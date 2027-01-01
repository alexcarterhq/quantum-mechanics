"""List or reserve one task on the upstream GitHub repository using the gh CLI."""
from __future__ import annotations

import argparse
from datetime import datetime, timedelta, timezone
import json
import re
import subprocess
import sys

REPO = "alexcarterhq/quantum-mechanics"
BASE = f"repos/{REPO}"
PRIORITIES = ("P1", "P2", "P3")
SIZES = ("S", "M", "L")
TRACKS = ("python", "lean", "documentation")
LEASE = timedelta(hours=24)


def api(path: str, *, pages: bool = False, body: str | None = None):
    """Only explicit claim and release operations write comments."""
    cmd = ["gh", "api", "--hostname", "github.com", path]
    if pages:
        cmd += ["--paginate", "--slurp"]
    if body is not None:
        cmd += ["--method", "POST", "--raw-field", f"body={body}"]
    data = json.loads(subprocess.check_output(cmd, timeout=90))
    return [item for page in data for item in page] if pages else data


def now() -> datetime:
    return datetime.now(timezone.utc)


def active(history: list[dict], at: datetime) -> int | None:
    """First eligible comment wins. A losing comment never becomes a reservation."""
    winner = None
    owner = None
    expires = at
    for msg in sorted(history, key=lambda x: (x["created_at"], x["id"])):
        written = datetime.fromisoformat(msg["created_at"])
        if written >= expires:
            winner = None
        command = (msg.get("body") or "").partition("\n")[0].strip()
        author = (msg.get("user") or {}).get("id")
        if command == "/claim" and winner is None:
            winner, owner, expires = msg["id"], author, written + LEASE
        elif winner and author and author == owner and command == f"/release {winner}":
            winner = None
    return winner if at < expires else None


def rank(issue: dict) -> tuple | None:
    if (issue["state"] != "open" or "pull_request" in issue or issue["locked"]
            or issue["assignees"]):
        return None
    tags = {label["name"] for label in issue["labels"]}
    priorities = tags.intersection(PRIORITIES)
    sizes = {s for s in SIZES if f"size:{s}" in tags}
    tracks = tags.intersection(TRACKS)
    if "agent-ready" not in tags or any(len(group) != 1 for group in (priorities, sizes, tracks)):
        return None
    return priorities.pop(), issue["number"], tracks.pop(), sizes.pop()


def in_review(pulls: list[dict]) -> set[int]:
    covered = set()
    pattern = (r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?|refs?)\s*:?\s+"
               rf"(?:#|{REPO}#|https://github\.com/{REPO}/issues/)([0-9]+)\b")
    for pr in pulls:
        if match := re.match(r"task-(\d+)(?:-|$)", pr["head"]["ref"]):
            covered.add(int(match[1]))
        for number in re.findall(pattern, pr["body"] or "", re.I):
            covered.add(int(number))
    return covered


def reviews() -> set[int]:
    return in_review(api(f"{BASE}/pulls?state=open&base=main&per_page=100", pages=True))


def comments(number: int) -> list[dict]:
    return api(f"{BASE}/issues/{number}/comments?per_page=100", pages=True)


def available(track: str | None, limit: str) -> list[dict]:
    issues = api(f"{BASE}/issues?state=open&labels=agent-ready&per_page=100", pages=True)
    covered = reviews()
    items = []
    for issue in issues:
        key = rank(issue)
        if key is None:
            continue
        priority, number, kind, size = key
        if number in covered or (track and kind != track) or SIZES.index(size) > SIZES.index(limit):
            continue
        if issue["comments"] and active(comments(number), now()):
            continue
        items.append(dict(priority=priority, number=number, track=kind, size=size,
                          title=issue["title"], url=f"https://github.com/{REPO}/issues/{number}"))
    return sorted(items, key=lambda x: (x["priority"], x["number"]))


def eligible(number: int, expected: int | None) -> bool:
    issue = api(f"{BASE}/issues/{number}")
    return (rank(issue) is not None and number not in reviews()
            and active(comments(number), now()) == expected)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    listing = commands.add_parser("list", help="show available tasks, highest priority first")
    listing.add_argument("--track", choices=TRACKS)
    listing.add_argument("--max-size", choices=SIZES, default="L")
    for action, help_text in (("claim", "post /claim and verify the winning comment ID"),
                              ("check", "verify a reservation without posting"),
                              ("release", "post /release for your own active reservation")):
        p = commands.add_parser(action, help=help_text)
        p.add_argument("issue", type=int)
        if action != "claim":
            p.add_argument("claim_id", type=int)
    args = parser.parse_args(argv)
    if args.action == "list":
        print(json.dumps(available(args.track, args.max_size), indent=2))
        return 0
    n = args.issue
    if n < 1:
        parser.error("use a positive issue number")
    thread = f"{BASE}/issues/{n}/comments"
    if args.action == "release":
        history = comments(n)
        winner = active(history, now())
        if winner == args.claim_id:
            msg = next(m for m in history if m["id"] == winner)
            if msg["user"]["id"] == api("user")["id"]:
                api(thread, body=f"/release {winner}")
                print(f"Released #{n}.")
                return 0
        print("No matching active claim by your account.")
        return 1
    if args.action == "claim":
        if not eligible(n, None):
            print(f"#{n} is unavailable. No comment posted.")
            return 1
        claim = api(thread, body="/claim\nI am working on this task for up to 24 hours.")["id"]
        print(f"Claim comment ID: {claim}", flush=True)
    else:
        claim = args.claim_id
    if eligible(n, claim):
        print(f"Confirmed #{n} with claim {claim}.")
        return 0
    print("Claim not confirmed. Stop and recheck the issue before starting work.")
    return 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit(f"GitHub request failed. Check the thread before retrying any write. {exc}")
