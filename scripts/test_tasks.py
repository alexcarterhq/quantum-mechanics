"""Exercise the public claim protocol without making GitHub requests."""
from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone
import io
import json
import unittest
from unittest.mock import patch

from scripts import tasks


NOW = datetime(2026, 12, 31, 12, tzinfo=timezone.utc)


def comment(cid, user=1, hours=0, body="/claim"):
    return {"id": cid, "user": {"id": user}, "body": body,
            "created_at": (NOW + timedelta(hours=hours)).isoformat()}


def issue(number, priority="P1", size="S", track="python", **changes):
    data = {"number": number, "state": "open", "locked": False, "assignees": [],
            "labels": [{"name": t} for t in ("agent-ready", priority, f"size:{size}", track)],
            "comments": 0, "title": f"Work item {number}"}
    return {**data, **changes}


class TaskTests(unittest.TestCase):
    def test_conflict_and_release(self):
        first, second = comment(10), comment(11, 2)
        self.assertEqual(tasks.active([second, first], NOW), 10)
        self.assertEqual(tasks.active([first, comment(12, 2, body="/release 10")], NOW), 10)
        self.assertEqual(tasks.active([first, comment(13, body="/release 11")], NOW), 10)
        self.assertIsNone(tasks.active([first, second, comment(14, body="/release 10")], NOW))
        self.assertEqual(tasks.active([first, second, comment(14, body="/release 10"),
                                       comment(15, 2)], NOW), 15)

    def test_expiry_does_not_resurrect_a_losing_claim(self):
        pair = [comment(7, hours=-24), comment(8, 2, -1)]
        self.assertIsNone(tasks.active(pair, NOW))
        self.assertEqual(tasks.active(pair + [comment(9, 3)], NOW), 9)

    def test_comment_must_be_an_exact_command(self):
        history = [comment(1, body="try /claim"), comment(2, body="/claim again"),
                   comment(3, body=None), comment(4, body="/claim\nWorking on this.")]
        self.assertEqual(tasks.active(history, NOW), 4)

    def test_locks_labels_and_pull_requests(self):
        for extra in ({"locked": True}, {"state": "closed"}, {"pull_request": {}},
                      {"assignees": [{"id": 3}]}, {"labels": []}):
            self.assertIsNone(tasks.rank(issue(12, **extra)))
        pulls = [{"body": "Closes #12", "head": {"ref": "feature"}},
                 {"body": None, "head": {"ref": "task-19-example"}},
                 {"body": "Refs #4", "head": {"ref": "partial"}}]
        self.assertEqual(tasks.in_review(pulls), {12, 19, 4})

    @patch.object(tasks.subprocess, "check_output")
    def test_paginated_output_and_fixed_comment_destination(self, run):
        run.side_effect = [b'[[{"id": 1}], [{"id": 2}]]', b'{"id": 3}']
        self.assertEqual(tasks.comments(12), [{"id": 1}, {"id": 2}])
        self.assertEqual(run.call_args.args[0][-2:], ["--paginate", "--slurp"])
        endpoint = "repos/alexcarterhq/quantum-mechanics/issues/12/comments"
        self.assertEqual(tasks.api(endpoint, body="/release 1"), {"id": 3})
        self.assertEqual(run.call_args.args[0], ["gh", "api", "--hostname", "github.com",
                         endpoint, "--method", "POST", "--raw-field", "body=/release 1"])

    @patch.object(tasks, "api")
    def test_filtered_listing_has_no_side_effects(self, api):
        api.side_effect = [[issue(2, "P2"), issue(5), issue(4, track="lean"),
                            issue(1, size="M"), issue(7, comments=1), issue(6)],
                           [{"body": "Fixes #6", "head": {"ref": "fix"}}],
                           [comment(11)]]
        with patch.object(tasks, "now", return_value=NOW), redirect_stdout(io.StringIO()) as out:
            self.assertEqual(tasks.main(["list", "--track", "python", "--max-size", "S"]), 0)
        self.assertEqual([x["number"] for x in json.loads(out.getvalue())], [5, 2])
        self.assertTrue(all("body" not in c.kwargs for c in api.call_args_list))

    @patch.object(tasks, "api")
    def test_two_agents_same_account_detect_lost_race(self, api):
        api.side_effect = [issue(1), [], [], comment(101), issue(1), [],
                           [comment(101), comment(100)]]
        with patch.object(tasks, "now", return_value=NOW), redirect_stdout(io.StringIO()):
            self.assertEqual(tasks.main(["claim", "1"]), 1)
        writes = [c.kwargs["body"] for c in api.call_args_list if "body" in c.kwargs]
        self.assertEqual(len(writes), 1)
        self.assertEqual(writes[0].splitlines()[0], "/claim")

    @patch.object(tasks, "api")
    def test_claim_and_check(self, api):
        api.side_effect = [issue(1), [], [], comment(101), issue(1), [], [comment(101)],
                           issue(1), [], [comment(101)]]
        with patch.object(tasks, "now", return_value=NOW), redirect_stdout(io.StringIO()) as out:
            self.assertEqual(tasks.main(["claim", "1"]), 0)
            self.assertIn("101", out.getvalue())
            self.assertEqual(tasks.main(["check", "1", "101"]), 0)

    @patch.object(tasks, "api")
    def test_preexisting_claim_blocks_a_new_comment(self, api):
        api.side_effect = [issue(4), [], [comment(10)]]
        with patch.object(tasks, "now", return_value=NOW), redirect_stdout(io.StringIO()):
            self.assertEqual(tasks.main(["claim", "4"]), 1)
        self.assertTrue(all("body" not in c.kwargs for c in api.call_args_list))

    @patch.object(tasks, "api")
    def test_release_checks_account_and_claim_id(self, api):
        api.side_effect = [[comment(10)], {"id": 2}, [comment(10)], {"id": 1},
                           comment(12, body="/release 10")]
        with patch.object(tasks, "now", return_value=NOW), redirect_stdout(io.StringIO()):
            self.assertEqual(tasks.main(["release", "4", "10"]), 1)
            self.assertEqual(tasks.main(["release", "4", "10"]), 0)
        self.assertEqual(api.call_args_list[-1].kwargs["body"], "/release 10")
