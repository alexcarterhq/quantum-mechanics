"""Synthetic, offline tests for the proof archive, staging and single-paper reader."""
import csv
import hashlib
import io
import json
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from literature import catalog, fts, reading, report
from . import manuscripts, proofs as p, resolve, verify


def pin(prefix, data):
    return {prefix + "bytes": len(data),
            prefix + "blob": hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(),
            prefix + "sha256": hashlib.sha256(data).hexdigest()}


class ProofsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.cache = self.base / "proofs"
        self.cache.mkdir()
        self.paper = dict(id="2501.01234", title="A spin measurement on the line",
                          authors=["Alice B. Researcher"], categories="math.SP")
        self.tex = (b"\\documentclass{article}\n\\title{A spin measurement on the line}\n"
                    b"\\author{A. B. Researcher}\n\\begin{document}\n"
                    b"\\input{not-run} A citation arXiv:2307.11071.\n\\end{document}\n")
        self.row = dict(id=self.paper["id"], version="v2", code="123456",
                        identity="title-author", **pin("", self.tex))
        self.row["edition"] = p.rendered.edition([dict(file=p.FILE, sha256=self.row["sha256"])])
        self.info = dict(problem_id="123456", source_id="arxiv:2501.01234v2",
                         source_version="arXiv:2501.01234v2 (CC BY 4.0)",
                         source_url="https://arxiv.org/abs/2501.01234v2",
                         license="CC BY 4.0", license_path="licenses/arxiv-2501.01234-CC-BY-4.0.txt",
                         origin_class="human_authored_native_tex",
                         primary=dict(source_file="sources/123456/source0.tex",
                                      source_sha256=self.row["sha256"]))
        self.notice = (b"CC BY 4.0 https://creativecommons.org/licenses/by/4.0/\n"
                       b"Source: https://arxiv.org/abs/2501.01234v2\n")
        self.meta = json.dumps(self.info).encode()
        self.row.update(pin("provenance_", self.meta))
        self.row.update(pin("notice_", self.notice))

    def save(self):
        for key, data in zip(p.LIMITS, (self.tex, self.meta, self.notice)):
            (self.cache / self.row[key + "blob"]).write_bytes(data)

    def test_manifest(self):
        path = self.base / "list.tsv"

        def parse(*entries):
            with path.open("w", newline="") as handle:
                writer = csv.DictWriter(handle, p.HEADER, delimiter="\t", extrasaction="ignore")
                writer.writeheader()
                writer.writerows(entries)
            return p.read_manifest(path)

        self.assertEqual(parse(self.row), [self.row])
        with self.assertRaisesRegex(ValueError, "empty"):
            parse()
        with self.assertRaisesRegex(ValueError, "duplicate"):
            parse(self.row, self.row)
        for change in [dict(id="2513.01234"), dict(version="v0"), dict(code="../23"),
                       dict(identity="filename"), dict(blob="../bad"), dict(bytes=0),
                       dict(notice_bytes=10**7), dict(provenance_sha256="x" * 64)]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                parse(dict(self.row, **change))

    def test_stage_and_resume(self):
        absent = self.base / "missing.sqlite"
        args = ["proofs", "--stage", "--db", str(absent), "--cache", str(self.cache)]
        files = [self.meta, self.notice, self.tex]
        with patch.object(p.pinned_pdf, "_download", side_effect=files) as fetch, \
                patch.object(p, "read_manifest", return_value=[self.row]), \
                patch("sys.argv", args), redirect_stdout(io.StringIO()):
            p.main()
            p.main()
            self.assertEqual(fetch.call_count, 3)
            self.assertEqual([call.args[2] for call in fetch.call_args_list], [
                "editable-corpus/sources/123456/provenance.json",
                "editable-corpus/licenses/arxiv-2501.01234-CC-BY-4.0.txt",
                "editable-corpus/sources/123456/source0.tex"])
        self.assertFalse(absent.exists())
        self.assertEqual(p.acquire(self.cache, self.row), self.tex)
        target = self.cache / self.row["blob"]
        target.write_bytes(b"x" * len(self.tex))
        with self.assertRaisesRegex(ValueError, "digest"):
            p.acquire(self.cache, self.row, True)
        target.unlink()
        target.symlink_to(absent)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            p.acquire(self.cache, self.row)

    def test_failure_never_publishes_damaged_file(self):
        with self.assertRaises(FileNotFoundError):
            p.acquire(self.cache, self.row)
        with patch.object(p.pinned_pdf, "_download", return_value=self.meta + b"x"):
            with self.assertRaisesRegex(ValueError, "digest"):
                p.acquire(self.cache, self.row, True)
        self.assertFalse(list(self.cache.iterdir()))

    def test_sidecars_must_agree_even_if_individually_pinned(self):
        self.save()
        for change in [dict(source_id="arxiv:2501.01234v3"), dict(problem_id="123457"),
                       dict(license="unknown"), dict(license_path="../wrong"),
                       dict(origin_class="annotation"), dict(primary={}),
                       dict(primary=dict(self.info["primary"], source_sha256="1" * 64))]:
            info = json.dumps(dict(self.info, **change)).encode()
            row = dict(self.row, **pin("provenance_", info))
            (self.cache / row["provenance_blob"]).write_bytes(info)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "provenance"):
                p.acquire(self.cache, row)
        for notice in [self.notice.replace(b"CC BY", b"Other"), self.notice.replace(b"v2", b"v21")]:
            row = dict(self.row, **pin("notice_", notice))
            (self.cache / row["notice_blob"]).write_bytes(notice)
            with self.assertRaisesRegex(ValueError, "rights"):
                p.acquire(self.cache, row)

    def test_independent_identity(self):
        self.assertEqual(p.identity(self.tex, self.paper), "title-author")
        with self.assertRaisesRegex(ValueError, "title-author"):
            p.identity(self.tex, dict(self.paper, authors=["Different Name"]))
        with self.assertRaisesRegex(ValueError, "complete"):
            p.identity(self.tex[:-17], self.paper)
        abstract = "An explicit commutation relation for observables of a quantum system. " * 7
        body = self.tex.replace(b"\\input", abstract.encode() + b"\\input")
        self.assertEqual(p.identity(body, dict(self.paper, title="Different", abstract=abstract)),
                         "abstract")

    def test_checked_ingestion_routing_and_rollback(self):
        self.save()
        db = self.base / "test.sqlite"
        key = "proof/2501.01234"
        with closing(catalog.connect(db)) as con, patch.object(p, "read_manifest", return_value=[self.row]):
            with con:
                catalog.store_batch(con, "example", "fixture", "2026-12-29", "", iter([self.paper]))
            with self.assertRaisesRegex(ValueError, "missing"):
                p.add(con, self.cache, self.row, check=True)
            with self.assertRaisesRegex(ValueError, "read-only"):
                p.add(con, self.cache, self.row, check=True, fetch=True)
            edition, = [e for e in resolve.editions(self.row["id"]) if e.source == key]
            self.assertTrue(edition.matches("v2", "tex"))
            self.assertFalse(edition.matches("v1", "tex"))
            self.assertFalse(edition.matches("v2", "pdf"))
            self.assertEqual(edition.url, p.url(self.row))
            with patch.object(p.pinned_pdf, "_download", side_effect=AssertionError):
                edition.parse(con, self.base, self.row["id"], offline=True)
            self.assertFalse(p.add(con, self.cache, self.row))
            with patch.object(p, "installed", return_value=False):
                with self.assertRaisesRegex(ValueError, "incomplete"):
                    p.add(con, self.cache, self.row, force=True)
            self.assertTrue(p.installed(con, self.row))
            self.assertEqual(con.execute("SELECT paper FROM citations").fetchone()[0], "2307.11071")
            first = reading.read(con, "2501.01234v2")["passages"][0]
            self.assertEqual(first["version_evidence"], "archive_provenance")
            self.assertTrue(first["url"].startswith(edition.url + "#L"))
            self.assertEqual(reading.read(con, "2501.01234v3")["status"], "version_unavailable")
            self.assertIsNone(fts.verified_version(dict(first, sha256="0" * 64), {}))
            member, = manuscripts.read_manifest()[key]
            self.assertEqual(member["sha256"], self.row["sha256"])
            self.assertNotIn(key, manuscripts.read_manifest(include_proofs=False))
            claim = dict(id="example", revision=p.REVISION, path=p.FILE, paper=self.row["id"],
                         edition_sha256=self.row["edition"], sha256=self.row["sha256"], lines=[2, 4])
            ref = report.line_reference(claim, dict(manuscripts.editions()[key], members=[member]))
            self.assertIn(edition.url + "#L2-L4", ref)
            sample = dict(papers=[dict(self.paper, id="2501.01234v2")], observed="2026-12-29", via="test")
            page = verify.markdown(con, sample, verify.crosscheck(con, sample))
            self.assertIn("## Author TeX from the proof archive", page)
            self.assertNotIn("### Source proof/", page)
        with closing(catalog.readonly(db)) as con:
            self.assertFalse(p.add(con, self.cache, self.row, check=True))
            self.assertEqual(con.total_changes, 0)
