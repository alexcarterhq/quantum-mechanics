"""Small offline tests for untrusted multi-file TeX and archived evidence."""

import hashlib
import json
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import catalog, reading, report
from . import july, manuscripts, pinned_pdf, rendered, resolve, verify


def pin(name, data):
    return dict(file=name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                blob=hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest())


class JulyTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.cache = self.base / "july"
        self.cache.mkdir()
        self.paper = dict(id="2307.12000", title="Microwave spectra of a trapped spin",
                          authors=["Alice B. Researcher"], categories="quant-ph")
        self.meta = dict(arxiv_id=self.paper["id"], title=self.paper["title"],
                         authors=self.paper["authors"], submission_date="2023-06-30T14:00:00Z",
                         revised_dates=["2023-10-10T14:00:00Z"])
        self.members = {
            "main.tex": (b"\\documentclass{article}\n\\title{Microwave spectra of a trapped spin}\n"
                         b"\\author{A. B. Researcher}\n\\begin{document}\n"
                         b"\\input{../ignored.tex}\n\\end{document}\n"),
            "main.bbl": b"\\bibitem{fixture} arXiv:2101.12345\n",
            "parts/appendix.tex": b"% A comment only\n\\section{Spin states}\n\\input{unlisted}\n",
        }
        self.row = self.make()
        self.key = july.KEY + self.row["id"]

    def make(self, **updates):
        info = json.dumps(dict(self.meta, **updates)).encode()
        part = pin("metadata.json", info)
        files = [pin(k, v) for k, v in sorted(self.members.items())]
        self.blobs = {p["blob"]: self.members[p["file"]] for p in files}
        self.blobs[part["blob"]] = info
        return dict(id=self.paper["id"], release="v2", metadata=part, main="main.tex",
                    files=files, edition=rendered.edition(files), identity="title-author")

    def save(self):
        for blob, data in self.blobs.items():
            (self.cache / blob).write_bytes(data)

    def test_manifest_bounds_and_paths(self):
        target = self.base / "manifest.jsonl"

        def read(*rows):
            target.write_text("".join(json.dumps(r) + "\n" for r in rows))
            return july.read_manifest(target)

        row = self.row
        self.assertEqual(read(row), [row])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(row, row)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(row, dict(row, id="2307.13000"))
        for key, value in (("id", "2307/12"), ("release", "../v1"), ("main", "main.bbl"),
                           ("files", row["files"][::-1]), ("files", row["files"] * 19),
                           ("metadata", dict(row["metadata"], bytes=july.META_BYTES + 1))):
            with self.subTest(key=key), self.assertRaises(ValueError):
                read(dict(row, **{key: value}))
        for path in ("../x.tex", "/x.tex", "p\\x.tex", "p//x.tex", ".hidden/x.tex", "file.sty"):
            files = [dict(row["files"][0], file=path)] + row["files"][1:]
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "unsafe"):
                read(dict(row, files=files, edition=rendered.edition(files)))
        oversized = [dict(row["files"][0], bytes=july.MAX_BYTES)] + row["files"][1:]
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            read(dict(row, files=oversized))

    def test_resumable_pinned_fetch_and_failure(self):
        expected = july.folder(self.row)
        remote = {expected + "/" + k: v for k, v in self.members.items()}
        remote["23127538_data/2307-12000/metadata.json"] = json.dumps(self.meta).encode()

        def get(repo, revision, name, size):
            self.assertEqual((repo, revision), (july.REPO, july.REVISION))
            self.assertEqual(len(remote[name]), size)
            return remote[name]

        with patch.object(pinned_pdf, "_download", side_effect=get) as download:
            info, files = july.acquire(self.cache, self.row, fetch=True)
            self.assertEqual((info, files), (self.meta, self.members))
            july.acquire(self.cache, self.row, fetch=True)
            self.assertEqual(download.call_count, len(remote))
        self.assertEqual(set(p.name for p in self.cache.iterdir()), self.blobs.keys())
        path = self.cache / self.row["metadata"]["blob"]
        path.unlink()
        with patch.object(pinned_pdf, "_download", return_value=b"{}"):
            with self.assertRaisesRegex(ValueError, "mismatch"):
                july.acquire(self.cache, self.row, fetch=True)
        self.assertFalse(path.exists())
        path.symlink_to(self.base / "absent")
        with self.assertRaisesRegex(ValueError, "unsafe"):
            july.acquire(self.cache, self.row, fetch=True)

    def test_only_independent_evidence(self):
        main = self.members["main.tex"]
        self.assertEqual(july.identity(self.meta, main, self.paper), "title-author")
        for data in (main.replace(b"\\title", b"%\\title"),
                     main.replace(b"\\author", b"%\\author"),
                     main.replace(b"\\end{document}", b"%\\end{document}")):
            with self.assertRaises(ValueError):
                july.identity(self.meta, data, self.paper)
        for changes in (dict(title="Another manuscript"), dict(authors=["Different Person"])):
            with self.assertRaisesRegex(ValueError, "disagreement"):
                july.identity(dict(self.meta, **changes), main, self.paper)
        for changes in (dict(arxiv_id="2307.12001"), dict(revised_dates=[]),
                        dict(revised_dates=["2021-10-10T14:00:00Z"])):
            row = self.make(**changes)
            self.save()
            with self.assertRaises(ValueError):
                july.acquire(self.cache, row)
        for bad in (b"%PDF-1.4", b"\0binary"):
            self.members["parts/appendix.tex"] = bad
            row = self.make()
            self.save()
            with self.assertRaisesRegex(ValueError, "binary"):
                july.acquire(self.cache, row)

    def test_offline_read_routing_and_rollback(self):
        self.save()
        path = self.base / "test.sqlite"
        ident = self.row["id"]
        with closing(catalog.connect(path)) as db, patch.object(july, "read_manifest", return_value=[self.row]):
            with db:
                catalog.store_batch(db, "example", "fixture", "2026-12-29", "", iter([self.paper]))
            with self.assertRaisesRegex(ValueError, "missing"):
                july.add(db, self.cache, self.row, check=True)
            edition, = [e for e in resolve.editions(ident) if e.source == self.key]
            self.assertEqual(edition.url, july.url(self.row))
            self.assertEqual(edition.summarize()["versions"], [])
            self.assertTrue(edition.matches("", "tex"))
            self.assertFalse(edition.matches("v2", "tex"))
            with patch.object(pinned_pdf, "_download", side_effect=AssertionError):
                edition.parse(db, self.base, ident, offline=True)
            self.assertFalse(july.add(db, self.cache, self.row))
            with patch.object(july, "installed", return_value=False):
                with self.assertRaisesRegex(ValueError, "incomplete"):
                    july.add(db, self.cache, self.row, force=True)
            self.assertTrue(july.installed(db, self.row))
            self.assertEqual(db.execute("SELECT paper FROM citations").fetchone()[0], "2101.12345")
            article = reading.read(db, ident, path="parts/appendix.tex")
            first = article["passages"][0]
            self.assertEqual(first["edition_kind"], "archived_tex")
            self.assertIsNone(first["version_evidence"])
            link = edition.url.replace("/tree/", "/blob/") + "/parts/appendix.tex#L2-L3"
            self.assertEqual(first["url"], link)
            self.assertEqual(reading.read(db, ident + "v2")["status"], "version_unavailable")
            self.assertNotIn(self.key, manuscripts.read_manifest(include_july=False))
            claim = dict(id="fixture", revision=july.REVISION, path="parts/appendix.tex",
                         paper=ident, edition_sha256=self.row["edition"],
                         sha256=first["sha256"], lines=[2, 3])
            entry = dict(manuscripts.editions()[self.key], members=manuscripts.read_manifest()[self.key])
            self.assertIn(link, report.line_reference(claim, entry))
            sample = dict(papers=[dict(self.paper, id=ident + "v2")], observed="2026-12-29", via="test")
            page = verify.markdown(db, sample, verify.crosscheck(db, sample))
            self.assertIn("## July 2023 manuscript sources", page)
            self.assertNotIn("### Source july/", page)
        with closing(catalog.readonly(path)) as db:
            self.assertFalse(july.add(db, self.cache, self.row, check=True))
            with self.assertRaisesRegex(ValueError, "read-only"):
                july.add(db, self.cache, self.row, check=True, fetch=True)
            self.assertEqual(db.total_changes, 0)
