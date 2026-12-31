"""Look up one paper with no catalog or network dependency."""
from __future__ import annotations

import gzip
import hashlib
import io
import json
import shutil
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import arxiv_pdf, catalog, lookup, reading, shards, snapshot
from literature.tests.test_documents import one_page
from sources import manuscripts, resolve
from sources.resolve import Edition


class RoutingTests(unittest.TestCase):
    def test_geiger_months_slots_and_modern_width(self):
        index = shards.load()
        cases = {"quant-ph/0603175v3": "quant-ph.tsv.xz", "0704.0001": "hep-ph.tsv.xz",
                 "1101.0001": "2011/1101.xxxx.jsonl", "1412.0339": "2014/1412.xxxx.jsonl",
                 "1501.00001": "2015/1501.0xxxx.jsonl", "2404.11272": "2024/2404.1xxxx.jsonl"}
        for key, name in cases.items():
            with self.subTest(key=key):
                self.assertEqual(index.file(key).name, name)
        for key in ("../missing", "quant-ph/0603999", "0901.4014", "1412.01234",
                    "1501.0012", "4206.00555", "2601.00001v0"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                index.file(key)

    def test_plan_is_local_and_specific(self):
        with patch.object(snapshot.File, "fetch", side_effect=AssertionError("unexpected fetch")):
            order = lookup.lookup("https://arxiv.org/pdf/1607.03236v3#page=16", plan=True)
            self.assertTrue(any(e["eligible"] for e in order["editions"]))
            wrong = lookup.lookup("1607.03236v999", plan=True)
            self.assertFalse(any(e["eligible"] for e in wrong["editions"]))
            author = lookup.lookup("2612.29586", plan=True)
            self.assertIn("carcassi-stone", [x["source"] for x in author["editions"]])
            pub = lookup.lookup("1902.02110v6", plan=True, fmt="tex")
            self.assertEqual([e["source"] for e in pub["editions"] if e["eligible"]],
                             ["publisher/1902.02110"])

    def test_category_and_file_mapping_integrity(self):
        with self.assertRaisesRegex(ValueError, "category table"):
            shards.Routing([], dict(files=["unknown"], months={}))
        with tempfile.TemporaryDirectory() as tmp:
            alt = Path(tmp) / "table.tsv"
            content = manuscripts.MANIFEST.read_text()
            rows = content.splitlines()
            alt.write_text("\n".join(rows[:-1]) + "\n")
            with self.assertRaisesRegex(ValueError, "digest"):
                manuscripts.read_manifest(alt)
            alt.write_text(content.replace("main.tex", "../main.tex", 1))
            with self.assertRaises(ValueError):
                manuscripts.read_manifest(alt)


class LookupTests(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.cache = Path(d.name)
        mock = patch.object(snapshot, "CACHE", self.cache)
        mock.start()
        self.addCleanup(mock.stop)
        self.paper = dict(id="1903.00221", categories="quant-ph", title="An example experiment",
                          authors=["A. Researcher"], abstract="One spin and two measurements.")
        self.metadata = json.dumps(self.paper).encode() + b"\n"
        self.file = snapshot.File("arxivdb", "2019/1903.0xxxx.jsonl", len(self.metadata),
                                  hashlib.sha256(self.metadata).hexdigest())
        self.source = b"Text of the first page.\n\nA spin is measured twice.\n"
        part = dict(file="main.tex", bytes=len(self.source), sha256=hashlib.sha256(self.source).hexdigest())
        self.edition = Edition("test", "test/example", "a" * 40, "preprint", "local", [part])
        self.routing = shards.Routing([self.file], dict(files=[], months={}))

    def test_fetch_cache_and_reuse(self):
        with patch.object(shards, "load", return_value=self.routing), \
             patch.object(resolve, "editions", return_value=[self.edition]), \
             patch("urllib.request.urlopen") as remote, patch("urllib.request.build_opener") as opener:
            with self.assertRaises(FileNotFoundError):
                lookup.lookup(self.paper["id"], offline=True)
            meta = io.BytesIO(self.metadata)
            meta.getheader = lambda name: str(len(self.metadata))
            remote.return_value = meta
            opener.return_value.open.return_value = io.BytesIO(self.source)
            data = lookup.lookup(self.paper["id"], text=True, contains="twice")
            self.assertEqual(data["metadata"]["title"], self.paper["title"])
            self.assertEqual(data["status"], "available")
            passage, = data["passages"]
            self.assertEqual(passage["locator"], "L3-L3")
            self.assertTrue(passage["url"].endswith("/preprint/main.tex#L3-L3"))
            repeat = lookup.lookup(self.paper["id"], text=True, offline=True, contains="twice")
            self.assertEqual(repeat, data)
            self.assertFalse(list(self.cache.rglob("*.sqlite")))
            self.assertEqual(lookup.lookup(self.paper["id"] + "v2", text=True, offline=True)
                             ["status"], "version_unavailable")
            remote.assert_called_once()
            opener.assert_called_once()
            self.file.path.write_bytes(gzip.compress(self.metadata.replace(b"spin", b"SpIn")))
            with self.assertRaisesRegex(ValueError, "integrity"):
                lookup.lookup(self.paper["id"], text=True)

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_direct_and_local_pdfs(self):
        data = one_page(b"arXiv:1903.00221v3 [quant-ph] 2 Apr 2019   Test passage", 8)
        path = self.cache / "another-filename.pdf"
        path.write_bytes(data)
        digest = hashlib.sha256(data).hexdigest()
        self.file.path.parent.mkdir(parents=True)
        self.file.path.write_bytes(gzip.compress(self.metadata))
        url = "https://arxiv.org/pdf/1903.00221v3#page=1"
        with patch.object(shards, "load", return_value=self.routing), \
             patch.object(resolve, "editions", return_value=[]), \
             patch("urllib.request.build_opener") as opener:
            local = lookup.lookup(url, local_pdf=path, offline=True, sha256=digest)
            text, = local["passages"]
            self.assertEqual((text["url"], text["sha256"], text["version"]), (url, digest, "v3"))
            self.assertTrue(local["pdf"]["checked_expected_digest"])
            self.assertEqual(local["pdf"]["origin"], "local")
            self.assertEqual(text["overlapping_claims"], [])
            self.assertEqual(lookup.lookup("1903.00221", local_pdf=path, locator="p2")["status"],
                             "no_matching_passage")
            with self.assertRaisesRegex(ValueError, "disagrees"):
                lookup.lookup("1903.00221v2", local_pdf=path)
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                lookup.lookup(url, local_pdf=path, sha256="0" * 64)
            with self.assertRaisesRegex(ValueError, "offline"):
                lookup.lookup(url, arxiv_pdf=True, offline=True)
            opener.assert_not_called()
            opener.return_value.open.return_value = io.BytesIO(data)
            direct = lookup.lookup(url, arxiv_pdf=True)
            self.assertEqual(direct["passages"][0]["content"], text["content"])
            self.assertEqual(direct["pdf"]["origin"], "arxiv")
            req, = opener.return_value.open.call_args.args
            self.assertEqual(req.full_url, "https://arxiv.org/pdf/1903.00221v3")
            self.assertFalse(list(self.cache.rglob("*.sqlite")))

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_stamp_and_url_rejection(self):
        self.assertEqual(arxiv_pdf.address("quant-ph/9805037", "v1"),
                         "https://arxiv.org/pdf/quant-ph/9805037v1")
        for address in ("../1234567", "https://example.org/a", "1903.00221v1"):
            with self.assertRaises(ValueError):
                arxiv_pdf.address(address, "")
        for text in (b"no stamp", b"arXiv:1903.00221v2", b"arXiv:1903.00222v2 2 Apr 2019",
                     b"arXiv:1903.00221v2 29 Feb 2019", b"arXiv:1903.00221v2 1 Foo 2019",
                     b"arXiv:1903.00221v2 1 Apr 2019 arXiv:1903.00221v2 2 Apr 2019",
                     b"arXiv:1903.00221v2 2 Apr 2019 arXiv:1903.00221v1 1 Apr 2019"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                arxiv_pdf.check_stamp(one_page(text, 6), "1903.00221")
        with self.assertRaisesRegex(ValueError, "signature"):
            arxiv_pdf.check_stamp(b"<html>failed</html>", "1903.00221")

    def test_bounds_and_cache_integrity(self):
        part, = self.edition.parts
        for filename in ("../escape.tex", "/root.tex"):
            with self.assertRaises(ValueError):
                self.edition.location(dict(part, file=filename))
        with patch("urllib.request.build_opener") as opener:
            opener.return_value.open.return_value = io.BytesIO(self.source + b"!")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                self.edition._read(self.cache, part, False)
            self.assertFalse(list(self.cache.rglob("main.tex")))
        with closing(catalog.connect(Path(":memory:"))) as con:
            self.file.path.parent.mkdir(parents=True)
            self.file.path.write_bytes(gzip.compress(self.metadata))
            with self.assertRaisesRegex(ValueError, "absent"):
                lookup.load_record(con, self.file, "1903.00222", True)
            self.assertEqual(con.execute("SELECT count(*) FROM papers").fetchone()[0], 0)

    def test_no_assumed_filename_versions(self):
        from literature.fts import verified_version
        entry = manuscripts.editions()["publisher/1902.02110"]
        member, = manuscripts.read_manifest()[entry["source"]]
        row = dict(source=entry["source"], revision=entry["revision"], id=entry["arxiv"],
                   edition_sha256=entry["sha256"], path=member["file"], sha256=member["sha256"])
        memo = {}
        self.assertEqual(verified_version(row, memo), "v6")
        for field in ("edition_sha256", "path", "revision", "sha256", "source", "id"):
            self.assertIsNone(verified_version(dict(row, **{field: "changed"}), memo))
