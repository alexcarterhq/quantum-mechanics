"""Offline checks for lab-hosted editions, including ambiguous paper titles."""
import csv
import hashlib
import io
import shutil
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import catalog
from literature.tests.test_documents import one_page
from . import labs


class LabTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.paper = dict(id="1704.01234", categories="quant-ph",
                          title="Spin projection for a qubit", authors=["A. Jones", "C. Lee"])
        self.page = "Spin projection for a qubit A. Jones, C. Lee doi:10.1234/test"
        self.data = one_page(self.page.encode(), size=8)
        self.row = dict(repo="kwiat", path="papers/My Collection.Data/PDF/My paper.pdf",
                        file="1704.01234.pdf", id=self.paper["id"], doi="10.1234/test",
                        provenance="lab", rights="source-terms",
                        identity="title-authors", version="", bytes=str(len(self.data)),
                        blob=hashlib.sha1(b"blob %d\0" % len(self.data) + self.data).hexdigest(),
                        sha256=hashlib.sha256(self.data).hexdigest())

    def test_byline_and_stamp(self):
        self.assertEqual(labs.identity(self.page, self.paper, self.row["doi"]), ("", "title-authors"))
        with self.assertRaisesRegex(ValueError, "DOI"):
            labs.identity(self.page, self.paper, "10.1234/test2")
        # A title collision in the real collection motivated testing both surname and scope.
        for page in [self.paper["title"] + " Another Researcher", self.page.replace("Jones", "Smith"),
                     "Jones and Lee\n" + self.paper["title"], self.paper["title"] + " " * 355 + "Jones Lee"]:
            with self.subTest(page=page), self.assertRaisesRegex(ValueError, "authors"):
                labs.identity(page, self.paper)
        sole = dict(self.paper, authors=["Alice Researcher"])
        self.assertEqual(labs.identity(sole["title"] + " Alice Researcher", sole), ("", "title-authors"))
        stamp = "arXiv:1704.01234v2 [quant-ph] 03 Apr 2017\n"
        self.assertEqual(labs.identity(stamp + self.page, self.paper), ("v2", "stamp"))
        with self.assertRaisesRegex(ValueError, "conflicting"):
            labs.identity(stamp.replace("1234", "1235") + self.page, self.paper)
        with self.assertRaisesRegex(ValueError, "title"):
            labs.identity(stamp + "Another title entirely", self.paper)

    def test_manifest(self):
        path = self.root / "manifest.tsv"

        def read(*rows):
            with path.open("w", encoding="utf-8", newline="") as handle:
                writer = csv.DictWriter(handle, delimiter="\t", fieldnames=labs.HEADER)
                writer.writeheader()
                writer.writerows(rows)
            return labs.read_manifest(path)

        self.assertEqual(read(self.row), [self.row])
        curated = dict(self.row, repo="gates", path="01_gate_calibration/demo.pdf",
                       provenance="curated")
        self.assertTrue(labs.is_lab(read(self.row)[0]))
        self.assertFalse(labs.is_lab(read(curated)[0]))
        self.assertIn("Curated public PDF", labs.rights(curated))
        self.assertEqual(labs.terms("Creative Commons Attribution License 4.0", ""), "CC-BY-4.0")
        self.assertEqual(labs.terms("arXiv copy", "v1"), "arxiv-copy")
        for change in [dict(path="/paper.pdf"), dict(path="papers/My Collection.Data/PDF/../a.pdf"),
                       dict(repo="unknown"), dict(file="../x.pdf"), dict(doi="abc"), dict(version="v1"),
                       dict(identity="stamp"), dict(id="1704.01234v1"), dict(blob="0" * 39),
                       dict(provenance="curated"), dict(rights="arxiv-copy"),
                       dict(bytes=str(labs.MAX_BYTES + 1))]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                read(dict(self.row, **change))
        with self.assertRaises(ValueError):
            read(self.row, self.row)

    def test_cache(self):
        target = self.root / self.row["file"]
        with patch.object(labs.pinned_pdf.urllib.request, "build_opener") as opener:
            request = opener.return_value.open
            request.return_value = io.BytesIO(self.data + b"!extra")
            with self.assertRaisesRegex(ValueError, "digest"):
                labs.acquire(self.root, self.row, True)
            self.assertFalse(target.exists())
            request.return_value = io.BytesIO(self.data)
            self.assertEqual(labs.acquire(self.root, self.row, True), self.data)
            url = request.call_args.args[0]
            self.assertIn(labs.PINS["kwiat"][1], url)
            self.assertIn("My%20Collection.Data/PDF/My%20paper.pdf", url)
            self.assertTrue(labs.url(self.row).endswith("/PDF/My%20paper.pdf"))
            self.assertEqual(labs.acquire(self.root, self.row), self.data)
            for change in [dict(blob="f" * 40), dict(sha256="f" * 64)]:
                with self.assertRaisesRegex(ValueError, "digest"):
                    labs.acquire(self.root, dict(self.row, **change), True)
            target.unlink()
            target.symlink_to(self.root / "missing")
            with self.assertRaisesRegex(ValueError, "unsafe"):
                labs.acquire(self.root, self.row, True)
            self.assertEqual(request.call_count, 2)

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_index_once_and_verify_read_only(self):
        (self.root / self.row["file"]).write_bytes(self.data)
        db = self.root / "example.sqlite"
        with closing(catalog.connect(db)) as con:
            with con:
                catalog.store_batch(con, "example", "fixture", "2026-12-29", "", iter([self.paper]))
            with self.assertRaisesRegex(ValueError, "absent"):
                labs.add(con, self.root, self.row, check=True)
            self.assertTrue(labs.add(con, self.root, self.row))
            self.assertFalse(labs.add(con, self.root, self.row))
            with self.assertRaisesRegex(ValueError, "abstract evidence"):
                labs.add(con, self.root, dict(self.row, repo="gates", provenance="curated",
                                             path="01_gate_calibration/example.pdf"))
            with self.assertRaisesRegex(ValueError, "rights notice"):
                labs.add(con, self.root, dict(self.row, rights="CC-BY-4.0"))
            with self.assertRaisesRegex(ValueError, "evidence changed"):
                labs.add(con, self.root, dict(self.row, version="v2"), force=True)
            self.assertTrue(labs.installed(con, self.row))
            self.assertEqual(con.execute("SELECT locator FROM passages").fetchone()[0], "p1")
        with closing(catalog.readonly(db)) as con:
            self.assertFalse(labs.add(con, self.root, self.row, check=True))
            self.assertEqual(con.total_changes, 0)
