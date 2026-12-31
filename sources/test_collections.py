"""Test reviewed PDF identity, bounded acquisition, and the offline replay."""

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
from . import collections as c


class CollectionTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.paper = dict(id="1604.07422", categories="quant-ph",
                          title="Projective readout for a model spin system",
                          authors=["Alice Researcher"])
        # Keep the fixture's PDF object offsets intact.
        old = b"Probability of the selected spin"
        self.data = one_page().replace(old, b"arXiv:1604.07422v1 25 Apr 2016".ljust(len(old)))
        self.row = dict(file="ptl(20).pdf", id=self.paper["id"], version="v1", identity="stamp",
                        bytes=str(len(self.data)), sha256=hashlib.sha256(self.data).hexdigest())
        self.file = self.root / self.row["file"]

    def test_identity(self):
        stamp = "arXiv:1604.07422v2 [quant-ph] 25 Apr 2016"
        self.assertEqual(c.evidence("Different title\n" + stamp, self.paper), ("v2", "stamp"))
        self.assertEqual(c.evidence("arXiv:quant-ph/0006043v2 28 Mar 2001",
                                    dict(id="quant-ph/0006043")), ("v2", "stamp"))
        page = self.paper["title"] + "\nAlice Researcher\n"
        self.assertEqual(c.evidence(page, self.paper), ("", "title-author"))
        for bad in ["See " + stamp, stamp.replace("v2", "v1") + "\n" + stamp,
                    stamp.replace("07422", "07423"), stamp.replace("25", "32")]:
            with self.assertRaises(ValueError):
                c.evidence(page + bad, self.paper)
        with self.assertRaises(ValueError):
            c.evidence(page, dict(self.paper, authors=["Another Person"]))
        abstract = "The projective readout of a spin observable on a normalized state. " * 4
        paper = dict(self.paper, abstract=abstract)
        self.assertEqual(c.evidence("Paper\n" + abstract, paper), ("", "abstract"))
        with self.assertRaises(ValueError):
            c.evidence(abstract[:-10], paper)

    def test_manifest_rejects_duplicates_and_unsafe_fields(self):
        path = self.root / "fixture.tsv"

        def read(*rows):
            with path.open("w", encoding="utf-8", newline="") as f:
                writer = csv.DictWriter(f, delimiter="\t", fieldnames=c.HEADER)
                writer.writeheader()
                writer.writerows(rows)
            return c.read_manifest(path)

        self.assertEqual(read(self.row), [self.row])
        earlier = c.stamped.read_manifest()[0]["sha256"]
        for change in [dict(file="../x.pdf"), dict(file="abc(2).pdf"), dict(version=""),
                       dict(identity="title"), dict(id="1604.07422v1"), dict(sha256=earlier),
                       dict(bytes=str(c.MAX_BYTES + 1))]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                read(dict(self.row, **change))
        with self.assertRaises(ValueError):
            read(self.row, dict(self.row, file="q(4).pdf", id="1604.07423"))

    def test_cache_is_bounded_and_pinned(self):
        with self.assertRaises(FileNotFoundError):
            c.acquire(self.root, self.row)
        with patch.object(c.pinned_pdf.urllib.request, "build_opener") as opener:
            opener.return_value.open.return_value = io.BytesIO(self.data + b"extra")
            with self.assertRaisesRegex(ValueError, "mismatch"):
                c.acquire(self.root, self.row, fetch=True)
            self.assertFalse(self.file.exists())
            opener.return_value.open.return_value = io.BytesIO(self.data)
            self.assertEqual(c.acquire(self.root, self.row, fetch=True), self.data)
            url = opener.return_value.open.call_args.args[0]
            self.assertIn("/" + c.PINS["ptl"][1] + "/ptl%2820%29.pdf", url)
            self.file.write_bytes(b"x" * len(self.data))
            with self.assertRaisesRegex(ValueError, "mismatch"):
                c.acquire(self.root, self.row, fetch=True)
            self.assertEqual(opener.return_value.open.call_count, 2)
            self.file.unlink()
            self.file.symlink_to(self.root / "missing")
            with self.assertRaisesRegex(ValueError, "unsafe"):
                c.acquire(self.root, self.row, fetch=True)

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_parse_and_resume(self):
        self.file.write_bytes(self.data)
        db = self.root / "fixture.sqlite"
        with closing(catalog.connect(db)) as con:
            with con:
                catalog.store_batch(con, "fixture", "fixture", "2026-12-29", "", iter([self.paper]))
            with self.assertRaisesRegex(ValueError, "missing or mismatched"):
                c.add(con, self.root, self.row, check=True)
            self.assertTrue(c.add(con, self.root, self.row))
            self.assertFalse(c.add(con, self.root, self.row))
            with self.assertRaisesRegex(ValueError, "unexpected identity"):
                c.add(con, self.root, dict(self.row, version="v2"), force=True)
            self.assertTrue(c.installed(con, self.row))
            self.assertEqual(con.execute("SELECT locator FROM passages").fetchone()[0], "p1")
        with closing(catalog.readonly(db)) as con:
            self.assertFalse(c.add(con, self.root, self.row, check=True))
            self.assertEqual(con.total_changes, 0)
