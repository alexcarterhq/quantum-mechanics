"""Negative evidence must never be accepted just because an ID appears in the path."""

import csv
import hashlib
import shutil
import tempfile
import unittest
from pathlib import Path

from literature.catalog import connect, store_batch
from literature.tests.test_documents import one_page
from .stamped import HEADER, add, evidence, inspect, installed, read_manifest


class StampedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.con = connect(self.root / "fixture.sqlite")
        self.addCleanup(self.con.close)
        self.ident = "1604.07422"
        self.k = self.ident + "v1"
        (self.root / self.k).mkdir()
        self.file = self.root / self.k / (self.k + ".pdf")
        self.file.write_bytes(one_page())
        with self.con:
            store_batch(self.con, "test", "test", "2026-12-29", "", iter([dict(
                id=self.ident, title="Probability of the selected spin", categories=["quant-ph"])]))

    def test_stamp_precedes_title_and_filename(self):
        text = "Older title\narXiv:1604.07422v2 [quant-ph] 25 Apr 2016\n"
        self.assertEqual(evidence(self.ident, text, "Updated title"), ("v2", "stamp"))
        self.assertEqual(evidence("1604.07423", text, "Older title"), ("", "conflict"))
        self.assertEqual(evidence("1604.07423", text + "arXiv:1604.07423v1 26 Aug 2016\n",
                                  "Older title"), ("", "conflict"))
        self.assertEqual(evidence(self.ident, "Based on arXiv:1604.07422v3.", "Something else"),
                         ("", "unconfirmed"))
        self.assertEqual(evidence("quant-ph/0405161", "arXiv:quant-ph/0405161v2 7 Feb 2005\n",
                                  "T"), ("v2", "stamp"))
        self.assertEqual(evidence("hep-th/9303103", "ABC-12\nhep-th/9303103\n", "Title"),
                         ("", "legacy-id"))

    def test_title_variants_and_metadata(self):
        self.assertEqual(evidence(self.ident, "Reports on weak ω-categories",
                                  "Reports on weak omega-categories"), ("", "title"))
        title = "Topics in Mathematical Physics (50-65)"
        self.assertEqual(evidence(self.ident, "Topics in Mathematical Physics\nWeeks 50 to 65",
                                  title), ("", "title"))
        self.assertEqual(evidence(self.ident, "Topics in Mathematical Physics\nWeeks 50 to 64",
                                  title), ("", "unconfirmed"))
        title = "Lecture Notes on Differential Forms"
        page = "Notes on Differential Forms\nLorenzo Sadun\nAustin"
        self.assertEqual(evidence(self.ident, page, title, {"authors": ["Lorenzo Sadun"]}),
                         ("", "title-author"))
        self.assertEqual(evidence(self.ident, page, title, {"authors": ["Another Person"]}),
                         ("", "unconfirmed"))
        abstract = ("An evolving spin state composed with a spectral projection has "
                    "a probability that depends on the angle between two directions. ") * 3
        self.assertEqual(evidence(self.ident, page + abstract, title, {"abstract": abstract}),
                         ("", "abstract"))
        self.assertEqual(evidence(self.ident, page + abstract, title, {"abstract": "x" * 201}),
                         ("", "unconfirmed"))

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_real_pdf_parse_and_resume(self):
        row = inspect(self.root, self.k, self.con)
        self.assertEqual(row["identity"], "title")
        self.assertEqual(row["version"], "")
        self.assertTrue(add(self.con, self.root, row))
        self.assertTrue(installed(self.con, row))
        self.assertFalse(add(self.con, self.root, row))
        self.assertEqual(self.con.execute("SELECT locator FROM passages").fetchone()[0], "p1")
        self.file.write_bytes(b"x" * int(row["bytes"]))
        with self.assertRaisesRegex(ValueError, "digest"):
            add(self.con, self.root, row, True)
        self.assertTrue(installed(self.con, row))

    def test_unsafe_or_unverified_ids(self):
        path = self.root / "inv.tsv"
        row = dict(folder=self.k, id=self.ident, identity="stamp", version="v1", bytes="12",
                   sha256=hashlib.sha256(b"fixture").hexdigest())

        def save(r):
            with path.open("w", newline="") as file:
                writer = csv.DictWriter(file, fieldnames=HEADER, delimiter="\t")
                writer.writeheader()
                writer.writerow(r)
        save(row)
        self.assertEqual(read_manifest(path), [row])
        duplicate = dict(row, folder=self.ident)
        with path.open("a", newline="") as file:
            csv.DictWriter(file, fieldnames=HEADER, delimiter="\t").writerow(duplicate)
        self.assertEqual(read_manifest(path), [row])
        self.assertEqual(read_manifest(path, include_skipped=True), [row, duplicate])
        with path.open("a", newline="") as file:
            csv.DictWriter(file, fieldnames=HEADER, delimiter="\t").writerow(
                dict(row, folder="1604.07425", id="1604.07425"))
        with self.assertRaisesRegex(ValueError, "conflicting identities"):
            read_manifest(path)
        for change in ({"folder": "../x"}, {"id": "1604.07425"}, {"version": ""},
                       {"sha256": "00"}, {"identity": "title"}):
            save(dict(row, **change))
            with self.assertRaises(ValueError):
                read_manifest(path)
        skip = dict(row, identity="conflict", version="")
        save(skip)
        self.assertEqual(read_manifest(path, include_skipped=True), [skip])
        with self.assertRaises(ValueError):
            add(self.con, self.root, skip)


if __name__ == "__main__":
    unittest.main()
