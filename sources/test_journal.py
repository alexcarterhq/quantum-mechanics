"""Offline tests for published editions linked to unversioned arXiv records."""

import csv
import hashlib
import shutil
import tempfile
import unittest
from contextlib import closing
from pathlib import Path

from literature import catalog, reading
from literature.tests.test_documents import one_page
from . import journal as j


class JournalTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.paper = dict(id="1504.03215", title="Spin statistics for a single atom",
                          authors=["Anne Smith", "Bob Jenkins"], categories="quant-ph")
        self.doi = "10.1038/srep00009"
        self.byline = "A. Smith, B. Jenkins"
        self.page = " ".join((self.paper["title"], self.byline, self.doi))
        self.data = one_page(self.page.encode(), 7)
        self.row = dict(repo="559", file="srep00009.pdf", id=self.paper["id"], doi=self.doi,
                        identity="title-authors", bytes=str(len(self.data)),
                        blob=hashlib.sha1(b"blob %d\0" % len(self.data) + self.data).hexdigest(),
                        sha256=hashlib.sha256(self.data).hexdigest())

    def test_identity_requires_printed_doi_full_title_and_support(self):
        self.assertEqual(j.identity(self.page + "\n\n1", self.doi, self.paper), "title-authors")
        article = dict(self.paper, authors=["Béatrice Müller"])
        self.assertEqual(j.identity(self.page.replace(self.byline, "Beatrice Muller"), self.doi,
                                    article), "title-authors")
        abstract = "Measurement of a spin along two axes in a varying magnetic field. " * 5
        item = dict(self.paper, abstract=abstract)
        self.assertEqual(j.identity(self.page.replace(self.byline, abstract), self.doi, item),
                         "title-abstract")
        for page in (self.page + "9", self.page[:-1], self.page.replace("atom", "molecule"),
                     self.page.replace(self.byline, "A. Smith"), self.page.replace("Smith", "Abe"),
                     "preface " * 62 + self.page):
            with self.subTest(page=page), self.assertRaises(ValueError):
                j.identity(page, self.doi, self.paper)

    def test_changed_title_requires_abstract_surnames_and_title_words(self):
        abstract = "A neutral particle in a varying electromagnetic field precesses. " * 6
        article = dict(self.paper, abstract=abstract)
        page = f"Single atom spin statistics {self.byline}\n{abstract}\n{self.doi}"
        self.assertEqual(j.identity(page, self.doi, article), "abstract-authors")
        for bad in (page.replace("Jenkins", "Smith"), page.replace(abstract, abstract[:180]),
                    page.replace(self.doi, ""), page.replace("spin statistics", "method"),
                    "preface " * 110 + page):
            with self.subTest(bad=bad[:80]), self.assertRaises(ValueError):
                j.identity(bad, self.doi, article)

    def test_manifest(self):
        path = self.root / "test.tsv"

        def read(*rows):
            with path.open("w", encoding="utf-8", newline="") as f:
                writer = csv.DictWriter(f, delimiter="\t", fieldnames=j.HEADER)
                writer.writeheader()
                writer.writerows(rows)
            return j.read_manifest(path)

        self.assertEqual(read(self.row), [self.row])
        for change in (dict(file="../srep00009.pdf"), dict(doi=self.doi + "9"),
                       dict(repo="555"), dict(blob="0" * 39), dict(sha256="a" * 63),
                       dict(id="1504.03215v1"), dict(identity="title"),
                       dict(bytes=str(j.MAX_BYTES + 1))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                read(dict(self.row, **change))
        with self.assertRaises(ValueError):
            read(self.row, self.row)
        with self.assertRaises(ValueError):
            read()

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_parse_review_and_exact_read(self):
        (self.root / self.row["file"]).write_bytes(self.data)
        db = self.root / "test.sqlite"
        with closing(catalog.connect(db)) as con:
            with con:
                catalog.store_batch(con, "batch", "test", "2026-12-29", "", iter([self.paper]))
            with self.assertRaisesRegex(ValueError, "Git blob"):
                j.add(con, self.root, dict(self.row, blob="a" * 40))
            with self.assertRaisesRegex(ValueError, "evidence changed"):
                j.add(con, self.root, dict(self.row, identity="title-abstract"))
            self.assertFalse(j.installed(con, self.row))
            self.assertTrue(j.add(con, self.root, self.row))
            self.assertFalse(j.add(con, self.root, self.row))
        with closing(catalog.readonly(db)) as con:
            self.assertFalse(j.add(con, self.root, self.row, check=True))
            result = reading.read(con, self.paper["id"], locator="p1")
            self.assertEqual(result["status"], "available")
            passage, = result["passages"]
            self.assertIn(self.doi, passage["content"])
            self.assertIn("/srep00009.pdf#page=1", passage["url"])
            self.assertIsNone(passage["version"])
            self.assertEqual(passage["edition_kind"], "journal")
            self.assertEqual(passage["doi"], self.doi)
            self.assertEqual(reading.read(con, "https://arxiv.org/pdf/" + self.paper["id"])
                             ["status"], "no_matching_file")
            versioned = reading.read(con, self.paper["id"] + "v1")
            self.assertEqual(versioned["status"], "version_unavailable")
            self.assertFalse(versioned["passages"])
            self.assertEqual(con.total_changes, 0)
