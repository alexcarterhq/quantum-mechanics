"""Offline archive tests with synthetic manuscripts and no external network access."""
import hashlib
import json
import shutil
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import catalog
from literature.tests.test_documents import one_page
from . import archives


def file_entry(path, name, data):
    return dict(path=path, file=name, bytes=len(data),
                blob=hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(),
                sha256=hashlib.sha256(data).hexdigest())


def edition(repo, fmt, files):
    return dict(repo=repo, format=fmt, id="1704.01234", identity="title", rights="source-terms",
                version="", bytes=sum(f["bytes"] for f in files), files=files,
                sha256=archives.rendered.edition(files))


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.db = self.root / "example.sqlite"
        self.paper = dict(id="1704.01234", categories="quant-ph",
                          title="Precession of an isolated spin", authors=["Anne Jones", "Bo Chen"],
                          abstract="The measured expectation of the transverse spin oscillates "
                                   "with a frequency proportional to the applied field. " * 4)
        self.text = b"\\title{Precession of an isolated spin}\n\nWe refer to arXiv:1704.01235."
        self.item = file_entry("1704.01234_source/main.tex", "main.tex", self.text)
        self.row = edition("algebra", "tex", [self.item])

    def example(self):
        con = catalog.connect(self.db)
        self.addCleanup(con.close)
        with con:
            catalog.store_batch(con, "test", "example", "2026-12-29", "", iter([self.paper]))
        return con

    def test_inventory(self):
        path = self.root / "fixtures.jsonl"

        def read(*rows):
            path.write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf8")
            return archives.read_manifest(path)

        self.assertEqual(read(self.row), [self.row])
        self.assertTrue(archives.file_url(self.row, "main.tex").endswith("_source/main.tex"))
        with self.assertRaises(ValueError):
            archives.file_url(self.row, "other.tex")
        for overrides in [dict(id="1704.01234v1"), dict(repo="qml"), dict(version="v3"),
                          dict(format="typ"), dict(files=[]), dict(sha256="f" * 64),
                          dict(bytes=1), dict(rights="CC-BY-4.0"), dict(identity="stamp")]:
            with self.subTest(overrides=overrides), self.assertRaises(ValueError):
                read(dict(self.row, **overrides))
        for changes in [dict(path="/absolute.tex"), dict(path="1704.01234_source/../a.tex"),
                        dict(path="1704.01234_source/a#b.tex"), dict(file="wrong.tex"),
                        dict(path="1704.56789_source/main.tex"), dict(blob="a" * 39),
                        dict(bytes=archives.MAX_TEXT + 1)]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                read(edition("algebra", "tex", [dict(self.item, **changes)]))
        for rows in [[], [self.row, self.row], [edition("algebra", "tex", [self.item] * 2)]]:
            with self.assertRaises(ValueError):
                read(*rows)

    def test_integrity_before_cache_publication(self):
        target = self.root / self.item["blob"]
        with self.assertRaises(FileNotFoundError):
            archives.acquire(self.root, "algebra", self.item)
        with patch.object(archives.pinned_pdf, "_download") as download:
            download.return_value = self.text + b"!"
            with self.assertRaisesRegex(ValueError, "digest"):
                archives.acquire(self.root, "algebra", self.item, True)
            self.assertFalse(target.exists())
            download.side_effect = [self.text[:5], self.text]
            self.assertEqual(archives.acquire(self.root, "algebra", self.item, True), self.text)
            self.assertEqual(download.call_count, 3)
            self.assertEqual(target.read_bytes(), self.text)
            self.assertEqual(archives.acquire(self.root, "algebra", self.item), self.text)
            for change in [dict(sha256="f" * 64), dict(path="../escape.tex")]:
                with self.assertRaises(ValueError):
                    archives.acquire(self.root, "algebra", dict(self.item, **change), True)
            target.unlink()
            target.symlink_to(self.root / "missing")
            with self.assertRaisesRegex(ValueError, "unsafe"):
                archives.acquire(self.root, "algebra", self.item, True)
            self.assertEqual(download.call_count, 3)

    def test_tex_replay_and_read_only_check(self):
        con = self.example()
        bib = b"\\bibitem{Spin} An earlier result"
        part = file_entry("1704.01234_source/notes.bbl", "notes.bbl", bib)
        row = edition("algebra", "tex", [self.item, part])
        for item, data in [(self.item, self.text), (part, bib)]:
            (self.root / item["blob"]).write_bytes(data)
        with self.assertRaisesRegex(ValueError, "absent"):
            archives.add(con, self.root, row, check=True)
        self.assertTrue(archives.add(con, self.root, row))
        self.assertFalse(archives.add(con, self.root, row))
        self.assertTrue(archives.installed(con, row))
        self.assertEqual(con.execute("SELECT count(*) FROM files").fetchone()[0], 2)
        self.assertEqual(con.execute("SELECT locator FROM citations").fetchone()[0], "L3-L3")
        with self.assertRaisesRegex(ValueError, "evidence"):
            archives.add(con, self.root, dict(row, identity="abstract"), force=True)
        self.assertTrue(archives.installed(con, row))
        with closing(catalog.readonly(self.db)) as ro:
            self.assertFalse(archives.add(ro, self.root, row, check=True))
            with self.assertRaisesRegex(ValueError, "read-only"):
                archives.add(ro, self.root, row, force=True, check=True)
            self.assertEqual(ro.total_changes, 0)
        with con:
            con.execute("UPDATE files SET sha256='changed' WHERE path='notes.bbl'")
        self.assertFalse(archives.installed(con, row))
        self.assertTrue(archives.add(con, self.root, row))

    def test_derived_edition_is_separate_and_not_executed(self):
        data = b'#import "never-run.typ"\n' + self.paper["abstract"].encode()
        item = file_entry("papers/1704.01234/main.typ", "main.typ", data)
        row = dict(edition("physics", "typ", [item]), identity="abstract")
        inventory = (b"paper,arxiv_url,main_typ,tex_source_kept,sha1_main_typ\n"
                     b"1704.01234,https://arxiv.org/abs/1704.01234,papers/1704.01234/main.typ,,obsolete\n")
        upstream = file_entry("MANIFEST.csv", "MANIFEST.csv", inventory)
        for f, raw in [(upstream, inventory), (item, data)]:
            (self.root / f["blob"]).write_bytes(raw)
        for bad in [inventory.replace(b"abs/1704", b"abs/1705"), inventory.replace(b"main", b"wrong"),
                    inventory + inventory.splitlines(keepends=True)[1]]:
            with self.assertRaises(ValueError):
                archives.check_inventory(bad, row)
        with patch.object(archives, "UPSTREAM", upstream), patch.object(archives.subprocess, "run") as run:
            con = self.example()
            self.assertTrue(archives.add(con, self.root, row))
            run.assert_not_called()
            self.assertIn("Derived Typst", con.execute("SELECT license FROM documents").fetchone()[0])
            self.assertEqual(tuple(con.execute("SELECT path,format FROM files").fetchone()),
                             ("main.typ", "txt"))
            with self.assertRaisesRegex(ValueError, "title or abstract"):
                archives.evidence(self.paper, [("fake.typ", "txt", b"unrelated manuscript")])

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_pdf_stamp_and_page(self):
        data = one_page(b"arXiv:1704.01234v2 [quant-ph] 03 Apr 2017", size=8)
        item = file_entry("topics/Spin paper.pdf", "1704.01234.pdf", data)
        row = dict(edition("qml", "pdf", [item]), identity="stamp", version="v2", rights="arxiv-copy")
        (self.root / item["blob"]).write_bytes(data)
        con = self.example()
        self.assertTrue(archives.add(con, self.root, row))
        self.assertEqual(con.execute("SELECT locator FROM passages").fetchone()[0], "p1")
        self.assertIn("Spin%20paper.pdf", archives.url(row))
        wrong = dict(self.paper, id="1704.01235")
        with self.assertRaisesRegex(ValueError, "conflicting"):
            archives.evidence(wrong, [("other.pdf", "pdf", data)])

    def test_cover_sheet_needs_independent_evidence_on_following_page(self):
        cover = b"Cover. Creative Commons Attribution 4.0 International License"
        byline = self.paper["title"].encode() + b"\nAnne Jones, Bo Chen\n"
        with patch.object(archives.subprocess, "run") as run:
            def test_page(body):
                run.side_effect = [archives.subprocess.CompletedProcess([], 0, stdout=data)
                                   for data in (cover, body)]
                return archives.evidence(self.paper, [("cover.pdf", "pdf", b"fixture")])
            with self.assertRaisesRegex(ValueError, "cover sheet"):
                test_page(byline)
            self.assertEqual(test_page(byline + self.paper["abstract"].encode()),
                             ("p2-title-authors-abstract", "", "CC-BY-4.0"))
