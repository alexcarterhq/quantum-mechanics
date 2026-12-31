"""Offline checks for the individually licensed PDFs and archived physics text."""
import csv
import hashlib
import io
import shutil
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from literature import arxiv_pdf, catalog, fts, reading, report
from literature.tests.test_documents import one_page
from . import pinned_pdf, preprints as pp, resolve, verify


def pinned(filename, data):
    return dict(file=filename, bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                blob=hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest())


def article(repo, folder, filename, ident, data):
    row = dict(pinned(filename, data), repo=repo, folder=folder, id=ident,
               version="v2", identity="title-author", glyphs=0 if repo == "gororoba" else 1,
               license="CC-BY-4.0" if repo == "gororoba" else "", notice="L2")
    return dict(row, edition=pp.rendered.edition([row]))


class PreprintTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.cache = self.root / "preprints"
        self.db = self.root / "test.sqlite"
        self.meta = dict(title="Matrix elements of a toy trap", authors=["A. Researcher"],
                         categories="quant-ph")
        heading = b"Matrix elements of a toy trap A. Researcher"
        self.stamp = b"arXiv:2501.12345v2 [quant-ph] 3 Feb 2025"
        self.page = one_page(heading + b" " + self.stamp, 6)
        self.pdf = article("gororoba", "physics/field-theory", "2501.12345v2.pdf", "2501.12345", self.page)
        receipt = ("sha256\tbytes\tpath\tsource_url\tlicense\tlicense_evidence\tkind\n"
                   f"{self.pdf['sha256']}\t{len(self.page)}\tphysics/field-theory/2501.12345v2.pdf\t"
                   "https://arxiv.org/abs/2501.12345v2\tCC-BY-4.0\ttest evidence\tpreprint\n")
        self.receipt = receipt.encode()
        replacement = patch.object(pp, "RECEIPT", pinned("manifest.tsv", self.receipt))
        replacement.start()
        self.addCleanup(replacement.stop)
        stamp = "arXiv:physics/0103001v2 [physics.atom-ph] 21 Mar 2001"
        self.margin = "\n".join(stamp[::-1]).encode()
        self.data = (heading + b"\nCopyright notice\n\n" + self.margin + b"\n\n"
                     + b"Example of a harmonic oscillator.\n" * 90 + b"\f")
        self.txt = article("legacy", "physics/physics.atom-ph", "0103001v2.txt", "physics/0103001", self.data)

    def test_validity_and_pinned_layout(self):
        for row in (self.pdf, self.txt):
            pp._validate(row)
        path = self.root / "manifest.tsv"
        for bad in (dict(self.pdf, file="../2501.12345v2.pdf"), dict(self.pdf, repo="elsewhere"),
                    dict(self.pdf, bytes=pp.MAX_PDF + 1), dict(self.pdf, license="inferred"),
                    dict(self.pdf, notice="L0"), dict(self.pdf, folder="physics/../escape"),
                    dict(self.pdf, version=""), dict(self.pdf, version="v1"), dict(self.txt, glyphs=-1),
                    dict(self.txt, id="physics/0113001"), dict(self.txt, blob="bad"),
                    dict(self.txt, folder="physics/physics.other"), dict(self.txt, license="CC-BY-4.0"),
                    dict(self.txt, version="", identity="title-stamp")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                with path.open("w", newline="") as f:
                    writer = csv.DictWriter(f, fieldnames=pp.HEADER, delimiter="\t", extrasaction="ignore")
                    writer.writeheader()
                    writer.writerow(bad)
                pp.read_manifest(path)
        rows = pp.read_manifest()
        self.assertEqual({r["repo"] for r in rows}, set(pp.PINS))
        self.assertTrue(all(r["notice"] and r["license"] and r["version"]
                            for r in rows if r["repo"] == "gororoba"))

    def test_license_line_must_match_file_version_digest_and_terms(self):
        pp.check_receipt(self.receipt, self.pdf)
        for cue in (dict(self.pdf, notice="L4"), dict(self.pdf, sha256="b" * 64),
                    dict(self.pdf, bytes=1200), dict(self.pdf, folder="physics/test"),
                    dict(self.pdf, license="CC0-1.0"), dict(self.pdf, version="v4")):
            with self.subTest(cue=cue), self.assertRaises(ValueError):
                pp.check_receipt(self.receipt, cue)
        with self.assertRaises(ValueError):
            pp.check_receipt(self.receipt.replace(b"test evidence", b""), self.pdf)

    def test_single_pdf_staging_and_cached_metadata(self):
        args = ["preprints", "--stage", "--cache", str(self.cache), "--db", str(self.db),
                "--format", "pdf"]
        with patch.object(pp, "read_manifest", return_value=[self.pdf, self.txt]), \
                patch.object(pinned_pdf, "_download", side_effect=[self.receipt, self.page]) as fetch, \
                patch("sys.argv", args), redirect_stdout(io.StringIO()):
            pp.main()
            pp.main()
            self.assertEqual(fetch.call_count, 2)
            fetch.assert_called_with(*pp.PINS["gororoba"], pp.path(self.pdf), len(self.page))
        self.assertFalse(self.db.exists())
        self.assertEqual(pp.acquire(self.cache, self.pdf), self.page)
        target = self.cache / pp.RECEIPT["blob"]
        target.write_bytes(self.receipt[::-1])
        with self.assertRaisesRegex(ValueError, "digest"):
            pp.acquire(self.cache, self.pdf, fetch=True)
        target.unlink()
        target.symlink_to(self.db)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            pp.acquire(self.cache, self.pdf)

    def test_rotated_margin_and_unversioned_dump(self):
        meta = dict(self.meta, id=self.txt["id"])
        self.assertEqual(pp.identity(self.data, meta, self.txt), ("v2", "title-author", 1, "L2"))
        no_stamp = self.data.replace(self.margin, b"")
        self.assertEqual(pp.identity(no_stamp, meta, self.txt)[0], "")
        no_author = dict(meta, authors=[])
        self.assertEqual(pp.identity(self.data, no_author, self.txt)[1], "title-stamp")
        with self.assertRaises(ValueError):
            pp.identity(no_stamp, no_author, self.txt)
        for bad in (dict(meta, id="physics/0103002"), dict(meta, title="Another paper")):
            with self.assertRaises(ValueError):
                pp.identity(self.data, bad, self.txt)
        bad = dict(self.txt, file="0103001v3.txt")
        with self.assertRaisesRegex(ValueError, "disagrees"):
            pp.identity(self.data, meta, bad)
        text = self.data.replace(self.margin, self.stamp)
        modern = article("nexus", "detection/arxiv_texts", "2501.12345v2.txt", "2501.12345", text)
        self.assertEqual(pp.identity(text, dict(meta, id=modern["id"]), modern)[0], "v2")

    def test_shared_date_checks(self):
        for stamp in (self.stamp.replace(b"3 Feb", b"31 Feb"), self.stamp + b"\n" +
                      self.stamp.replace(b"3 Feb", b"4 Feb"), self.stamp.replace(b"v2", b"v1")):
            with self.subTest(stamp=stamp), self.assertRaises(ValueError):
                arxiv_pdf.check_first_page(stamp.decode(), "2501.12345", "v2")

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_first_page_identity(self):
        meta = dict(self.meta, id=self.pdf["id"])
        self.assertEqual(pp.identity(self.page, meta, self.pdf), ("v2", "title-author", 0, "L2"))
        self.assertEqual(arxiv_pdf.check_stamp(self.page, meta["id"]), "v2")
        with self.assertRaisesRegex(ValueError, "title-author"):
            pp.identity(self.page, dict(meta, title="Some unrelated manuscript"), self.pdf)
        self._exercise(self.pdf, self.page, "pdf", "p1", "dated_stamp")

    def test_text_reader(self):
        self._exercise(self.txt, self.data, "txt", "L1-L2", "extracted_stamp")

    def _exercise(self, row, data, fmt, loc, evidence):
        self.cache.mkdir()
        (self.cache / row["blob"]).write_bytes(data)
        if fmt == "pdf":
            (self.cache / pp.RECEIPT["blob"]).write_bytes(self.receipt)
        ident = row["id"]
        meta = dict(self.meta, id=ident)
        key = pp.KEY + ident
        with patch.object(pp, "read_manifest", return_value=[row]), closing(catalog.connect(self.db)) as con:
            with con:
                catalog.store_batch(con, "test", "fixture", "2026-12-29", "", iter([meta]))
            with self.assertRaisesRegex(ValueError, "missing"):
                pp.add(con, self.cache, row, check=True)
            with self.assertRaisesRegex(ValueError, "read-only"):
                pp.add(con, self.cache, row, check=True, force=True)
            edition, = [e for e in resolve.editions(ident) if e.source == key]
            self.assertTrue(edition.matches("v2", fmt))
            self.assertFalse(edition.matches("v1", fmt))
            self.assertEqual(edition.url, pp.url(row))
            with patch.object(pinned_pdf, "_download", side_effect=AssertionError):
                edition.parse(con, self.root, ident, offline=True)
            self.assertFalse(pp.add(con, self.cache, row))
            with patch.object(pp, "installed", return_value=False), self.assertRaisesRegex(
                    ValueError, "incomplete"):
                pp.add(con, self.cache, row, force=True)
            self.assertTrue(pp.installed(con, row))
            key2 = ident + "v2"
            passage, = reading.read(con, key2, locator=loc)["passages"]
            self.assertEqual(passage["version_evidence"], evidence)
            self.assertIsNone(fts.verified_version(dict(passage, sha256="a" * 64), {}))
            self.assertEqual(reading.read(con, ident + "v3")["status"], "version_unavailable")
            claim = dict(id="physics.fixture", source=key, revision=edition.revision, paper=ident,
                         path=row["file"], edition_sha256=row["edition"], sha256=row["sha256"],
                         lean=["QM.Example"], kind="example", hypotheses="Example",
                         statement="Example", author="Fixture")
            if fmt == "pdf":
                expected = "https://arxiv.org/pdf/" + key2 + "#page=1"
                claim.update(version="v2", locators=["p1"])
            else:
                expected = pp.url(row) + "#L1-L2"
                claim.update(lines=[1, 2])
            self.assertEqual(passage["url"], expected)
            with patch.object(report, "claims", return_value=[claim]):
                self.assertIn(expected, report.links())
                self.assertEqual(report.claim_links(con), {"physics.fixture": "located"})
                claim["edition_sha256"] = "3" * 64
                with self.assertRaises(ValueError):
                    report.links()
            sample = dict(papers=[meta], observed="2026-12-29", via="test")
            page = verify.markdown(con, sample, verify.crosscheck(con, sample))
            self.assertIn("## Archived preprints", page)
            self.assertNotIn("### Source preprint/", page)
        with closing(catalog.readonly(self.db)) as con:
            self.assertFalse(pp.add(con, self.cache, row, check=True))
            self.assertEqual(con.total_changes, 0)
