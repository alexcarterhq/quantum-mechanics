"""Offline fixtures for pinned independent many-body renderings."""
import csv
import hashlib
import io
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from literature import catalog, fts, reading, report
from . import manybody as mb, resolve, verify


def pinned(file, data, *, version="", label="", glyphs=0):
    r = dict(id=Path(file).stem.replace("cond-mat-", "cond-mat/"), file=file,
             identity="title-author", bytes=len(data), version=version, license=label, glyphs=glyphs,
             blob=hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(),
             sha256=hashlib.sha256(data).hexdigest())
    return dict(r, edition=mb.rendered.edition([r]))


class ManyBodyTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.cache = self.root / "manybody"
        self.cache.mkdir()
        self.db = self.root / "test.sqlite"
        self.paper = dict(id="2501.01234", title="Ground states of the harmonic lattice",
                          authors=["A. B. Researcher"], categories="cond-mat.str-el")
        self.text = (b"Ground states of the harmonic lattice\nAlice B. Researcher\n\n"
                     b"an example for the lattice and its spectrum\n" * 60)
        self.txt = pinned("2501.01234.txt", self.text)
        self.page = (b'<!doctype html><a href="/abs/2501.01234v2">article</a>'
                     b'<a id="license-tr">License: CC BY 4.0</a>'
                     b'<article class="ltx_document">'
                     b'<h1>Ground states of the harmonic lattice</h1><p>Alice B. Researcher</p>'
                     b'<script>ignore()</script><p id="S1.p1">See arXiv:2001.12345.</p>'
                     b'<table class="ltx_equation" id="S1.E1"><tr><td>'
                     b'<math alttext="x+y"><mi>x</mi></math></td></tr></table>'
                     b'</article>')
        self.html = pinned("2501.01234.html", self.page, version="v2", label="CC BY 4.0")

    def test_manifest(self):
        path = self.root / "test.tsv"

        def read(*rows):
            with path.open("w", newline="") as handle:
                writer = csv.DictWriter(handle, mb.HEADER, delimiter="\t", extrasaction="ignore")
                writer.writeheader()
                writer.writerows(rows)
            return mb.read_manifest(path)

        older = pinned("cond-mat-0012001.txt", self.text)
        self.assertEqual(read(older, self.html), [older, self.html])
        with self.assertRaisesRegex(ValueError, "empty"):
            read()
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(self.txt, older)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(self.txt, self.html)
        for bad in [dict(id="2513.01234"), dict(file="../2501.01234.html"),
                    dict(file="2501.01234.zip"), dict(license="<script>"),
                    dict(version=""), dict(version="v0"), dict(blob="../hash"),
                    dict(bytes=0), dict(bytes=mb.MAX_BYTES + 1), dict(sha256="a" * 63),
                    dict(identity="filename")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                read(dict(self.html, **bad))

    def test_atomic_stage_and_resume(self):
        args = ["manybody", "--stage", "--db", str(self.db), "--cache", str(self.cache)]
        with patch.object(mb.pinned_pdf, "_download", return_value=self.page) as fetch, \
                patch.object(mb, "read_manifest", return_value=[self.html]), \
                patch("sys.argv", args), redirect_stdout(io.StringIO()):
            mb.main()
            mb.main()
            fetch.assert_called_once_with(mb.REPO, mb.REVISION, "sources/2501.01234.html", len(self.page))
        self.assertFalse(self.db.exists())
        self.assertEqual(mb.acquire(self.cache, self.html), self.page)
        target = self.cache / self.html["blob"]
        target.write_bytes(self.page[::-1])
        with self.assertRaisesRegex(ValueError, "digest"):
            mb.acquire(self.cache, self.html, fetch=True)
        target.unlink()
        target.symlink_to(self.db)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            mb.acquire(self.cache, self.html)

    def test_pins_and_empty_cache(self):
        with self.assertRaises(FileNotFoundError):
            mb.acquire(self.cache, self.txt)
        for row, body in [(self.txt, self.text + b"x"), (dict(self.txt, blob="a" * 40), self.text)]:
            with self.subTest(row=row), patch.object(mb.pinned_pdf, "_download", return_value=body), \
                    self.assertRaisesRegex(ValueError, "digest"):
                mb.acquire(self.cache, row, fetch=True)
        self.assertFalse(list(self.cache.iterdir()))

    def test_text_evidence_and_bad_controls(self):
        stamp = b"arXiv:2501.01234v3 [quant-ph] 3 May 2025\n"
        self.assertEqual(mb.identity(self.text, self.paper, "txt"), ("", "title-author", "", 0))
        self.assertEqual(mb.identity(stamp + self.text, self.paper, "txt"), ("v3", "title-author", "", 0))
        for bad in [self.text[:25], self.text + b"\f" * 300, self.text + b"\0" * 300,
                    stamp.replace(b"3 May", b"31 Feb") + self.text,
                    stamp.replace(b"01234", b"01235") + self.text,
                    stamp + stamp.replace(b"v3", b"v4") + self.text]:
            with self.subTest(bad=bad[:32]), self.assertRaises(ValueError):
                mb.identity(bad, self.paper, "txt")
        other = dict(self.paper, authors=["Different Name"])
        with self.assertRaisesRegex(ValueError, "title-author"):
            mb.identity(self.text, other, "txt")
        abstract = "The bound on the energy describes the oscillator in a harmonic trap. " * 6
        self.assertEqual(mb.identity(abstract.encode() + self.text, dict(other, abstract=abstract),
                                     "txt"), ("", "abstract", "", 0))

    def test_independent_html_evidence(self):
        self.assertEqual(mb.identity(self.page, self.paper, "html"), ("v2", "title-author", "CC BY 4.0", 0))
        title_match = dict(self.paper, authors=[])
        self.assertEqual(mb.identity(self.page, title_match, "html")[1], "title-header")
        with self.assertRaisesRegex(ValueError, "title-author"):
            mb.identity(self.page, dict(self.paper, title="Unrelated study"), "html")
        for bad in [self.page[:-12], self.page.replace(b"v2", b""),
                    self.page.replace(b"01234", b"01235"), self.page + b"document may be truncated",
                    b'<a href="/abs/2501.01234v1">other</a>' + self.page]:
            with self.subTest(bad=bad[:35]), self.assertRaises(ValueError):
                mb.identity(bad, self.paper, "html")

    def test_checked_add_and_rollback(self):
        (self.cache / self.html["blob"]).write_bytes(self.page)
        with closing(catalog.connect(self.db)) as con:
            with con:
                catalog.store_batch(con, "example", "fixture", "2026-12-29", "", iter([self.paper]))
            with self.assertRaisesRegex(ValueError, "missing"):
                mb.add(con, self.cache, self.html, check=True)
            with self.assertRaisesRegex(ValueError, "read-only"):
                mb.add(con, self.cache, self.html, check=True, force=True)
            with self.assertRaisesRegex(ValueError, "provenance"):
                mb.add(con, self.cache, dict(self.html, version="v3"))
            self.assertTrue(mb.add(con, self.cache, self.html))
            self.assertFalse(mb.add(con, self.cache, self.html))
            with patch.object(mb, "installed", return_value=False), self.assertRaisesRegex(
                    ValueError, "incomplete"):
                mb.add(con, self.cache, self.html, force=True)
            self.assertTrue(mb.installed(con, self.html))
            self.assertEqual(con.execute("SELECT paper FROM citations").fetchone()[0], "2001.12345")
            blocks = dict(con.execute("SELECT locator,content FROM passages"))
            self.assertEqual(blocks["#S1.E1"], r"\(x+y\)")
            self.assertNotIn("ignore()", "".join(blocks.values()))
        with closing(catalog.readonly(self.db)) as con:
            self.assertFalse(mb.add(con, self.cache, self.html, check=True))
            self.assertEqual(con.total_changes, 0)

    def test_nonprinting_glyphs_keep_raw_pins_and_git_line_numbers(self):
        data = b"one\fel\0ement\r\n\nreviewed line\n\n" + self.text
        row = pinned("2501.01234.txt", data, glyphs=2)
        (self.cache / row["blob"]).write_bytes(data)
        with closing(catalog.connect(self.db)) as con:
            with con:
                catalog.store_batch(con, "example", "fixture", "2026-12-29", "", iter([self.paper]))
            with self.assertRaisesRegex(ValueError, "provenance"):
                mb.add(con, self.cache, dict(row, glyphs=1))
            self.assertTrue(mb.add(con, self.cache, row))
            blocks = dict(con.execute("SELECT locator,content FROM passages"))
            self.assertEqual(blocks["L1-L1"], "one\ufffdel\ufffdement")
            self.assertEqual(blocks["L3-L3"], "reviewed line")
            self.assertEqual(con.execute("SELECT sha256 FROM files").fetchone()[0], row["sha256"])
            self.assertIn("2 control glyphs", con.execute("SELECT license FROM documents").fetchone()[0])
            self.assertTrue(mb.installed(con, row))

    def test_reader_resolves_only_the_pinned_format_and_revision(self):
        for row, data, fmt in [(self.txt, self.text, "txt"), (self.html, self.page, "html")]:
            ident = row["id"]
            (self.cache / row["blob"]).write_bytes(data)
            with self.subTest(fmt=fmt), patch.object(mb, "read_manifest", return_value=[row]), \
                    closing(catalog.connect(self.root / (fmt + ".sqlite"))) as con:
                with con:
                    catalog.store_batch(con, "example", "fixture", "2026-12-29", "", iter([self.paper]))
                key = mb.KEY + ident
                edition, = [e for e in resolve.editions(ident) if e.source == key]
                self.assertEqual(edition.url, mb.url(row))
                self.assertEqual(edition.summarize()["formats"], [fmt])
                self.assertTrue(edition.matches(row["version"], fmt))
                self.assertFalse(edition.matches("v1", fmt))
                for wrong in ("tex", "pdf"):
                    self.assertFalse(edition.matches("", wrong))
                with patch.object(mb.pinned_pdf, "_download", side_effect=AssertionError):
                    edition.parse(con, self.root, ident, offline=True)
                self.assertEqual(reading.read(con, ident + "v3")["status"], "version_unavailable")
                self.assertEqual(reading.read(con, ident, fmt="pdf")["status"], "no_matching_file")
                claim = dict(id="many.fixture", source=key, revision=mb.REVISION, paper=ident,
                             path=row["file"], edition_sha256=row["edition"], sha256=row["sha256"],
                             lean=["QM.Example"], kind="example", hypotheses="Test", statement="Test",
                             author="Fixture")
                if fmt == "html":
                    ref = f"https://arxiv.org/html/{ident}v2#S1.E1"
                    block, = reading.read(con, ref)["passages"]
                    self.assertEqual(block["version_evidence"], "html_header")
                    self.assertEqual(block["url"], ref)
                    self.assertIsNone(fts.verified_version(dict(block, sha256="0" * 64), {}))
                    claim.update(version="v2", locators=["#S1.E1"])
                else:
                    block = reading.read(con, ident)["passages"][0]
                    self.assertEqual(block["edition_kind"], "extracted_pdf_text")
                    self.assertEqual(block["url"], mb.url(row) + "#L1-L2")
                    self.assertIsNone(block["version_evidence"])
                    claim.update(lines=[1, 2])
                with patch.object(report, "claims", return_value=[claim]):
                    self.assertIn(block["url"], report.links())
                    self.assertEqual(report.claim_links(con), {"many.fixture": "located"})
                    claim["edition_sha256"] = "f" * 64
                    with self.assertRaises(ValueError):
                        report.links()
                sample = dict(papers=[self.paper], observed="2026-12-29", via="fixture")
                page = verify.markdown(con, sample, verify.crosscheck(con, sample))
                self.assertIn("## Many-body articles", page)
                self.assertNotIn("### Source manybody/", page)
