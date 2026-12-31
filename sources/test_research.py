"""Offline checks of independent research renderings and version evidence."""
import csv
import hashlib
import io
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from literature import catalog, fts, lookup, reading, report
from . import pinned_pdf, research as rs, resolve, verify


def pinned(repo, folder, filename, data, *, version="", glyphs=0, notice=""):
    row = dict(repo=repo, folder=folder, id="2205.02483", file=filename, identity="title-author",
               version=version, license=notice, glyphs=glyphs, bytes=len(data),
               blob=hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(),
               sha256=hashlib.sha256(data).hexdigest())
    return dict(row, edition=rs.rendered.edition([row]))


def margin(value):
    return ("\n".join(value[::-1]) + "\n\n").encode()


class ResearchTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cache = self.root / "research"
        self.db = self.root / "test.sqlite"
        self.paper = dict(id="2205.02483", title="An example for testing state reconstruction",
                          authors=["A. Researcher"], categories="quant-ph")
        self.stamp = "arXiv:2205.02483v2[quant-ph]12Jul2022"
        self.data = (b"An example for testing state reconstruction\nA. Researcher\n\n"
                     b"Copyright notice\n\n" + margin(self.stamp)
                     + b"The outcome of this projection is certain.\n" * 70 + b"\f")
        self.txt = pinned("dabi", "data/AR", "2205.02483.txt", self.data,
                          version="v2", glyphs=1, notice="L4")
        self.page = (b'<meta property="og:url" content="https://ar5iv.labs.arxiv.org/html/2205.02483">'
                     b'<article class="ltx_document"><h1>An example for testing state reconstruction</h1>'
                     b'<p>A. Researcher</p><p id="S2.p1">Example on a projection.</p>'
                     b'<p>See arXiv:2001.12345</p></article>')
        self.html = pinned("search", "candidate_corpus/html", "2205.02483v3.html", self.page)

    def test_all_registrations(self):
        rows = rs.read_manifest()
        self.assertEqual(set(rs.PINS), {r["repo"] for r in rows})
        self.assertTrue(any(r["version"] for r in rows))
        self.assertFalse(any(r["version"] for r in rows if r["repo"] != "dabi"))

    def test_invalid_locator_or_manifest(self):
        def read(*rows):
            path = self.root / "manifest.tsv"
            with path.open("w", newline="") as f:
                writer = csv.DictWriter(f, rs.HEADER, delimiter="\t", extrasaction="ignore")
                writer.writeheader()
                writer.writerows(rows)
            return rs.read_manifest(path)

        self.assertEqual(read(self.txt), [self.txt])
        self.assertEqual(read(self.html), [self.html])
        legacy = dict(self.html, repo="tree", folder="articles", file="quant-ph9704026.html",
                      id="quant-ph/9704026")
        self.assertEqual(read(legacy)[0]["id"], legacy["id"])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(self.txt, self.html)
        for bad in [dict(self.txt, repo="unknown"), dict(self.txt, folder="../data/AR"),
                    dict(self.txt, file="2205.02100.txt"), dict(self.txt, version="v0"),
                    dict(self.txt, license="CC BY"), dict(self.txt, glyphs=-1),
                    dict(self.txt, bytes=rs.MAX_BYTES + 1), dict(self.txt, identity="filename"),
                    dict(self.html, version="v3"), dict(self.html, blob="../blob"),
                    dict(self.html, folder="data/AR"), dict(self.html, file="../2205.02483v1.html"),
                    dict(legacy, id="quant-ph/9714026"), dict(legacy, file="quant-ph/9704026.html")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                read(bad)

    def test_first_page_only_and_strict_margin(self):
        self.assertEqual(rs.identity(self.data, self.paper, "txt"), ("v2", "title-author", "L4", 1))
        unstamped = self.data.replace(margin(self.stamp), b"")
        self.assertEqual(rs.identity(unstamped + margin(self.stamp), self.paper, "txt")[0], "")
        for bad in (self.stamp.replace("12Jul", "31Feb"), self.stamp.replace("02483", "02484"),
                    self.stamp.replace("v2", "v1"), self.stamp.replace("Jul", "XYZ")):
            with self.subTest(stamp=bad), self.assertRaises(ValueError):
                rs.identity(margin(bad) + self.data, self.paper, "txt")
        with self.assertRaises(ValueError):
            rs.identity(self.data, dict(self.paper, authors=[]), "txt")

    def test_html_id_and_authorship(self):
        self.assertEqual(rs.identity(self.page, self.paper, "html"), ("", "title-author", "", 0))
        bare = self.page[self.page.index(b"<article"):]
        self.assertEqual(rs.identity(bare, self.paper, "html")[1], "title-author")
        for bad in (self.page.replace(b".02483", b".02484"), self.page.replace(b"A. Researcher", b""),
                    self.page.replace(b".02483", b".02483v3"), self.page[:-15]):
            with self.subTest(bad=bad[:50]), self.assertRaises(ValueError):
                rs.identity(bad, self.paper, "html")

    def test_cache_before_database(self):
        args = ["research", "--stage", "--db", str(self.db), "--cache", str(self.cache)]
        with patch.object(rs, "read_manifest", return_value=[self.txt]), \
                patch.object(pinned_pdf, "_download", return_value=self.data) as fetch, \
                patch("sys.argv", args), redirect_stdout(io.StringIO()):
            rs.main()
            rs.main()
            fetch.assert_called_once_with(*rs.PINS["dabi"], rs.path(self.txt), len(self.data))
        self.assertFalse(self.db.exists())
        target = self.cache / self.txt["blob"]
        target.write_bytes(self.data[::-1])
        with self.assertRaisesRegex(ValueError, "digest"):
            rs.acquire(self.cache, self.txt, fetch=True)
        target.unlink()
        target.symlink_to(self.db)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            rs.acquire(self.cache, self.txt)

    def test_lookup_read_and_review(self):
        self.cache.mkdir()
        for fmt, row, data in [("txt", self.txt, self.data), ("html", self.html, self.page)]:
            with self.subTest(fmt=fmt), patch.object(rs, "read_manifest", return_value=[row]):
                (self.cache / row["blob"]).write_bytes(data)
                ident = row["id"]
                key = rs.KEY + ident
                edition, = [e for e in resolve.editions(ident) if e.source == key]
                self.assertTrue(edition.matches(row["version"], fmt))
                self.assertFalse(edition.matches("v3", fmt))
                self.assertEqual(edition.url, rs.url(row))
                self.assertEqual(edition.summarize()["formats"], [fmt])
                db = self.root / (fmt + ".sqlite")
                with closing(catalog.connect(db)) as con:
                    with con:
                        catalog.store_batch(con, "test", "fixture", "2026-12-29", "", iter([self.paper]))
                    with self.assertRaisesRegex(ValueError, "missing"):
                        rs.add(con, self.cache, row, check=True)
                    with self.assertRaisesRegex(ValueError, "read-only"):
                        rs.add(con, self.cache, row, check=True, force=True)
                    with patch.object(pinned_pdf, "_download", side_effect=AssertionError):
                        edition.parse(con, self.root, ident, offline=True)
                    self.assertFalse(rs.add(con, self.cache, row))
                    with patch.object(rs, "installed", return_value=False), self.assertRaisesRegex(
                            ValueError, "incomplete"):
                        rs.add(con, self.cache, row, force=True)
                    self.assertTrue(rs.installed(con, row))
                    self.assertEqual(reading.read(con, ident + "v3")["status"], "version_unavailable")
                    claim = dict(id="intro.fixture", source=key, revision=edition.revision, paper=ident,
                                 path=row["file"], edition_sha256=row["edition"], sha256=row["sha256"],
                                 lean=["QM.Example"], kind="example", hypotheses="Example",
                                 statement="Example", author="Fixture")
                    if fmt == "html":
                        block, = reading.read(con, ident, locator="#S2.p1")["passages"]
                        self.assertIsNone(block["version_evidence"])
                        self.assertEqual(block["url"], rs.url(row))
                        self.assertEqual(block["locator"], "#S2.p1")
                        ref = f"https://arxiv.org/html/{ident}#S2.p1"
                        self.assertFalse(reading.read(con, ref)["passages"])
                        self.assertFalse(any(e["eligible"] for e in lookup.lookup(ref, plan=True)["editions"]
                                             if e["source"] == key))
                        claim.update(locators=["#S2.p1"])
                    else:
                        block = reading.read(con, ident + "v2")["passages"][0]
                        self.assertEqual(block["version_evidence"], "extracted_stamp")
                        self.assertEqual(block["url"], rs.url(row) + "#L1-L2")
                        self.assertIsNone(fts.verified_version(dict(block, sha256="0" * 64), {}))
                        claim.update(lines=[1, 2])
                    with patch.object(report, "claims", return_value=[claim]):
                        self.assertIn(block["url"], report.links())
                        self.assertEqual(report.claim_links(con), {"intro.fixture": "located"})
                        claim["edition_sha256"] = "f" * 64
                        with self.assertRaises(ValueError):
                            report.links()
                    sample = dict(papers=[self.paper], observed="2026-12-29", via="test")
                    page = verify.markdown(con, sample, verify.crosscheck(con, sample))
                    self.assertIn("## Research datasets", page)
                    self.assertNotIn("### Source research/", page)
                with closing(catalog.readonly(db)) as con:
                    self.assertFalse(rs.add(con, self.cache, row, check=True))
                    self.assertEqual(con.total_changes, 0)
