"""Offline tests of the optional disposable index, including stale WAL snapshots."""

import hashlib
import io
import json
import sqlite3
import sys
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from literature import catalog, documents, fts, report
from literature.__main__ import main
from literature.snapshot import HERE


def has_fts5():
    with closing(sqlite3.connect(":memory:")) as con:
        try:
            con.execute("CREATE VIRTUAL TABLE test USING fts5(content)")
        except sqlite3.OperationalError:
            return False
    return True


@unittest.skipUnless(has_fts5(), "optional SQLite FTS5 extension unavailable")
class SearchIndexTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.path = self.root / "quantum #1.sqlite"
        self.db = catalog.connect(self.path)
        self.addCleanup(self.db.close)
        self.db.execute("PRAGMA wal_autocheckpoint=0")
        catalog.load_json(self.db, HERE / "sample.jsonl", "sample", "2026-12-27")
        target = self.root / "spin notes.md"
        target.write_text("Lüders and the Born rule for spin-1/2.\n\nAnother observation.",
                          encoding="utf-8")
        documents.parse(self.db, target, source="demo", title="Spin", kind="notes",
                        revision="abc", license="fixture",
                        url="https://github.com/demo/notes/tree/abc/chapters")
        page = self.root / "lecture.html"
        page.write_text('<article class="ltx_document"><section id="S1"><p>Born rule.</p>'
                        '<p>More from the Born rule.</p></section></article>', encoding="utf-8")
        documents.parse(self.db, page, source="lecture", title="Notes", kind="notes",
                        revision="1", license="fixture", url="https://example.invalid/lecture.html")

    def test_ranked_read_only_results(self):
        before = fts.signature(self.path)
        with self.assertRaisesRegex(ValueError, "missing or stale"):
            fts.find(self.path, "Bell")
        stats = fts.build(self.path)
        self.assertEqual((stats["abstracts"], stats["passages"]), (4, 4))
        self.assertTrue(stats["rebuilt"])
        self.assertFalse(fts.build(self.path)["rebuilt"])
        with closing(sqlite3.connect(stats["index"])) as cache:
            # A contentless FTS table retains postings but no readable documents.
            self.assertEqual(cache.execute("SELECT title,body FROM abstracts LIMIT 1").fetchone(),
                             (None, None))
        books = fts.find(self.path, "Luders spin-1/2")
        self.assertEqual(books["abstracts"], [])
        note, = books["passages"]
        self.assertEqual(note["locator"], "L1-L1")
        self.assertEqual(note["url"],
                         "https://github.com/demo/notes/blob/abc/chapters/spin%20notes.md#L1-L1")
        self.assertIn("‹Lüders›", note["excerpt"])
        papers = fts.find(self.path, 'title:"extended nonlocal games"', expr=True, scope="abstracts")
        self.assertEqual(papers["abstracts"][0]["url"], "https://arxiv.org/abs/1704.07375")
        self.assertEqual(fts.find(self.path, "rotational inertia")["abstracts"], [])
        self.assertEqual(report.search(self.db, "rotational inertia", "titles", 1, False, None)[0]["id"],
                         "1704.00001")
        hits = fts.find(self.path, '"Born rule" OR spin', source="lecture", expr=True)
        self.assertEqual(set(hits), {"passages"})
        self.assertEqual({r["locator"] for r in hits["passages"]}, {"#S1", "#S1~2"})
        self.assertEqual({r["url"] for r in hits["passages"]}, {"https://example.invalid/lecture.html#S1"})
        self.assertEqual(fts.signature(self.path), before)
        for args in [{"limit": 0}, {"limit": 200}, {"scope": "abstracts", "source": "demo"}]:
            with self.assertRaises(ValueError):
                fts.find(self.path, "x", **args)

    def test_all_uses_an_independent_active_papers_index(self):
        def cli(*arguments):
            output = io.StringIO()
            with patch.object(sys, "argv", ["literature", "--db", str(self.path), *arguments]), \
                    redirect_stdout(output):
                self.assertEqual(main(), 0)
            return json.loads(output.getvalue())

        with self.db:
            catalog.store_batch(self.db, "test", "fixture", "2026-12-29", "0" * 64, iter([
                {"id": "quant-ph/0201001", "deleted": True},
            ]))
        entire = cli("index", "--all")
        self.assertEqual((entire["abstracts"], entire["passages"]), (5, 0))
        self.assertFalse(fts.location(self.path).exists())
        with closing(sqlite3.connect(entire["index"])) as cache:
            self.assertIsNone(cache.execute("SELECT 1 FROM sqlite_schema WHERE name='passages'").fetchone())
        hits = cli("find", "--all", "--expr", 'title:"rotational inertia"')
        self.assertEqual(set(hits), {"abstracts"})
        self.assertEqual([r["id"] for r in hits["abstracts"]], ["1704.00001"])
        smaller = cli("index")
        self.assertNotEqual(smaller["index"], entire["index"])
        self.assertEqual((smaller["abstracts"], smaller["passages"]), (4, 4))
        self.assertFalse(cli("index", "--all")["rebuilt"])
        self.assertEqual(cli("find", "rotational inertia")["abstracts"], [])
        with self.assertRaisesRegex(ValueError, "titles and abstracts"):
            fts.find(self.path, "spin", all_articles=True, scope="passages")
        with self.db:
            self.db.execute("UPDATE papers SET deleted=1 WHERE id='1704.00001'")
        for entire in (False, True):
            with self.assertRaisesRegex(ValueError, "missing or stale"):
                fts.find(self.path, "spin", all_articles=entire)
        self.assertEqual(cli("index", "--all")["abstracts"], 4)
        self.assertEqual(cli("find", "rotational inertia", "--all")["abstracts"], [])

    def test_all_reuses_abstracts_when_only_passages_change(self):
        fts.build(self.path, all_articles=True)
        fts.build(self.path)
        signature = fts.signature(self.path, True)
        self.assertIsNotNone(catalog.paper_generation(self.db))
        with self.db:
            self.db.execute("UPDATE passages SET content='new transcription' WHERE source='demo'")
        self.assertEqual(fts.signature(self.path, True), signature)
        self.assertFalse(fts.build(self.path, all_articles=True)["rebuilt"])
        self.assertTrue(fts.find(self.path, "rotational inertia", all_articles=True)["abstracts"])
        with self.assertRaisesRegex(ValueError, "missing or stale"):
            fts.find(self.path, "spin")
        self.db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        self.assertEqual(fts.signature(self.path, True), signature)

    def test_all_tracks_committed_changes_even_from_another_connection(self):
        fts.build(self.path, all_articles=True)
        stamp = fts.signature(self.path, True)
        with closing(sqlite3.connect(self.path)) as writer:
            writer.execute("UPDATE papers SET title='Changed' WHERE id='1704.00001'")
            self.assertEqual(fts.signature(self.path, True), stamp)
            writer.rollback()
            self.assertEqual(fts.signature(self.path, True), stamp)
            for sql in ["UPDATE papers SET title='Changed' WHERE id='1704.00001'",
                        "DELETE FROM papers WHERE id='1704.00001'",
                        "INSERT INTO papers SELECT '1704.00001',title,categories,details,"
                        "version,reason,deleted,batch FROM papers LIMIT 1"]:
                with writer:
                    writer.execute(sql)
                now = fts.signature(self.path, True)
                self.assertNotEqual(stamp, now)
                stamp = now
                with self.assertRaisesRegex(ValueError, "missing or stale"):
                    fts.find(self.path, "spin", all_articles=True)
                self.assertTrue(fts.build(self.path, all_articles=True)["rebuilt"])

    def test_all_tracking_requires_the_original_triggers(self):
        fts.build(self.path, all_articles=True)
        stamp = fts.signature(self.path, True)
        with self.db:
            self.db.execute("DROP TRIGGER article_stamp_update")
            self.db.execute("CREATE TRIGGER article_stamp_update AFTER UPDATE ON papers "
                            "BEGIN SELECT 1; END")
        self.assertIsNone(catalog.paper_generation(self.db))
        self.assertNotEqual(fts.signature(self.path, True), stamp)
        with self.assertRaisesRegex(ValueError, "missing or stale"):
            fts.find(self.path, "spin", all_articles=True)
        with self.db:
            self.db.execute("UPDATE papers SET title='Changed'")
            self.db.execute("DROP TRIGGER article_stamp_update")
            self.db.execute(catalog._PAPER_TRIGGERS["article_stamp_update"])
        self.assertIsNotNone(catalog.paper_generation(self.db))
        self.assertNotEqual(fts.signature(self.path, True), stamp)

    def test_all_legacy_fallback_and_upgrade(self):
        for name in catalog._PAPER_TRIGGERS:
            self.db.execute("DROP TRIGGER " + name)
        self.db.execute("DROP TABLE article_stamp")
        fts.build(self.path, all_articles=True)
        self.assertIsNone(catalog.paper_generation(self.db))
        with self.db:
            self.db.execute("UPDATE papers SET title='Changed'")
        with self.assertRaisesRegex(ValueError, "missing or stale"):
            fts.find(self.path, "spin", all_articles=True)
        with closing(catalog.connect(self.path)) as upgraded:
            self.assertIsNotNone(catalog.paper_generation(upgraded))
        self.assertTrue(fts.build(self.path, all_articles=True)["rebuilt"])

    def test_all_detects_writer_during_build(self):
        fts.build(self.path, all_articles=True)
        def revise(message):
            if message.startswith("Finished"):
                with self.db:
                    self.db.execute("UPDATE papers SET title='Changed'")
        with self.assertRaisesRegex(ValueError, "changed"):
            fts.build(self.path, True, all_articles=True, progress=revise)
        with self.assertRaisesRegex(ValueError, "missing or stale"):
            fts.find(self.path, "spin", all_articles=True)


    def test_stale_wal_rebuild_and_preserve_old_cache(self):
        # Even --force must not replace a different database at the cache path.
        unrelated = fts.location(self.path, all_articles=True)
        with closing(sqlite3.connect(unrelated)) as other:
            other.execute("CREATE TABLE private_data (value TEXT)")
        original = unrelated.read_bytes()
        with self.assertRaisesRegex(ValueError, "unrecognized search sidecar"):
            fts.build(self.path, force=True, all_articles=True)
        self.assertEqual(unrelated.read_bytes(), original)
        path = Path(fts.build(self.path)["index"])
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        with patch.object(fts, "_populate", side_effect=KeyboardInterrupt), self.assertRaises(KeyboardInterrupt):
            fts.build(self.path, force=True)
        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), digest)
        self.assertEqual(list(self.root.glob(".qm-fts-*")), [])
        self.assertTrue(fts.find(self.path, "Born")["passages"])
        populate = fts._populate

        def concurrent(*args):
            result = populate(*args)
            with self.db:
                self.db.execute("UPDATE passages SET content='replacement' WHERE source='demo'")
            return result

        with patch.object(fts, "_populate", concurrent), self.assertRaisesRegex(ValueError, "changed"):
            fts.build(self.path, force=True)
        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), digest)
        with self.assertRaisesRegex(ValueError, "missing or stale"):
            fts.find(self.path, "Born")
        self.assertTrue(fts.build(self.path)["rebuilt"])
        self.assertTrue(fts.find(self.path, "replacement", source="demo")["passages"])
        self.assertFalse(fts.find(self.path, "Luders")["passages"])

    def test_rendered_locators(self):
        from sources.rendered import read_manifest
        from sources.stamped import read_manifest as pdfs
        catalog_rows = read_manifest()
        versions = {}
        for kind in ["stamp", "title", "legacy-id"]:
            original = next(r for r in pdfs() if r["identity"] == kind)
            paper, version = original["id"], original["version"]
            path = original["folder"] + ".pdf"
            row = {"source": f"paper-pdf/{original['folder']}", "path": path, "id": paper,
                   "format": "pdf", "sha256": original["sha256"], "locator": "p3",
                   "file_url": "https://github.com/fixture/copy/tree/revision/papers"}
            local = f"https://raw.githubusercontent.com/fixture/copy/revision/papers/{path}#page=3"
            expected = f"https://arxiv.org/pdf/{paper}{version}#page=3" if kind == "stamp" else local
            self.assertEqual(fts._link(row, versions), expected)
            self.assertEqual(fts._link({**row, "sha256": "0" * 64}, versions), local)
        for paper, fmt, loc, expected in [
            ("2401.07302", "pdf", "p76", "https://arxiv.org/pdf/2401.07302v1#page=76"),
            ("2405.10899", "html", "#A1.EGx2", "https://arxiv.org/html/2405.10899v1#A1.EGx2"),
        ]:
            file = next(r for r in catalog_rows[paper] if r["file"].endswith(fmt))
            row = {"source": f"rendered/{paper}", "path": file["file"], "id": paper,
                   "format": fmt, "sha256": file["sha256"], "locator": loc,
                   "file_url": "https://github.com/fixture/copy/tree/revision/papers"}
            self.assertEqual(fts._link(row, versions), expected)
            claim = next(c for c in report.claims() if c["path"] == row["path"])
            row["revision"] = claim["revision"]
            self.assertTrue(fts._overlaps(row, claim))
            row["sha256"] = "0" * 64
            self.assertFalse(fts._overlaps(row, claim))

    def test_reviewed_lines(self):
        for claim in report.claims():
            if "locators" not in claim:
                continue
            ident = claim.get("paper", Path(claim["path"]).stem)
            item = {**claim, "id": ident, "locator": claim["locators"][0]}
            self.assertTrue(fts._overlaps(item, claim))
            self.assertFalse(fts._overlaps({**item, "id": "unrelated"}, claim))
            self.assertFalse(fts._overlaps({**item, "locator": "p999999"}, claim))
            self.assertIn("arxiv.org", report.article_reference(claim))
            with self.assertRaises(ValueError):
                report.article_reference({**claim, "sha256": "0" * 64})
        claim = next(c for c in report.claims() if c["id"] == "measurement.trace_probability")
        item = {**claim, "id": claim["paper"], "locator": "L541-L544"}
        self.assertTrue(fts._overlaps(item, claim))
        self.assertFalse(fts._overlaps({**item, "locator": "L542-L544"}, claim))
        self.assertFalse(fts._overlaps({**item, "edition_sha256": "0" * 64}, claim))
        self.assertFalse(fts._overlaps({**item, "id": "0000.0000"}, claim))
