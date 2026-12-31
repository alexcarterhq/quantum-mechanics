"""Offline checks of sparse author editions and the book passage reader."""
import io
import json
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from literature import catalog, documents
from . import __main__ as ingest
from . import notes


class NotesTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.db = self.base / "test.sqlite"
        folder = self.base / "notes"
        folder.mkdir()
        self.path = "Part 1.tex"
        (folder / self.path).write_text(
            "\\section{Spectrum}\n\nFirst line\nSecond line\n\n% comment\nLast.\n")
        self.entry = dict(source="demo", title="Notes", author="Example", kind="notes",
                          repo="example/course", root=".", revision="b" * 40, fmt="tex",
                          sparse=["*.tex"], license="Fixture")
        with closing(catalog.connect(self.db)) as con:
            self.entry["sha256"] = documents.parse(con, folder, source="demo", title="Notes",
                                                   kind="notes", url="fixture", revision="b" * 40,
                                                   license="Fixture")["sha256"]
        (self.base / "reading.json").write_text(json.dumps([self.entry]))

    def test_sparse_checkout_option_is_not_a_parse_keyword(self):
        args = ["sources", "--db", str(self.db), "--only", "demo"]
        with patch.object(ingest, "HERE", self.base), patch("sys.argv", args), \
                patch.object(ingest, "checkout", return_value=self.base / "notes") as fetch, \
                redirect_stdout(io.StringIO()) as output:
            ingest.main()
        self.assertEqual(fetch.call_args.args[0]["sparse"], ["*.tex"])
        self.assertEqual(json.loads(output.getvalue())["sha256"], self.entry["sha256"])
        with closing(catalog.readonly(self.db)) as con:
            self.assertEqual(con.execute("SELECT url FROM documents").fetchone()[0],
                             "https://github.com/example/course/tree/" + "b" * 40)

    def test_shared_checkout_with_distinct_quoted_roots(self):
        folder = self.base / "notes"
        roots = ["Part A/chapters", "Part #2/chapters"]
        manifest = [dict(self.entry, root=root, source=f"notes-{i}") for i, root in enumerate(roots)]
        (self.base / "reading.json").write_text(json.dumps(manifest))
        args = ["sources", "--db", str(self.db)]
        with patch.object(ingest, "HERE", self.base), patch("sys.argv", args), \
                patch.object(ingest, "checkout", return_value=folder), redirect_stdout(io.StringIO()):
            ingest.main()
        with closing(catalog.readonly(self.db)) as con, \
                patch.object(notes, "registry", return_value={r["source"]: r for r in manifest}):
            for source, expected in [("notes-0", "Part%20A/chapters"), ("notes-1", "Part%20%232/chapters")]:
                url, = con.execute("SELECT url FROM documents WHERE source=?", (source,)).fetchone()
                self.assertTrue(url.endswith("/" + expected))
                result = notes.read(con, source, path=self.path, lines="L3")
                self.assertTrue(result["passages"][0]["url"].endswith(
                    "/" + expected + "/Part%201.tex#L3-L4"))

    def test_shared_student_checkouts_can_be_fetched_in_any_order(self):
        entries = notes.registry()
        for names, suffix in [(("mancino-manybody", "mancino-path"), "/*.tex"),
                              (("seago-qt", "seago-qft", "seago-stat", "seago-symmetry"), "/**/*.tex"),
                              (("rocchietti-qm", "rocchietti-qft"), "/**/*.tex")]:
            rows = [entries[key] for key in names]
            for key in ("repo", "revision", "sparse"):
                self.assertTrue(all(r[key] == rows[0][key] for r in rows))
            for key in ("root", "sha256"):
                self.assertEqual(len({r[key] for r in rows}), len(rows))
            for row in rows:
                self.assertIn("/" + row["root"] + suffix, row["sparse"])

    def test_independent_course_sources_and_exclusions(self):
        entries = notes.registry()
        for key, name in (("weil", "Rio Weil"), ("wang", "Daniel Wang"),
                          ("frangi", "Bernat Frangi Mahiques"),
                          ("rocchietti-qm", "Paolo Rocchietti March"),
                          ("rocchietti-qft", "Paolo Rocchietti March")):
            row = entries[key]
            self.assertEqual((row["author"], row["kind"], row["fmt"]), (name, "notes", "tex"))
            self.assertIn("/LICENSE", row["sparse"])
            self.assertIn("/README.md", row["sparse"])
            self.assertTrue(all(s in {"/LICENSE", "/README.md"} or s.endswith(".tex")
                                for s in row["sparse"]))
        self.assertIn("OpenCourseWare", entries["wang"]["license"])
        self.assertIn("Zettili", entries["frangi"]["license"])
        self.assertEqual(entries["frangi"]["sparse"][-1], "/Theory/*.tex")

    def test_publisher_reading_selections_are_explicit(self):
        rows = notes.registry()
        book = rows["openstax-v3"]
        self.assertEqual((book["kind"], book["fmt"], book["root"]), ("book", "cnxml", "modules"))
        self.assertIn("CC BY-NC-SA 4.0", book["license"])
        files = {p for p in book["sparse"] if p.endswith(".cnxml")}
        self.assertEqual(len(files), 31)
        self.assertIn("/modules/m62204/index.cnxml", files)
        self.assertIn("/modules/m58576/index.cnxml", files)
        self.assertNotIn("/modules/m58606/index.cnxml", files)
        reference = rows["certik"]
        self.assertEqual((reference["kind"], reference["fmt"]), ("book", "rst"))
        self.assertIn("/src/quantum/*.rst", reference["sparse"])
        self.assertIn("/src/math/operators.rst", reference["sparse"])
        self.assertTrue(all(p.endswith(".rst") or p == "/LICENSE" for p in reference["sparse"]))

    def test_cnxml_id_and_rst_equation_retrieval(self):
        root = self.base / "reading"
        root.mkdir()
        xml = ('<document xmlns="http://cnx.rice.edu/cnxml">\n<content>\n'
               '<para id="p42">Wave function.</para>\n</content></document>')
        (root / "index.cnxml").write_text(xml)
        (root / "section.rst").write_text("The oscillator\n==============\n\n.. math::\n\n    E_0\n")
        selected = dict(self.entry, root="part 1", kind="book", fmt="auto")
        with closing(catalog.connect(self.db)) as db:
            selected["sha256"] = documents.parse(db, root, source="demo", title="Notes",
                                                  kind="book", url="fixture", revision="b" * 40,
                                                  license="Fixture")["sha256"]
        with closing(catalog.readonly(self.db)) as db, \
                patch.object(notes, "registry", return_value={"demo": selected}):
            row, = notes.read(db, "demo", contains="[p42]")["passages"]
            self.assertTrue(row["url"].endswith("/part%201/index.cnxml#L3-L3"))
            self.assertEqual(row["content"], "[p42] Wave function.")
            math, = notes.read(db, "demo", path="section.rst", lines="L6")["passages"]
            self.assertEqual((math["kind"], math["locator"]), ("equation", "L4-L6"))
            self.assertTrue(math["url"].endswith("section.rst#L4-L6"))
            self.assertEqual(db.total_changes, 0)

    def test_scattering_title_is_preserved_and_code_is_excluded(self):
        entry = notes.registry()["tbt-scattering"]
        self.assertIn("散射理论讲义笔记", entry["title"])
        self.assertEqual(entry["fmt"], "tex")
        self.assertEqual(entry["root"], "note_latex/note")
        self.assertEqual([x for x in entry["sparse"] if x != "/README.md"],
                         ["/note_latex/note/*.tex"])

    def test_historical_book_provenance(self):
        entries = notes.registry()
        historical = [row for row in entries.values() if row["fmt"] == "gutenberg"]
        self.assertGreaterEqual(len(historical), 11)
        for book in historical:
            self.assertIn("www.gutenberg.org", book["license"])
            self.assertIn(f"/blob/{book['revision']}/LICENSE", book["license"])
            self.assertIn("public domain in the USA", book["license"])
            self.assertEqual(book["sparse"][:3], ["/LICENSE", "/README.rst", "/metadata.yaml"])
            self.assertEqual(len(book["sparse"]), 4)
            self.assertTrue(book["sparse"][-1].endswith((".htm", ".tex")))
        # The two Bohr records carry the same title in some of the boilerplate.
        self.assertIn("Nature 121, 580–590 (1928)", entries["bohr-postulate"]["title"])
        self.assertTrue(entries["bohr-postulate"]["repo"].endswith("_72800"))
        self.assertIn("(1915)", entries["bohr-radiation"]["title"])
        self.assertTrue(entries["bohr-radiation"]["repo"].endswith("_73087"))

    def test_blocks_headings_and_exact_file(self):
        with closing(catalog.readonly(self.db)) as con, \
                patch.object(notes, "registry", return_value={"demo": self.entry}):
            one = notes.read(con, "demo", headings=True, contains="spectrum")
            self.assertEqual(one["passages"][0]["locator"], "L1-L1")
            part = notes.read(con, "demo", path=self.path, lines="L4")
            self.assertEqual(part["passages"][0]["content"], "First line\nSecond line")
            self.assertTrue(part["passages"][0]["url"].endswith("/Part%201.tex#L3-L4"))
            self.assertEqual(notes.read(con, "demo", path=self.path, lines="L5-L6")["passages"], [])
            page = notes.read(con, "demo", limit=1, offset=1)
            self.assertEqual(page["next_offset"], 2)
            self.assertEqual(notes.read(con, "demo", offset=2)["passages"][0]["locator"], "L7-L7")
            self.assertEqual(con.total_changes, 0)

    def test_missing_or_mismatched_evidence(self):
        with closing(catalog.connect(self.db)) as con, \
                patch.object(notes, "registry", return_value={"demo": self.entry}):
            for kwargs in [dict(path="../unsafe"), dict(lines="L1"),
                           dict(lines="L5-L1", path=self.path), dict(limit=0), dict(offset=-2)]:
                with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                    notes.read(con, "demo", **kwargs)
            with self.assertRaisesRegex(ValueError, "unknown"):
                notes.read(con, "other")
            con.execute("UPDATE files SET sha256=?", ("a" * 64,))
            with self.assertRaisesRegex(ValueError, "mismatch"):
                notes.read(con, "demo")
            con.execute("DELETE FROM documents")
            with self.assertRaisesRegex(ValueError, "load this edition"):
                notes.read(con, "demo")
