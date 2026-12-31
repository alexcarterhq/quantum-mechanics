"""Offline tests for the external Lean package crosswalk."""
import hashlib
import io
import json
import tempfile
import unittest
from contextlib import closing, redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from literature import catalog
from . import formalizations as fm


class FormalizationTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.row = dict(id="2310.00001", version="v2", title="Fixture", revision="a" * 40,
                        source_license="CC-BY-4.0", areas=["states"], near=["Measurement"],
                        axioms=["propext", "Quot.sound"], sorry_count=0, sorry_in_definitions=0,
                        notes=3, blobs={}, modules={}, focus=["Group/Main", 2, "lemma_name"])
        raw = {
            "formalization.yaml": ('project:\n  license: "Apache-2.0"\nsources:\n  - title: "Fixture"\n'
                                   '    license: "CC-BY-4.0"\n    arxiv: "2310.00001"\n'
                                   '    arxiv_version: "v2"\nstatus:\n  axioms:\n    - propext\n'
                                   '    - "Quot.sound"\n  sorry_count: 0\n  sorry_in_definitions: 0\n'),
            "README.md": "# Fixture\n\n## Formalization Notes\n",
            "lean-toolchain": fm.TOOLCHAIN + "\n",
            "Papers/arxiv_2310_00001/Group/Main.lean": "-- Example\ntheorem lemma_name : True := trivial\n",
        }
        for name, text in raw.items():
            data = text.encode()
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            if name.endswith(".lean"):
                self.row["modules"]["Group/Main"] = digest
            else:
                self.row["blobs"][name] = digest

    def test_inventory_and_selectors(self):
        rows = fm.load()
        self.assertEqual(len(rows), 132)
        self.assertEqual(sum(len(r["modules"]) for r in rows), 1307)
        self.assertEqual(len(fm.select(rows, featured=True)), 13)
        standard = {r["id"] for r in fm.select(rows, standard_only=True)}
        extra = [r for r in rows if r["id"] not in standard]
        self.assertEqual([r["id"] for r in extra], ["2603.15301"])
        self.assertIn("PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds",
                      fm.detail(extra[0])["extra_axioms"])
        one, = fm.select(rows, ident="arXiv:2310.13296v3", near="QM.ProductFormula", area="dynamics",
                         query="Trotterization", module="trotterf", featured=True, standard_only=True)
        entry = fm.detail(one, "trotterf")
        self.assertEqual(entry["article"], "https://arxiv.org/abs/2310.13296v3")
        self.assertIn("/blob/" + one["revision"] + "/", entry["metadata"])
        self.assertEqual(entry["example"]["url"], entry["modules"]["TrotterFormula"] + "#L489")
        self.assertEqual(fm.select(rows, ident="2310.13296v2"), [])
        self.assertEqual(fm.select([dict(one, sorry_in_definitions=1)], standard_only=True), [])
        self.assertTrue(fm.select(rows, near="QM.Wave.Oscillator"))

    def test_unsafe_module_names_and_inconsistent_pins(self):
        index = self.root / "rows"
        for rows in ([self.row, self.row],
                     [self.row, dict(self.row, id="2301.00001", revision="b" * 40)],
                     [dict(self.row, modules={"../out": "a" * 40})],
                     [dict(self.row, id="../../unsafe")],
                     [dict(self.row, areas=["untracked"])]):
            index.write_text("".join(json.dumps(r) + "\n" for r in rows))
            with self.assertRaises(ValueError):
                fm.load(index)

    def test_local_package_anchors_and_hashes(self):
        self.assertEqual(fm.check_package(self.root, self.row), 4)
        for changes in (dict(sorry_count=1), dict(version="v1"), dict(notes=2),
                        dict(focus=["Group/Main", 1, "lemma_name"])):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, "mismatch"):
                fm.check_package(self.root, dict(self.row, **changes))
        folder = self.root / "Papers"
        folder.rename(self.root / "original")
        folder.symlink_to(self.root / "original", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "symlink"):
            fm.check_package(self.root, self.row)
        (self.root / "README.md").write_bytes(b"# altered")
        with self.assertRaisesRegex(ValueError, "Git blob mismatch"):
            fm.check_package(self.root, self.row)

    def test_unknown_status_format_fails_closed(self):
        data = (self.root / "formalization.yaml").read_text()
        for old, new in [('    - propext', '    - !!tag propext'), ('"Apache-2.0"', '"other"'),
                         ('    arxiv: ', '    arxiv: "2301.00001"\n    arxiv: ')]:
            with self.assertRaises(ValueError):
                fm.status(data.replace(old, new))

    def run_cli(self, *args):
        with patch.object(fm, "load", return_value=[self.row]), \
                patch("sys.argv", ["sources.formalizations", *args]), \
                redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()):
            fm.main()
        return json.loads(out.getvalue())

    def test_readonly_coverage_is_independent_of_external_version(self):
        db = self.root / "catalog.sqlite"
        with closing(catalog.connect(db)) as con, con:
            catalog.store_batch(con, "test", "fixture", "2026-12-31", "0" * 64, iter([
                dict(id="2310.00001v1", title="Fixture", categories="quant-ph")]))
            con.execute("INSERT INTO documents VALUES (?,?,?,?,?,?,?,?)",
                        ("trial", "Fixture", "paper", "", "v1", "", self.row["id"], "0" * 64))
        before = db.read_bytes()
        data = self.run_cli("--id", "2310.00001v2", "--db", str(db), "--coverage", "with-text",
                            "--check-package", str(self.root))
        self.assertEqual(data["results"][0]["local_editions"], ["trial"])
        self.assertEqual(data["pinned_files_checked"], 4)
        self.assertEqual(data["papers_with_local_text"], 1)
        self.assertNotIn("local_editions", self.row)
        none = self.run_cli("--db", str(db), "--coverage", "without-text", "--summary")
        self.assertEqual(none["packages"], 0)
        self.assertNotIn("results", none)
        self.assertEqual(db.read_bytes(), before)
        with self.assertRaises(SystemExit):
            self.run_cli("--coverage", "with-text")
        with self.assertRaises(SystemExit):
            self.run_cli("--check-package", str(self.root))
        with self.assertRaises(SystemExit):
            self.run_cli("--id", "bad-id")
        self.row["title"] = "Wrong title"
        with self.assertRaises(SystemExit):
            self.run_cli("--db", str(db))


if __name__ == "__main__":
    unittest.main()
