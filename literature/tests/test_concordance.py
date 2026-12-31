"""Offline checks of reviewed book sections, theorem types and reverse lookup."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from literature import classics, concordance as index


class ConcordanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = index.load()

    def test_hydrogen_cues_and_exact_declarations(self):
        self.assertEqual(index.summary(self.rows),
                         {"editions": 3, "sections": 30, "readings": 19, "theorems": 54})
        levels, = index.select(self.rows, edition="dirac4", section="39")
        anchor, = levels["sections"]
        self.assertEqual((anchor["chapter"], anchor["lines"], anchor["cue"]), (6, [768, 837], "hydrogen"))
        self.assertEqual(len(anchor["chapter_sha256"]), 64)
        self.assertEqual(len(anchor["revision"]), 40)
        self.assertIn("QM.Coulomb.level_mem_pointSpectrum", {d["name"] for d in levels["declarations"]})
        chapter = index.select(self.rows, edition="shankar2", chapter=13)
        self.assertEqual({r["id"] for r in chapter},
                         {"hydrogen-levels", "hydrogen-ground", "hydrogen-multiplicity"})
        result, = index.select(self.rows, theorem="QM.Coulomb.bound_subspace")
        self.assertIn("lower bound", result["scope"])
        self.assertEqual(result["related_theorems"], ["QM.Coulomb.levels_orthogonal",
                         "QM.Coulomb.eigenspace_eq_modes", "QM.Coulomb.multiplicity", "QM.Coulomb.ground_simple"])
        self.assertEqual(result["sections"][0]["lines"], [150, 180])
        declaration, = result["declarations"]
        self.assertEqual(declaration["module"], "QM.Coulomb.Hydrogen")
        self.assertIn("0 < H.k", declaration["signature"])
        self.assertIn("Module.finrank", declaration["signature"])

    def test_round_trip_every_reviewed_link(self):
        for row in self.rows:
            for ref in row["sections"]:
                edition = ref["edition"]
                chapter = ref["chapter"]
                section = str(ref["section"])
                forward = index.select(self.rows, edition=edition, chapter=chapter, section=section)
                self.assertEqual(forward, index.select(self.rows, edition=edition,
                                                       section=f"{chapter}.{section}"))
                found = {d["name"] for entry in forward for d in entry["declarations"]}
                for theorem in row["declarations"]:
                    name = theorem["name"]
                    self.assertIn(name, found)
                    reverse, = index.select(self.rows, theorem=name)
                    self.assertIn(ref, reverse["sections"])
                    self.assertEqual(reverse["declarations"], [theorem])
                    source = index.ROOT / theorem["path"]
                    line = source.read_text(encoding="utf-8").splitlines()[theorem["line"] - 1]
                    self.assertIn(name.split(".")[-1], line)

    def test_intersections_and_unknown_sections(self):
        matches = index.select(self.rows, edition="landau3", topic="Hydrogen")
        self.assertEqual({row["id"] for row in matches}, {"hydrogen-levels", "hydrogen-ground"})
        self.assertFalse(index.select(self.rows, edition="dirac4", section="1"))
        self.assertFalse(index.select(self.rows, theorem="QM.Coulomb"))
        self.assertFalse(index.select(self.rows, edition="shankar2", section="9.2",
                                      theorem="QM.Coulomb.energy_formula"))
        for filters in (dict(chapter=7), dict(edition="landau3", section="1"),
                        dict(edition="shankar2", chapter=2, section="7.3"),
                        dict(edition="dirac4", section="0"), dict(topic=" ")):
            with self.assertRaises(ValueError):
                index.select(self.rows, **filters)

    def test_lean_audit_and_portable_reader(self):
        with tempfile.TemporaryDirectory() as folder:
            portable = index.load(project=Path(folder))
        entry, = index.select(portable, theorem="QM.Perturbation.firstOrder_energy")
        decl, = entry["declarations"]
        self.assertIsNone(decl["line"])
        self.assertIn("ContinuousAt u 0", decl["signature"])
        self.assertIn("HasDerivAt E", decl["signature"])
        self.assertNotIn("HasDerivAt u", decl["signature"])
        self.assertIn(decl["signature"], index.render([entry], types=True))
        source = index.lean_checks([entry])
        self.assertIn("import QM.Perturbation", source)
        self.assertIn("ci.isTheorem", source)
        self.assertIn("moduleNames[idx]!", source)
        self.assertIn("#check @QM.Perturbation.firstOrder_energy", source)
        self.assertIn(decl["signature"], source)
        self.assertEqual(index.lean_checks(portable).count("#guard_msgs"), 54)

    def test_inventory_drift_unknown_cues_and_unsafe_check_input(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "test.json"
            path.write_bytes(classics.REFERENCE.read_bytes() + b" ")
            with self.assertRaisesRegex(ValueError, "inventory changed"):
                index.load(inventory=path)
            for field, override in (("sections", {"cue": "unrelated"}),
                                    ("sections", {"section": 999}),
                                    ("declarations", {"module": "QM.Fake\n#check Nat"}),
                                    ("declarations", {"signature": "QM.Coulomb.energy_formula : Nat -/"})):
                record = json.loads(index.DATA.read_text())
                record["readings"][0][field][0].update(override)
                path.write_text(json.dumps(record))
                with self.assertRaises(ValueError):
                    index.load(data=path)

    def test_cli(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.assertEqual(index.main(["--edition", "shankar2", "--section", "9.3", "--json"]), 0)
        data = json.loads(buf.getvalue())
        self.assertEqual(data["counts"]["theorems"], 3)
        self.assertIn("Gaussian", data["readings"][0]["title"])
        with redirect_stderr(io.StringIO()):
            self.assertEqual(index.main(["--theorem", "QM.unknown"]), 1)
            self.assertEqual(index.main(["--section", "39"]), 2)
