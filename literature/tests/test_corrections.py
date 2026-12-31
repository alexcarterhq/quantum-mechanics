"""A bibliographic proposal applies only to the reviewed occurrence."""

import hashlib
import tempfile
import unittest
from contextlib import closing
from pathlib import Path

from literature import catalog, corrections, documents
from literature.snapshot import HERE


class CorrectionTest(unittest.TestCase):
    def test_second_edition_is_outside_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "test.sqlite"
            path = Path(tmp) / "notes.tex"
            path.write_text("Nonlocal games.\n\nRusso, arXiv:1704.0737v2.\n", encoding="utf-8")
            with closing(catalog.connect(db)) as con:
                catalog.load_json(con, HERE / "sample.jsonl", "sample", "2026-12-27")
                for source in ["first", "second"]:
                    documents.parse(con, path, source=source, title="Fixture", kind="notes",
                                    revision="1", license="fixture", url="https://example.invalid/")
            entry = dict(source="first", path=path.name, locator="L3-L3",
                         sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                         verbatim="arXiv:1704.0737v2", context=["L1-L1", "Nonlocal games"],
                         proposed_id="1704.07375", title="Extended Nonlocal Games",
                         authors=["Vincent Russo"], abstract_contains="entanglement")
            with closing(catalog.readonly(db)) as con:
                self.assertEqual(corrections.review(con, [entry, dict(entry, source="later")]), {
                    "unresolved_identifiers": 1, "unresolved_locations": 2,
                    "unresolved_occurrences": 2, "reviewed": 1, "outside_review": 1, "applied": 0,
                    "proposed_articles": 1, "ambiguous_identifiers": [], "not_loaded": 1,
                    "covered_by_supplemental_metadata": 0,
                })
                for change in [dict(verbatim="arXiv:1704.0737v1"), dict(sha256="0" * 64),
                               dict(authors=["Incorrect"]), dict(context=["L1-L1", "wrong"]),
                               dict(proposed_id="1704.03714")]:
                    with self.subTest(change=change), self.assertRaises(ValueError):
                        corrections.review(con, [{**entry, **change}])
                with self.assertRaises(ValueError):
                    corrections.review(con, [entry, entry])
                self.assertEqual(con.total_changes, 0)

    def test_two_distinct_papers_share_one_spelling_and_page(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            db, metadata = root / "subset.sqlite", root / "full.sqlite"
            # Build an isolated metadata fixture and a separate, paper-free text index.
            with closing(catalog.connect(metadata)) as full, full:
                catalog.load_json(full, HERE / "sample.jsonl", "sample", "2026-12-27")
                catalog.store_batch(full, "test", "alias", "2026-12-27", "a" * 64, iter([
                    dict(id="math/9811037", categories="math.AT", title="Fixture"),
                ]))
            text = root / "references.txt"
            text.write_text(
                "[0] Another work, arXiv:math.AT/9811037. "
                "[1] V. Russo, Extended Nonlocal Games, arXiv:1704.0371. "
                "[2] M. Kawamoto, Quantum scattering with time-decaying harmonic oscillators, "
                "arXiv:1704.0371.", encoding="utf-8")
            with closing(catalog.connect(db)) as con:
                documents.parse(con, text, source="fixture", title="Fixture", kind="notes",
                                revision="1", license="fixture", url="https://example.invalid/")
            common = dict(source="fixture", path=text.name, locator="L1-L1",
                          sha256=hashlib.sha256(text.read_bytes()).hexdigest(),
                          verbatim="arXiv:1704.0371")
            first = dict(common, ordinal=1, reference="[1] V. Russo", proposed_id="1704.07375",
                         title="Extended Nonlocal Games", authors=["Vincent Russo"],
                         abstract_contains="entanglement")
            second = dict(common, ordinal=2, reference="[2] M. Kawamoto", proposed_id="1704.03714",
                          title="Quantum scattering with time-decaying harmonic oscillators",
                          authors=["Masaki Kawamoto"], abstract_contains="harmonic potentials")
            with closing(catalog.readonly(db)) as con, closing(catalog.readonly(metadata)) as full:
                result = corrections.review(con, [first, second], metadata=full)
                self.assertEqual(result["unresolved_locations"], 1)
                self.assertEqual(result["unresolved_occurrences"], 2)
                self.assertEqual(result["proposed_articles"], 2)
                self.assertEqual(result["ambiguous_identifiers"], ["1704.0371"])
                self.assertEqual(result["covered_by_supplemental_metadata"], 1)
                self.assertEqual(result["outside_review"], 0)
                self.assertEqual(corrections.review(con, [first], metadata=full)["outside_review"], 1)
                with self.assertRaisesRegex(ValueError, "wrong bibliography"):
                    corrections.review(con, [dict(first, ordinal=2)], metadata=full)
                with self.assertRaisesRegex(ValueError, "wrong bibliography"):
                    corrections.review(con, [dict(first, reference="[0] Another work")], metadata=full)
                with self.assertRaisesRegex(ValueError, "missing corroborating"):
                    corrections.review(con, [dict(first, corroboration=common)], metadata=full)
                self.assertEqual((con.total_changes, full.total_changes), (0, 0))
