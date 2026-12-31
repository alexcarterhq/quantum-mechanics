"""Coverage checks use only tiny temporary catalogs and local source fixtures."""

import json
import sqlite3
import tempfile
import unittest
from contextlib import closing
from pathlib import Path

from literature import catalog, documents, report, topics
from literature.snapshot import HERE


class TopicsTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name) / "test.sqlite"
        self.db = catalog.connect(self.path)
        self.addCleanup(self.db.close)
        catalog.load_json(self.db, HERE / "sample.jsonl", "sample", "2026-12-27")

    def test_stream_and_filters(self):
        with self.db:
            catalog.store_batch(self.db, "test", "fixture", "2026-12-29", "0" * 64, iter([
                {"id": "quant-ph/9801001", "title": "Spin-1/2 and PVM", "categories": "quant-ph",
                 "license": "test", "abstract": r'Schr{\"o}dinger and canonical commutation relations'},
                {"id": "astro-ph/9801002", "title": "Quantum measurement of a Gibbs state",
                 "categories": "astro-ph"},
                {"id": "quant-ph/9801003", "deleted": True},
            ]))
        with closing(catalog.readonly(self.path)) as con:
            stats = topics.scan(con, limit=2)
            self.assertEqual(stats["totals"]["selected"], 6)
            self.assertEqual(stats["totals"]["missing_abstract"], 1)
            self.assertEqual(stats["totals"]["missing_license"], 5)
            self.assertEqual(stats["months"]["1998-01"][0], 2)
            for i, key in enumerate(stats["month_columns"]):
                self.assertEqual(sum(v[i] for v in stats["months"].values()), stats["totals"][key])
            self.assertEqual(list(stats["areas"]), list(topics.RULES))
            self.assertTrue(all(area["articles"] > 0 for area in stats["areas"].values()))
            self.assertEqual([r["id"] for r in stats["examples"]], ["1912.02324", "1901.04405"])
            self.assertIn("../QM/Spin.lean", topics.markdown(stats))
            thermal = topics.scan(con, area="thermal", month="1998-01", limit=2)
            self.assertEqual([row["id"] for row in thermal["examples"]], ["astro-ph/9801002"])
            self.assertIn("equilibrium", thermal["examples"][0]["hits"]["thermal"])
            filtered = topics.scan(con, area="waves", month="1998-01", query="cAnoNICal",
                                   metadata_license="test", limit=1)
            self.assertEqual(filtered["totals"]["selected"], 1)
            item = filtered["examples"][0]
            self.assertEqual(set(item["hits"]), {"dynamics", "states", "spin", "waves"})
            self.assertEqual(item["source_glob"], "arXiv_src_9801_*.tar")
            self.assertEqual(topics.scan(con, metadata_license="other")["totals"]["selected"], 0)
            with self.assertRaises(sqlite3.OperationalError):
                con.execute("DELETE FROM papers")

    def test_linked_text_citations_and_overlapping_selection(self):
        source = self.path.parent / "paper.txt"
        source.write_text("arXiv:1704.00001 and arXiv:1704.07375", encoding="utf-8")
        for name in ("first", "second"):
            documents.parse(self.db, source, source=name, title="Sample", kind="paper",
                            url="https://example.invalid", revision="test", license="fixture",
                            arxiv="1704.07375")
        expected = report.report(self.db)["metadata"]
        stats = topics.scan(self.db, limit=10)
        self.assertEqual(stats["totals"]["selected"], expected["selected"])
        self.assertEqual(stats["totals"]["parsed"], expected["indexed_with_text"])
        self.assertEqual(stats["areas"]["composite"]["with_text"], 1)
        self.assertEqual(topics.scan(self.db, without_text=True)["totals"]["selected"], 4)
        self.assertEqual(len({x["id"] for x in stats["examples"]}), 5)
        outside = topics.scan(self.db, area="unmatched")
        self.assertEqual(outside["totals"]["selected"], stats["totals"]["unmatched"])
        for attr in ({"area": "unknown"}, {"month": "2000-00"}, {"limit": -1}, {"query": " "}):
            with self.assertRaises(ValueError):
                topics.scan(self.db, **attr)

    def test_normalization(self):
        for word in ("Schrödinger", "Schroedinger", r'Schr\"odinger', r'Schr\"{o}dinger', r'Schr{\"o}dinger'):
            self.assertEqual(topics.words(word), ["schrodinger"])
        self.assertEqual(topics.words("Lüders–PVM"), ["luders", "pvm"])
        index = topics.cue_index()
        for area, group in {**topics.RULES, "gaps": topics.GAPS}.items():
            for topic, terms in group.items():
                for term in terms:
                    self.assertIn(topic, topics.matches(term, index)[area])
        for mod, anchor in topics.LINKS.values():
            self.assertTrue((HERE.parent / "QM" / (mod + ".lean")).is_file())
            self.assertIn("\n## " + anchor.capitalize() + "\n", report.links())

    def test_reference_inventory(self):
        data = json.loads((HERE / "topics.json").read_text(encoding="utf-8"))
        self.assertEqual(topics.markdown(data), (HERE / "Topics.md").read_text(encoding="utf-8"))
        for i, name in enumerate(data["month_columns"]):
            self.assertEqual(data["totals"][name], sum(row[i] for row in data["months"].values()))
        self.assertEqual(set(data["areas"]), set(topics.RULES))
        checklist = json.loads((HERE.parent / "checklist.json").read_text(encoding="utf-8"))
        self.assertEqual(set(data["areas"]), {r["id"] for r in checklist["requirements"]})
        for key, area in data["areas"].items():
            self.assertEqual(set(area["topics"]), set(topics.RULES[key]))
            self.assertEqual(data["totals"][key], area["articles"])
            self.assertLessEqual(area["with_text"], area["articles"])
