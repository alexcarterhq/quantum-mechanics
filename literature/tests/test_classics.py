"""Offline checks of the textbook concordance and exact source replay."""

import hashlib
import io
import json
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import catalog, classics, documents, snapshot
from sources.digests import summarize


class ClassicsTest(unittest.TestCase):
    def test_concordance(self):
        corpus = json.loads(classics.REFERENCE.read_text(encoding="utf-8"))
        classics.validate(corpus)
        self.assertEqual(sum(len(c["sections"]) for b in corpus for c in b["chapters"]), 333)
        corpus[0]["chapters"][0]["sections"].pop()
        with self.assertRaises(ValueError):
            classics.validate(corpus)

    def test_optional_title_and_missing_pages(self):
        raw = rb"""\chapter{Fixture}
% \sect{1}{Comment}
\sect[short]{8}{Test of the oscillator}
Linear harmonic oscillator
\origpage{102}
\sect{9}{End}
Born rule
"""
        record = classics.analyze(raw, 2)
        self.assertEqual([s["number"] for s in record["sections"]], [8, 9])
        self.assertEqual(record["page_markers"], [102, 102])
        self.assertEqual(record["sections"][0]["lines"], [3, 5])
        self.assertIn("oscillator", record["sections"][0]["topics"])
        self.assertNotIn("Fixture", json.dumps(record))
        self.assertNotIn("Born rule", json.dumps(record))
        chapter = classics.analyze(rb"\chapter{Free particle}", 5)
        self.assertEqual(chapter["sections"], [])
        self.assertIn("free particle", chapter["topics"])
        self.assertEqual(chapter["page_markers"], [])

    def test_content_digests_change_on_edit(self):
        with tempfile.TemporaryDirectory() as folder, closing(
                catalog.connect(Path(folder) / "corpus.sqlite")) as db:
            for key in ("b", "a"):
                with db:
                    documents.index_text(db, iter([("x.tex", "tex", b"This is a test.")]),
                        source=key, title="Fixture", url="test", revision="2", license="test",
                        arxiv=None, kind="book")
            initial = summarize(db)
            self.assertEqual(initial["documents"]["rows"], 2)
            db.execute("UPDATE passages SET content='Changed' WHERE source='a'")
            modified = summarize(db)
            self.assertEqual(initial["files"], modified["files"])
            self.assertNotEqual(initial["passages"], modified["passages"])

    def test_short_fetch_is_retried_before_publication(self):
        raw = b'{"id":"2001.00001"}\n'
        class Response(io.BytesIO):
            def getheader(self, key):
                return str(len(raw))

        with tempfile.TemporaryDirectory() as folder, patch.object(snapshot, "CACHE", Path(folder)), \
                patch.object(snapshot.urllib.request, "urlopen",
                             side_effect=[Response(raw[:7]), Response(raw)]) as fetch, \
                patch.object(snapshot.time, "sleep"):
            f = snapshot.File("arxivdb", "2020/2001.0xxxx.jsonl", len(raw),
                              hashlib.sha256(raw).hexdigest())
            self.assertEqual(f.fetch(), f)
            self.assertEqual(fetch.call_count, 2)
            self.assertEqual(f.fetch(offline=True), f)
            self.assertFalse(list(f.path.parent.glob("*.part")))


if __name__ == "__main__":
    unittest.main()
