"""Resolve arXiv references with explicit evidence for versioned manuscripts."""
import tempfile
import unittest
from pathlib import Path

from literature.catalog import connect, store_batch
from literature.documents import index_text
from literature.reading import read, reference
from sources import collections


class ReaderTests(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.con = connect(Path(d.name) / "test.sqlite")
        self.addCleanup(self.con.close)
        self.row = next(r for r in collections.read_manifest() if r["version"])
        self.id = self.row["id"]
        with self.con:
            store_batch(self.con, "fixture", "demo", "2026-12-29", "", iter([
                dict(id=self.id + "v8", title="Demonstration", categories=["quant-ph"],
                     abstract="A mathematical example."),
                dict(id="quant-ph/0703160", title="Another example", categories=["quant-ph"]),
            ]))
            index_text(self.con, iter([("main.tex", "tex", b"One.\n\nTwo.\n\nThree.")]),
                       source="draft", title="Example", kind="paper", url="https://example.com",
                       revision="v8", license="test", arxiv=self.id)

    def test_bare_and_online_references(self):
        self.assertEqual(reference("arXiv:quant-ph/0703160v2"), ("quant-ph/0703160", "v2", ""))
        self.assertEqual(reference("https://arxiv.org/pdf/quant-ph/0703160v3.pdf#page=4"),
                         ("quant-ph/0703160", "v3", "p4"))
        self.assertEqual(reference("https://arxiv.org/html/2501.00001#A1.EGx1"),
                         ("2501.00001", "", "#A1.EGx1"))
        for bad in ("https://arxiv.org.invalid/abs/2501.00001", "file:///etc/hosts",
                    "https://arxiv.org/unrelated", "https://arxiv.org/abs/../2501.00001"):
            with self.assertRaises(ValueError):
                reference(bad)

    def test_metadata_and_passages(self):
        r = read(self.con, "quant-ph/0703160")
        self.assertEqual((r["status"], r["passages"]), ("metadata_only", []))
        self.assertEqual(read(self.con, self.id, fmt="pdf")["status"], "no_matching_file")
        self.assertEqual(read(self.con, self.id, locator="L21-L24")["status"], "no_matching_passage")
        r = read(self.con, self.id, path="main.tex", limit=1)
        self.assertEqual((r["next_offset"], r["passages"][0]["content"]), (1, "One."))
        r = read(self.con, self.id, offset=r["next_offset"], limit=2)
        self.assertEqual([p["content"] for p in r["passages"]], ["Two.", "Three."])
        self.assertIsNone(r["next_offset"])
        self.assertEqual(read(self.con, self.id, contains="tWo")["passages"][0]["locator"], "L3-L3")
        with self.assertRaises(ValueError):
            read(self.con, self.id, limit=0)

    def test_version_requires_positive_evidence(self):
        r = read(self.con, self.id + "v8")
        self.assertEqual(r["metadata_version"], "v8")
        self.assertEqual((r["status"], r["passages"]), ("version_unavailable", []))
        # A small DB fixture with the actual public inventory row but synthetic text.
        k = collections.KEY + self.id
        with self.con:
            self.con.execute("INSERT INTO documents VALUES(?,?,?,?,?,?,?,?)",
                             (k, "PDF", "paper", "https://example.com/file", "test", "demo",
                              self.id, "123"))
            self.con.execute("INSERT INTO files VALUES (?,?,?,?)",
                             (k, self.row["file"], "pdf", self.row["sha256"]))
            for loc in ("p2", "p10"):
                self.con.execute("INSERT INTO passages VALUES(?,?,?,?,?)",
                                 (k, self.row["file"], loc, "text", loc))
        link = "https://arxiv.org/pdf/" + self.id + self.row["version"]
        self.assertEqual([p["content"] for p in read(self.con, link)["passages"]], ["p2", "p10"])
        result = read(self.con, link + "#page=2")
        self.assertEqual(result["passages"][0]["url"], link + "#page=2")
        with self.assertRaises(ValueError):
            read(self.con, link + "#page=2", locator="p10")
        with self.assertRaises(ValueError):
            read(self.con, link, fmt="html")
        with self.con:
            self.con.execute("UPDATE files SET sha256='invalid' WHERE source=?", (k,))
        self.assertEqual(read(self.con, link)["status"], "version_unavailable")


if __name__ == "__main__":
    unittest.main()
