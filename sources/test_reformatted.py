import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from literature.catalog import connect, store_batch
from .reformatted import abstract_match, add, id_from_dir, inspect, installed, normalize, read_manifest


class TeXTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.con = connect(self.root / "test.sqlite")
        self.addCleanup(self.con.close)
        self.directory = self.root / "quant-ph-0208072v2"
        self.directory.mkdir()
        self.paper = self.directory / "first.tex"
        self.paper.write_bytes(b'\\title{Schr\\"odinger on $\\psi$}\n\nFirst paragraph\xd5\n')
        with self.con:
            store_batch(self.con, "fixture", "test", "2026-12-29", "", iter([{
                "id": "quant-ph/0208072", "title": "Schrödinger on ψ", "categories": ["quant-ph"]
            }]))

    def test_versions_and_legacy_ids(self):
        self.assertEqual(id_from_dir("quant-ph-0208072v2"), "quant-ph/0208072")
        self.assertEqual(id_from_dir("0208072"), "quant-ph/0208072")
        self.assertEqual(id_from_dir("1305.1280v2"), "1305.1280")
        self.assertIsNone(id_from_dir("0000000"))
        self.assertIsNone(id_from_dir("../1305.1280"))

    def test_title_normalization(self):
        self.assertEqual(normalize("Schrödinger's ψ"), normalize(r'Schr\"odinger\textnormal{’s} $\psi$'))
        self.assertEqual(normalize(r"A\\[2pt]title"), "atitle")
        self.assertNotEqual(normalize("Absent-title"), normalize("% Absent-title\nOther"))

    def test_resume_and_hash_of_original_bytes(self):
        entry = inspect(self.directory, self.con)
        self.assertEqual(entry["match"], "first.tex")
        self.assertEqual(entry["encodings"], {"first.tex": "mac_roman"})
        self.assertTrue(add(self.con, self.root, entry))
        self.assertFalse(add(self.con, self.root, entry))
        stored = self.con.execute("SELECT sha256 FROM files").fetchone()[0]
        self.assertEqual(stored, hashlib.sha256(self.paper.read_bytes()).hexdigest())
        self.paper.write_bytes(b"A changed manuscript")
        with self.assertRaises(ValueError):
            add(self.con, self.root, entry, True)
        self.assertTrue(installed(self.con, entry))

    def test_conservative_abstract_evidence(self):
        abstract = ("Instantaneous velocity and the state of a particle in three dimensions "
                    "can be studied through the spectral measure of its Hamiltonian. ") * 3
        opening = normalize(abstract)
        self.assertTrue(abstract_match(abstract, opening))
        self.assertFalse(abstract_match(abstract[:100], opening))
        self.assertFalse(abstract_match(abstract, "z" * 9000 + opening))
        self.assertFalse(abstract_match("AAAA" * 200, "a" * 800))

    def test_exclude_failed_matches_and_reject_duplicates(self):
        entry = inspect(self.directory, self.con)
        self.paper.write_bytes(b"An unrelated manuscript")
        failed = inspect(self.directory, self.con)
        self.assertEqual(failed["match"], "")
        with self.assertRaises(ValueError):
            add(self.con, self.root, failed)
        manifest = self.root / "manifest.jsonl"
        manifest.write_text(json.dumps(entry) + "\n" + json.dumps(entry))
        with self.assertRaises(ValueError):
            read_manifest(manifest)
