import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from literature.catalog import connect, store_batch

from .verify import (HERE, check_editions, crosscheck, load_sample, markdown, observations,
                     safe_cell, source_link, title_key)
from literature.catalog import normalize_id


class LiveRecordTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.con = connect(self.base / "test.sqlite")
        self.addCleanup(self.con.close)
        self.a = {"id": "quant-ph/0103153v1", "title": "Schrödinger and the Atom",
                  "published": "2001-03-10T10:00:00Z", "authors": ["Test Author"]}
        self.sample = {"papers": [self.a], "observed": "2026-12-29", "via": "test"}

    def insert(self, **kw):
        paper = dict(self.a, categories=["quant-ph"])
        paper.update(kw)
        with self.con:
            store_batch(self.con, "test", "fixture", "2026-12-29", "", iter([paper]))

    def test_record_identity_and_title_normalization(self):
        self.assertEqual(crosscheck(self.con, self.sample)[0]["status"], "missing")
        self.insert(id="quant-ph/0103153v2", title=" SCHRO\u0308DINGER and\nthe atom ")
        rows = crosscheck(self.con, self.sample)
        self.assertEqual(rows[0]["status"], "match")
        self.assertEqual(rows[0]["api_version"], "v1")
        self.assertEqual(rows[0]["mirror_version"], "v2")
        self.assertIn("**1 matched**", markdown(self.con, self.sample, rows))

    def test_changed_title_reported(self):
        self.insert(title="Schrödinger and the Atoms")
        self.assertEqual(crosscheck(self.con, self.sample)[0]["status"], "title differs")
        self.assertEqual(safe_cell("a|b"), "a\\|b")

    def test_tex_diaeresis(self):
        for spelling in [r'Schr\"odinger', r'Schr\"{O}dinger']:
            self.assertEqual(title_key(spelling), title_key("Schrödinger"))
        self.assertNotEqual(title_key("Schrodinger"), title_key("Schrödinger"))

    def test_deleted_record_is_not_coverage(self):
        self.insert(deleted=True)
        self.assertEqual(crosscheck(self.con, self.sample)[0]["status"], "deleted")

    def test_edition_integrity(self):
        self.insert()
        entry = dict(source="example", revision="rev", sha256="digest",
                     title=self.a["title"], arxiv="quant-ph/0103153")
        self.assertEqual(check_editions(self.con, [entry])[0]["reason"], "source missing")
        self.con.execute("INSERT INTO documents VALUES(?,?,?,?,?,?,?,?)",
                         ("example", entry["title"], "paper", "fixture", "rev", "test",
                          entry["arxiv"], "digest"))
        self.assertEqual(check_editions(self.con, [entry]), [])
        for field in ("title", "sha256", "revision", "arxiv"):
            self.assertTrue(check_editions(self.con, [dict(entry, **{field: "wrong"})]))

    def test_manuscript_identifiers(self):
        sample = load_sample()
        ids = {normalize_id(p["id"])[0]: p["title"] for p in sample["papers"]}
        seen = set()
        for src in json.loads((HERE / "reading.json").read_text(encoding="utf-8")):
            self.assertNotIn(src["source"], seen)
            seen.add(src["source"])
            self.assertRegex(src["revision"], r"^[0-9a-f]{40}$")
            self.assertRegex(src["sha256"], r"^[0-9a-f]{64}$")
            if src["kind"] == "paper":
                ident, version = normalize_id(src["arxiv"])
                self.assertFalse(version)
                self.assertIn(ident, ids)
                self.assertEqual(title_key(src["title"]), title_key(ids[ident]))

    def test_one_version_per_work(self):
        sample = self.base / "invalid.json"
        self.sample["papers"].append(dict(self.a, id="quant-ph/0103153v2"))
        sample.write_text(json.dumps(self.sample), encoding="utf-8")
        with self.assertRaises(ValueError):
            load_sample(sample)

    def test_separate_observations(self):
        path = self.base / "sample.json"
        follow = dict(self.a, id="2601.00123v3", title="A second paper")
        batch = dict(observed="2026-12-31", selection="Coulomb", papers=[follow])
        path.write_text(json.dumps(dict(self.sample, additional_observations=[batch])))
        sample = load_sample(path)
        self.insert(id="quant-ph/0103153v2")
        rows = crosscheck(self.con, sample)
        self.assertEqual([r["observed"] for r in rows], ["2026-12-29", "2026-12-31"])
        self.assertEqual(observations(rows), [
            dict(observed="2026-12-29", selection="Initial sample", checked=1, matched=1,
                 with_text=0, known_versions=1, version_differences=1),
            dict(observed="2026-12-31", selection="Coulomb", checked=1, matched=0,
                 with_text=0, known_versions=0, version_differences=0)])
        page = markdown(self.con, sample, rows)
        self.assertIn("| 2026-12-31 | Coulomb | 1 | 0 | 0 | 0 | 0 |", page)
        self.assertIn("| 2026-12-29 | [quant-ph/0103153v1]", page)
        self.assertIn("| 2026-12-31 | [2601.00123v3]", page)

    def test_repeat_across_observations_or_invalid_dates_rejected(self):
        path = self.base / "sample.json"
        for stamp, item in [
                ("2026-12-31", dict(self.a, id="quant-ph/0103153v2")),
                ("2026-02-29", dict(self.a, id="2601.00123v1")),
                ("1999-12-31", dict(self.a, id="2601.00123v1"))]:
            extra = dict(observed=stamp, selection="Other", papers=[item])
            path.write_text(json.dumps(dict(self.sample, additional_observations=[extra])))
            with self.assertRaises(ValueError):
                load_sample(path)

    def test_missing_citation_check_is_separate(self):
        path = self.base / "sample.json"
        lookup = dict(observed="2026-12-31", requested="hep-ex/0103153", status="error",
                      message="Paper not found", proposed_id="quant-ph/0103153")
        path.write_text(json.dumps(dict(self.sample, missing_citation_checks=[lookup])))
        sample = load_sample(path)
        rows = crosscheck(self.con, sample)
        self.assertEqual(len(rows), 1)
        self.assertIn("| 2026-12-31 | `hep-ex/0103153` |", markdown(self.con, sample, rows))
        for change in [dict(status="success"), dict(proposed_id="hep-ph/0103153"),
                       dict(requested="quant-ph/0103153"), dict(message="Timeout")]:
            path.write_text(json.dumps(dict(self.sample,
                                           missing_citation_checks=[dict(lookup, **change)])))
            with self.assertRaises(ValueError):
                load_sample(path)

    def test_edition_links(self):
        for source, target in [("publisher/1902.02110", "publisher-source-archives"),
                               ("lab/1506.01649", "laboratory-and-control-papers"),
                               ("archive/2109.08033", "additional-archived-manuscripts"),
                               ("journal/srep43768", "published-journal-editions"),
                               ("july/2307.16327", "july-2023-manuscript-sources"),
                               ("rubio", "source-rubio")]:
            self.assertIn(f"(#{target})", source_link(source))

    def test_published_observations_and_proposal_provenance(self):
        sample = load_sample()
        previous = [p for p in sample["papers"] if p["observed"] == "2026-12-29"]
        self.assertEqual(len(previous), 41)
        ids = {p["id"] for p in sample["papers"] if p["observed"] == "2026-12-31"}
        self.assertTrue({"quant-ph/0010078v1", "quant-ph/0310019v1", "1902.00967v2"} <= ids)
        corrections = json.loads((HERE.parent / "literature/corrections.json").read_text(
            encoding="utf-8"))
        evidence = {(r["verbatim"].split(":", 1)[-1].strip(), r["proposed_id"])
                    for r in corrections}
        for lookup in sample["missing_citation_checks"]:
            self.assertIn((lookup["requested"], lookup["proposed_id"]), evidence)
