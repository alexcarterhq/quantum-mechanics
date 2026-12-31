"""Exercise a tiny, offline corpus and the full harvest state machine."""

import gzip
import hashlib
import json
import lzma
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from urllib.parse import parse_qs, urlparse

from literature import catalog, oai, snapshot
from literature.report import inventory, report, search


def page(body: str) -> bytes:
    return f"""<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">
      <responseDate>2026-12-27T21:00:00Z</responseDate>{body}</OAI-PMH>""".encode()


def record(ident: str, token: str = "", *, deleted: bool = False) -> bytes:
    flag = 'status="deleted"' if deleted else ""
    meta = "" if deleted else f"""
        <metadata><arXivRaw xmlns="http://arxiv.org/OAI/arXivRaw/">
          <id>{ident}</id><version version="v1"><date>1 Jan 1998</date></version>
          <version version="v2"><date>2 Jan 1999</date><size>15kb</size>
            <source_type>pdf</source_type></version>
          <title>  Test of  normalization </title>
          <authors>Example</authors><categories>physics.optics quant-ph</categories>
          <license>https://example.invalid/license</license><abstract>Test</abstract>
        </arXivRaw></metadata>"""
    return page(f"""<ListRecords><record><header {flag}>
        <identifier>oai:arXiv.org:{ident}</identifier><datestamp>2026-11-15</datestamp>
        </header>{meta}</record><resumptionToken>{token}</resumptionToken></ListRecords>""")


class CatalogTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.db = catalog.connect(self.base / "test.sqlite")
        self.addCleanup(self.db.close)

    def test_real_sample_repeat_and_search(self):
        path = snapshot.HERE / "sample.jsonl"
        self.assertEqual(catalog.load_json(self.db, path, "sample", "2026-12-27"), 5)
        self.assertEqual(catalog.load_json(self.db, path, "sample", "2026-12-27"), 0)
        stats = report(self.db)["metadata"]
        self.assertEqual(stats["unique_articles"], 5)
        self.assertEqual(stats["quant_ph"], 3)
        self.assertEqual(stats["other_categories_keyword"], 1)
        self.assertEqual(stats["selected_without_text"], 4)
        self.assertEqual(catalog.get_article(self.db, "1912.02324")["authors"], ["Jesús Rubio"])
        self.assertEqual(catalog.get_article(self.db, "arxiv: 1912.02324v1")["id"], "1912.02324")
        self.assertEqual(search(self.db, "Metrology", "titles", 10, True, None)[0]["id"],
                         "1912.02324")
        self.assertEqual(search(self.db, "Rotational", "titles", 10, True, None), [])
        self.assertTrue(search(self.db, "quantum", "abstracts", 10, False, None))

    def test_bad_json_rolls_back_and_preserves_receipt(self):
        path = self.base / "raw.jsonl.gz"
        row = {"id": "2012.01234", "title": "Measurement", "categories": "quant-ph"}
        path.write_bytes(gzip.compress((json.dumps(row) + "\n{bad\n").encode()))
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            catalog.load_json(self.db, path, "test", "2026-01-01", "not-a-hash")
        with self.assertRaisesRegex(ValueError, "jsonl.gz:2"):
            catalog.load_json(self.db, path, "test", "2026-01-01")
        self.assertEqual(report(self.db)["metadata"]["unique_articles"], 0)
        self.assertEqual(report(self.db)["metadata"]["batches"], [])
        path.write_bytes(gzip.compress(json.dumps(row).encode()))
        catalog.load_json(self.db, path, "test", "2026-01-01")
        row["title"] = "Older text"
        path.write_bytes(gzip.compress(json.dumps(row).encode()))
        catalog.load_json(self.db, path, "test", "2025-12-31")
        self.assertEqual(catalog.get_article(self.db, row["id"])["title"], "Measurement")

    def test_resume_json_snapshot_after_interruption(self):
        sample = (snapshot.HERE / "sample.jsonl").read_bytes()
        original = catalog.write_rows
        for suffix, compress in (("", bytes), (".gz", gzip.compress), (".xz", lzma.compress)):
            with self.subTest(suffix=suffix):
                path = self.base / ("snapshot.jsonl" + suffix)
                path.write_bytes(compress(sample))
                calls = 0

                def interrupt(*args):
                    nonlocal calls
                    count = original(*args)
                    calls += 1
                    if calls == 2:
                        raise KeyboardInterrupt
                    return count

                with self.assertRaises(KeyboardInterrupt), patch.object(catalog, "write_rows", interrupt):
                    catalog.load_json(self.db, path, "snapshot", "2026-12-27", chunk_rows=2)
                missing = report(self.db)["metadata"]["unfinished_imports"]
                self.assertEqual([(r["lines"], r["rows_kept"]) for r in missing], [(2, 2)])
                rest = catalog.load_json(self.db, path, "snapshot", "2026-12-27", chunk_rows=1)
                self.assertEqual(rest, 3)
                self.assertEqual(catalog.load_json(self.db, path, "snapshot", "2026-12-27"), 0)
                self.assertEqual(report(self.db)["metadata"]["unfinished_imports"], [])
                receipt = self.db.execute("SELECT rows_seen,rows_kept FROM batches WHERE locator=?",
                                          (path.name,)).fetchone()
                self.assertEqual(tuple(receipt), (5, 5))

    def test_identifier_inventory(self):
        self.assertEqual(inventory(self.db)["slot_examples"], [])
        with self.db:
            rows = iter({"id": ident, "title": "Test", "categories": "quant-ph",
                         "deleted": ident == "1502.00002"} for ident in (
                             "quant-ph/9903001", "1412.0001", "1412.0003",
                             "1502.00002", "1502.00003"))
            catalog.store_batch(self.db, "test", "test", "2026-12-29", "0" * 64, rows)
        counts = inventory(self.db)
        self.assertEqual(counts["legacy_by_id_year"], {1999: 1})
        self.assertEqual(counts["numeric_by_id_year"], {2014: 2, 2015: 2})
        self.assertEqual(counts["missing_numeric_months_between_endpoints"], ["2015-01"])
        self.assertEqual(counts["unused_numeric_slots"], 2)
        self.assertEqual(counts["slot_examples"], ["1412.0002", "1502.00001"])
        self.assertEqual(inventory(self.db, sample_size=1)["slot_examples"], ["1412.0002"])

    def test_historical_archive(self):
        self.assertEqual(catalog.geiger_id("1001.013"), "1001.0130")
        self.assertEqual(catalog.geiger_id("704.001"), "0704.0010")
        self.assertEqual(catalog.geiger_id("1510.0208300000002"), "1510.02083")
        self.assertEqual(catalog.geiger_id("quant-ph/0101001"), "quant-ph/0101001")
        with self.assertRaises(ValueError):
            catalog.geiger_id("0710.12345")
        with patch.object(snapshot, "CACHE", self.base):
            file = snapshot.File("geiger", "quant-ph.tsv.xz")
            file.path.parent.mkdir()
            header = "arxiv_id\tprimary_cat\tcategories\ttitle\tauthor_text\tcreated\tupdated\tdoi\tabstract"
            tsv = [header] + [
                f"{ident}\t{category}\t{category},math-ph\tExample\tX\t2009-01-02\t\t\tText"
                for ident, category in [("1001.013", "quant-ph"), ("1001.013", "math-ph"),
                                        ("1101.0090", "quant-ph")]
            ]
            data = lzma.compress("\n".join(tsv).encode())
            file.path.write_bytes(data)
            digest = hashlib.sha256(data).hexdigest()
            manifest = self.base / "test.tsv"
            manifest.write_text("\t".join(snapshot.FIELDS) +
                                f"\ngeiger\t{file.name}\t{len(data)}\t{digest}\n", encoding="utf-8")
            self.assertEqual(catalog.mirror(self.db, True, manifest), 1)
            self.assertEqual(catalog.mirror(self.db, True, manifest), 0)
            self.assertEqual(catalog.get_article(self.db, "1001.0130")["reason"], "quant-ph")
            bad = snapshot.File("geiger", file.name, len(data), "0" * 64)
            with self.assertRaisesRegex(ValueError, "integrity"):
                bad.fetch(offline=True)

    def test_oai_resume_expired_token_and_deletion(self):
        calls = []
        responses = iter([
            record("quant-ph/9801001", "a=b&%".replace("&", "&amp;")),
            page('<error code="badResumptionToken">expired</error>'),
            record("quant-ph/9801001", "new"),
            record("quant-ph/9801001", deleted=True),
        ])

        def get(url):
            calls.append(parse_qs(urlparse(url).query))
            return next(responses)

        first = oai.harvest(self.db, "sample", pages=1, getter=get)
        self.assertEqual(first["complete"], 0)
        self.assertNotIn("set", calls[0])
        self.assertNotIn("from", calls[0])
        data = catalog.get_article(self.db, "quant-ph/9801001")
        self.assertEqual((data["version"], data["update_date"]), ("v2", "2026-11-15"))
        self.assertEqual(len(data["versions"]), 2)
        self.assertEqual(data["versions"][1]["source_type"], "pdf")
        self.assertEqual(data["versions"][1]["size"], "15kb")
        self.assertEqual(data["title"], "Test of normalization")
        status = oai.harvest(self.db, "sample", getter=get)
        self.assertEqual(calls[1], {"verb": ["ListRecords"], "resumptionToken": ["a=b&%"]})
        self.assertEqual(calls[2]["from"], ["2026-11-15"])
        self.assertEqual(status["complete"], 1)
        self.assertEqual(status["pages"], 3)
        self.assertEqual(oai.harvest(self.db, "sample", getter=get), status)
        self.assertEqual(report(self.db)["metadata"]["deleted"], 1)
        self.assertEqual(report(self.db)["metadata"]["unique_articles"], 0)
        pages = list((self.base / "oai" / "sample").glob("*.xml.gz"))
        self.assertEqual(len(pages), 3)
        for stored in pages:
            self.assertEqual(hashlib.sha256(gzip.decompress(stored.read_bytes())).hexdigest(),
                             stored.name.split(".")[0])

    def test_oai_malformed_page_and_bad_token(self):
        with self.assertRaises(ValueError):
            oai.harvest(self.db, "run", getter=lambda _: b"unavailable")
        self.assertFalse(report(self.db)["metadata"]["oai"][0]["complete"])
        with self.assertRaises(ValueError):
            oai.read_page(b"<!DOCTYPE x><x/>")
        oai.harvest(self.db, "run", pages=1, getter=lambda _: record("1704.07375", "same"))
        with self.assertRaisesRegex(ValueError, "repeated"):
            oai.harvest(self.db, "run", getter=lambda _: record("1704.07375", "same"))
        self.assertEqual(report(self.db)["metadata"]["oai"][0]["pages"], 1)

    def test_empty_oai_update_and_restart(self):
        def get(url):
            self.assertEqual(parse_qs(urlparse(url).query)["from"], ["2026-12-27"])
            return page('<error code="noRecordsMatch">No updates</error>')

        state = oai.harvest(self.db, "idle", "2026-12-27", getter=get)
        self.assertTrue(state["complete"])
        self.assertEqual(oai.harvest(self.db, "idle", getter=None), state)
        self.assertEqual(report(self.db)["metadata"]["unique_articles"], 0)

    def test_oai_spacing_without_network(self):
        from urllib.error import HTTPError
        import io
        from unittest.mock import call
        throttle = HTTPError("test", 429, "slow down", {"Retry-After": "17"}, io.BytesIO())
        with patch("literature.oai.time.sleep") as wait, patch(
            "literature.oai.urllib.request.urlopen", side_effect=[throttle, io.BytesIO(b"page")]
        ):
            self.assertEqual(oai.fetch("https://example.invalid/"), b"page")
        self.assertEqual(wait.call_args_list, [call(3), call(17), call(3)])
