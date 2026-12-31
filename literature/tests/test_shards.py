"""Small local inventories exercise the full offline bulk directory path."""

import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from literature import bulk, bulk_shards, catalog
from literature.reading import read
from literature.report import check
from literature.tests.test_bulk import HERE, TEX, archive_bytes, stamped_pdf


class TestShards(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.db_path = self.root / "test.sqlite"
        self.db = catalog.connect(self.db_path)
        self.addCleanup(self.db.close)
        catalog.load_json(self.db, HERE / "sample.jsonl", "sample", "2026-12-27")
        self.manifest = self.root / "manifest.xml"
        self.entries = []
        self.tex = gzip.compress(TEX, mtime=0)

    def add(self, suffix, members, first="", last="", *, pdf=False):
        kind = "pdf" if pdf else "src"
        path = self.root / f"arXiv_{kind}_{suffix}.tar"
        payload = archive_bytes(members)
        path.write_bytes(payload)
        digest = hashlib.md5(payload, usedforsecurity=False).hexdigest()
        self.entries.append(f"<file><filename>{kind}/{path.name}</filename>"
                            f"<size>{len(payload)}</size><md5sum>{digest}</md5sum>"
                            f"<first_item>{first}</first_item><last_item>{last}</last_item></file>")
        self.write_manifest(pdf)
        return path

    def write_manifest(self, pdf=False):
        root = "arXivPDF" if pdf else "arXivSRC"
        self.manifest.write_text(f"<{root}>" + "".join(self.entries) + f"</{root}>")

    def ingest(self, **kwargs):
        return bulk_shards.run(self.db, self.root, self.manifest, **kwargs)

    def cli(self, *args):
        return subprocess.run([sys.executable, "-m", "literature", "--db", str(self.db_path),
                               "shards", str(self.root), "--manifest", str(self.manifest), *args],
                              text=True, capture_output=True, timeout=30)

    def test_read_only_plan_month_priorities_and_global_limit(self):
        first = self.add("1704_001", [("1704.00001.gz", self.tex)], "1704.00001", "1704.00001")
        second = self.add("1704_002", [("1704.03714.gz", self.tex), ("1704.07375.gz", self.tex)],
                          "1704.00002", "1704.09999")
        self.add("1912_001", [("1912.02324.gz", self.tex)])
        outside = self.root / "arXiv_src_1704_005.tar"
        outside.write_bytes(b"absent from the manifest")
        with patch.object(bulk, "_open_local", side_effect=AssertionError("tar was opened")):
            plan = self.ingest(plan=True)
            self.assertEqual(plan["unlisted_local_files"], 1)
            self.assertEqual([s["without_text"] for s in plan["shards"]], [2, 1, 0])
            self.assertEqual(plan["shards"][0]["filename"], second.name)
            self.assertEqual(self.ingest(plan=True, month="1704", all_indexed=True)["shards"][1]
                             ["candidate_ids"], 1)
            missing = self.ingest(plan=True, papers=["1912.02324v1", "2101.10000"])
            self.assertEqual(missing["local_candidates"], 1)
            self.assertEqual(missing["no_candidate"], ["2101.10000"])
        self.assertEqual(self.cli("--plan").returncode, 0)
        self.assertFalse(self.db.execute("SELECT 1 FROM sqlite_master WHERE name='bulk_shards'").fetchone())
        part = self.ingest(limit=1)
        self.assertFalse(part["scanned_to_end"])
        self.assertEqual(part["counts"], {"indexed": 1})
        self.assertFalse(self.db.execute("SELECT 1 FROM bulk_shards").fetchone())
        self.assertEqual(self.ingest(limit=2)["counts"], {"already_indexed": 1, "indexed": 2})
        self.assertEqual(self.ingest()["counts"], {"already_indexed": 3, "not_selected": 1})
        self.assertEqual(self.ingest(all_indexed=True)["counts"], {"already_indexed": 3, "indexed": 1})
        self.assertTrue(first.is_file())

    def test_resume_no_payload_io_stale_receipts_and_forced_verification(self):
        self.add("1704_001", [("1704.07375v1.gz", self.tex)])
        self.add("1912_001", [("1912.02324.gz", self.tex)])
        self.assertEqual(self.ingest()["counts"], {"indexed": 2})
        with patch.object(bulk, "_open_local", side_effect=AssertionError("read completed file")):
            resumed = self.ingest()
            self.assertTrue(all(shard["reused_receipt"] for shard in resumed["shards"]))
            self.assertEqual(resumed["counts"], {"already_indexed": 2})
        with patch.object(bulk, "_verify", wraps=bulk._verify) as hashed:
            self.ingest(rehash=True)
            self.assertEqual(hashed.call_count, 2)
        with self.db:
            self.db.execute("DELETE FROM documents WHERE paper='1704.07375'")
            self.db.execute("DELETE FROM bulk_members WHERE paper='1912.02324'")
        repaired = self.ingest()
        self.assertEqual(repaired["counts"], {"indexed": 2})
        self.assertEqual(check(self.db)["integrity"], "ok")
        self.assertEqual(read(self.db, "1704.07375v1")["passages"][0]["version_evidence"],
                         "bulk_member_name")

    def test_selection_grows_and_failed_receipts_require_retry(self):
        data = self.add("0101_001", [("quant-ph0101001.gz", self.tex)])
        errors = self.add("1912_001", [("1912.02324.gz", self.tex)])
        with patch.object(bulk, "MAX_GZIP", 5):
            first = self.ingest()
            self.assertEqual(first["counts"], {"metadata_missing": 1, "failed": 1})
        with self.db:
            catalog.store_batch(self.db, "local", "fixture", "2026-12-29", "", iter([
                dict(id="quant-ph/0101001", title="Example", categories="quant-ph", license="test")]))
        plan = self.ingest(plan=True, metadata_license="test")
        self.assertEqual(plan["shards"][0]["filename"], data.name)
        self.assertEqual(plan["shards"][0]["candidate_ids"], 1)
        again = self.ingest(metadata_license="test")
        self.assertEqual(again["counts"], {"indexed": 1, "failed": 1})
        self.assertEqual(again["issues_sample"][0]["archive"], errors.name)
        retried = self.ingest(metadata_license="test", retry_failed=True)
        self.assertEqual(retried["counts"], {"already_indexed": 1, "license_unmatched": 1})
        self.assertEqual(self.ingest()["counts"], {"already_indexed": 1, "indexed": 1})

    def test_skip_heavy_archive_uses_bounded_batches(self):
        self.add("1704_001", [(f"1704.{i:05}.gz", self.tex) for i in range(10000, 11025)])
        transactions = []
        self.db.set_trace_callback(lambda sql: transactions.append(sql) if sql == "COMMIT" else None)
        self.assertEqual(self.ingest()["counts"], {"metadata_missing": 1025})
        self.assertLessEqual(len(transactions), 4)
        self.assertEqual(self.db.execute("SELECT count(*) FROM bulk_members").fetchone()[0], 1025)
        self.db.set_trace_callback(None)
        self.assertTrue(self.ingest()["shards"][0]["reused_receipt"])

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_duplicate_pdf_members_across_shards_and_real_cli(self):
        pdf = stamped_pdf()
        self.add("1704_001", [("1704.07375.pdf", pdf), ("1704.07375v2.pdf", pdf)], pdf=True)
        self.add("1704_002", [("1704/1704.07375.pdf", pdf)], pdf=True)
        self.add("1912_001", [("1912.02324.pdf", stamped_pdf("1912.02324v1"))], pdf=True)
        with patch.object(bulk.arxiv_pdf, "check_stamp", wraps=bulk.arxiv_pdf.check_stamp) as checked:
            result = self.ingest(pdf=True, month="1704")
            self.assertEqual(checked.call_count, 1)
            self.assertEqual(result["counts"], {"indexed": 1, "duplicate": 2})
        self.assertEqual(self.db.execute("SELECT count(*) FROM documents").fetchone()[0], 1)
        self.assertEqual(self.db.execute("SELECT count(*) FROM bulk_members").fetchone()[0], 3)
        self.assertEqual(read(self.db, "1704.07375v2")["passages"][0]["version_evidence"], "dated_stamp")
        replay = self.cli("--pdf", "--progress", "--paper", "1704.07375v2", "--paper", "1912.02324")
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertIn("1/3", replay.stderr)
        self.assertEqual(json.loads(replay.stdout)["counts"], {"already_indexed": 3, "indexed": 1})
        wrong = self.cli("--pdf", "--paper", "1704.07375v1")
        self.assertEqual(wrong.returncode, 1)
        self.assertEqual(json.loads(wrong.stdout)["requested_not_seen"], ["1704.07375v1"])
        self.assertEqual(self.cli("--pdf", "--plan", "--paper", "1705.10000").returncode, 1)
        with self.db:
            self.db.execute("DELETE FROM files WHERE source LIKE 'bulk-pdf:1704%'")
        repaired = self.ingest(pdf=True)
        self.assertEqual(repaired["counts"], {"indexed": 1, "already_indexed": 3})

    def test_duplicate_tex_bytes_never_merge_ids_or_distinct_revisions(self):
        self.add("1704_001", [("1704.07375v2.gz", self.tex), ("1704.07375v1.gz", self.tex),
                               ("1704.03714v2.gz", self.tex), ("x/1704.07375v2.gz", self.tex)])
        self.assertEqual(self.ingest()["counts"], {"indexed": 3, "duplicate": 1})
        self.assertEqual(self.db.execute("SELECT count(*) FROM files").fetchone()[0], 3)
        self.assertEqual(self.ingest()["counts"], {"already_indexed": 4})

    def test_partial_tex_file_loss_triggers_repair(self):
        bundle = archive_bytes([("article.tex", TEX), ("refs.bib", b"@book{source}")])
        self.add("1704_001", [("1704.07375.gz", gzip.compress(bundle))])
        self.ingest()
        with self.db:
            self.db.execute("DELETE FROM files WHERE path='refs.bib'")
        self.assertEqual(self.ingest()["counts"], {"indexed": 1})
        self.assertEqual(self.db.execute("SELECT count(*) FROM files").fetchone()[0], 2)

    def test_change_during_member_read_never_certifies_new_bytes(self):
        path = self.add("1704_001", [("1704.07375.gz", self.tex)])
        read_member = bulk.read_member

        def mutate(*args):
            data = read_member(*args)
            with path.open("ab") as stream:
                stream.write(b"modified")
            return data

        with patch.object(bulk, "read_member", side_effect=mutate), self.assertRaisesRegex(OSError, "changed"):
            self.ingest()
        self.assertFalse(self.db.execute("SELECT 1 FROM documents").fetchone())

    def test_refuse_untrusted_names_duplicates_symlinks_and_replaced_file(self):
        path = self.add("1704_001", [("1704.07375.gz", self.tex)])
        original = self.manifest.read_text()
        for change in (original.replace("src/", "../"), original.replace("src/", "/"),
                       original.replace("src/", "src//"), original.replace("1704_001", "1799_001"),
                       original.replace("</arXivSRC>", self.entries[0].replace("src/", "") + "</arXivSRC>"),
                       "<!DOCTYPE arXivSRC>" + original):
            self.manifest.write_text(change)
            with self.assertRaises(ValueError):
                self.ingest()
        self.manifest.write_text(original)
        target = path.rename(path.with_suffix(".other"))
        path.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "regular"):
            self.ingest()
        path.unlink()
        target.rename(path)
        self.ingest()
        original_times = path.stat()
        data = path.read_bytes()
        path.write_bytes(data[:-1] + b"x")
        os.utime(path, ns=(original_times.st_atime_ns, original_times.st_mtime_ns))
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.ingest()

    def test_reject_oversized_chains_and_corrupt_end_markers(self):
        header = tarfile.TarInfo("metadata")
        header.type = tarfile.XHDTYPE
        chain = header.tobuf(format=tarfile.GNU_FORMAT) * (bulk.MAX_HEADER // 512 + 1)
        data = archive_bytes([("1704.07375.gz", self.tex)])
        overrun = tarfile.TarInfo("1704.07375.gz")
        overrun.size = 2**70
        for bad in (chain, overrun.tobuf(format=tarfile.GNU_FORMAT), data[:1024],
                    data[:1024] + b"x" * 512, data + b"hidden"):
            path = self.root / "invalid.tar"
            path.write_bytes(bad)
            with self.assertRaises((ValueError, tarfile.TarError)):
                bulk.ingest(self.db, path, hashlib.sha256(bad).hexdigest())
        with self.assertRaisesRegex(ValueError, "header chain"):
            list(bulk.tex_files(gzip.compress(chain)))
