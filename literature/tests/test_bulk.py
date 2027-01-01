"""Synthetic archives mimic the layout only. No official distribution is needed."""

import gzip
import hashlib
import io
import shutil
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path, PurePosixPath
from unittest.mock import patch

from literature import bulk, catalog
from literature.reading import read
from literature.report import check, report
from literature.snapshot import HERE
from literature.tests.test_documents import one_page

TEX = b"\\documentclass{article}\n\\begin{document}A local test.\\end{document}\n"


def archive_bytes(members: list[tuple[str, bytes | None]]) -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as archive:
        for name, payload in members:
            member = tarfile.TarInfo(name)
            if payload is None:
                member.type = tarfile.SYMTYPE
                member.linkname = "outside"
                archive.addfile(member)
            else:
                member.size = len(payload)
                archive.addfile(member, io.BytesIO(payload))
    return buf.getvalue()


def stamped_pdf(ident="1704.07375v2"):
    return one_page(f"arXiv:{ident} [quant-ph] 15 Apr 2017".encode(), size=7)


class TestBulk(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.path = self.root / "fixture.tar"
        self.db = catalog.connect(self.root / "test.sqlite")
        self.addCleanup(self.db.close)
        catalog.load_json(self.db, HERE / "sample.jsonl", "sample", "2026-12-27")

    def archive(self, members):
        data = archive_bytes(members)
        self.path.write_bytes(data)
        return hashlib.sha256(data).hexdigest()

    def test_selection_integrity_and_restart(self):
        bundle = archive_bytes([("./text/main.tex", TEX), ("refs.bib", b"@book{item}"),
                                ("figure.png", b"ignored"), ("supplement.html", b"ignored")])
        digest = self.archive([
            ("1704/1704.07375.gz", gzip.compress(TEX)),
            ("1912/1912.02324v2.tar.gz", gzip.compress(bundle)),
            ("1704/1704.00001.gz", gzip.compress(TEX)),
            ("quant-ph0101001.gz", gzip.compress(TEX)),
        ])
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            bulk.ingest(self.db, self.path, "0" * 64)
        self.assertEqual(report(self.db)["text"]["bulk_members"], [])
        part = bulk.ingest(self.db, self.path, digest, limit=1)
        self.assertFalse(part["scanned_to_end"])
        self.assertEqual(part["counts"], {"indexed": 1})
        resume = bulk.ingest(self.db, self.path, digest)
        self.assertTrue(resume["scanned_to_end"])
        self.assertEqual(resume["counts"], {"already_indexed": 1, "indexed": 1,
                                           "not_selected": 1, "metadata_missing": 1})
        self.assertEqual(report(self.db)["text"]["files"], 3)
        with self.db:
            catalog.store_batch(self.db, "local", "fixture", "2026-12-29", "0" * 64, iter([
                {"id": "quant-ph/0101001", "title": "Local fixture", "categories": "quant-ph"}
            ]))
        again = bulk.ingest(self.db, self.path, digest, all_indexed=True)
        self.assertEqual(again["counts"], {"already_indexed": 2, "indexed": 2})
        self.assertEqual(report(self.db)["metadata"]["indexed_with_text"], 4)
        with self.db:
            self.db.execute("DELETE FROM documents WHERE paper='1704.07375'")
        with self.assertRaisesRegex(ValueError, "stale bulk receipt"):
            check(self.db)
        repaired = bulk.ingest(self.db, self.path, digest, all_indexed=True)
        self.assertEqual(repaired["counts"], {"already_indexed": 3, "indexed": 1})
        self.assertEqual(check(self.db)["integrity"], "ok")
        self.assertEqual(bulk.identifier(PurePosixPath("quant-ph/0101001v2.gz")),
                         ("quant-ph/0101001", "v2"))

    def test_official_manifest_format(self):
        digest = self.archive([("1704/1704.07375.gz", gzip.compress(TEX))])
        manifest = self.root / "arXiv_src_manifest.xml"
        checksum = hashlib.md5(self.path.read_bytes(), usedforsecurity=False).hexdigest()
        entry = (f"<file><filename>src/{self.path.name}</filename>"
                 f"<size>{self.path.stat().st_size}</size><md5sum>{checksum}</md5sum></file>")
        for bad in (entry * 2, entry.replace(checksum, "0" * 32), entry.replace("src/", "pdf/")):
            manifest.write_text(f"<arXivSRC>{bad}</arXivSRC>", encoding="utf-8")
            with self.assertRaises(ValueError):
                bulk.ingest(self.db, self.path, manifest=manifest)
        self.assertEqual(report(self.db)["text"]["files"], 0)
        manifest.write_text(f"<arXivSRC>{entry}</arXivSRC>", encoding="utf-8")
        result = bulk.ingest(self.db, self.path, manifest=manifest)
        self.assertEqual(result["archive_sha256"], digest)
        self.assertEqual(result["counts"], {"indexed": 1})

    def test_locate_and_restrict(self):
        manifest = self.root / "arXiv_src_manifest.xml"
        entries = "".join(
            f"<file><filename>src/arXiv_src_1704_{i:03}.tar</filename>"
            f"<first_item>{first}</first_item><last_item>{last}</last_item><size>42</size></file>"
            for i, (first, last) in enumerate([("1704.00001", "1704.03000"),
                                              ("1704.07001", "1704.07500"), ("", "")], 1)
        )
        manifest.write_text(f"<arXivSRC>{entries}</arXivSRC>", encoding="utf-8")
        found = bulk.locate(self.db, "1704.07375", manifest)
        self.assertEqual(found["source_glob"], "arXiv_src_1704_*.tar")
        self.assertIsNone(found["metadata_license"])
        self.assertEqual([r["match"] for r in found["manifest_candidates"]],
                         ["numeric range", "month only"])
        self.assertEqual(bulk.locate(self.db, "1912.02324", manifest)["manifest_candidates"], [])
        self.assertFalse(bulk.locate(self.db, "1704.00001")["selected"])
        digest = self.archive([("1704.00001v2.gz", gzip.compress(TEX)),
                               ("1704.07375.gz", gzip.compress(TEX))])
        papers = ["1704.00001v2", "1912.02324"]
        refused = bulk.ingest(self.db, self.path, digest, papers=papers, metadata_license="fixture")
        self.assertEqual(refused["requested_not_seen"], ["1912.02324"])
        self.assertEqual(refused["counts"], {"outside_request": 1, "license_unmatched": 1})
        with self.db:
            catalog.store_batch(self.db, "local", "fixture", "2026-12-29", "0" * 64, iter([
                {"id": "1704.00001v2", "title": "Fixture", "categories": "math", "license": "fixture"}
            ]))
        accepted = bulk.ingest(self.db, self.path, digest, papers=papers, metadata_license="fixture")
        self.assertEqual(accepted["counts"], {"outside_request": 1, "indexed": 1})
        version = bulk.ingest(self.db, self.path, digest, papers=["1704.00001v1"])
        self.assertEqual(version["requested_not_seen"], ["1704.00001v1"])
        found = bulk.locate(self.db, "1704.00001")
        self.assertEqual(len(found["local_editions"]), 1)
        self.assertTrue(found["selected"])
        self.assertEqual(found["metadata_license"], "fixture")

    def test_unsafe_paths_links_and_failed_documents_are_atomic(self):
        attacks = ["../escape", "/absolute/path", "C:/drive", r"..\escape",
                   "subfolder/../escape", "./main.tex", "untrusted-link"]
        members = []
        for bad in attacks:
            bundle = archive_bytes([("main.tex", TEX),
                                    (bad, None if bad == "untrusted-link" else TEX)])
            members.append(("1704.07375.gz", gzip.compress(bundle)))
        members += [("../1704.07375.gz", gzip.compress(TEX)), ("1704.07375.gz", None),
                    ("1704.07375.gz", b"corrupt"), ("1901.04405.gz", gzip.compress(b"%PDF"))]
        digest = self.archive(members + [("1912.02324.gz", gzip.compress(TEX))])
        expected = {"failed": len(members), "indexed": 1}
        self.assertEqual(bulk.ingest(self.db, self.path, digest)["counts"], expected)
        self.assertEqual(report(self.db)["text"]["files"], 1)
        self.assertFalse((self.root / "escape").exists())
        self.assertEqual(bulk.ingest(self.db, self.path, digest)["counts"],
                         {"failed": len(members), "already_indexed": 1})

    def test_bounds_and_retry(self):
        data = gzip.compress(TEX + b" " * 4096)
        self.assertLess(len(data), 256)
        digest = self.archive([("1912.02324.gz", data)])
        with patch.object(bulk, "MAX_GZIP", 10):
            result = bulk.ingest(self.db, self.path, digest)
            self.assertEqual(result["counts"], {"failed": 1})
        with patch.object(bulk, "MAX_EXPANDED", 256):
            result = bulk.ingest(self.db, self.path, digest, retry_failed=True)
            self.assertIn("decompressed", result["issues_sample"][0]["detail"])
        with patch.object(bulk, "MAX_FILES", 1), self.assertRaisesRegex(ValueError, "too many"):
            list(bulk.tex_files(gzip.compress(archive_bytes([("x.tex", TEX), ("y.tex", TEX)]))))
        self.assertEqual(report(self.db)["text"]["files"], 0)
        ok = bulk.ingest(self.db, self.path, digest, retry_failed=True)
        self.assertEqual(ok["counts"], {"indexed": 1})

    def test_pdf_locator_and_preflight(self):
        self.path = self.root / "arXiv_pdf_1704_002.tar"
        digest = self.archive([("1704/1704.07375.pdf", stamped_pdf())])
        manifest = self.root / "arXiv_pdf_manifest.xml"
        checksum = hashlib.md5(self.path.read_bytes(), usedforsecurity=False).hexdigest()
        entry = (f"<file><filename>pdf/{self.path.name}</filename>"
                 "<first_item>1704.07001</first_item><last_item>1704.09000</last_item>"
                 f"<size>{self.path.stat().st_size}</size><md5sum>{checksum}</md5sum></file>")
        for bad in (entry * 2, entry.replace(checksum, "0" * 32), entry.replace("pdf/", "src/"),
                    entry.replace("</size>", "</size><size>1</size>"),
                    entry.replace("<size>", "<size>1")):
            manifest.write_text(f"<arXivPDF>{bad}</arXivPDF>")
            with self.assertRaises(ValueError):
                bulk.ingest(self.db, self.path, manifest=manifest, pdf=True)
        manifest.write_text(f"<arXivSRC>{entry}</arXivSRC>")
        with self.assertRaisesRegex(ValueError, "arXivPDF"):
            bulk.locate(self.db, "1704.07375", manifest, pdf=True)
        manifest.write_text(f"<arXivPDF>{entry}</arXivPDF>")
        with self.assertRaisesRegex(ValueError, "arXivSRC"):
            bulk.ingest(self.db, self.path, manifest=manifest)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            bulk.ingest(self.db, self.path, "0" * 64, pdf=True)
        with self.assertRaisesRegex(ValueError, "arXivPDF"):
            bulk.ingest(self.db, self.path, pdf=True)
        self.assertFalse(self.db.execute("SELECT 1 FROM bulk_members").fetchone())
        found = bulk.locate(self.db, "1704.07375v2", manifest, pdf=True)
        self.assertEqual(found["pdf_glob"], "arXiv_pdf_1704_*.tar")
        self.assertEqual(found["manifest_candidates"][0]["match"], "numeric range")
        self.assertEqual(bulk.locate(self.db, "1704.00001", manifest, pdf=True)["manifest_candidates"], [])
        result = bulk.ingest(self.db, self.path, manifest=manifest, pdf=True, papers=["1912.02324"])
        self.assertEqual(result["archive_sha256"], digest)
        self.assertEqual(result["counts"], {"outside_request": 1})

    def test_archive_limits_reject_reads_before_touching_input(self):
        with bulk._ArchiveReader(io.BytesIO(b"x"), 1) as reader:
            with self.assertRaisesRegex(ValueError, "outer tar read"):
                reader.read(bulk.MAX_TEXT_BYTES + io.DEFAULT_BUFFER_SIZE + 1)
            self.assertEqual(reader.raw.tell(), 0)
            reader.header_remaining = bulk.MAX_HEADER
            with self.assertRaisesRegex(ValueError, "header chain"):
                reader.read(bulk.MAX_HEADER + 1)
            self.assertEqual(reader.raw.tell(), 0)

    def test_oversized_pax_header_is_rejected_before_allocation(self):
        header = tarfile.TarInfo("metadata")
        header.type = tarfile.XHDTYPE
        header.size = 512 * 1024**2
        data = header.tobuf(format=tarfile.GNU_FORMAT)
        self.path.write_bytes(data)
        # tarfile can request the whole PAX record or read it in chunks.
        # The latter hits the cumulative header limit first.
        with self.assertRaisesRegex(ValueError, "outer tar read|header chain"):
            bulk.ingest(self.db, self.path, hashlib.sha256(data).hexdigest(), pdf=True)
        self.assertFalse(self.db.execute("SELECT 1 FROM bulk_members").fetchone())

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_unversioned_pdf_filename_stamp_filter_restart_and_reader(self):
        data = stamped_pdf()
        digest = self.archive([("1704/1704.07375.pdf", data),
                               ("1912/1912.02324v1.pdf", stamped_pdf("1912.02324v1"))])

        def run(*papers, limit=None):
            return bulk.ingest(self.db, self.path, digest.upper(), pdf=True, papers=list(papers), limit=limit)

        other = run("1704.07375v1", "1912.02324v2")
        self.assertEqual(other["requested_not_seen"], ["1704.07375v1", "1912.02324v2"])
        self.assertEqual(other["counts"], {"outside_request": 2})
        self.assertFalse(self.db.execute("SELECT 1 FROM bulk_members").fetchone())
        part = run("1704.07375", "1704.07375v2", "1912.02324v1", limit=1)
        self.assertFalse(part["scanned_to_end"])
        self.assertEqual(part["requested_not_seen"], ["1912.02324v1"])
        self.assertEqual(run()["counts"], {"already_indexed": 1, "indexed": 1})
        with patch.object(bulk, "read_member", side_effect=AssertionError("reread PDF")):
            resumed = run("1704.07375v1", "1704.07375v2", "1912.02324")
            self.assertEqual(resumed["counts"], {"already_indexed": 2})
            self.assertEqual(resumed["requested_not_seen"], ["1704.07375v1"])
            self.assertEqual(run("1704.07375v1")["counts"], {"outside_request": 2})
        result = read(self.db, "1704.07375v2", fmt="pdf", locator="p1")
        item = result["passages"][0]
        self.assertEqual(item["source"], "bulk-pdf:1704.07375v2:" + hashlib.sha256(data).hexdigest())
        self.assertEqual(item["path"], "1704.07375v2.pdf")
        self.assertEqual(item["version_evidence"], "dated_stamp")
        self.assertEqual(item["file_url"], "https://arxiv.org/pdf/1704.07375v2")
        self.assertEqual(read(self.db, "1704.07375v1")["status"], "version_unavailable")
        # A wrong parser flag must leave the successful receipts intact.
        self.assertEqual(bulk.ingest(self.db, self.path, digest)["counts"], {"failed": 2})
        self.assertEqual(run()["counts"], {"already_indexed": 2})
        with self.db:
            self.db.execute("DELETE FROM files WHERE source=?", (item["source"],))
        self.assertEqual(run()["counts"], {"indexed": 1, "already_indexed": 1})
        self.assertEqual(check(self.db)["integrity"], "ok")

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_pdf_legacy_members_and_selection_before_reading(self):
        with self.db:
            catalog.store_batch(self.db, "local", "fixture", "2026-12-29", "", iter([
                dict(id=f"quant-ph/010100{i}", categories="quant-ph", title="Example", license="test")
                for i in (1, 2)]))
        digest = self.archive([
            ("0101/quant-ph0101001.pdf", stamped_pdf("quant-ph/0101001v4")),
            ("0101/quant-ph/0101002v1.pdf", stamped_pdf("quant-ph/0101002v1")),
            ("1704/1704.00001.pdf", b"not selected"),
            ("1912/1912.02324.pdf", b"missing license"),
            ("1704/1704.99999.pdf", b"no metadata"),
        ])
        with patch.object(tarfile.TarFile, "getmembers", side_effect=AssertionError("read all")), \
                patch.object(bulk, "read_member", wraps=bulk.read_member) as read_member:
            result = bulk.ingest(self.db, self.path, digest, pdf=True, metadata_license="test")
        self.assertEqual(read_member.call_count, 2)
        self.assertEqual(result["counts"], {"indexed": 2, "not_selected": 1,
                                           "license_unmatched": 1, "metadata_missing": 1})
        self.assertEqual(read(self.db, "quant-ph/0101001v4")["files"][0]["path"],
                         "quant-ph0101001v4.pdf")
        self.assertEqual(bulk.locate(self.db, "quant-ph/0101002", pdf=True)["pdf_glob"],
                         "arXiv_pdf_0101_*.tar")

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_pdf_bounds_stamp_errors_and_rollback(self):
        members = [("../1704.07375.pdf", stamped_pdf()), ("1704.07375.pdf", None),
                   ("1704.07375.pdf", b"wrong signature"),
                   ("1704.07375.pdf", one_page(b"arXiv:1704.07375v2")),
                   ("1704.07375.pdf", stamped_pdf("1912.02324v2")),
                   ("1704.07375v3.pdf", stamped_pdf())]
        digest = self.archive(members)
        result = bulk.ingest(self.db, self.path, digest, pdf=True)
        self.assertEqual(result["counts"], {"failed": len(members)})
        self.assertFalse(self.db.execute("SELECT 1 FROM documents").fetchone())
        digest = self.archive([("1704.07375.pdf", stamped_pdf())])
        with patch.object(bulk, "MAX_PDF", 100):
            result = bulk.ingest(self.db, self.path, digest, pdf=True)
            self.assertIn("size limit", result["issues_sample"][0]["detail"])
        with patch.object(bulk, "read_member", side_effect=AssertionError("retried")):
            self.assertEqual(bulk.ingest(self.db, self.path, digest, pdf=True)["counts"], {"failed": 1})
        with patch.object(bulk, "index_text", side_effect=subprocess.TimeoutExpired("pdftotext", 120)):
            result = bulk.ingest(self.db, self.path, digest, pdf=True, retry_failed=True)
            self.assertEqual(result["counts"], {"failed": 1})
        self.assertFalse(self.db.execute("SELECT 1 FROM documents").fetchone())
        fixed = bulk.ingest(self.db, self.path, digest, pdf=True, retry_failed=True)
        self.assertEqual(fixed["counts"], {"indexed": 1})
