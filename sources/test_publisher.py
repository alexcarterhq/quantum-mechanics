"""Offline tests for Quantum's reviewed publisher archives."""
import csv
import gzip
import hashlib
import io
import tarfile
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import catalog
from . import publisher as p


def bundle(*entries):
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w") as tar:
        for name, data in entries:
            member = tarfile.TarInfo(name)
            if data is None:
                member.type, member.linkname = tarfile.SYMTYPE, "paper.tex"
                tar.addfile(member)
            else:
                member.size = len(data)
                tar.addfile(member, io.BytesIO(data))
    return gzip.compress(buffer.getvalue(), mtime=0)


def pinned(name, data):
    return dict(file=name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


class PublisherTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.paper = dict(id="1604.07422", categories="quant-ph",
                          title="Projective measurement with spin",
                          authors=["Alice Researcher"])
        self.tex = (b"\\documentclass{article}\n\\title{Projective measurement with spin}\n"
                    b"\\author{Alice Researcher}\n\\begin{document}\n"
                    b"\\input{missing}\n\\end{document}\n")
        self.data = bundle(("paper.tex", self.tex), ("figure.pdf", b"ignored"),
                           ("refs.bbl", b"\\bibitem{a} arXiv:1704.07375"))
        self.name = "1604.07422v1.tar.gz"
        self.row = dict(id=self.paper["id"], version="v1", files=2,
                        edition=p.rendered.edition([pinned("paper.tex", self.tex),
                                                   pinned("refs.bbl", b"\\bibitem{a} arXiv:1704.07375")]),
                        **pinned(self.name, self.data))

    def test_manifest(self):
        path = self.root / "rows.tsv"

        def read(*rows):
            with path.open("w", encoding="utf-8", newline="") as handle:
                writer = csv.DictWriter(handle, delimiter="\t", fieldnames=p.HEADER)
                writer.writeheader()
                writer.writerows(rows)
            return p.read_manifest(path)

        self.assertEqual(read(self.row), [self.row])
        for change in [dict(file="../paper.tex"), dict(file="1604.07422v2.tex"),
                       dict(id="1604.07423"), dict(bytes=p.MAX_BYTES + 1),
                       dict(files=0), dict(edition="x" * 64), dict(sha256="0")]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                read(dict(self.row, **change))
        with self.assertRaises(ValueError):
            read(self.row, self.row)

    def test_plain_and_archive_sources(self):
        files = p.unpack("1604.07422v1.tex", self.tex)
        self.assertEqual(p.identity(files, self.paper), "1604.07422v1.tex")
        with self.assertRaises(ValueError):
            p.identity(files, dict(self.paper, authors=["Another Author"]))
        with self.assertRaises(ValueError):
            p.identity(files, dict(self.paper, title="Another manuscript about spin"))
        with self.assertRaises(ValueError):
            p.unpack("1604.07422v1.tex", b"%PDF-1.4")
        txt = bundle(("main.txt", self.tex))
        self.assertEqual(p.unpack("2202.11338v4.tar.gz", txt), [("main.txt", "tex", self.tex)])
        with self.assertRaises(ValueError):
            p.unpack(self.name, txt)
        for extra in [("../figure.pdf", b"ignored"), ("paper.tex", self.tex), ("link", None),
                      ("notes.tex", b"\0"), ("/abs.tex", self.tex), ("a\\b.tex", self.tex)]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                p.unpack(self.name, bundle(("paper.tex", self.tex), extra))
        with patch.object(p, "MAX_EXPANDED", 4096), self.assertRaisesRegex(ValueError, "decompressed"):
            p.unpack(self.name, self.data)
        with patch.object(p, "MAX_MEMBERS", 1), self.assertRaisesRegex(ValueError, "members"):
            p.unpack(self.name, self.data)

    def test_checked_download_and_cache(self):
        target = self.root / self.name
        with self.assertRaises(FileNotFoundError):
            p.acquire(self.root, self.row)
        with patch.object(p.pinned_pdf, "_download") as fetch:
            fetch.return_value = b"X" * len(self.data)
            with self.assertRaisesRegex(ValueError, "digest"):
                p.acquire(self.root, self.row, True)
            self.assertFalse(target.exists())
            fetch.return_value = self.data
            self.assertEqual(p.acquire(self.root, self.row, True), self.data)
            fetch.assert_called_with(p.REPO, p.REVISION, p.FOLDER + "/" + self.name, len(self.data))
            self.assertEqual(p.acquire(self.root, self.row, True), self.data)
            self.assertEqual(fetch.call_count, 2)
            target.unlink()
            target.symlink_to(self.root / "missing")
            with self.assertRaisesRegex(ValueError, "unsafe"):
                p.acquire(self.root, self.row, True)

    def test_replay_and_rollback(self):
        db = self.root / "example.sqlite"
        license_file = self.root / "license.txt"
        (self.root / self.name).write_bytes(self.data)
        with patch.object(p, "LICENSE", pinned("license.txt", b"fixture")):
            with closing(catalog.connect(db)) as con:
                with con:
                    catalog.store_batch(con, "example", "fixture", "2026-12-29", "", iter([self.paper]))
                license_file.write_bytes(b"invalid")
                with self.assertRaisesRegex(ValueError, "digest"):
                    p.add(con, self.root, self.row)
                license_file.write_bytes(b"fixture")
                self.assertTrue(p.add(con, self.root, self.row))
                self.assertFalse(p.add(con, self.root, self.row))
                self.assertEqual(con.execute("SELECT paper FROM citations").fetchone()[0], "1704.07375")
                with self.assertRaisesRegex(ValueError, "edition mismatch"):
                    p.add(con, self.root, dict(self.row, edition="0" * 64))
                with patch.object(p, "installed", return_value=False):
                    with self.assertRaisesRegex(ValueError, "incomplete publisher"):
                        p.add(con, self.root, self.row, force=True)
                self.assertTrue(p.installed(con, self.row))
            with closing(catalog.readonly(db)) as con:
                self.assertFalse(p.add(con, self.root, self.row, check=True))
                self.assertEqual(con.total_changes, 0)
