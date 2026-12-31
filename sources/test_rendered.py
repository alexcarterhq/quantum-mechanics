import csv
import hashlib
import shutil
import tempfile
import unittest
from pathlib import Path

from literature.catalog import connect, store_batch
from literature.latexml import html_blocks
from literature.tests.test_documents import one_page
from .rendered import HEADER, add, identity, inspect_file, installed, read_manifest


PAPER = b"""<!DOCTYPE html>
<html><head><base href="/html/2401.00001v3/"><title>Test</title></head>
<body><nav>ignore this</nav>
<article class="ltx_document ltx_authors_1line">
<h1>Test</h1>
<div id="S1" class="ltx_theorem ltx_theorem_lemma">
<p id="S1.p1">Spin <math alttext="a &lt; b"><semantics>SHADOW
<annotation encoding="application/x-tex">a &lt; b</annotation></semantics></math>.</p>
</div>
<table class="ltx_equation" id="E1"><tr><td><math><semantics>REPEAT
<annotation encoding="application/x-tex">x^2</annotation></semantics></math></td><td>(1)</td></tr>
<tr><td>one more row</td></tr></table>
<script>no_network()</script>
<li id="ref" class="ltx_bibitem"><a href="https://arxiv.org/abs/0902.0012">paper</a></li>
</article><footer>ignore this too</footer></body></html>"""


class RenderedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.conn = connect(self.folder / "test.sqlite")
        self.addCleanup(self.conn.close)
        self.path = self.folder / "2401.00001.html"
        self.path.write_bytes(PAPER)
        self.ident = self.path.stem
        with self.conn:
            store_batch(self.conn, "fixture", "test", "2026-12-29", "",
                        iter([{"id": self.ident, "title": "Test", "categories": ["quant-ph"]}]))

    def test_math_references_and_fragments(self):
        data = list(html_blocks(PAPER.decode()))
        self.assertEqual(data, [
            ("block-1", "heading", "Test"),
            ("#S1.p1", "lemma", r"Spin \(a < b\)."),
            ("#E1", "equation", r"\(x^2\) (1)"),
            ("#E1~2", "equation", "one more row"),
            ("#ref", "reference", "paper [https://arxiv.org/abs/0902.0012]"),
        ])

    def test_exclude_non_articles_and_wrong_file(self):
        with self.assertRaises(ValueError):
            list(html_blocks("<article class='ltx_document'><p>incomplete"))
        with self.assertRaises(ValueError):
            identity("2401.00002", ".html", PAPER, "Test")
        with self.assertRaises(ValueError):
            identity(self.ident, ".html", PAPER.split(b"<article>")[0].split(b"</article>")[0], "Test")
        stub = b'<link rel="canonical" href="https://arxiv.org/abs/2401.00001">Abstract page for arXiv paper'
        self.assertEqual(identity(self.ident, ".html", stub, "Test"), ("", "abstract"))

    @unittest.skipUnless(shutil.which("pdftotext"), "requires Poppler")
    def test_pdf_title(self):
        self.assertEqual(identity(self.ident, ".pdf", one_page(),
                                  "Probability of the selected spin"), ("", "title"))
        self.assertEqual(identity(self.ident, ".pdf", one_page(), "A different scientific paper"),
                         ("", "unconfirmed"))

    def test_rollback_and_resume(self):
        rows = [inspect_file(self.path, self.conn)]
        self.assertEqual(rows[0]["version"], "v3")
        self.assertEqual(rows[0]["sha256"], hashlib.sha256(PAPER).hexdigest())
        self.assertTrue(add(self.conn, self.folder, self.ident, rows))
        self.assertFalse(add(self.conn, self.folder, self.ident, rows))
        self.assertEqual(self.conn.execute("SELECT paper FROM citations").fetchone()[0], "0902.0012")
        self.path.write_bytes(PAPER.replace(b"Spin", b"Ruin"))
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            add(self.conn, self.folder, self.ident, rows, force=True)
        self.assertTrue(installed(self.conn, self.ident, rows))
        self.assertEqual(self.conn.execute("SELECT count(*) FROM passages").fetchone()[0], 5)

    def test_manifest_rejects_duplicates_and_traversal(self):
        path = self.folder / "articles.tsv"
        row = inspect_file(self.path, self.conn)
        stub = dict(row, file="2401.00002.html", identity="abstract")
        for entries in [[row, row], [row, dict(row, file="../x")], [row, stub]]:
            with path.open("w") as handle:
                writer = csv.DictWriter(handle, fieldnames=HEADER, delimiter="\t")
                writer.writeheader()
                writer.writerows(entries)
            if entries[1] == stub:
                self.assertEqual(read_manifest(path), {self.ident: [row]})
                self.assertEqual(len(read_manifest(path, include_skipped=True)), 2)
            else:
                with self.assertRaises(ValueError):
                    read_manifest(path)
