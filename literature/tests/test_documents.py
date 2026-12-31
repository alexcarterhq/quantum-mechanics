"""No network, licensed books or external test PDFs are needed."""

import hashlib
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from literature import catalog, documents
from literature.report import article_reference, claim_links, claims, lean_checks, links, report, search
from literature.snapshot import HERE


def one_page(text: bytes = b"Probability of the selected spin", size: int = 12) -> bytes:
    """A PDF containing one short line of original text and a valid cross-reference table."""
    drawing = b"BT /F1 %d Tf 40 100 Td (%s) Tj ET\n" % (size, text)
    parts = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
        b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 400 200] "
        b"/Resources << /Font << /F1 4 0 R >> >> /Contents 5 0 R >>",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
        b"<< /Length %d >>\nstream\n" % len(drawing) + drawing + b"endstream",
    ]
    pdf = b"%PDF-1.4\n"
    offsets = []
    for i, obj in enumerate(parts, 1):
        offsets.append(len(pdf))
        pdf += b"%d 0 obj\n" % i + obj + b"\nendobj\n"
    start = len(pdf)
    pdf += b"xref\n0 6\n0000000000 65535 f \n"
    pdf += b"".join(b"%010d 00000 n \n" % n for n in offsets)
    return pdf + b"trailer\n<< /Size 6 /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n" % start


class TestDocuments(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.db = catalog.connect(self.root / "test.sqlite")
        self.addCleanup(self.db.close)
        self.kw = dict(source="demo", title="Spin notes", revision="fixture",
                       kind="notes", url="https://example.invalid/", license="local")
        self.docs = self.root / "texts"
        self.docs.mkdir()

    def test_tex_safe_citations_and_atomic_failure(self):
        tex = self.docs / "lecture.tex"
        tex.write_text(
            "\\section{Prelude}\n% arXiv:9999.00099\n\n"
            "\\begin{lemma}\nA phase leaves probability invariant. arXiv:1704.00001v1.\n"
            "\\end{lemma}\n\\input{never-opened.tex}\n", encoding="utf-8")
        (self.docs / "refs.bib").write_bytes(
            b"% Encoding: windows-1252\n@book{key,\ntitle={Q \x97 A},\neprint = {quant-ph/9801001}\n}")
        (self.docs / "lecture.pdf").write_text("ignore PDF beside TeX", encoding="utf-8")
        extracted = documents.parse(self.db, self.docs, **self.kw)
        self.assertEqual(extracted["files"], 2)
        self.assertEqual(extracted["citation_mentions"], 2)
        hit = search(self.db, "phase", "passages", 10, False, "demo")[0]
        self.assertEqual((hit["locator"], hit["kind"]), ("L4-L7", "lemma"))
        self.assertEqual(documents.parse(self.db, self.docs, fmt="tex", **self.kw), extracted)
        tex.write_bytes(b"\x80")
        with self.assertRaises(UnicodeDecodeError):
            documents.parse(self.db, self.docs, **self.kw)
        self.assertEqual(report(self.db)["text"]["unique_arxiv_citations"], 2)
        self.assertEqual(report(self.db)["text"]["documents"][0]["sha256"], extracted["sha256"])

    def test_only_explicit_legacy_tex_encodings(self):
        source = b"\\usepackage[latin1]{inputenc}\nSchr\xf6dinger on the line."
        self.assertIn("Schrödinger", documents.decode(source, "tex", "test.tex")[1])
        with self.assertRaises(UnicodeDecodeError):
            documents.decode(b"%" + source, "tex", "test.tex")

    def test_expected_document_hash_before_commit(self):
        source = self.docs / "chapter.tex"
        source.write_text("Original text. arXiv:1704.07375", encoding="utf-8")
        old = documents.parse(self.db, source, **self.kw)
        opts = dict(self.kw, expected_sha256=old["sha256"])
        self.assertEqual(documents.parse(self.db, source, **opts), old)
        source.write_text("A changed edition.", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "document SHA-256 mismatch"):
            documents.parse(self.db, source, **opts)
        stats = report(self.db)["text"]
        self.assertEqual(stats["documents"][0]["sha256"], old["sha256"])
        self.assertEqual(stats["unique_arxiv_citations"], 1)
        self.assertTrue(search(self.db, "Original", "passages", 1, False, "demo"))

    def test_paper_and_citations_count_once(self):
        catalog.load_json(self.db, HERE / "sample.jsonl", "sample", "2026-12-27")
        paper = self.docs / "text.md"
        paper.write_text(
            "# Introduction\n\nSee https://arxiv.org/abs/1704.00001 and arXiv:1704.00001.\n"
            "\nThe article is arXiv:1912.02324.", encoding="utf-8")
        self.kw.update(kind="paper", arxiv="1912.02324")
        documents.parse(self.db, paper, **self.kw)
        stats = report(self.db)
        self.assertEqual(stats["metadata"]["additional_linked"], 1)
        self.assertEqual(stats["metadata"]["selected"], 5)
        self.assertEqual(stats["metadata"]["indexed_with_text"], 1)
        self.assertEqual(stats["text"]["unique_arxiv_citations"], 1)
        self.assertEqual(stats["text"]["unresolved_arxiv_citations"], 0)
        self.assertEqual(catalog.get_article(self.db, "1704.00001")["cited_by"][0]["source"], "demo")
        self.assertEqual(catalog.get_article(self.db, "1912.02324")["sources"][0]["source"], "demo")
        self.assertTrue(search(self.db, "Rotational", "titles", 1, True, None))
        paper.write_text("A replacement without references.", encoding="utf-8")
        documents.parse(self.db, paper, **self.kw)
        self.assertEqual(report(self.db)["metadata"]["selected"], 4)

    def test_legacy_citation_aliases(self):
        paper = self.docs / "test.txt"
        raw = ("arXiv:math.AG/0206203v1, arXiv:math/0206203 and arXiv:math.dg/0412256. "
               "arXiv:math.AT/0206203 and arXiv:math.AG/9908039. "
               "arXiv:quant--ph/0006043, arXiv:1810.0993 and arXiv:math.QA/9803063.")
        paper.write_text(raw, encoding="utf-8")
        self.kw.update(kind="paper", arxiv="math/9803063")
        original = documents.parse(self.db, paper, **self.kw)
        self.assertEqual(original["citation_mentions"], 8)
        self.assertEqual(documents.normalize_citations(self.db)["resolved_ids"], 0)
        with self.db:
            entries = [
                ("math/0206203", "math.AG"), ("math/0412256", "math.CA math.DG"),
                ("math/9908039", "math.AG"), ("math/9803063", "math.QA"),
                ("quant-ph/0006043", "quant-ph"), ("1810.00993", "quant-ph")
            ]
            catalog.store_batch(self.db, "test", "fixture", "2026-12-29", "0" * 64, iter(
                {"id": ident, "title": "Fixture", "categories": cats, "deleted": ident == "math/9908039"}
                for ident, cats in entries))
        result = documents.normalize_citations(self.db)
        self.assertEqual(result["resolved_ids"], 3)
        self.assertEqual(result["coalesced_or_self"], 2)
        self.assertEqual(documents.normalize_citations(self.db)["resolved_ids"], 0)
        self.assertEqual(self.db.execute("SELECT content FROM passages").fetchone()[0], raw)
        expected = {"math/0206203", "math/0412256", "math.AT/0206203", "math.AG/9908039",
                    "quant--ph/0006043", "1810.0993"}
        self.assertEqual({r[0] for r in self.db.execute("SELECT paper FROM citations")}, expected)
        direct = documents.parse(self.db, paper, **self.kw)
        self.assertEqual(direct["sha256"], original["sha256"])
        self.assertEqual({r[0] for r in self.db.execute("SELECT paper FROM citations")}, expected)

    def test_edition_and_claim_integrity(self):
        text = self.docs / "chapter.txt"
        text.write_text("A locally supplied test page.", encoding="utf-8")
        self.kw.update(kind="book", source="hall")
        documents.parse(self.db, text, **self.kw)
        self.assertEqual(report(self.db)["text"]["canonical_editions"]["hall"], "different_edition")
        claim = json.loads((HERE / "claims.json").read_text(encoding="utf-8"))[0]
        self.kw.update(source=claim["source"], revision=claim["revision"])
        documents.parse(self.db, text, **self.kw)
        self.assertEqual(claim_links(self.db)[claim["id"]], "file_mismatch")
        self.assertIn("#print axioms QM.Spin.prob_repeat", lean_checks())
        self.assertIn("import QM.Coulomb.Hydrogen", lean_checks())
        self.assertIn("#check QM.Coulomb.bound_subspace", lean_checks())
        rendered = links()
        self.assertEqual(rendered, (HERE / "Claims.md").read_text(encoding="utf-8"))
        self.assertEqual(rendered.count("https://github.com/"), len(claims()))
        self.assertIn("/chapters/ch-04-time-evolution.md#L574-L592", rendered)
        self.assertIn("/2026-QuantumOntologySI/QuantumOntologySI2.tex#L397-L401", rendered)
        self.assertIn("2401.07302v1#page=76", rendered)
        self.assertIn("2405.10899v1#A1.EGx2", rendered)
        self.assertIn("Archived HTML locator `#S4.p5.16`", rendered)
        self.assertNotIn("2406.07305v1.html#S4.p5.16", rendered)
        self.assertIn("/0712.0149/0712.0149.tex#L539-L541", rendered)
        self.assertIn("/papers/2109.00548/main.typ#L683-L791", rendered)

    def test_reformatted_edition_and_article_identity(self):
        claim = next(c for c in claims() if c["id"] == "measurement.trace_probability")
        path = self.docs / claim["path"]
        path.write_text("Fixture with a line locator.", encoding="utf-8")
        claim["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        claim["lines"] = [1, 1]
        self.kw.update(kind="paper", source=claim["source"], revision=claim["revision"],
                       arxiv=claim["paper"], fmt="tex")
        result = documents.parse(self.db, path, **self.kw)
        with patch("literature.report.claims", return_value=[claim]):
            self.assertEqual(claim_links(self.db)[claim["id"]], "edition_mismatch")
            claim["edition_sha256"] = result["sha256"]
            self.assertEqual(claim_links(self.db)[claim["id"]], "located")
            claim["paper"] = "0804.4849"
            self.assertEqual(claim_links(self.db)[claim["id"]], "edition_mismatch")
            with self.assertRaisesRegex(ValueError, "manuscript digest or identifier mismatch"):
                links()

    def test_equation_group_locator(self):
        claim = next(c for c in claims() if c["id"] == "bell.chsh_bounds")
        anchor = claim["locators"][0]
        for occurrence in ("2", "12"):
            url = article_reference({**claim, "locators": [anchor + "~" + occurrence]})
            self.assertIn(f"{anchor}, passage {occurrence}", url)
            self.assertIn(f"{anchor})", url)
            self.assertNotIn("~", url)
        for suffix in ("~", "~1", "~01", "~0", "~2~3", "~2#injected"):
            with self.assertRaisesRegex(ValueError, "invalid passage locator"):
                article_reference({**claim, "locators": [anchor + suffix]})

    def test_article_passages(self):
        claim = next(c for c in claims() if c["id"] == "bell.chsh_bounds")
        path = self.docs / claim["path"]
        path.write_text('<article class="ltx_document"><p id="A1.EGx1">First.</p>'
                        '<p id="A1.EGx2">Second.</p></article>', encoding="utf-8")
        claim["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        self.kw.update(kind="paper", source=claim["source"], revision=claim["revision"],
                       arxiv=path.stem, fmt="html")
        documents.parse(self.db, path, **self.kw)
        with patch("literature.report.claims", return_value=[claim]):
            self.assertEqual(claim_links(self.db)[claim["id"]], "located")
            claim["locators"][1] = "#other"
            self.assertEqual(claim_links(self.db)[claim["id"]], "locator_missing")
            claim["locators"][1] = "p3"
            with self.assertRaises(ValueError):
                article_reference(claim)

    @unittest.skipUnless(shutil.which("pdftotext"), "Poppler is not installed")
    def test_pdf_page_and_corrupt_file(self):
        path = self.docs / "source.pdf"
        path.write_bytes(one_page())
        documents.parse(self.db, path, **self.kw)
        matches = search(self.db, "spin", "passages", 1, False, None)
        self.assertEqual(matches[0]["locator"], "p1")
        path.write_bytes(b"not a PDF")
        with self.assertRaisesRegex(ValueError, "pdftotext failed"):
            documents.parse(self.db, path, **self.kw)
        self.assertEqual(report(self.db)["text"]["passages"], 1)
