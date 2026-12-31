"""Static publisher XML and reStructuredText with no outside content or dependencies."""

import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import catalog, cnxml, documents


OPEN = (f'<document xmlns="{cnxml.CNXML}" xmlns:m="{cnxml.MATHML}" '
        'xmlns:md="http://cnx.rice.edu/mdml">')
FORMULA = '<m:math display="block"><m:mrow>\n<m:mi>ψ</m:mi><m:mo>&lt;</m:mo><m:mn>2</m:mn></m:mrow></m:math>'
MODULE = f"""{OPEN}
<title>A test chapter</title>
<metadata><md:title>Duplicate</md:title><md:abstract>
<para id="aim">Read a symbol <m:math><m:mi>ℏ</m:mi></m:math></para>
</md:abstract></metadata>
<content><section id="sec-1">
<title>Spectral projections</title>
<para id="prob">α &amp; β an equation {FORMULA} in prose.</para>
<equation id="energy">{FORMULA}</equation>
<exercise id="ex"><problem id="ask">
<para id="p">Find the <emphasis>projection</emphasis>.</para>
</problem><solution id="reply">
<para id="a">A projection.</para>
</solution></exercise>
<figure id="fig"><media id="image" alt="an axis">
<iframe src="https://example.invalid">Skipped contents</iframe>
</media><caption>A sketch.</caption></figure>
</section></content>
</document>"""


class BookParserTests(unittest.TestCase):
    def test_ids_and_mathml_are_preserved(self):
        rows = list(documents.blocks(MODULE, "cnxml"))
        table = {key: (kind, text) for key, kind, text in rows}
        self.assertEqual(len(rows), len(table))
        self.assertEqual(table["L2-L2"], ("heading", "A test chapter"))
        self.assertEqual(table["L7-L7"], ("heading", "[sec-1] Spectral projections"))
        self.assertEqual(table["L8-L9"][1], f"[sec-1] [prob] α & β an equation {FORMULA} in prose.")
        self.assertEqual(table["L10-L11"], ("equation", f"[sec-1] [energy] {FORMULA}"))
        self.assertEqual(table["L13-L13"], ("exercise", "[sec-1] [ex] [ask] [p] Find the projection."))
        self.assertEqual(table["L15-L15"][0], "solution")
        joined = "\n".join(t[2] for t in rows)
        self.assertIn("[aim] Read a symbol <m:math><m:mi>ℏ</m:mi></m:math>", joined)
        self.assertIn("[fig] [image] [media] an axis", joined)
        for hidden in ("Duplicate", "example.invalid", "Skipped contents"):
            self.assertNotIn(hidden, joined)

    def test_shared_lines_and_empty_math(self):
        xml = OPEN + ('<content><para id="a">Left<m:math/></para>'
                      '<para id="b"><m:math><m:mspace/></m:math>Right</para></content></document>')
        self.assertEqual(list(documents.blocks(xml, "cnxml")), [
            ("L1-L1", "text", "[a] Left<m:math/>\n[b] <m:math><m:mspace/></m:math>Right")])

    def test_reject_external_entities_and_excessive_depth(self):
        for xml in (
            '<!DOCTYPE document [<!ENTITY x SYSTEM "file:///fiction">]>' + MODULE,
            '<?xml-stylesheet href="remote.xsl"?>' + MODULE,
            OPEN + "<section>" * 80 + "</section>" * 80 + "</document>",
            OPEN + '<para id="../bad">x</para></document>',
            "<not-cnxml><para>x</para></not-cnxml>",
            OPEN + "<content/></document>", MODULE[:-4],
        ):
            with self.subTest(prefix=xml[:30]), self.assertRaises(ValueError):
                list(cnxml.cnxml_blocks(xml))
        for key in ("MAX_BYTES", "MAX_ELEMENTS"):
            with patch.object(cnxml, key, 10), self.assertRaisesRegex(ValueError, "exceeds"):
                list(cnxml.cnxml_blocks(MODULE))

    def test_static_rst_keeps_equations_and_directives_separate(self):
        source = ("========\nSpectrum\n========\n\nProjection\n----------\n\n"
                  "Operators.\n\n..  math::\n    :label: p\n\n    P^2=P\n\n    P^*=P\n\n"
                  ".. literalinclude:: missing.py\n   :lines: 5-9\n\n"
                  ".. [S] A reference arXiv:2401.12345\n")
        self.assertEqual(list(documents.blocks(source, "rst")), [
            ("L1-L3", "heading", "Spectrum"),
            ("L5-L6", "heading", "Projection"),
            ("L8-L8", "text", "Operators."),
            ("L10-L15", "equation", "..  math::\n    :label: p\n\n    P^2=P\n\n    P^*=P"),
            ("L17-L18", "directive", ".. literalinclude:: missing.py\n   :lines: 5-9"),
            ("L20-L20", "reference", ".. [S] A reference arXiv:2401.12345")])

    def test_malformed_replacement_keeps_prior_edition(self):
        with tempfile.TemporaryDirectory() as tmp, closing(catalog.connect(Path(":memory:"))) as db:
            root = Path(tmp)
            (root / "section.rst").write_text("See arXiv:2401.12345\n")
            module = root / "intro.cnxml"
            module.write_text(MODULE)
            options = dict(source="demo", title="Fixture", kind="book", url="fixture",
                           revision="example", license="test")
            first = documents.parse(db, root, **options)
            self.assertEqual((first["files"], first["citation_mentions"]), (2, 1))
            module.write_text(OPEN + "<broken>")
            with self.assertRaisesRegex(ValueError, "invalid CNXML"):
                documents.parse(db, root, **options)
            self.assertEqual(db.execute("SELECT sha256 FROM documents").fetchone()[0], first["sha256"])
            self.assertEqual(db.execute("SELECT paper FROM citations").fetchone()[0], "2401.12345")
