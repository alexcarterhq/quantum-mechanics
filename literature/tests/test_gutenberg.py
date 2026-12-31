"""The historical readers never execute TeX or resolve references outside the source."""

import hashlib
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from literature import catalog, documents, gutenberg
from sources import notes

OPEN = "*** START OF THE PROJECT GUTENBERG EBOOK TEST ***"
END = "*** END OF THE PROJECT GUTENBERG EBOOK TEST ***"
HTML = fr"""<!DOCTYPE html>
<html><head><title>Metadata title</title></head><body>
<div>{OPEN}</div>
<h2 id="first">First section</h2>
<p>Mean energy <img alt=" " src="external.svg" data-tex="
E = \frac{{h\nu}}2
"> &amp; ground state.</p>
<p>One.</p><p>Two.</p>
<img src="https://example.invalid/image" alt="a graph">
<p><span>Fig. 1.</span> A graph.</p>
<div>{END}</div>
</body></html>"""
TEX = fr"""% Character set encoding: ISO-8859-1  %
\newcommand{{\inert}}{{Never run}}
\begin{{document}}
{OPEN}
\Section{{2}} Wärme
\[
E=n\epsilon
% transcriber note
\Tag{{(22)}}
\]
Adjacent prose.
\input{{not-a-file}}
{END}
\end{{document}}
Machine log to exclude."""


class HistoricalReaderTests(unittest.TestCase):
    def test_embedded_tex_preserves_lines_without_loading_assets(self):
        rows = list(documents.blocks(HTML, "gutenberg"))
        indexed = {k: (typ, body) for k, typ, body in rows}
        self.assertEqual(len(indexed), len(rows))
        self.assertEqual(indexed["L4-L4"], ("heading", "[first] First section"))
        self.assertEqual(indexed["L5-L7"], ("text", "Mean energy \\(\nE = \\frac{h\\nu}2\n\\) & ground state."))
        self.assertEqual(indexed["L8-L8"], ("text", "One.\nTwo."))
        self.assertEqual(indexed["L9-L9"], ("text", "[illustration] a graph"))
        self.assertEqual(indexed["L10-L10"], ("caption", "Fig. 1. A graph."))
        self.assertEqual([s for _, t, s in rows if t == "notice"], [OPEN, END])
        joined = "\n".join(s for _, _, s in rows)
        for hidden in ("Metadata title", "example.invalid", "external.svg"):
            self.assertNotIn(hidden, joined)

    def test_historical_tex_retains_notice_but_excludes_log(self):
        raw = TEX.replace("\n", "\r\n").encode("latin1")
        digest, text = documents.decode(raw, "gutenberg", "test.tex")
        self.assertEqual(digest, hashlib.sha256(raw).hexdigest())
        rows = list(documents.blocks(text, "gutenberg"))
        self.assertIn(("L5-L5", "heading", r"\Section{2} Wärme"), rows)
        self.assertIn(("L6-L10", "equation", "\n".join(TEX.splitlines()[5:10])), rows)
        self.assertIn(("L11-L12", "text", "Adjacent prose.\n\\input{not-a-file}"), rows)
        self.assertEqual([s for _, t, s in rows if t == "notice"], [OPEN, END])
        joined = "\n".join(s for _, _, s in rows)
        for hidden in ("Machine log", "Never run"):
            self.assertNotIn(hidden, joined)
        with self.assertRaises(UnicodeDecodeError):
            gutenberg.decode(b"\xff")  # No implicit Latin-1 fallback.

    def test_invalid_sources_are_rejected(self):
        for example in (HTML.replace(END, ""), HTML.replace("</body>", ""),
                        HTML.replace('alt=" "', 'data-tex="hidden"'),
                        HTML.replace("</body>", "<iframe></iframe></body>"),
                        TEX.replace(END, ""), TEX + TEX, TEX.replace(r"\end{document}", "")):
            with self.subTest(example=example[-80:]), self.assertRaises(ValueError):
                list(documents.blocks(example, "gutenberg"))
        with patch.object(gutenberg, "LIMIT", 64), self.assertRaisesRegex(ValueError, "byte limit"):
            gutenberg.decode(HTML.encode())

    def test_historical_format_is_opt_in_and_transactional(self):
        with tempfile.TemporaryDirectory() as tmp, closing(catalog.connect(Path(":memory:"))) as db:
            folder = Path(tmp)
            source = folder / "example.htm"
            source.write_text(HTML)
            with self.assertRaises(ValueError):
                documents.paths(folder, "auto")
            entry = dict(source="test", title="Book", kind="book", url="fixture", fmt="gutenberg",
                         revision="1" * 40, license="This example is synthetic.")
            result = documents.parse(db, folder, **entry)
            self.assertEqual(result["files"], 1)
            source.write_text(HTML.replace(END, ""))
            with self.assertRaises(ValueError):
                documents.parse(db, folder, **entry)
            book = dict(entry, sha256=result["sha256"], repo="example/book", root="source", author="Test")
            with patch.object(notes, "registry", return_value={"test": book}):
                row, = notes.read(db, "test", path="example.htm", lines="L6")["passages"]
                self.assertTrue(row["url"].endswith("/source/example.htm#L5-L7"))
                self.assertIn(r"\frac{h\nu}2", row["content"])
