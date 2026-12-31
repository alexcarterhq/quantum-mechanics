"""Offline extraction from full arXiv and ar5iv LaTeXML HTML renderings.

Document text stays local. No embedded code, stylesheets, links or images are
executed or fetched. MathML commonly embeds four different encodings of the
same formula. Keep its original TeX exactly once when available.
"""
from __future__ import annotations

import re
from collections.abc import Iterator
from html import unescape
from html.parser import HTMLParser

ARTICLE = re.compile(r"<article\b[^>]*\bltx_document\b[^>]*>.*?</article\s*>", re.I | re.S)
# Replace only math with alttext. Older renderings have a TeX annotation instead.
MATH = re.compile(r"<math\b(?P<attrs>[^>]*)>(?P<inner>.*?)</math\s*>", re.I | re.S)
ALT = re.compile(r"""\balttext\s*=\s*(["'])(.*?)\1""", re.I | re.S)
ANNOTATION = re.compile(r"""<annotation\b[^>]*encoding=["']application/x-tex["'][^>]*>(.*?)</annotation>""",
                        re.I | re.S)
VOID = frozenset(("area", "base", "br", "col", "embed", "hr", "img", "input", "link",
                  "meta", "param", "source", "track", "wbr"))
BLOCKS = frozenset(("address", "aside", "blockquote", "br", "dd", "div", "dt", "figcaption",
                    "figure", "h1", "h2", "h3", "h4", "h5", "h6", "li", "p", "pre", "section",
                    "table", "tr"))
SKIP = frozenset(("script", "style", "nav", "button", "template", "svg", "annotation",
                  "annotation-xml", "noscript", "iframe"))
KINDS = frozenset(("theorem", "lemma", "corollary", "proposition", "definition", "axiom",
                   "example", "postulate", "conjecture", "remark"))
CITE_LINK = re.compile(r"^https?://(?:www\.)?arxiv\.org/(?:abs|pdf|html)/[\w./-]+$", re.I)


def _math(m: re.Match[str]) -> str:
    """Collapse presentation and content markup without generating active HTML."""
    from html import escape

    if alt := ALT.search(m["attrs"]):
        raw = alt[2]
    elif ann := ANNOTATION.search(m["inner"]):
        raw = ann[1]
    else:
        return m[0]
    return r"\(" + escape(unescape(raw), quote=False) + r"\)"


def tag_kind(tag: str, classes: list[str]) -> str | None:
    if "ltx_equation" in classes or "ltx_equationgroup" in classes:
        return "equation"
    if "ltx_bibitem" in classes:
        return "reference"
    if "ltx_proof" in classes:
        return "proof"
    if "ltx_theorem" in classes:
        for name in classes:
            if name.startswith("ltx_theorem_") and name[12:] in KINDS:
                return name[12:]
        return "theorem"
    if tag in {"h1", "h2", "h3", "h4", "h5", "h6"}:
        return "heading"
    if tag == "figcaption":
        return "caption"
    return None


class Body(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.stack: list[tuple[str, str, str, bool]] = []
        self.parts: list[str] = []
        self.result: list[tuple[str, str, str]] = []
        self.refs: list[str] = []
        self.used: set[str] = set()

    def flush(self) -> None:
        text = " ".join("".join(self.parts).split())
        if text:
            fragment, kind = self.stack[-1][1:3] if self.stack else ("", "text")
            key = "#" + fragment if fragment else f"block-{len(self.result) + 1}"
            locator = key
            suffix = 1
            while locator in self.used:
                suffix += 1
                locator = f"{key}~{suffix}"
            self.used.add(locator)
            for url in dict.fromkeys(self.refs):
                if url not in text:
                    text += f" [{url}]"
            self.result.append((locator, kind, text))
        self.parts.clear()
        self.refs.clear()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        classes = (attrs.get("class") or "").split()
        parent = self.stack[-1] if self.stack else ("", "", "text", False)
        skip = parent[3] or tag in SKIP or "ltx_page_navbar" in classes
        if not skip and tag in BLOCKS:
            self.flush()
        if not skip:
            if tag == "a" and CITE_LINK.fullmatch(attrs.get("href") or ""):
                self.refs.append(attrs["href"])
            if tag in {"td", "th", "br"}:
                self.parts.append(" ")
            if tag == "img" and attrs.get("alt"):
                self.parts.append(" " + attrs["alt"] + " ")
        if tag not in VOID:
            fragment = attrs.get("id") if tag in BLOCKS else None
            self.stack.append((tag, fragment or parent[1], tag_kind(tag, classes) or parent[2], skip))

    def handle_endtag(self, tag):
        if tag in VOID:
            return
        for j in range(len(self.stack) - 1, -1, -1):
            if self.stack[j][0] == tag:
                if not self.stack[j][3] and tag in BLOCKS:
                    self.flush()
                del self.stack[j:]
                return

    def handle_data(self, data):
        if self.stack and not self.stack[-1][3]:
            self.parts.append(data)


def html_blocks(text: str) -> Iterator[tuple[str, str, str]]:
    page = ARTICLE.search(text)
    if not page:
        raise ValueError("expected a complete LaTeXML article")
    parser = Body()
    parser.feed(MATH.sub(_math, page[0]))
    parser.close()
    parser.flush()
    if not parser.result:
        raise ValueError("empty LaTeXML article")
    yield from parser.result
