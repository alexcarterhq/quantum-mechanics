"""Static reading of historical Project Gutenberg editions with physical line locators."""

from __future__ import annotations

import re
from collections.abc import Iterator
from html.parser import HTMLParser

LIMIT = 2 * 1024**2
LATIN_1 = re.compile(br"(?im)^%[ \t]*Character set encoding:[ \t]*ISO-8859-1[ \t]*%?[ \t]*\r?$")
HEADER = re.compile(r"^\\(?:(?:Chapter|Part|Paragraph|Section|Essay|Preface|Forward)\b"
                    r"|begin\{Large\}[A-Z]{2,})")
DISPLAY_END = re.compile(r"^\s*\\(?:\]|end\{(?:equation|align|gather|multline)\*?\})")
BEGIN = re.compile(r"(?m)^\\begin\{document\}[ \t]*\r?$")
END = re.compile(r"(?m)^\\end\{document\}[ \t]*\r?$")
MARKER = re.compile(r"(?m)^\*{3} (START|END) OF (?:THE|THIS) PROJECT GUTENBERG EBOOK ")
HEADINGS = {"h1", "h2", "h3", "h4", "h5", "h6"}
BREAKS = HEADINGS | {"body", "div", "p", "hr", "li", "tr", "blockquote", "figure", "figcaption"}


def decode(data: bytes) -> str:
    if len(data) > LIMIT:
        raise ValueError("historical edition exceeds byte limit")
    if LATIN_1.search(data[:4096]):
        return data.decode("latin1")
    return data.decode("utf-8-sig")


def tex_body(text: str) -> str:
    """Exclude macro definitions and appended TeX engine logs. Retain printed notices."""
    begin, end = list(BEGIN.finditer(text)), list(END.finditer(text))
    if len(begin) != 1 or len(end) != 1 or end[0].start() <= begin[0].end():
        raise ValueError("expected a single historical TeX document")
    content = text[begin[0].end():end[0].start()]
    if MARKER.findall(content) != ["START", "END"]:
        raise ValueError("expected Gutenberg start and end notices")
    return "\n" * text.count("\n", 0, begin[0].start()) + content


class BookHTML(HTMLParser):
    """Read only the HTML body. No media, stylesheet, script or link is followed."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.active = self.done = False
        self.first = self.last = self.elements = 0
        self.kind = "text"
        self.parts: list[str] = []
        self.rows: dict[str, tuple[str, list[str]]] = {}

    def emit(self, value: str, span: int = 0) -> None:
        line = self.getpos()[0]
        if not self.parts and not value.strip():
            return
        if not self.first:
            self.first = line
        self.last = line + span
        self.parts.append(value)

    def finish(self, end: int = 0) -> None:
        value = "".join(self.parts).strip()
        if value:
            loc = f"L{self.first}-L{max(self.last, end)}"
            # Compact HTML can put several paragraphs on one physical line.
            kind = "notice" if MARKER.search(value) else self.kind
            if kind == "text" and re.match(r"Fig\. [0-9]+[.]", value):
                kind = "caption"
            self.rows.setdefault(loc, (kind, []))[1].append(value)
        self.parts.clear()
        self.first = self.last = 0
        self.kind = "text"

    def handle_starttag(self, tag: str, attrs: list) -> None:
        self.elements += 1
        if self.elements > 75000:
            raise ValueError("too many elements in historical HTML")
        if tag == "body":
            if self.active or self.done:
                raise ValueError("multiple historical HTML bodies")
            self.active = True
        if not self.active:
            return
        if tag in {"script", "iframe", "object", "embed", "style"}:
            raise ValueError("unexpected embedded content in historical HTML")
        if tag in BREAKS:
            self.finish()
            if tag == "hr":
                return
            self.first = self.getpos()[0]
            if tag in HEADINGS:
                self.kind = "heading"
                if ident := dict(attrs).get("id"):
                    self.emit(f"[{ident}] ")
            elif tag == "tr":
                self.kind = "table"
            elif tag == "figcaption" or "caption" in (dict(attrs).get("class") or "").split():
                self.kind = "caption"
        elif tag == "img":
            # These editions encode the formula in data-tex, often with a blank alt.
            # HTMLParser decodes character references in attributes. Keep embedded
            # whitespace and TeX commands without rendering or executing them.
            values = [v for k, v in attrs if k == "data-tex"]
            if values:
                if len(values) != 1 or not (values[0] or "").strip():
                    raise ValueError("ambiguous or empty historical TeX formula")
                value = r"\(" + values[0] + r"\)"
            else:
                value = "[illustration] " + (dict(attrs).get("alt") or "")
            self.emit(value, self.get_starttag_text().count("\n"))
        elif tag == "br":
            self.emit("\n")
        elif tag in {"td", "th"} and self.parts:
            self.emit(" | ")
        elif tag in {"sub", "sup"}:
            self.emit("_{" if tag == "sub" else "^{")

    def handle_endtag(self, tag: str) -> None:
        if not self.active:
            return
        if tag in BREAKS:
            self.finish(self.getpos()[0])
        elif tag in {"sub", "sup"}:
            self.emit("}")
        if tag == "body":
            self.active, self.done = False, True

    def handle_data(self, data: str) -> None:
        if self.active:
            # Trailing indentation belongs to neither the previous illustration
            # nor its caption. Keep it for inline spacing without extending the span.
            self.emit(data, data.rstrip().count("\n"))


def html_blocks(text: str) -> Iterator[tuple[str, str, str]]:
    parser = BookHTML()
    parser.feed(text)
    parser.close()
    if not parser.done or not parser.rows:
        raise ValueError("expected a complete historical HTML document")
    notices = [token for _, parts in parser.rows.values() for part in parts
               for token in MARKER.findall(part)]
    if notices != ["START", "END"]:
        raise ValueError("expected Gutenberg start and end notices")
    for loc, (kind, parts) in parser.rows.items():
        yield loc, kind, "\n".join(parts)
