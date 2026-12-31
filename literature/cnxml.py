"""Static CNXML passages with physical source lines and verbatim MathML."""

from __future__ import annotations

import re
from collections.abc import Iterator
from xml.parsers import expat

CNXML = "http://cnx.rice.edu/cnxml"
MATHML = "http://www.w3.org/1998/Math/MathML"
MAX_BYTES = 2 * 1024**2
MAX_DEPTH = 64
MAX_ELEMENTS = 75000
BLOCKS = {"title": "heading", "equation": "equation", "para": "text",
          "caption": "caption", "definition": "definition", "row": "table",
          "item": "text", "label": "label", "media": "description"}


def _forbidden(*args):
    raise ValueError("CNXML directives, document types and external entities are disabled")


def cnxml_blocks(text: str) -> Iterator[tuple[str, str, str]]:
    """Read a bounded module. Never load a stylesheet, media, link or entity."""
    data = text.encode("utf-8")
    if len(data) > MAX_BYTES:
        raise ValueError("CNXML module exceeds byte limit")
    parser = expat.ParserCreate("utf-8", namespace_separator=" ")
    stack: list[tuple[str, str]] = []
    rows: dict[str, tuple[str, list[str]]] = {}
    chunks: list[str] = []
    ids: list[str] = []
    level = first = nodes = output_size = 0
    kind = ""
    math = None

    def start(tag: str, attrs: dict) -> None:
        nonlocal level, first, nodes, kind, math
        nodes += 1
        if nodes > MAX_ELEMENTS or len(stack) >= MAX_DEPTH:
            raise ValueError("CNXML module exceeds element or depth limit")
        namespace, _, name = tag.rpartition(" ")
        if not stack and (namespace, name) != (CNXML, "document"):
            raise ValueError("expected a CNXML document")
        ident = attrs.get("id", "")
        if ident and not re.fullmatch(r"[-a-zA-Z0-9_.:]{1,128}", ident):
            raise ValueError("invalid CNXML ID")
        stack.append((name, ident))
        if math is not None:
            return
        parents = [k for k, _ in stack]
        # Learning objectives are in the abstract. The metadata title repeats
        # the module heading. Media URLs and embedded frames are never read.
        if ("media" in parents[:-1] or "iframe" in parents or "metadata" in parents
                and ("abstract" not in parents or name == "abstract")):
            return
        if namespace == MATHML and name == "math":
            # Byte offsets preserve the exact spelling, structure and whitespace.
            math = (len(stack), parser.CurrentByteIndex)
        elif namespace != CNXML:
            raise ValueError(f"unsupported CNXML namespace {namespace!r}")
        if not level and (name in BLOCKS or math is not None):
            level, first = len(stack), parser.CurrentLineNumber
            kind = BLOCKS.get(name, "equation")
            ids.extend(parent_id for _, parent_id in stack[:-1] if parent_id)
            if kind == "text":
                if "solution" in parents:
                    kind = "solution"
                elif "problem" in parents:
                    kind = "exercise"
        if level:
            if ident:
                ids.append(ident)
            if name in {"newline", "item", "entry", "meaning", "para"} and chunks:
                chunks.append("\n")
            if name == "link" and attrs.get("target-id"):
                chunks.append("[" + attrs["target-id"] + "]")
            if name == "media":
                chunks.append("[media] " + attrs.get("alt", ""))

    def content(value: str) -> None:
        if level and math is None and not any(k in {"media", "iframe"} for k, _ in stack):
            chunks.append(value)

    def end(tag: str) -> None:
        nonlocal math, level, output_size
        if math is not None and math[0] == len(stack):
            pos = parser.CurrentByteIndex
            # Expat reports the end of a self-closing element, otherwise
            # the beginning of its closing tag.
            single = data[pos - 2:pos] == b"/>" and data.find(b"<", math[1] + 1, pos) < 0
            if not single:
                pos = data.index(b">", pos) + 1
            chunks.append(data[math[1]:pos].decode("utf-8"))
            math = None
        if level == len(stack):
            body = "".join(chunks).strip()
            if body:
                loc = f"L{first}-L{parser.CurrentLineNumber}"
                # Multiple paragraphs may share the same physical source line.
                _, parts = rows.setdefault(loc, (kind, []))
                value = "".join(f"[{key}] " for key in ids) + body
                # Ancestor identifiers repeat across blocks. Bound their total
                # cost even in a deliberately deep document with long IDs.
                output_size += len(value)
                if output_size > 4 * MAX_BYTES:
                    raise ValueError("CNXML passage output exceeds limit")
                parts.append(value)
            level = 0
            chunks.clear()
            ids.clear()
        stack.pop()

    parser.StartElementHandler = start
    parser.EndElementHandler = end
    parser.CharacterDataHandler = content
    parser.StartDoctypeDeclHandler = _forbidden
    parser.EntityDeclHandler = _forbidden
    parser.ExternalEntityRefHandler = _forbidden
    parser.ProcessingInstructionHandler = _forbidden
    try:
        parser.Parse(data, True)
    except expat.ExpatError as exc:
        raise ValueError(f"invalid CNXML: {exc}") from exc
    if not rows:
        raise ValueError("no CNXML content")
    for loc, (kind, parts) in rows.items():
        yield loc, kind, "\n".join(parts)
