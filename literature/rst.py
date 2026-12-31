"""Read source lines in reStructuredText without running Sphinx or directives."""

from __future__ import annotations

import re
from collections.abc import Iterator

RULE = re.compile(r"""([=\-~^*+_"'#])\1{2,}[ \t]*$""")
DIRECTIVE = re.compile(r"^\.\.\s+([\w-]+)::")


def rst_blocks(text: str) -> Iterator[tuple[str, str, str]]:
    """Keep displayed equations intact and recognize underlined source headings."""
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        if not lines[i].strip():
            i += 1
            continue
        start = i
        if (i + 2 < len(lines) and RULE.fullmatch(lines[i]) and lines[i + 1].strip()
                and lines[i + 2].rstrip() == lines[i].rstrip()):
            i += 3
            kind, body = "heading", lines[start + 1].strip()
        elif i + 1 < len(lines) and RULE.fullmatch(lines[i + 1]):
            i += 2
            kind, body = "heading", lines[start].strip()
        elif directive := DIRECTIVE.match(lines[i]):
            # Directives are inert text, including "include", "raw" and "literalinclude".
            kind = "equation" if directive[1] == "math" else "directive"
            i += 1
            while i < len(lines) and (not lines[i].strip() or lines[i][0].isspace()):
                i += 1
            end = i
            while end > start + 1 and not lines[end - 1].strip():
                end -= 1
            yield f"L{start + 1}-L{end}", kind, "\n".join(lines[start:end])
            continue
        else:
            kind = "reference" if lines[i].startswith(".. [") else "text"
            i += 1
            while (i < len(lines) and i - start < 80 and lines[i].strip()
                   and not DIRECTIVE.match(lines[i])):
                i += 1
            body = "\n".join(lines[start:i])
        yield f"L{start + 1}-L{i}", kind, body
