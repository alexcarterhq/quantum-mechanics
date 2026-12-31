"""Stream a read-only view of selected titles and abstracts. No document classification."""

from __future__ import annotations

import heapq
import json
import re
import sqlite3
import zlib
from collections import Counter, defaultdict

# Each cue starts at a word boundary. The final word can be a stem. Subtopics,
# areas and the separate gap probes all overlap. Keep the checklist IDs stable.
RULES = {
    "spin": {
        "precession": ("spin precess", "larmor precess", "rabi oscillat", "spin rotation"),
        "spin measurements": ("stern gerlach", "spin measurement", "projective measurement",
                              "sequential measurement", "luders"),
        "two levels": ("spin 1 2", "spin half", "pauli matri", "pauli operator", "two level system"),
    },
    "states": {
        "pure and mixed states": ("pure state", "mixed state", "density matri", "density operator",
                                  "state vector", "quantum state"),
        "statistics": ("born rule", "born s rule", "expectation value", "quantum observable",
                       "quantum measurement", "measurement statistic"),
        "PVM and POVM": ("pvm ", "pvms ", "povm", "projection valued", "positive operator valued",
                         "projective measurement", "spectral measure"),
    },
    "composite": {
        "tensors and subsystems": ("tensor product", "partial trace", "bipartite", "multipartite",
                                   "reduced density", "composite system"),
        "entanglement and Bell": ("entangl", "bell inequal", "bell state", "bell s theorem", "chsh",
                                   "nonlocal game", "no signal", "nonsignal", "schmidt decompos"),
        "identical particles": ("identical particle", "indistinguishable particle", "fermion", "boson",
                                "pauli exclusion", "exchange symmetr"),
    },
    "dynamics": {
        "operators and spectra": ("bounded operator", "unbounded operator", "self adjoint",
                                   "selfadjoint", "spectral theorem", "spectral measure",
                                   "spectral decompos", "functional calculus"),
        "Stone and unitary groups": ("stone s theorem", "stone theorem", "one parameter unitary",
                                     "one parameter group", "unitary group", "strongly continuous group"),
        "evolution": ("schrodinger", "unitary evolution", "time evolution", "quantum dynam",
                      "heisenberg picture", "evolution operator"),
    },
    "waves": {
        "position and momentum": ("position operator", "momentum operator", "wave packet",
                                  "wavepacket", "wave function", "wavefunction", "position and momentum"),
        "Fourier": ("fourier transform", "plancherel", "fourier analys"),
        "commutation and uncertainty": ("canonical commutation", "commutation relation",
                                        "uncertainty relation", "uncertainty princip",
                                        "uncertainty inequal", "robertson schrodinger"),
    },
    "models": {
        "free particle": ("free particle", "free schrodinger", "free hamiltonian"),
        "square well": ("square well", "infinite well", "particle in a box", "infinite potential well"),
        "oscillator": ("harmonic oscillator", "quantum oscillator", "oscillator hamiltonian"),
        "barrier": ("rectangular barrier", "square barrier", "potential barrier", "tunnel barrier"),
        "hydrogen": ("hydrogen atom", "hydrogenic", "hydrogen like", "coulomb potential",
                     "coulomb hamiltonian", "coulomb problem"),
    },
    "extensions": {
        "angular momentum": ("angular momentum", "clebsch gordan", "spin orbit", "wigner eckart"),
        "symmetries": ("symmetr", "rotational invariance", "noether"),
        "perturbation": ("perturbation theor", "perturbation expansion", "perturbative correction"),
        "scattering": ("scattering", "wave operator", "transmission coefficient", "reflection coefficient"),
        "open systems": ("open quantum", "open system", "quantum channel", "decoher", "dephasing",
                         "lindblad", "gksl", "kraus operator", "quantum master equation"),
    },
    "thermal": {
        "equilibrium": ("gibbs state", "gibbs ensemble", "canonical ensemble", "partition function",
                        "thermal state", "helmholtz free energy", "heat capacity"),
        "work and fluctuations": ("quantum thermodynam", "quantum work", "passive state",
                                  "fluctuation theorem", "fluctuation relation", "jarzynski",
                                  "crooks relation", "crooks theorem"),
        "free fermions": ("free fermion", "fermi dirac", "fermi gas", "fermionic gaussian",
                          "grand canonical", "wick s theorem"),
    },
}
# These probes identify possible future reading beyond the checklist.
GAPS = {
    "quantum computation": ("quantum comput", "quantum circuit", "quantum algorithm"),
    "many-body physics": ("many body", "many particle", "quantum phase transition"),
    "heat engines and relaxation": ("quantum heat engine", "quantum thermalization"),
    "relativistic field theory": ("quantum field theor", "quantum electrodynam", "dirac equation"),
    "quantum gravity": ("quantum gravity", "quantum spacetime"),
}
LINKS = {
    "spin": ("Spin", "spin"),
    "states": ("Measurement", "measurement"),
    "composite": ("Composite", "composite"),
    "dynamics": ("Stone", "spectral"),
    "waves": ("Wave", "wave"),
    "models": ("Wave/Oscillator", "wave"),
    "extensions": ("AngularMomentum", "spin"),
    "thermal": ("Thermal", "thermal"),
}
# Use disjoint selection branches so there is no temporary copy of the articles.
# The second branch only probes IDs cited by, or directly linked to, local sources.
SELECTED = """
    WITH selected(id) AS (
        SELECT id FROM papers INDEXED BY papers_by_selection
        WHERE deleted=0 AND reason IN ('quant-ph','keyword')
        UNION ALL
        SELECT id FROM (SELECT paper FROM citations UNION SELECT paper FROM documents) links
        CROSS JOIN papers ON id=links.paper WHERE deleted=0 AND reason=''
    )
    SELECT p.id, title, details, p.id IN (SELECT paper FROM documents)
    FROM selected s CROSS JOIN papers p ON s.id=p.id {month}
"""
ALPHANUMERIC = bytes(i if 97 <= i <= 122 or 48 <= i <= 57 else 32 for i in range(256))
ACCENTS = re.compile(r'\\"\{?([ou])\}?')
AREAS = (*RULES, "unmatched")


def words(text: str) -> list[str]:
    text = text.casefold()
    if '\\"' in text:
        text = ACCENTS.sub(r"\1", text.replace('{\\"o}', 'o').replace('{\\"u}', 'u'))
    text = text.replace("ö", "o").replace("ü", "u").replace("schroedinger", "schrodinger")
    return text.encode("ascii", errors="replace").translate(ALPHANUMERIC).decode("ascii").split()


def cue_index():
    """Index phrases by the beginning of their first word, then check the full phrase."""
    index = defaultdict(list)
    for area, group in {**RULES, "gaps": GAPS}.items():
        for topic, phrases in group.items():
            for phrase in phrases:
                word = phrase.split()[0]
                # Short first words are exact tokens. Single-word stems use at least four letters.
                if len(word) < 4 and " " not in phrase:
                    raise ValueError(f"ambiguous short stem {word}")
                index[word[:4]].append((area, topic, " " + phrase))
    return index


def matches(text: str, index: dict) -> dict:
    tokens = words(text)
    normalized = " " + " ".join(tokens) + " "
    prefixes = {token[:4] for token in tokens} & index.keys()
    found = {(area, topic) for prefix in prefixes for area, topic, phrase in index[prefix]
             if phrase in normalized}
    hits = {}
    for area, topic in sorted(found):
        hits.setdefault(area, []).append(topic)
    return hits


def scan(con: sqlite3.Connection, *, area: str | None = None, month: str | None = None,
         query: str | None = None, metadata_license: str | None = None,
         without_text: bool = False, limit: int = 0) -> dict:
    """Count each selected article once per matching group. Keep only bounded previews."""
    if limit < 0 or (area and area not in AREAS):
        raise ValueError("invalid limit or topic area")
    if any(s is not None and not s.strip() for s in (query, metadata_license)):
        raise ValueError("query and license must be nonempty")
    if month and not re.fullmatch(r"(?:199[1-9]|20[0-8]\d|2090)-(?:0[1-9]|1[0-2])", month):
        raise ValueError("expected month YYYY-MM, 1991 through 2090")
    sql = SELECTED.format(month="WHERE substr(s.id,instr(s.id,'/')+1,4)=:stamp" if month else "")
    index = cue_index()
    needle = query.casefold() if query else ""
    totals, with_text = Counter(), Counter()
    monthly = defaultdict(Counter)
    preview = []
    for ident, title, details, parsed in con.execute(sql, {"stamp": month and month[2:].replace("-", "")}):
        if without_text and parsed:
            continue
        fields = json.loads(zlib.decompress(details))
        license = fields.get("license")
        if metadata_license and metadata_license != license:
            continue
        abstract = fields["abstract"]
        text = title + "\n" + abstract
        if needle and needle not in text.casefold():
            continue
        hits = matches(text, index)
        names = [key for key in hits if key != "gaps"]
        if not names:
            names = ["unmatched"]
        if area and area not in names:
            continue
        stamp = ident.split("/")[-1][:4]
        date = ("19" if stamp[:2] >= "91" else "20") + stamp[:2] + "-" + stamp[2:]
        counts = ["selected", *names]
        if not abstract:
            counts.append("missing_abstract")
        if not license:
            counts.append("missing_license")
        if parsed:
            counts.append("parsed")
        monthly[date].update(counts)
        counts.extend((key, name) for key in hits for name in hits[key])
        totals.update(counts)
        if parsed:
            with_text.update(counts)
        if limit and (len(preview) < limit or (date, ident) > preview[0][:2]):
            item = {"id": ident, "month": date, "title": title, "hits": hits,
                    "url": f"https://arxiv.org/abs/{ident}", "parsed": bool(parsed),
                    "metadata_license": license, "source_glob": f"arXiv_src_{stamp}_*.tar"}
            heapq.heappush(preview, (date, ident, item))
            if len(preview) > limit:
                heapq.heappop(preview)

    def count(key):
        return {"articles": totals[key], "with_text": with_text[key]}

    columns = ("selected", "missing_abstract", "missing_license", "parsed", *AREAS)
    return {
        "filters": {"area": area, "month": month, "query": query, "metadata_license": metadata_license,
                    "without_text": without_text},
        "totals": {k: totals[k] for k in columns},
        "areas": {k: {**count(k), "lean": f"QM/{module}.lean", "claims": f"Claims.md#{anchor}",
                      "topics": {t: count((k, t)) for t in RULES[k]}}
                  for k, (module, anchor) in LINKS.items()},
        "beyond_checklist": {t: count(("gaps", t)) for t in GAPS},
        "month_columns": list(columns),
        "months": {d: [m[k] for k in columns] for d, m in sorted(monthly.items())},
        "examples": [item for _, _, item in sorted(preview, reverse=True)],
    }


def markdown(data: dict) -> str:
    """Render the compact counters. The JSON carries the full monthly matrix."""
    t = data["totals"]
    months = list(data["months"])
    lines = ["# Reading candidates by physics area", ""]
    if any(data["filters"].values()):
        filters = {k: v for k, v in data["filters"].items() if v}
        lines += ["Applied filters", "", "    " + json.dumps(filters, ensure_ascii=False), ""]
    lines += [
        "| Distinct reading candidates | With abstract | With local text | Without local text |",
        "| ---: | ---: | ---: | ---: |",
        f"| {t['selected']:,} | {t['selected'] - t['missing_abstract']:,} | {t['parsed']:,} | "
        f"{t['selected'] - t['parsed']:,} |", "",
        "The [topic rules](topics.py) search titles and abstracts for phrases associated with "
        "the [physics requirements](../checklist.json). Each row counts distinct IDs. "
        "Areas can overlap. A paper counts as parsed if any local edition is linked to its "
        "arXiv ID. The links lead to representative Lean modules and reviewed claims. "
        "A phrase match does not establish that a specific paper supports a theorem.", "",
        "| Area and Lean module | Articles | With local text | Without local text | Reviewed examples |",
        "| --- | ---: | ---: | ---: | --- |",
    ]
    for key, count in data["areas"].items():
        n, parsed = count["articles"], count["with_text"]
        labels = ", ".join(count["topics"])
        lines.append(f"| [`{key}`](../{count['lean']}) · {labels} | {n:,} | {parsed:,} | {n - parsed:,} | "
                     f"[Claims]({count['claims']}) |")
    lines += [
        "", f"Articles without an area match total **{t['unmatched']:,}**. "
        f"The metadata lacks an article license for **{t['missing_license']:,}** candidates. "
        "Check the actual edition before using a source.", "",
        "## Gaps in local reading", "",
        "These subtopics have matching metadata but no matching paper with local text. "
        "A local text may discuss a subject absent from its title and abstract. "
        "This comparison excludes books and notes without arXiv IDs.", "",
    ]
    uncovered = []
    for key, area in data["areas"].items():
        gaps = [f"{name} ({n['articles']:,})" for name, n in area["topics"].items()
                if n["articles"] and not n["with_text"]]
        if gaps:
            uncovered.append(f"- **{key}** · " + ", ".join(gaps))
    lines.extend(uncovered or ["No subtopics meet this criterion for the current filters."])
    lines += [
        "", "## Reading beyond the checklist", "",
        "The following phrases suggest additional topics. They can occur in papers that "
        "also match a checklist area. The checklist does not cover these subjects in full.", "",
        "| Topic | Articles | With local text |", "| --- | ---: | ---: |",
    ]
    for name, n in data["beyond_checklist"].items():
        lines.append(f"| {name} | {n['articles']:,} | {n['with_text']:,} |")
    if months:
        lines += [
            "", f"The matched identifiers span {len(months)} represented months from "
            f"{months[0]} to {months[-1]}. Each month comes from the identifier. "
            "Counts can be incomplete near the archive cutoff.", "",
        ]
    if data["examples"]:
        lines += ["## Example articles", ""]
        for item in data["examples"]:
            title = re.sub(r"([\\\[\]`*_<>])", r"\\\1", item["title"])
            lines.append(f"- [{item['id']}]({item['url']}) · {title}")
    else:
        lines += ["See the [reference monthly counts](topics.json) and "
                  "[instructions for searching and reproducing the scan](README.md#topic-inventory)."]
    return "\n".join(lines) + "\n"
