# Quantum physics papers from four PDF collections

The [reviewed manifest](../sources/collections.tsv) adds **116 distinct
arXiv papers** to the [reading corpus](../literature/README.md). Each has
`quant-ph` among its categories. The archived PDFs occupy 92,236,771 bytes.
The local replay with Poppler 25.03.0 extracted 2,265 nonempty pages.
None of the 116 identifiers appears in the earlier author, rendering,
reformatted TeX or companion PDF inventories.

| Pinned table of contents | PDFs | Dated arXiv stamps | Other first-page evidence |
| --- | ---: | ---: | ---: |
| [Quantum Algorithm Papers][algorithms] | 83 | 81 | 2 |
| [Most Cited Papers on Quantum Computers][computers] | 12 | 11 | 1 |
| [Quantum Annealing Papers][annealing] | 2 | 1 | 1 |
| [Quantum ML Papers][ml] | 19 | 19 | 0 |

The selection covers Hamiltonian dynamics, physical implementations,
quantum states and measurements, open systems, annealing and simulation.
It excludes security, cryptography and attack papers. We screened the
tables of contents, checked first pages for 130 distinct candidate files,
and retained one verified edition per selected article. The manifest
records the exact file size, SHA-256, paper ID, version when present and
basis for identification. The [importer](../sources/collections.py) pins
the four repository commits and checks for repeated PDF digests across
the earlier collections.

## What identifies a paper?

A dated, versioned arXiv stamp on the first page identifies 112 papers.
Conflicting stamps fail verification. For example, two catalog records have
the title *Holonomic Quantum Computation*. The stamp on [the archived
PDF][holonomic] identifies [quant-ph/9904011v3](https://arxiv.org/abs/quant-ph/9904011v3).
A title can also change across revisions. The [Setia and Whitfield
manuscript][setia] identifies [1712.00446v3](https://arxiv.org/abs/1712.00446v3)
and says “electronic structure” where the current metadata says “fermions”.

The first pages of four PDFs identify the paper but leave the arXiv
version uncertain. Their version fields remain empty.

| Local file | Linked paper | Evidence on page one |
| --- | --- | --- |
| [`ptl(319).pdf`][energies] | [quant-ph/0604193](https://arxiv.org/abs/quant-ph/0604193) | Unique title and byline including Alán Aspuru-Guzik |
| [`quc(7).pdf`][oneway] | [quant-ph/0503126](https://arxiv.org/abs/quant-ph/0503126) | Unique title and byline including P. Walther |
| [`ptl(348).pdf`][fermi] | [quant-ph/9703054](https://arxiv.org/abs/quant-ph/9703054) | Entire catalog abstract |
| [`q(4).pdf`][temperature] | [1606.00919](https://arxiv.org/abs/1606.00919) | Entire catalog abstract |

For this review, both title matches were unique in the local catalog.
Replay checks for the complete title of at least 30 normalized characters
near the start of the page and a catalog author name in the byline.
The abstract test requires the entire abstract, with at least 120
normalized letters or digits. These comparisons ignore case, punctuation,
spacing and most Latin accents. File hashes pin the copies in these repositories. Page numbers
refer to these copies, including when the file is a journal edition.
Rights remain with the respective rights holders. Only the inventory and
code are distributed here.

## Local replay

Run these commands from the repository root after
[loading the metadata](../literature/README.md#reproduce-the-indexed-collection).
Poppler’s `pdftotext` must be available.

```sh
python3 -m sources.collections --fetch
python3 -m sources.collections --check
python3 -m literature search 'Lindblad' --scope passages --source collection/1612.09512
python3 -m unittest sources.test_collections
```

`--fetch` requests missing files sequentially from their pinned GitHub
revisions. It verifies the expected length and SHA-256 before publishing
each cache file. Each PDF is indexed in its own transaction. Rerun the
command after an interruption. Omitting `--fetch` uses only the local
cache in `literature/.cache/reading/collections/`. `--check` opens the
database read-only and verifies the files, first-page evidence and
installation records. Use `--only 1612.09512 1607.03236` to restrict
either operation to selected unversioned IDs. For a custom location, pass
the same `--db PATH` and `--cache DIRECTORY` to both commands.

The indexed source key is `collection/` followed by the unversioned ID,
including the archive prefix on legacy identifiers. Page locators start
at `p1`. The following pages are useful starting points.

| Topic | Source key | Passage |
| --- | --- | --- |
| Sequential projective measurements | `collection/1607.03236` | [Page 2, Theorem 1](https://arxiv.org/pdf/1607.03236v3#page=2) |
| Adiabatic approximation | `collection/quant-ph/0603175` | [Page 4, Theorem 1](https://arxiv.org/pdf/quant-ph/0603175v3#page=4) |
| Lindblad evolution | `collection/1612.09512` | [Page 1, equation 1](https://arxiv.org/pdf/1612.09512v3#page=1) |

These are reading leads. A proof link requires separate review of the
hypotheses and the Lean declaration.

[algorithms]: https://github.com/manjunath5496/Quantum-Algorithm-Papers/tree/6a41db09af7b33d5729a9af3141f9ca3596ee8db
[computers]: https://github.com/manjunath5496/Most-Cited-Papers-Quantum-Computers/tree/a98d8869180038956dbc7f6bcf4c8c573be6cb80
[annealing]: https://github.com/manjunath5496/Quantum-Annealing-Papers/tree/ebb81c6ec30590ff4c7461742845f113e4c4f7b5
[ml]: https://github.com/manjunath5496/Quantum-ML-Papers/tree/871fa6e646b169441e629e94cd50a1432b75703d
[holonomic]: https://github.com/manjunath5496/Most-Cited-Papers-Quantum-Computers/blob/a98d8869180038956dbc7f6bcf4c8c573be6cb80/quc%2810%29.pdf
[setia]: https://github.com/manjunath5496/Quantum-Algorithm-Papers/blob/6a41db09af7b33d5729a9af3141f9ca3596ee8db/ptl%28229%29.pdf
[energies]: https://github.com/manjunath5496/Quantum-Algorithm-Papers/blob/6a41db09af7b33d5729a9af3141f9ca3596ee8db/ptl%28319%29.pdf
[oneway]: https://github.com/manjunath5496/Most-Cited-Papers-Quantum-Computers/blob/a98d8869180038956dbc7f6bcf4c8c573be6cb80/quc%287%29.pdf
[fermi]: https://github.com/manjunath5496/Quantum-Algorithm-Papers/blob/6a41db09af7b33d5729a9af3141f9ca3596ee8db/ptl%28348%29.pdf
[temperature]: https://github.com/manjunath5496/Quantum-Annealing-Papers/blob/ebb81c6ec30590ff4c7461742845f113e4c4f7b5/q%284%29.pdf
