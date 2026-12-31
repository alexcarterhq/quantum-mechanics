# Many-body articles

The [manifest](../sources/manybody.tsv) adds **1,813 previously unrepresented arXiv papers** to the [3,543-edition replay](Proofs.md). They come from the independent [Quantum Many-Body Leaderboard archive][archive]. The searchable text comes from the manuscripts held in its `sources/` directory. The benchmark’s tables, scores and commentary are outside this collection.

| Evidence | Count |
| --- | ---: |
| Papers carrying quant-ph, including cross-lists | 532 |
| Other papers selected by the catalog’s keyword scan | 472 |
| Additional related papers, mainly on condensed matter | 809 |
| LaTeXML HTML renderings with version evidence | 456 |
| Extracted PDF texts with dated arXiv stamps | 81 |
| Extracted PDF texts with no verified version | 1,276 |
| Raw bytes of accepted files | 396,951,320 |
| Passages | 296,833 |
| Citation rows / distinct printed identifiers | 9,129 / 5,307 |

These are different ways of counting the same corpus. Each article contributes one file. Even a matching title and version cannot establish that an extraction is complete. Six printed identifiers remain unresolved in seven citations. The [review](Citations.md#seven-mentions-in-the-many-body-archive) records proposed matches without changing the citation counts.

## From a paper to a theorem

Medvidović and Robledo Moreno’s *Neural-network quantum states for many-body physics* gives four useful identities in sequence. The corresponding Lean statements use a finite ordered set of fermionic modes. The order fixes the signs when inserting and removing particles.

| Source passage | Mathematical scope in Lean |
| --- | --- |
| [Equation 41](https://arxiv.org/html/2402.11014v2#S3.E41) | The creation-operator product and the normalized antisymmetric sum have the same overlaps, including phases. See [`QM.Fermion.slater_first_quantized`](../QM/Fermion/Slater.lean). |
| [Equation 42](https://arxiv.org/html/2402.11014v2#S3.E42) | [`electronic_formula`](../QM/Hubbard/Integrals.lean) constructs the one-body and normally ordered two-body terms. `number_electronic` proves conservation of the total particle number. |
| [Equation 43](https://arxiv.org/html/2402.11014v2#S3.E43) | [`electronic_eq`](../QM/Hubbard/Embedding.lean) recovers the [spinful Hubbard model](Hubbard.md), including the interaction. The two orders of opposite spins cancel the factor 1/2. |
| [Equation 44](https://arxiv.org/html/2402.11014v2#S3.E44) | [`car_create`, `car_annihilate` and `car_mixed`](../QM/Fermion/CAR.lean) prove the canonical anticommutation relations on the finite fermionic Fock space. |

Bespalova et al. include longer-range hopping in [equation 1](https://arxiv.org/html/2410.07789v1#S2.E1). Their [mode definitions](https://arxiv.org/html/2410.07789v1#S2.p2.2) identify each index with a pair of site and spin. The same algebra therefore applies to a hopping term between any two distinct sites. No simulation or interacting ground-state energy follows from those identities alone.

## Read or replay

Run the commands from the repository root. The [one-paper reader](../literature/Lookup.md) can load one matching paper without the full database.

```sh
python3 -m literature lookup 2402.11014v2 --plan
python3 -m literature lookup 'https://arxiv.org/html/2402.11014v2#S3.E44' --text
python3 -m literature lookup 0807.4878 --text --format txt --locator L1-L1
```

To append the collection to an [existing metadata catalog](../literature/README.md#reproduce-the-indexed-collection), run the following.

```sh
python3 -m sources.manybody --fetch
python3 -m sources.manybody --check
python3 -m literature read 2410.07789v1 --locator '#S2.E1'
python3 -m unittest sources.test_manybody
```

For a separate staging and offline replay, use a writable cache and a database containing the article metadata.

```sh
python3 -m sources.manybody --stage --cache /path/to/manybody
python3 -m sources.manybody --cache /path/to/manybody --db /path/to/catalog.sqlite
python3 -m sources.manybody --check --cache /path/to/manybody --db /path/to/catalog.sqlite
```

- `--stage` checks file pins without opening a database. The subsequent import compares each opening with the local metadata and checks its version and rights evidence.
- `--fetch` downloads missing files during import. Repeating an interrupted run reuses verified files and complete editions. A mismatched cache file stops the run.
- `--only 2402.11014 0807.4878` limits any of the above operations to those two papers. The importer takes unversioned IDs. The reader accepts exact versions.
- `--force` reparses from the cache. `--check` compares the cache and the stored edition read-only. The option `--without-manybody` in `sources.verify` skips this archive. Use `--without-research` as well to skip the [additional research datasets](Research.md).
- After changing a catalog, rebuild any [optional search indexes](../literature/README.md) used with that file.

## Evidence and limits

We removed IDs already represented, screened metadata for relevant physics and considered 1,854 pinned files. A closer review left out 24 peripheral studies, largely of classical models. Fifteen more lacked sufficient text evidence and two exceeded the limit on control glyphs. The [importer](../sources/manybody.py) checks the resulting inventory as follows.

1. Each flat filename must agree exactly with the modern identifier or a legacy `cond-mat/…` identifier. Only plain UTF-8 text and HTML are eligible. The downloader accepts a single file at the pinned revision, rejects redirects, reads at most the declared bytes plus one and enforces a 7 MiB file limit. No archive, code or embedded URL is opened. Each file must match its Git blob ID and SHA-256 before atomic publication.
2. In 1,734 files the normalized opening matches the indexed title and an author. Another 78 match at least 200 consecutive normalized alphanumerics of the abstract. One HTML paper matches a long title together with its versioned arXiv header. These checks use only the opening of each article.
3. An HTML revision comes from the rendering’s own article links and any dated stamp. A plain-text version requires a dated stamp in the opening 12,500 characters. Contradictory IDs or versions stop the import. A version taken from extracted text has weaker provenance than one read directly from an original PDF. Versionless files remain ineligible for version-specific requests.
4. The HTML parser retains LaTeXML fragments and equation text. A suffix such as `~2` identifies another block sharing the same anchor. Plain text uses the pinned file’s lines. Its form feeds may represent broken glyphs, so no PDF page numbers are inferred. In 303 files, 10,270 control characters become visible replacement marks (U+FFFD). The manifest records the exact count per file, the file SHA-256 covers the raw bytes and the reader flags affected editions. The replacement applies only to these text extractions. Column order and mathematical symbols can still be wrong. Check equations in the typeset paper.
5. The source key is `manybody/<arXiv ID>`, the revision is the pinned Git commit, and the edition hash covers the filename and file digest. Each import is transactional. A passage in the collection is a reading aid and supplies no proof by itself.

## Rights

The project’s [Apache license][project-license] covers its project material. Individual manuscripts have their own terms. The manifest stores 455 linked HTML license labels verbatim after whitespace normalization. One additional HTML header, [2309.13121v2][unlinked], displays CC BY 4.0 as unlinked text. Its linked-label field is empty. Plain-text dumps have no comparable header field. Consult each article’s authors and version-specific terms before reuse. The distributed files contain the importer, evidence and fingerprints. Manuscripts and parsed passages stay in the local cache and database.

[archive]: https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/tree/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources
[project-license]: https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/LICENSE
[unlinked]: https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/2309.13121.html
