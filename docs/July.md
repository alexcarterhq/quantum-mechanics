# July 2023 arXiv manuscripts

The [manifest](../sources/july.jsonl) identifies 199 papers represented by
234 TeX files and 124 compiled bibliography files in a
[public GitHub archive][archive]. The 2026-12-29 catalog selects 154 of
these papers by the `quant-ph` category and 45 by physics keywords. This
is a topic selection from one partial archive. It covers a fraction of the
papers announced in July 2023.

## Read a result

Use a bare arXiv ID. The source folder label `v1`, `v2`, etc. is preserved
in the GitHub path. It is insufficient evidence for an official arXiv file
revision. A version-specific lookup will not substitute this edition.

```sh
python3 -m literature lookup 2307.16327 --plan
python3 -m literature lookup 2307.16327 --text --format tex --locator L216-L219
python3 -m literature read 2307.16327 --path 2307.16327v1.tex --locator L208-L211
```

The first command lists available editions. The second can retrieve the
article and its catalog entry. The third reads the local text. The
[lookup guide](../literature/Lookup.md) also covers cached and offline use.
Source links below resolve to one pinned revision. The archive holds TeX,
so `L216-L219` refers to source lines.

| Work | Reading passage | Scope |
| --- | --- | --- |
| Stanley Gudder, [Properties of Sequential Products](https://arxiv.org/abs/2307.16327) | [Lines 207–219][gudder] | The Lüders branch sends ρ to √a ρ √a. A subsequent effect b gives the sequential effect √a b √a by trace duality. |
| M. E. Shirokov, [Compactness criterion for families of quantum operations](https://arxiv.org/abs/2307.13694) | [Lines 123–141][shirokov] | Stinespring representation of a quantum operation by a contraction. For channels the dilation map is an isometry. Complementation traces out the other factor. |
| David Berenstein and George Hulsey, [One-dimensional reflection in the quantum mechanical bootstrap](https://arxiv.org/abs/2307.11724) | [Lines 140–155][reflection] | For incoming exp(ikx) on x ≤ 0 and boundary condition ψ(0) + aψ′(0) = 0, the reflected amplitude is (ika + 1)/(ika − 1) for k > 0. The amplitude depends on this convention. |
| Sascha Lill and Davide Lonigro, [Self-adjointness and domain of generalized spin-boson models](https://arxiv.org/abs/2307.14727) | [Lines 235–280][spinboson] | A singular interaction with 0 < s ≤ 1, form factors independent modulo the one-particle Hilbert space, and commuting normal matrices with trivial common kernel. The main result gives a self-adjoint domain and norm-resolvent approximation. |

Gudder uses finite-dimensional complex Hilbert spaces. The local
[`QM.Dilation.Observable.branch_operator` and `joint_rule`][branch]
work for a finite outcome family on a complex Hilbert space. The latter
uses a density operator and a strictly positive probability for the first
outcome to define the conditional state. The passages above are reading
references. They do not certify a Lean proof of every result in these papers.

## Replay and verify

Start with the [metadata index](../literature/README.md). Use the source
reader only where you may obtain the original manuscripts. The archive
offers public access. We found no blanket license authorizing
redistribution of the underlying papers. Rights remain with their original
holders. The repository here contains fingerprints and source coordinates
only.

```sh
python3 -m sources.july --fetch --only 2307.11724 2307.13694 2307.14727 2307.16327
python3 -m sources.july --fetch
python3 -m sources.july --check
```

To separate staging from the database import, use the following commands
with a cache directory and a catalog that already has the metadata.

```sh
python3 -m sources.july --stage --cache /path/to/july
python3 -m sources.july --cache /path/to/july --db /path/to/catalog.sqlite
python3 -m sources.july --check --cache /path/to/july --db /path/to/catalog.sqlite
```

Staging reuses intact blobs and can resume after interruption. It does not
open the database. The default import is offline. It checks the cached files
and both identity tests even when the article is already installed. Each
article commits as a unit. Use `--force` to replace a cached edition's index
and `--check` for a read-only comparison. After a change, refresh the
focused search index with `python3 -m literature index`.
`python3 -m sources.verify --without-july` checks the preceding replay
without requiring this collection.

### Evidence and limitations

1. We screened the archived folders against local metadata, then reviewed
   titles and the available source files for quantum physics relevance. Of
   203 shortlisted papers, two had conflicting normalized titles between
   the catalog and the archive, one lacked independent manuscript-opening
   evidence and one had PDF bytes under a TeX name. They were excluded.
2. Each selected record pins a metadata sidecar, a main TeX document and
   its reviewed additional sources by path, byte count, Git blob ID and
   SHA-256. The edition digest covers the ordered manuscript files. The
   sidecar is separate. Its arXiv ID and release count must agree with the
   folder label. The submission and revision dates must increase. The local
   catalog must match the sidecar title and at least one author after
   normalization.
3. Independently, 188 main documents match the catalog title and an author
   in their opening. Eleven match 200 consecutive normalized alphanumerics
   of the catalog abstract. Commented lines do not supply evidence. These
   checks establish article identity, leaving revision identity open.
4. The importer reads only the manifest's TeX and BBL members. It never
   compiles TeX, follows input directives, or fetches a link from a paper.
   Raw BibTeX libraries, references JSON, prior drafts, templates, figures
   and package code are outside this reading set. Some manuscripts use
   macros defined elsewhere, so a line can require context from the article.
   Each source set is bounded to 48 files and 3 MiB plus a 128 KiB sidecar.
5. The isolated replay parsed 34,434 TeX and 7,282 bibliography passages.
   It identified 959 explicit arXiv reference mentions across 919 distinct
   IDs, all present in the dated mirror. Presence in that mirror alone
   does not verify the intended citation. A citation counts a distinct
   ID in one passage. References without an explicit arXiv ID can be absent.

[archive]: https://github.com/ndthanh308/IntroDS_LAB/tree/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data
[gudder]: https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-16327/tex/2307-16327v1/2307.16327v1.tex#L207-L219
[shirokov]: https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-13694/tex/2307-13694v1/2307.13694v1.tex#L123-L141
[reflection]: https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-11724/tex/2307-11724v1/main.tex#L140-L155
[spinboson]: https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-14727/tex/2307-14727v2/main_mild.tex#L235-L280
[branch]: ../QM/Dilation/Instrument.lean#L29-L80
