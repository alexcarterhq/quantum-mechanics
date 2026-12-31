# Review of unmatched arXiv citations

The [catalog](../literature/README.md) contained 40 unresolved arXiv
identifiers across 46 mentions when it reached 6,761 editions. We compared
each reference and its context with article titles, authors and abstracts.
We found a likely match for every mention. The [proposed corrections](../literature/corrections.json)
leave the source text, citation links and counts unchanged.

| Replay | Unmatched IDs | Citation rows | Mentions reviewed | Distinct proposed articles |
| --- | ---: | ---: | ---: | ---: |
| Original 1,191 editions | 6 | 6 | 6 | 6 |
| Expanded 2,042 editions | 27 | 31 | 32 | 28 |
| With the journal and archived editions, 3,194 | 32 | 36 | 37 | 33 |
| With the proof archive, 3,543 | 33 | 37 | 38 | 34 |
| With the many-body archive, 5,356 | 39 | 44 | 45 | 40 |
| With lecture notes and research datasets, 5,477 | 39 | 44 | 45 | 40 |
| With archived physics preprints, 6,761 | 40 | 45 | 46 | 41 |

One identifier refers to two different papers. On
[page 147 of Daniel Harlow's lectures](https://arxiv.org/pdf/1409.1231v5#page=147),
references 192 and 193 both print `arXiv:1504.0553`. Both have M. Dodelson
and E. Silverstein as authors. The [archived bibliography][harlow-pair]
confirms the repetition. The [two complete citations in Polchinski's
lectures][polchinski-pair] distinguish the papers by title.

| Reference | Title | Proposed article |
| --- | --- | --- |
| 192 | Longitudinal nonlocality in the string S-matrix | [1504.05537](https://arxiv.org/abs/1504.05537) |
| 193 | String-theoretic breakdown of effective field theory near black hole horizons | [1504.05536](https://arxiv.org/abs/1504.05536) |

The catalog stores one citation row per identifier and passage. These two
mentions share a row. The review checks each mention's position, reference
number and text. A global substitution would misidentify one paper.

## An omitted hyphen in a legacy preprint

[Reference 10 in physics/0309076v1][baranov-ref] reads
`M. Baranov at al., arXiv:condmat/0201100 (2002)` in the archived text.
The [discussion citing references 9 and 10][baranov-context] concerns chromium's
magnetic dipole–dipole interactions in Bose–Einstein condensates.
[M. Baranov et al., *Ultracold dipolar gases – a challenge for experiments and theory*](https://arxiv.org/abs/cond-mat/0201100)
matches the first author, year, numeric ID and this specific application.
Its abstract explicitly discusses condensation in dipolar Bose gases.
The proposal restores the archive hyphen for this occurrence alone. The original
reference and citation row remain unchanged.

[baranov-ref]: https://github.com/nelsonco/phys_categorizer/blob/3f80e330546e4123b900d7ed19a7e2f39d14340d/physics/physics.atom-ph/0309076v1.txt#L885
[baranov-context]: https://github.com/nelsonco/phys_categorizer/blob/3f80e330546e4123b900d7ed19a7e2f39d14340d/physics/physics.atom-ph/0309076v1.txt#L88-L89

## Seven mentions in the many-body archive

The [many-body editions](ManyBody.md) supply two occurrences of
`2604.2337`. Both point to the **same work**. The papers give different
titles. The first describes Lorentz RNN/GRU and Poincaré RNN in
[its discussion of reference 13](https://arxiv.org/html/2606.25600v1#S1.p1.1).
Those are exactly the additions described by Dao's abstract. The second
prints the indexed title. This evidence supports the common target
without inferring when a title changed.

| Source | Printed ID | Proposed article | Evidence |
| --- | --- | --- | --- |
| [1105.1374, line 600][mc] | `0804.25090` | [0804.2509](https://arxiv.org/abs/0804.2509) | Reference 30 names McCulloch. It concerns infinite one-dimensional systems. [Another paper](https://arxiv.org/html/2203.07321v3#bib.bib76) pairs the author with the four-digit suffix. |
| [1607.03228, line 3186][li] | `1601.0216` | [1601.02165](https://arxiv.org/abs/1601.02165) | T. Li's 2016 kagome spin-liquid study appears beside a detached 5. The discussion of the U(1) Dirac liquid and a [separate complete citation](https://arxiv.org/html/2609.11745v1#bib.bib77) support this reading. |
| [2102.12142, line 486][huang] | `2106.1267` | [2106.12627](https://arxiv.org/abs/2106.12627) | Huang, Kueng, Torlai, Albert and Preskill in order, cited for learning in quantum many-body systems. |
| [2505.22083v4, reference 5](https://arxiv.org/html/2505.22083v4#bib.bib5) | `1902.0405` | [1902.04057](https://arxiv.org/abs/1902.04057) | The five authors and autoregressive variational model agree. The title reverses the order of "quantum" and "many-body". [Another bibliography](https://arxiv.org/html/2506.01891v4#bib.bib15) supplies the full ID. |
| [2606.25600v1, reference 13](https://arxiv.org/html/2606.25600v1#bib.bib13) and [2609.26032v2, reference 18](https://arxiv.org/html/2609.26032v2#bib.bib18) | `2604.2337` | [2604.24337](https://arxiv.org/abs/2604.24337) | H. L. Dao's hyperbolic recurrent quantum states, as described above. |
| [2611.14006v1, reference 5](https://arxiv.org/html/2611.14006v1#bib.bib20) | `Quant-Ph/0607151` | [quant-ph/0607151](https://arxiv.org/abs/quant-ph/0607151) | Ben Rudiak-Gould's sum-over-histories paper. The author and title confirm the lower-case archive name. |

Line numbers refer to the pinned extracted text. A malformed identifier
could originate in the manuscript, in typesetting or in extraction.

[mc]: https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/1105.1374.txt#L600
[li]: https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/1607.03228.txt#L3186
[huang]: https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/2102.12142.txt#L486

## A shortened identifier in the proof archive

The [bibliography of 2506.23098v1, line 3242][avila] prints
`arXiv:2307.1107`. The author, year and full title match
[Artur Avila's 2307.11071](https://arxiv.org/abs/2307.11071).
The [local use of the citation][avila-context] concerns almost reducibility
of subcritical analytic cocycles, consistent with the abstract. The
proposal restores the missing final digit for this occurrence only.

## Five additional journal references

All five new unmatched spellings in the [journal inventory](../sources/journal.tsv)
omit a hyphen in a legacy subject name. Each numbered reference names the
matching authors and title. The arXiv abstract independently confirms the
topic. Only the proposed article identity is recorded. The surrounding
bibliography and its original spelling remain available in the reader.

| Journal PDF and reference | Printed identifier | Proposed article | Additional evidence |
| --- | --- | --- | --- |
| [p8, 24](https://doi.org/10.1038/srep00302) | `quantph/0011046` | [quant-ph/0011046](https://arxiv.org/abs/quant-ph/0011046) | Gács's *Quantum Algorithmic Entropy* has a June 2001 revision consistent with the cited year. |
| [p8, 38](https://doi.org/10.1038/s41598-019-39832-9) | `quantph/0507223` | [quant-ph/0507223](https://arxiv.org/abs/quant-ph/0507223) | The same reference prints the canonical URL for Herreño-Fierro and Luthra's two-qutrit paper. |
| [p8, 24](https://doi.org/10.1038/s41598-019-46729-0) | `quantph/0001106` | [quant-ph/0001106](https://arxiv.org/abs/quant-ph/0001106) | The reference also prints the hyphenated ID for Farhi et al. [Reference 51](https://arxiv.org/html/2401.01246v7#bib.bib51) independently cites it. |
| [p10, 32](https://doi.org/10.1038/s41598-019-54594-0) | `quantph/0403133` | [quant-ph/0403133](https://arxiv.org/abs/quant-ph/0403133) | Renner and Koenig's numbered entry includes both spellings. |
| [p15, 53](https://doi.org/10.1038/s41598-019-56849-2) | `condmat/0211635` | [cond-mat/0211635](https://arxiv.org/abs/cond-mat/0211635) | The title *Conductance of a hydrogen molecule* and five surnames agree, allowing for the spelling of Schön. |

The reader already counts the correct URL in reference 38. The proposed
match for its other spelling is a separate observation and adds no citation
edge.

## Matches from the 2,042-edition replay

The two lecture bibliographies repeatedly omit the last digit of modern
five-digit sequence numbers. The table gives PDF pages and numbered entries
in [Harlow, version 5][harlow] (H) and [Mark Van Raamsdonk, version 1][van]
(V). The shortened forms also appear in the archived [H bibliography][harlow-bbl]
and [V bibliography][van-bbl]. Each match uses the reference text and the
catalog record. The registry also cites a second local source with the full
identifier for 16 of the 22 newly proposed articles.

| Page and reference | Printed ID | Proposed article | Author and subject |
| --- | --- | --- | --- |
| H 142, 106 and V 76, 68 | `1503.0623` | [1503.06237](https://arxiv.org/abs/1503.06237) | Pastawski et al., holographic quantum error-correcting codes |
| V 75, 53 | `1503.0882` | [1503.08825](https://arxiv.org/abs/1503.08825) | Papadodimas and Raju, state dependence in a black hole interior |
| V 76, 75 | `1505.0551` | [1505.05515](https://arxiv.org/abs/1505.05515) | Czech et al., integral geometry and holography |
| V 76, 70 | `1505.0783` | [1505.07839](https://arxiv.org/abs/1505.07839) | Bao et al., holographic entropy cone |
| H 146, 167 | `1506.0133` | [1506.01337](https://arxiv.org/abs/1506.01337) | Marolf and Polchinski, Born rule violations in state-dependent horizons |
| V 75, 59 | `1506.0619` | [1506.06195](https://arxiv.org/abs/1506.06195) | Casini et al., mutual information and the F-theorem |
| V 75, 65 | `1508.0089` | [1508.00897](https://arxiv.org/abs/1508.00897) | Lashkari and Van Raamsdonk, canonical energy and quantum Fisher information |
| V 73, 25 | `1511.0517` | [1511.05179](https://arxiv.org/abs/1511.05179) | Faulkner et al., shape dependence of entanglement entropy |
| V 76, 78 | `1601.0169` | [1601.01694](https://arxiv.org/abs/1601.01694) | Hayden et al., random tensor networks |
| V 74, 47 | `1601.0541` | [1601.05416](https://arxiv.org/abs/1601.05416) | Dong, Harlow and Wall, entanglement wedge reconstruction |
| V 76, 76 | `1604.0311` | [1604.03110](https://arxiv.org/abs/1604.03110) | Czech et al., stereoscopic view of the bulk |
| V 75, 66 | `1605.0107` | [1605.01075](https://arxiv.org/abs/1605.01075) | Lashkari et al., gravitational positive energy theorems |
| V 74, 37 | `1605.0939` | [1605.09396](https://arxiv.org/abs/1605.09396) | Radičević, entanglement entropy and duality |
| V 76, 77 | `1606.0330` | [1606.03307](https://arxiv.org/abs/1606.03307) | de Boer et al., causal diamonds |
| V 75, 58 | `1607.0039` | [1607.00390](https://arxiv.org/abs/1607.00390) | Casini et al., the g-theorem |
| V 74, 38 | `1607.0390` | [1607.03901](https://arxiv.org/abs/1607.03901) | Harlow, Ryu–Takayanagi formula and quantum error correction |
| V 73, 27 | `1607.0750` | [1607.07506](https://arxiv.org/abs/1607.07506) | Dong, Lewkowycz and Rangamani, covariant holographic entanglement |
| V 74, 36 | `1608.0204` | [1608.02040](https://arxiv.org/abs/1608.02040) | Lin, a toy model of entwinement |
| V 76, 74 | `1608.0510` | [1608.05101](https://arxiv.org/abs/1608.05101) | Mezei and Stanford, entanglement spreading |

Two titles differ across versions. In reference 53, "Remarks" appears in
place of "Comments". [A second bibliography][papadodimas] confirms the
authors, journal coordinates and full number. In reference 47, an
[independent TeX citation][dong] pairs the shorter AdS/CFT title with the
full identifier for the paper on reconstruction within the entanglement wedge.

**An omitted zero.** [Berry et al., page 7, reference 17][berry] prints
`arXiv: 1706.0023`. The six surnames in order are Babbush, Wiebe, McClean,
McClain, Neven and Chan. They match [1706.00023](https://arxiv.org/abs/1706.00023),
*Low Depth Quantum Simulation of Electronic Structure*. Page 1 cites this
group of papers in the context of time evolution of fermionic systems.
Appending a digit to the printed string would miss the paper.

## Original six identifiers and their additional PDF occurrences

Each unmatched identifier in the base replay occurred once. Three also
appear in companion PDFs in the expanded replay. The two `v2` spellings
below are transcribed as printed. The metadata cannot confirm the version
number in either case.

| Verbatim occurrence | Pinned source | Proposed article |
| --- | --- | --- |
| `arXiv: 0701.0401` | [1105.4326, line 709][norsen] and [PDF p12](https://arxiv.org/pdf/1105.4326v1#page=12) | [0707.0401](https://arxiv.org/abs/0707.0401) |
| `arXiv:1810.0993v2` | [2112.02444, lines 1730–1731][inflation] and [PDF p26](https://arxiv.org/pdf/2112.02444v1#page=26) | [1810.09934](https://arxiv.org/abs/1810.09934) |
| `arXiv:2405.1228` | [2501.06816v2, #bib.bib87][qin] | [2405.12288](https://arxiv.org/abs/2405.12288) |
| `arXiv:hep-ex/0109166` | [hep-ph/0508097, lines 2417–2423][collider] | [hep-ph/0109166](https://arxiv.org/abs/hep-ph/0109166) |
| `arXiv: quant--ph/0006043v2` | [quant-ph/0604079, lines 1485–1487][simon] | [quant-ph/0006043](https://arxiv.org/abs/quant-ph/0006043) |
| `arXiv: quant-ph/0811081` | [1206.1084, lines 4569–4570][valentini] and [PDF p84](https://arxiv.org/pdf/1206.1084v3#page=84) | [0811.0810](https://arxiv.org/abs/0811.0810) |

**Bell's local causality.** The bibliography gives T. Norsen and the exact title
*J.S. Bell's Concept of Local Causality*. Travis Norsen's abstract discusses
Bell's mathematical formulation of local causality and the role of beables.
The [citing discussion][norsen-context] uses both ideas. The July 2007 record
also carries [DOI 10.1119/1.3630940](https://doi.org/10.1119/1.3630940).

**Inflation.** J. Alberto Vazquez, Luis E. Padilla and Tonatiuh Matos match
all three credited authors of *Inflationary Cosmology: From Theory to
Observations*. The [citing passage][inflation-context] recommends a review
after discussing the horizon and flatness problems. The abstract explicitly
addresses both. The printed identifier lacks the final digit `4`.

**Anyonic statistics.** Yi Qin, Ching Hua Lee and Linhu Li match all three
authors. The title agrees up to capitalization. Their abstract describes how
anyonic statistics can suppress or reverse boundary accumulation. This fits
the [discussion of interacting non-Hermitian systems][qin-context]. The
[archived HTML][qin-raw] ends the identifier one `8` short.

**Linear collider report.** The [table caption][collider-context] refers to
working group reports. Its bibliography entry groups three reports together.
Only the last names the ACFA Linear Collider Working Group. That group is the
catalog author of *Particle Physics Experiments at JLC*, whose abstract identifies
it as the ACFA report. The digits agree under `hep-ph`. The group credit is
confirmed, although the metadata does not list the individual K. Abe.

**Kochen–Specker tests.** The [citing paragraph][simon-context] names Simon,
Brukner and Zeilinger and discusses the robustness of the Kochen–Specker
paradox. Their *Hidden-variable theorems for real experiments* addresses
finite experimental precision. The metadata update date, 28 March 2001,
matches the date in the bibliography. The source doubles the archive hyphen.

**Valentini's contribution to an edited volume.** The bibliography names
S. W. Saunders and colleagues, while the [citation key][valentini-context]
names Valentini in a discussion of de Broglie and Bohm. Antony Valentini's
*De Broglie-Bohm Pilot-Wave Theory: Many Worlds in Denial?* discusses the
pilot-wave theory and nonequilibrium. The decisive evidence is in the
[archived metadata][geiger]. Its `comments` field names *Everett and his
Critics*, the Saunders editors, Oxford University Press and the prospective
year 2009, exactly as cited. The proposed link identifies Valentini's paper.
The comment reflects the publication plan at the time of submission.

## Recheck offline

After [loading the metadata and texts](../literature/README.md#reproduce-the-indexed-collection)
and retaining the cached `quant-ph.tsv.xz`, run from the repository root

```sh
python3 -m literature.corrections
python3 -m unittest literature.tests.test_corrections
```

The [read-only check](../literature/corrections.py) compares each
[proposal](../literature/corrections.json) with the unresolved passage, stored
file digest, nearby citation context, article title, authors and abstract.
It checks the Simon and Gács update dates and reads the Valentini comment from the
SHA-256-verified metadata shard. Additional unmatched mentions appear in
`outside_review`. Entries for editions absent from the local catalog appear
in `not_loaded`. No proposal is applied. TeX links identify the archived
reformatted files, which can differ from the originally submitted manuscripts.

When the text index contains a subset of the metadata, point the checker
at a separate full catalog. Both databases open read-only.

```sh
python3 -m literature.corrections --db subset.sqlite --metadata-db literature/.cache/quantum.sqlite
```

The earlier 2,042-edition test subset lacked four ordinary archive identifiers.
The full catalog's category checks already handle `math.AT/9811037`,
`math.CT/0702535`, `math.DG/0405068` and `math.GT/9807016` under `math/`.
The checker reports these in `covered_by_supplemental_metadata` when needed
and excludes them from the correction proposals.

[harlow]: https://arxiv.org/pdf/1409.1231v5
[van]: https://arxiv.org/pdf/1609.00026v1
[berry]: https://arxiv.org/pdf/1711.10460v3#page=7
[harlow-bbl]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1409.1231v5/jerusalemarxivv5.bbl#L495-L499
[van-bbl]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1609.00026/Lectures.bbl#L122-L135
[harlow-pair]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1409.1231v5/jerusalemarxivv5.bbl#L915-L922
[polchinski-pair]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1609.04036/1609.04036.tex#L1215-L1222
[papadodimas]: https://arxiv.org/pdf/1607.03901v2#page=59
[dong]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1609.01287/hee-arxiv-bibliography.tex#L1172-L1175

[avila]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/180681/source0.tex#L3242
[avila-context]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/180681/source0.tex#L2721-L2723
[norsen]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1105.4326/superqms_rev.tex#L709
[norsen-context]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1105.4326/superqms_rev.tex#L237-L240
[inflation]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/2112.02444/CPP3r.tex#L1730-L1731
[inflation-context]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/2112.02444/CPP3r.tex#L1026-L1030
[qin]: https://arxiv.org/html/2501.06816v2#bib.bib87
[qin-context]: https://arxiv.org/html/2501.06816v2#S1.p4.1
[qin-raw]: https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2501.06816.html#L1492-L1495
[collider]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0508097/collider-2005.tex#L2417-L2423
[collider-context]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0508097/collider-2005.tex#L260-L265
[simon]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0604079/K-C3.tex#L1485-L1487
[simon-context]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0604079/K-C3.tex#L1008-L1009
[valentini]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1206.1084v3/Overview_of_Bohmian_Mechanics_second_edition.tex#L4569-L4570
[valentini-context]: https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1206.1084v3/Overview_of_Bohmian_Mechanics_second_edition.tex#L264
[geiger]: https://github.com/staeiou/arxiv_archive/blob/f043eb1d71da6ed2fb9eac63ab8707359ff606ea/processed_data/20200101/per_category/quant-ph.tsv.xz
