# Find a theorem by textbook section

The [concordance](../literature/concordance.json) links 30 textbook sections
to 54 Lean theorems. The 19 readings cover the textbooks by Dirac, Shankar
and Landau–Lifshitz. Each reading gives the physical setup, assumptions and
result. It also explains where the theorem and the text differ.

Search by section or theorem with Python 3.11 or later. Both searches work
offline without an article database.

## Look up hydrogen by section or theorem

Run these commands from the project root or the extracted reader directory.

```sh
python3 -m literature.concordance --edition dirac4 --section 39
python3 -m literature.concordance --edition shankar2 --chapter 13
python3 -m literature.concordance --edition shankar2 --section 13.2 --types
python3 -m literature.concordance --theorem QM.Coulomb.bound_subspace
```

The entry for Dirac §39 links the energy formula to the [proof of quantization](../QM/Coulomb/Quantization.lean).
Lean indexes levels starting at `n = 0`, so the principal quantum number is
`N = n + 1`. The attractive Hamiltonian requires positive coupling. The proof
must also exhibit a nonzero vector in the operator domain with that energy.

The entry for Shankar 13.2 links to [the multiplicity construction](../QM/Coulomb/Hydrogen.lean).
For every positive principal number, the Hamiltonian acts by −Ry/N² on
a subspace of dimension N². The [exhaustion proof](../QM/Coulomb/Multiplicity.lean)
identifies this subspace with the full eigenspace. The spinless degeneracy
is therefore exactly N².

The reverse query for `QM.Coulomb.bound_subspace` returns Shankar 13.2,
`chapter13.tex` lines 150–180, and Lean's type for that particular theorem.
Use `--theorem QM.Coulomb.multiplicity` for the exact count or
`--theorem QM.Coulomb.levels_orthogonal` for distinct levels. For the
[minimum energy](../QM/Coulomb/Ground.lean) of arbitrary unit vectors in
the operator domain, use `--theorem QM.Coulomb.ground_variational`.

## Reading the references

| Edition key | Section numbers | Examples in this concordance |
| --- | --- | --- |
| `dirac4` | Printed section numbers across the revised fourth edition | §24 uncertainty, §29 stationary states, §30 free motion, §34 oscillator, §37 spin, §39 hydrogen |
| `shankar2` | Chapter then section within the chapter | 4.1 measurement, 5.2 square well, 9.3 Gaussian, 10.3 exchange, 13.2 hydrogen degeneracy, 14.4 spin dynamics, 17.3 degenerate perturbation |
| `landau3` | Chapter then section within the chapter | 2.7 density matrix, 3.9 transmission, 4.2 angular momentum, 5.5 hydrogen, 6.1 stationary perturbation, 8.2 spin |

In the latter two editions, `--chapter 9 --section 3` and `--section 9.3`
are equivalent. The chapter is required because section numbers repeat.
Theorem names must match exactly, including the namespace. Combine
filters to narrow a reading or add `--topic` for a case-insensitive
substring of a reading title, key or verified section cue.

```sh
python3 -m literature.concordance --topic uncertainty
python3 -m literature.concordance --edition landau3 --section 6.1 --types
python3 -m literature.concordance --theorem QM.Perturbation.firstOrder_energy --json
```

The last example gives the energy derivative for a bounded linear perturbation.
The theorem assumes an eigenvector branch that satisfies the local
eigen-equation, varies continuously at zero and has unit norm there.
You still need to construct that branch.

## Evidence and checks

The [structural inventory](Classics.md) records 333 section markers.
It identifies particular transcriptions by revision and chapter digest.
The references here use the chapter files' line numbers. They were not
collated with publisher copies. A section can motivate a special case or
a stronger domain statement. The concordance records those differences.
It makes no claim that a book proves each corresponding Lean theorem.

The [reader](../literature/concordance.py) checks the inventory digest
and verifies that every reviewed topic cue occurs in its designated
section record. Cues help locate a section. A cue by itself never creates
a theorem link. An empty query result means the concordance has no reviewed
match. The broader structural inventory remains available through
`python3 -m literature.classics`.

`--json` includes the precise edition revision, chapter SHA-256, section
bounds, cue, theorem module and printed type. The project checkout also
supplies current Lean source line numbers. In the standalone reader those
line numbers are null. The command returns status 0 for a match, 1 for
no match and 2 for invalid input or data.

```sh
python3 -m literature.concordance --check
python3 -m unittest literature.tests.test_concordance
```

After building the full Lean project, run the compiler check from the
project root.

```sh
python3 -m literature.concordance --lean-checks | lake env lean --stdin
```

The emitted module checks that each declaration is a theorem owned by
the specified module. For each entry it compares Lean's output for
`#check @theoremName` to the stored type, ignoring whitespace. The printer
can abbreviate proof terms with `⋯`. A toolchain or notation change can
require review of the printed form. The compiler check validates the
formal references. The correspondence with a textbook remains a reading
judgment.
