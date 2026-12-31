# Contributing

A good first contribution is a small prediction in [tests/Predictions.lean](tests/Predictions.lean),
a corrected source locator, or a proof that removes a hypothesis. For a larger
result, open an issue with the physical question, the proposed Lean signature
and any prerequisites. Check [the theorem index](literature/Claims.md) first.

## Develop on a branch

Fork the repository, create a topic branch from `main` and open a pull request
against `main`. Anyone can review a proposed statement, reproduce a calculation
or suggest a counterexample. Follow the [code of conduct](CODE_OF_CONDUCT.md).
For sensitive reports use [SECURITY.md](SECURITY.md).

Use Elan with the pinned `lean-toolchain` and Python 3.11 or later. With Git
and Poppler installed, the following checks work without a literature database.

```sh
lake exe cache get
lake build QM.Measurement
python3 -m unittest discover -v
python3 scripts/verify.py
```

Replace `QM.Measurement` with your module for a quick iteration. Run
`python3 scripts/verify.py --replay` for a full kernel replay. See the
[literature instructions](literature/README.md) for the separate local
`--corpus` checks. Say which checks ran, including failures or skipped steps.

## Review the physics as well as the proof

* State units, normalization, domain and boundary conditions. Distinguish a
  model assumption from a consequence, especially for unbounded operators.
  Include a limiting case or a small prediction that would catch a sign,
  factor of two or convention error.
* Start a file with `module`, import the minimum prerequisites and add one
  `public import` in [QM.lean](QM.lean). Keep `autoImplicit = false`. Use
  explicit hypotheses and kernel-checked proofs. The audit permits only
  `propext`, `Quot.sound` and `Classical.choice` as transitive axioms.
* Link major results to named theorems in [checklist.json](checklist.json).
  For source claims, give an edition or revision, a precise locator and the
  hypotheses of the proved statement. A mathematical analogy or a different
  model needs an explicit qualification. Keep [the ledger](literature/claims.json)
  and its rendered index consistent.
* Use small synthetic fixtures in tests. Keep papers, book scans, databases,
  logs, environment files and credentials out of commits. Include only
  material that you can contribute under the applicable terms. Original
  contributions use [Apache-2.0](LICENSE). Preserve credits and modification
  notes for adapted material. See [NOTICE](NOTICE).

## Before pushing

Run `git diff --cached --check` and `python3 scripts/check_public.py` after
staging. The latter scans the complete Git index, including blobs whose
working copies changed after staging. It flags common token patterns,
unsupported file types, symlinks, oversized files and local data directories.
Review every commit in the branch as well. The script can miss credentials
and does not inspect history, untracked files or the legal status of text.

## Maintainer review

Read the diff including manifests, imports, build configuration, verification
scripts and workflow changes before running contributed code. Run unfamiliar
code only in a disposable environment with no secrets. Review the statement
and its source independently of the test results. Request changes for weakened
checks or hidden assumptions. Resolve discussions and obtain maintainer review
before merging. Ownership rules request review. Their enforcement depends on
GitHub branch settings.
