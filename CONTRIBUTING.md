# Contributing

Start with the [open tasks](https://github.com/alexcarterhq/quantum-mechanics/issues?q=is%3Aissue%20is%3Aopen%20label%3Aagent-ready)
and [reservation instructions](AGENTS.md). You can use them with or without
an agent. Run `python3 scripts/tasks.py list` with an authenticated GitHub
CLI to see available work in priority order. Reservations use issue comments
and expire after 24 hours. Review any agent's changes yourself before sharing.

Add a [prediction](tests/Predictions.lean), correct a source reference
or prove a result under weaker assumptions. Reviews, counterexamples and
independent calculations also help. Check the [theorem index](literature/Claims.md)
first. For a larger proof, open an issue with the physical question, proposed
Lean signature and prerequisites.

Follow the [code of conduct](CODE_OF_CONDUCT.md). [Report security issues privately](SECURITY.md).

## Test a change

Fork the repository and branch from `main`. Install Elan, Git, Poppler
and Python 3.11 or later. Elan reads [lean-toolchain](lean-toolchain).
Run these commands in the repository root without a literature database.

```sh
lake exe cache get
lake build QM.Measurement
python3 -m unittest discover -v
python3 scripts/verify.py
```

Replace `QM.Measurement` with your module. The last command checks the full
library and reruns the Python tests. Use `python3 scripts/verify.py --replay`
for independent kernel replay. The `--corpus` checks require a
[local literature database](literature/README.md).

## Document the physics

State the units, normalization, operator domains and boundary conditions.
Separate assumptions from conclusions. Include a limiting case or prediction
that would catch a sign error, a missing factor of two or a convention change.

Start each new file with `module`. Import only the prerequisites. Add one
`public import` to [QM.lean](QM.lean). Keep `autoImplicit = false` and make
hypotheses explicit. Lean's kernel must check every proof. The audit allows
only `propext`, `Quot.sound` and `Classical.choice`, including in dependencies.

Link major results to named theorems in [checklist.json](checklist.json).
For source claims, give the edition or revision, exact passage and theorem
hypotheses. Explain where the models differ. Keep [claims.json](literature/claims.json)
and the [rendered index](literature/Claims.md) in sync.

## Check what you staged

Run both checks after staging your changes and before committing.

```sh
git diff --cached --check
python3 scripts/check_public.py
```

The second command reads every file in Git's index, even if you edited a
file again after staging it. It flags common credential patterns, local data
directories, symlinks, oversized files and unsupported file types.

Review every commit before pushing. The scanner can miss secrets. It skips
commit history and untracked files and cannot determine redistribution rights.

## Open a pull request

Target `main`. List the checks you ran, their results and any checks you skipped.
Use small synthetic test files. Leave papers, book scans, databases, logs,
environment files and credentials out of commits.

Only submit material you have the right to contribute. The project licenses
original contributions under [Apache-2.0](LICENSE). Keep the credits and
modification notes for adapted material. See [NOTICE](NOTICE).

## Before pushing

Run `git diff --cached --check` and `python3 scripts/check_public.py` after
staging. The latter scans the complete Git index, including blobs whose
working copies changed after staging. It flags common token patterns,
unsupported file types, symlinks, oversized files and local data directories.
Review every commit in the branch as well. The script can miss credentials
and does not inspect history, untracked files or the legal status of text.

## Maintainer review

Review the entire diff before approving a workflow run or running code
locally. Check manifests, imports, build settings, verification scripts
and workflows. Run unfamiliar code in a disposable environment without
secrets.

Compare the theorem with its source even if the tests pass. Flag weakened
checks and implicit assumptions. Resolve discussions and obtain maintainer
review before merging. [CODEOWNERS](.github/CODEOWNERS) requests reviews.
Branch settings determine whether GitHub requires approval.

## Maintain the queue

Give each independent task a question, relevant files, required tools,
expected evidence, checks and a useful stopping point. Search for duplicates
and open PRs first. Apply exactly one label from each row.

| Category | Options |
| --- | --- |
| Priority | `P1` first, `P2` next, `P3` follow-up |
| Tools | `lean`, `python`, `documentation` |
| Scope | `size:S`, `size:M`, `size:L` |

Add `agent-ready` only once prerequisites are available. Remove it while an
issue is blocked. Check the linked PR against the acceptance criteria before
closing. Split remaining work into independent issues when appropriate.
