# Security

Security fixes target the current `main` branch. Treat Lean elaboration, Lake
builds, Python tools, Git repositories and downloaded documents as potentially
executable or untrusted inputs.

## Reporting privately

If the repository’s Security tab offers **Report a vulnerability**, use it for
a private report. If that option is unavailable, open an issue asking only for
a private reporting channel. Keep sensitive details, reproductions, affected
paths and credentials out of the public issue. For an exposed credential,
revoke it through the issuing service immediately.

In the private report identify the revision, affected component, expected and
observed behavior and a minimal sanitized reproduction. For a scientific error
with no security impact use the physics issue template instead.

## Reviewing contributions

* Prefer an isolated, patched environment with resource limits and no private
  keys, cloud credentials, mounted personal directories or write access to the
  repository. Use GitHub-hosted runners for public pull requests.
* Avoid privileged workflows for code from forks. Keep workflow token access
  read-only. Check changes to dependencies, actions, cache inputs, parsers,
  file paths, subprocesses and proof verification before running them.
* Parse research files locally under an unprivileged account. Do not compile
  downloaded TeX, execute notebooks or import untrusted Python modules to
  extract their text. Verify the expected origin, version and digest. A
  matching digest checks identity and makes no security guarantee.
* Check staged files and commit metadata before sharing a branch. Avoid
  including source text or private paths in logs, issue reports and fixtures.
