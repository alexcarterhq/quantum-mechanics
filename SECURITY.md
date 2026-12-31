# Security

Maintainers fix security issues on `main`. Treat unfamiliar repositories and
downloads as untrusted. Lean elaboration, Lake builds and Python imports
can all execute code.

## Report a vulnerability privately

Choose **Report a vulnerability** in the Security tab. If that option is
missing, open an issue asking only for a private channel. Never post
sensitive details, affected paths, reproduction steps or credentials in a
public issue. Revoke exposed credentials immediately through the issuer.

In private, identify the revision and component. Describe what you expected
and what happened. Include a minimal example with sensitive data removed.

Use the physics issue template for scientific errors with no security impact.

## Review contributions

* Use an isolated, patched environment with resource limits. Keep private
  keys, cloud credentials, personal directories and repository write access
  out of that environment. Use GitHub-hosted runners for public pull requests.
* Avoid privileged workflows for code from forks. Give workflow tokens
  read-only access. Before you run a change, review dependencies, actions,
  cache inputs, parsers, file paths, subprocesses and proof checks.
* Parse research files locally under an unprivileged account. Do not compile
  downloaded TeX, run notebooks or import untrusted Python modules to extract
  text. Check the origin, version and digest. A matching digest confirms file
  identity. The file may still be unsafe.
* Check staged files and commit metadata before sharing a branch. Leave
  source text and private paths out of logs, issue reports and test data.
