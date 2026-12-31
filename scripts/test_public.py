"""The scanner reads the index and never echoes a secret in diagnostics."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts import check_public as check


class PublicFilesTest(unittest.TestCase):
    def test_normal_sources(self):
        for name in ["QM/Wave.lean", "README.md", ".github/workflows/verify.yml",
                     ".github/CODEOWNERS", "sources/articles.tsv", "LICENSE", "NOTICE"]:
            self.assertIsNone(check.path_error(name, "100644"), name)
        self.assertIsNone(check.content_error("lemma ψ₁ := rfl\n".encode()))

    def test_local_files_even_when_misnamed(self):
        for name in ["backup.pdf", "sources/.cache/pages.json", ".env.local",
                     "credentials.json", "data.sqlite", "a.tar.gz", "corpus/book.md",
                     "bad\nname.lean", "../home/config.json"]:
            self.assertIsNotNone(check.path_error(name, "100644"), name)
        for mode in ["120000", "160000"]:
            self.assertIsNotNone(check.path_error("README.md", mode))
        for data in [b"%PDF-1.7", b"SQLite format 3\x00", b"\xff", b"z" * (check.MAX_BYTES + 1),
                     "example\u202e".encode(), b"version https://git-lfs.github.com/spec/v1"]:
            self.assertIsNotNone(check.content_error(data))

    def test_synthetic_credentials(self):
        for sample in ["ghp_" + "x" * 36, "github_pat_" + "y" * 60,
                       "-----BEGIN " + "OPENSSH PRIVATE KEY-----",
                       "https://user" + ":pw@example.invalid/repo",
                       "Authorization: Bearer " + "b" * 24,
                       '{"password":"' + "p" * 16 + '"}']:
            self.assertIsNotNone(check.content_error(sample.encode()))

    def test_staged_not_worktree(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)

            def git(*args):
                subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

            git("init", "-q")
            file = root / "README.md"
            sample = "ghp_" + "Z" * 36
            file.write_text(sample)
            git("add", "README.md")
            file.write_text("safe copy")
            count, issues = check.check_index(root)
            self.assertEqual(count, 1)
            self.assertIn("service token", issues[0])
            self.assertNotIn(sample, issues[0])
            git("add", "README.md")
            file.write_text(sample)
            self.assertEqual(check.check_index(root), (1, []))

    def test_oversize_preserves_following_record(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            (root / "a.md").write_bytes(b"a" * (check.MAX_BYTES + 1))
            (root / "b.md").write_text("safe")
            subprocess.run(["git", "add", "a.md", "b.md"], cwd=root, check=True)
            count, issues = check.check_index(root)
            self.assertEqual(count, 2)
            self.assertEqual(len(issues), 1)
            self.assertIn("oversize", issues[0])
