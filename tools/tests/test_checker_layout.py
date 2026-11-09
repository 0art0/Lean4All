"""Check legacy/new load paths and their actual Rocq module identities."""

import importlib.util
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location(
    "checker_layout", Path(__file__).resolve().parents[1] / "checker_layout.py")
LAYOUT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(LAYOUT)


class CheckerLayoutTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def write(self, name, text):
        target = self.root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
        return target

    def test_flat_baseline(self):
        self.write("safechecker/_RocqProject.in", "-R theories MetaRocq.SafeChecker\n")
        self.assertEqual(LAYOUT.checker_flags(self.root), [
            "-R", str(self.root / "safechecker/theories"), "MetaRocq.SafeChecker"])

    def test_manifest_is_the_source_of_load_paths(self):
        self.write("safechecker/_RocqProject.in",
                   "# -R bogus Ignored\n-R theories/normal MetaRocq.SafeChecker\n"
                   "-R ../utils/theories MetaRocq.Utils\n"
                   "-R theories/typed MetaRocq.SafeChecker\n"
                   "-R theories/untyped MetaRocq.UntypedSafeChecker\n")
        self.assertEqual(LAYOUT.checker_flags(self.root, "../safechecker/theories"), [
            "-R", "../safechecker/theories/normal", "MetaRocq.SafeChecker",
            "-R", "../safechecker/theories/typed", "MetaRocq.SafeChecker",
            "-R", "../safechecker/theories/untyped", "MetaRocq.UntypedSafeChecker"])

    def test_source_lookup_requires_unique_module(self):
        expected = self.write("safechecker/theories/typing/GuardChecker/Guard.v", "")
        self.assertEqual(LAYOUT.checker_source(self.root, "Guard"), expected)
        self.write("safechecker/theories/template/Guard.v", "")
        with self.assertRaises(ValueError):
            LAYOUT.checker_source(self.root, "Guard")

    @unittest.skipUnless(shutil.which("rocq"), "Rocq is needed for the namespace smoke test")
    def test_split_roots_preserve_qualified_imports(self):
        self.write("safechecker/_RocqProject.in",
                   "-R theories/normal MetaRocq.SafeChecker\n"
                   "-R theories/typed MetaRocq.SafeChecker\n"
                   "-R theories/untyped MetaRocq.UntypedSafeChecker\n")
        # The GuardChecker namespace occurs under more than one physical root.
        sources = [
            ("normal/Value.v", "Definition value : nat := 1.\n"),
            ("normal/GuardChecker/One.v", "Definition first : nat := 1.\n"),
            ("typed/GuardChecker/Two.v",
             "From MetaRocq.SafeChecker.GuardChecker Require Import One.\n"
             "Definition second := first.\n"),
            ("typed/Use.v",
             "From MetaRocq.SafeChecker Require Import Value.\n"
             "From MetaRocq.SafeChecker.GuardChecker Require Import One Two.\n"
             "Example same : MetaRocq.SafeChecker.Value.value = second.\n"
             "Proof. reflexivity. Qed.\n"),
            ("untyped/Neutral.v",
             "From MetaRocq.SafeChecker Require Import Value.\n"
             "Definition neutral := value.\n"),
            ("untyped/Check.v",
             "From MetaRocq.UntypedSafeChecker Require Import Neutral.\n"
             "Example retained : MetaRocq.UntypedSafeChecker.Neutral.neutral = 1.\n"
             "Proof. reflexivity. Qed.\n"),
        ]
        paths = [self.write("safechecker/theories/" + name, text)
                 for name, text in sources]
        for source in paths:
            subprocess.run(["rocq", "compile", *LAYOUT.checker_flags(self.root), str(source)],
                           check=True, capture_output=True, text=True)


if __name__ == "__main__":
    unittest.main()
