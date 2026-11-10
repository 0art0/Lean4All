"""Regression tests for omissions and stale artifacts in the build audit."""

import hashlib
import importlib.util
from pathlib import Path
import tempfile
import unittest


SPEC = importlib.util.spec_from_file_location(
    "build_coverage", Path(__file__).resolve().parents[1] / "check-build-coverage.py")
COVERAGE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(COVERAGE)


class BuildCoverageTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.local_targets = " ".join(sorted(set(COVERAGE.LOCAL.values())))
        self.write("Makefile", "all: core\ncore:\n\t$(MAKE) -C core\n"
                   f"all-local: all {self.local_targets}\n")
        self.manifest = "core/_RocqProject.in"
        self.source = "core/theories/One.v"
        self.write(self.manifest, "-R theories Example\ntheories/One.v\n")
        for name in [self.source, *COVERAGE.LOCAL, *COVERAGE.EXTERNAL]:
            self.write(name, "Definition one := 1.\n")

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def errors(self, **kwargs):
        return COVERAGE.inspect(self.root, **kwargs)[2]

    def artifact(self, name):
        path = self.root / name
        path.with_suffix(".vo").touch()
        digest = hashlib.md5(path.read_bytes()).hexdigest()
        path.with_name("." + path.stem + ".aux").write_text(
            f'COQAUX1 {digest} {path}\n0 0 vo_compile_time "0.1"\n')

    def test_complete_registration_and_generated_manifest(self):
        # Generated copies must not be mistaken for duplicate registration.
        self.write("core/_RocqProject", (self.root / self.manifest).read_text())
        self.assertEqual(self.errors(), [])

    def test_new_source_needs_registration(self):
        self.write("core/theories/Forgotten.v", "Definition forgotten := 0.\n")
        self.assertIn("unregistered source: core/theories/Forgotten.v", self.errors())

    def test_duplicate_and_missing_source(self):
        self.write(self.manifest, "theories/One.v\ntheories/One.v\ntheories/Missing.v\n")
        errors = self.errors()
        self.assertTrue(any(e.startswith("duplicate registration:") for e in errors))
        self.assertIn("missing source: core/theories/Missing.v", errors)

    def test_project_must_be_reachable_from_all(self):
        path = self.root / "Makefile"
        path.write_text(path.read_text().replace("all: core", "all:"))
        self.assertIn(f"project absent from make all: {self.manifest}", self.errors())

    def test_local_target_must_be_reachable(self):
        path = self.root / "Makefile"
        path.write_text(path.read_text().replace(f"all {self.local_targets}", "all"))
        self.assertEqual(len(self.errors()), len(COVERAGE.LOCAL))

    def test_build_artifacts_and_source_changes(self):
        self.assertIn(f"no successful build for current source: {self.source}",
                      self.errors(built=True))
        self.artifact(self.source)
        self.assertEqual(self.errors(built=True), [])
        self.write(self.source, "Definition one := 2.\n")
        self.assertIn(f"no successful build for current source: {self.source}",
                      self.errors(built=True))

    def test_local_artifacts_and_incomplete_compile(self):
        for name in [self.source, *COVERAGE.LOCAL]:
            self.artifact(name)
        self.assertEqual(self.errors(built=True, local=True), [])
        path = self.root / "pipeline/.Inputs.aux"
        path.write_text(path.read_text().splitlines()[0] + "\n")
        self.assertIn("no successful build for current source: pipeline/Inputs.v",
                      self.errors(built=True, local=True))


if __name__ == "__main__":
    unittest.main()
