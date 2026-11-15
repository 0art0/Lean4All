"""Exercise the actual shell verdict helpers without a built checker."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
SCRIPT = (ROOT / "pipeline/run_tests.sh").read_text()
HELPERS = SCRIPT[SCRIPT.index("failures=0"):SCRIPT.index("\nreprint()")]
CHECKER = """#!/usr/bin/env python3
import os
from pathlib import Path
import sys

recheck = "--rocq" in sys.argv[1:]
prefix = "RECHECK" if recheck else "FIRST"
source, output = map(Path, sys.argv[-2:])
output.write_bytes(source.read_bytes())
print(os.environ.get(prefix + "_VERDICT", "ACCEPT"))
raise SystemExit(int(os.environ.get(prefix + "_CODE", "0")))
"""


class PipelineHarnessTests(unittest.TestCase):
    def expect(self, expected="ACCEPT", **settings):
        with tempfile.TemporaryDirectory(prefix="pipeline-harness-") as directory:
            root = Path(directory)
            (root / "tests/out").mkdir(parents=True)
            (root / "input.ndjson").write_text("fixture\n")
            checker = root / "checker.exe"
            checker.write_text(CHECKER)
            checker.chmod(0o755)
            script = ("TIME=\nLIMIT=5\n" + HELPERS +
                      '\nexpect fixture "" "' + expected + '" input.ndjson\n' +
                      '[ "$failures" -eq 0 ]\n')
            return subprocess.run(["sh", "-c", script], cwd=root,
                                  env={**os.environ, **settings},
                                  capture_output=True, text=True, timeout=15)

    def test_accept_and_accepted_fixpoint(self):
        result = self.expect()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_accept_text_with_bad_exit_is_a_failure(self):
        self.assertNotEqual(self.expect(FIRST_CODE="42").returncode, 0)

    def test_recheck_bad_exit_with_identical_bytes_is_a_failure(self):
        self.assertNotEqual(self.expect(RECHECK_CODE="42").returncode, 0)

    def test_rejected_recheck_with_identical_bytes_is_a_failure(self):
        self.assertNotEqual(self.expect(RECHECK_VERDICT="REJECT", RECHECK_CODE="1").returncode, 0)

    def test_recheck_verdict_and_exit_must_agree(self):
        self.assertNotEqual(self.expect(RECHECK_VERDICT="REJECT").returncode, 0)

    def test_extra_verdict_text_is_a_failure(self):
        self.assertNotEqual(self.expect(FIRST_VERDICT="unexpected ACCEPT").returncode, 0)

    def test_empty_verdict_is_a_failure(self):
        self.assertNotEqual(self.expect(FIRST_VERDICT="").returncode, 0)

    def test_expected_negative_verdicts_keep_their_exit_codes(self):
        for verdict, code in (("REJECT", "1"), ("DECLINED", "2"), ("PARSE ERROR", "2")):
            with self.subTest(verdict=verdict):
                result = self.expect(verdict, FIRST_VERDICT=verdict, FIRST_CODE=code)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_wrong_negative_exit_is_a_failure(self):
        self.assertNotEqual(self.expect("REJECT", FIRST_VERDICT="REJECT", FIRST_CODE="42").returncode, 0)


if __name__ == "__main__":
    unittest.main()
