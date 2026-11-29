#!/usr/bin/env python3
"""Dependent conversion and well-typed forgery controls for genuine Lean gcd.

Keep this environment separate: gcd imports modulo correctness proofs, which
would invalidate the division suite's intentionally modified modulo bodies.
"""
from test_verified_division import ROOT, main

if __name__ == "__main__":
    main(fixture=ROOT / "pipeline/fixtures/lean/VerifiedGcdWorkers.ndjson", only="gcd")
