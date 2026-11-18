#!/usr/bin/env python3
"""Write a lean4export Export.lean copy carrying actual reducibility attributes.

Usage: patch_lean4export_reducibility.py INPUT_EXPORT_LEAN OUTPUT_EXPORT_LEAN
The upstream source is never modified in place. Kernel hints remain unchanged.
"""
import argparse
from pathlib import Path
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("source", type=Path)
p.add_argument("output", type=Path)
a = p.parse_args()
if a.source.resolve() == a.output.resolve():
    p.error("use a separate output copy")
s = a.source.read_text()
needle = '("hints", val.hints.toJson),'
if s.count(needle) != 1:
    p.error("unsupported exporter source: expected one definition hints field")
s = s.replace(needle, needle + '\n        ("irreducible", toJson (Lean.getReducibilityStatusCore (← read).env val.name == .irreducible)),')
a.output.write_text(s)
