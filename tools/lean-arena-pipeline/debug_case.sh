#!/bin/bash
# debug_case.sh <tutorial test name, e.g. 106_funEta> : rerun one arena case,
# keep its directory and print the Rocq output.
P=/home/rocq4lean/lean-arena-pipeline
f=$(ls $P/lean-kernel-arena/_build/tests/tutorial/*/"$1".ndjson 2>/dev/null | head -1)
[ -n "$f" ] || { echo "no such test: $1"; exit 2; }
mkdir -p $P/debug/cases
METALEAN_TMP_ROOT=$P/debug/cases METALEAN_KEEP_TMP=1 $P/lean-kernel-arena/checkers/metalean/run.sh "$f"
echo "exit: $?"
