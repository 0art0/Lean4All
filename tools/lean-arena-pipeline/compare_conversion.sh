#!/bin/bash
# compare_conversion.sh MODE [SUITE] : run every test of SUITE (tutorial,
# perf, corner-cases; default tutorial) with
# METALEAN_CONVERSION=MODE (view | partial | both) and collect, per test, the
# exit code, wall time and the conversion hook's summary line in OUT (TSV).
P=/home/rocq4lean/lean-arena-pipeline
mode=${1:?mode}; suite=${2:-tutorial}
results=${METALEAN_RESULTS_ROOT:-$P}; mkdir -p "$results"
out=$results/conversion-$suite-$mode.tsv
timeout=${METALEAN_TEST_TIMEOUT:-600}
runs=${METALEAN_RUNS_ROOT:-$P/runs-conv-$mode}
mkdir -p "$runs"
: > "$out"
for f in $(find $P/lean-kernel-arena/_build/tests/$suite -name '*.ndjson' | sort); do
  name=$(basename "$f" .ndjson); kind=$(basename "$(dirname "$f")")
  t0=$(date +%s.%N)
  output=$(METALEAN_MEMORY_KB=${METALEAN_MEMORY_KB:-16777216} METALEAN_CONVERSION=$mode METALEAN_TMP_ROOT=$runs \
    timeout -k 10 $timeout $P/lean-kernel-arena/checkers/metalean/run.sh "$f" 2>&1)
  code=$?
  t1=$(date +%s.%N)
  summary=$(grep -o "MetaLean conversion \[.*" <<<"$output" | head -1)
  verdict=$(grep -o "^verdict: .*" <<<"$output" | head -1)
  printf "%s\t%s\t%d\t%.3f\t%s\t%s\n" "$name" "$kind" "$code" "$(echo "$t1 - $t0" | bc)" "$verdict" "$summary" >> "$out"
done
echo "=== DONE $mode $suite"
