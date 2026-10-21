#!/bin/bash
# phase_probe.sh SUITE MODE SECONDS: for each test, report whether quoting
# finished and how many conversion calls started and finished.
P=/home/rocq4lean/lean-arena-pipeline
suite=$1; mode=$2; secs=$3; mkdir -p $P/debug/phase
for f in $(find $P/lean-kernel-arena/_build/tests/$suite -name '*.ndjson' | sort); do
  n=$(basename $f .ndjson); log=$P/debug/phase/$n.$mode.log; rm -f $log
  out=$(METALEAN_TRACE=1 METALEAN_CONVERSION=$mode METALEAN_CONVERSION_LOG=$log METALEAN_MEMORY_KB=16777216 \
    METALEAN_KEEP_TMP=1 METALEAN_TMP_ROOT=$P/debug/phase timeout -k 5 $secs \
    $P/lean-kernel-arena/checkers/metalean/run.sh $f 2>&1); code=$?
  d=$(ls -td $P/debug/phase/metalean.* | head -1)
  quoted=$(grep -o "quoted in [0-9.]*s" $d/rocq.stderr 2>/dev/null)
  oom=$(grep -c "out of memory" $d/rocq.stderr 2>/dev/null)
  starts=$(grep -c "^start" $log 2>/dev/null); ends=$(grep -vc "^start" $log 2>/dev/null)
  echo -e "$n\t$code\t${quoted:-not-quoted}\toom=$oom\tstarted=${starts:-0}\tfinished=${ends:-0}\t$(grep -o '^verdict: .*' <<<"$out")"
  rm -rf $d
done
echo "=== DONE"
