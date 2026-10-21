#!/bin/bash
# Try OCaml extraction of single definitions to locate the Prop instance of prod.
cd "$(dirname "$0")"; . ./rocq_env.sh
exec 9>/home/rocq4lean/.claude/jobs/metalean-rocq-build.lock
flock -w 3600 9 || { echo "LOCK TIMEOUT"; exit 98; }
ulimit -v 16777216
mkdir -p bisect
for spec in "$@"; do
  mod="${spec%%:*}"; name="${spec#*:}"
  f=bisect/B_${name//./_}.v
  cat > $f <<V
From MetaRocq Require Import $mod.
From Stdlib Require Import ExtrOcamlBasic.
Set Warnings "-extraction-opaque-accessed,-extraction-logical-axiom".
Extraction Language OCaml.
Set Extraction Output Directory "bisect/out_${name//./_}".
V
  mkdir -p bisect/out_${name//./_}
  echo "Separate Extraction $name." >> $f
  if timeout -k 10 900 rocq compile -q "${ROCQ_PATHS[@]}" $f > $f.log 2>&1; then echo "OK   $name"; else echo "FAIL $name: $(grep -m1 'informative\|Error' -A1 $f.log | tr '\n' ' ')"; fi
done
