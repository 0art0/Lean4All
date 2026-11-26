#!/bin/bash
# one round: make -k; fixloop on each failing file. usage: drive.sh <round>
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r136
$S/mk.sh $S/mkd$1.log
cd /home/rocq4lean/wt-setmodel-m6/setmodel
for f in $(grep -B1 "^Error" $S/mkd$1.log | grep -o 'theories/[A-Za-z0-9_]*\.v' | sort -u); do
  python3 $S/tools/fixloop.py $f 2>&1 | grep -v "^ *[A-Za-z0-9_']* :" | tail -12
done
echo ROUNDDONE
