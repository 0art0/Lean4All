#!/bin/zsh
# usage: runr.sh OUTNAME KB [ENV=VAL ...] -- args
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r122
out=$1; kb=$2; shift 2
envs=()
while [ "$1" != "--" ]; do envs+=("$1"); shift; done; shift
cd $S/rec
ulimit -s unlimited
CERT=${CERT:-$S/cert/cert.txt}
/usr/bin/time -f "TIME %e s %M KB" env KB=$kb FALSEF=$S/cert/false.txt $envs ./rec4b.exe $CERT "$@" > out/$out.out 2>&1
echo "RUN EXIT $?" >> out/$out.out
