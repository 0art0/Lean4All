#!/bin/bash
i=$1
cd /home/rocq4lean/wt-setmodel-m6/setmodel
eval $(opam env --switch=rocq-dev --set-switch); export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH
echo START $(date -u +%T) > /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/b$i.log
/usr/bin/time -f "WALL %e s USER %U s MAXRSS %M KB" timeout 18000 rocq c $(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/B$i.v -o /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/B$i.vo 2>&1 | grep -v "Warning\|cannot-open\|^$" >> /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/b$i.log
echo EXIT $(date -u +%T) >> /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/b$i.log
rm -f /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/B$i.vo /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/B$i.glob /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/r123/bd/.B$i.aux
