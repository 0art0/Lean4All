#!/bin/bash
# collect.sh TAG : run the recorder in RECALL mode on all measurements, write the distinct uncertified pairs to new_TAG.txt
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
C=$S/r119/cert; R=$S/r119/rec
cd $R; ulimit -s unlimited
(RECALL=1 DIAG=l8 L8=cap,cfl,keys,keysh,keys17,keys17b,keyshx,vdiff,cap9,cfl9,ct9,ctx9,keys9,keys9b,keyshg FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rl8_$1.out 2>&1) &
(RECALL=1 DIAG=d8 FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rd8_$1.out 2>&1) &
(RECALL=1 FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 0,1,2,3,4,6,7,8,9,11 > $C/rc_$1.out 2>&1) &
(RECALL=1 DIAG=cfx FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rcfx_$1.out 2>&1) &
for m in lf9:9,15,18,20 bk9:1,3,11,13,15,18 bkb:11,15,18 ld9:11,15,18 ix9:15,18 or9:15,16,18; do
  (RECALL=1 CUT=10 DIAG=str:$m FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rs_${m%%:*}_$1.out 2>&1) &
done
wait
cat $C/rl8_$1.out $C/rd8_$1.out $C/rc_$1.out $C/rcfx_$1.out $C/rs_*_$1.out | grep -a '^ALLUN ' | sed 's/^ALLUN //' | awk '!seen[$0]++' | grep -vxFf $C/false.txt | grep -vxFf $C/cert.txt > $C/new_$1.txt
wc -l $C/new_$1.txt
