#!/bin/bash
# collect.sh TAG KB : run the recorder (table mode KB=0 moving, KB=1 hybrid B) in RECALL mode on all
# measurements, write the distinct uncertified pairs to new_TAG.txt
S=/tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad
C=$S/r122/cert; R=$S/r122/rec
export KB=$2
cd $R; ulimit -s unlimited
(RECALL=1 DIAG=l8 L8=cap,cfl,keys,keysh,keys17,keys17b,keyshx,vdiff,cap9,cfl9,ct9,ctx9,keys9,keys9b,keyshg,al10,cap10,cfl10,ct10,keys10,keys10b,al11,cap11,cfl11,ct11,keys11,keys11b FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rl8_$1.out 2>&1) &
(RECALL=1 DIAG=d8 FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rd8_$1.out 2>&1) &
(RECALL=1 FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 0,1,2,3,4,6,7,8,9,11 > $C/rc_$1.out 2>&1) &
(RECALL=1 DIAG=cfx FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rcfx_$1.out 2>&1) &
(RECALL=1 DIAG=ents FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rents_$1.out 2>&1) &
for m in lf9:9,15,18,20 bk9:1,3,11,13,15,18 bkb:11,15,18 ld9:11,15,18 ix9:15,18 or9:15,16,18 ru9:15,18 in1:11,15,18 in4:11,15,18 tbk:0 bar:15,18 is1:0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39 is1:40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77; do
  (RECALL=1 CUT=10 DIAG=str:$m FALSEF=$C/false.txt ${EXE:-./rec4.exe} $C/cert.txt 99 > $C/rs_${m%%,*}_$1.out 2>&1) &
done
wait
cat $C/rl8_$1.out $C/rd8_$1.out $C/rc_$1.out $C/rcfx_$1.out $C/rents_$1.out $C/rs_*_$1.out | grep -a '^ALLUN ' | sed 's/^ALLUN //' | awk '!seen[$0]++' | grep -vxFf $C/false.txt | grep -vxFf $C/cert.txt > $C/new_$1.txt
wc -l $C/new_$1.txt
echo COLLECT DONE
