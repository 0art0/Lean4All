#!/bin/bash
# assemble Rec3.v (run 120): r119 recorder without diag20 (option B is now the mode flag of the theory), plus diag23
cd $(dirname $0)
cat head3z.v body3.v diag3.v diag4.v diag5.v diag5b.v diag6.v diag7.v diag8.v diag9.v diag10.v diag11.v diag12.v diag13.v diag14.v diag15.v diag16.v diag17.v diag18.v diag19.v diag21.v diag22.v diag23.v diag24.v diag25.v diag26.v diag27.v diag28.v diag29.v diag30.v diag31.v diag32.v diag33.v diag34.v diag35.v diag36.v diag37.v diag39.v diag41.v diag42.v ext3.v > Rec3.v
