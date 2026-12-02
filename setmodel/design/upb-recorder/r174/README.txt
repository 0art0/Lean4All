Run 174 universe-pair certification (table PT174 = PT169 ++ PT174x, tests-long/TypingTopDefs.v).

Method: the r169 head (T_ch_N00.v.txt shows one chunk): phi := global_constraints
typing_environment, wof = constraint closure of the pair's levels, cres = map
(mvp_tab_certw phi [(p, wof cs p)]) prs, Eval vm_compute.

- C174.v.txt / r_C174.txt: the 16 NEW-C / def instance pairs (design/R171 §3.4 and the
  run-173 def pair max(0,BasicAst.186,.624,.625) vs max(0,BasicAst.186,.625,Universes.2076),
  both directions) plus a membership check of their 11 levels in global_levels: all true (160 s).
- rec174.txt: native `rec top true` (RDG BKD CAPN ACCRD DZNC BZUA): 382 non-reflexive pairs
  queried under the all-true oracle, 367 certify natively (the 15 others are not needed: the inventory under the 367 equals all-true) (cw); first column = native result.
  The native pipeline still uses the pre-a93ee1d86 names PCUICCumulativitySpec.1232/1236/
  1254/1262/1486 = Rocq .1237/.1241/.1259/.1267/.1491 (only these 5 Spec levels exist
  with those numbers; the rest are unchanged).
- r_N00..N09 (24 pairs each, partly with the stale names: 42 false, all on the 5 renamed
  levels) and r_M00/M01 (the 22 remaining pairs, renamed): every renamed new pair true.
- pt174_extra.txt: the 211 pairs of PT174x (16 + 195 renamed new pairs not in PT169).
Native result under CERTF=rec174.txt (certified oracle) equals the all-true oracle.
