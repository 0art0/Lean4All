# run 115: recorder after D114-1 (NormGen4) and D114-2 (oracle d7, args n13)

Untrusted tooling, same layout as r114 (Rec3.v = head3.v + body3.v + diag3..8.v + ext3.v, main3.ml, run_build4.sh /
build4.sh; run_build4.sh now also copies pipeline/byte_string.ml into ext/). Changes against r114:
- ft2 builder: `mvp_ngen_copy_ft2nfr4_ks (ft := ft) 8` (NestedMvpNormGen4.v, generator with the
  tInd-vs-tUp(tInd) arm emitting `nc2_old (nc_upind mask)`); certificates replayed by `mvp_nred2`.
- conversion oracle `mvp_copy_dv7` (NestedMvpConvCert.v d7 = d6 || c7(d6 || upnd));
  arg check `mvp_arg_capb_n13` (NestedMvpArgSOpenZ13.v); codes 7/10 use `acb13`; code 11 = raw n13 args.
- diag6.v: `ifl` descends through Lambda / Up / UpA / tInd args / App (APPCODE, c7red print).

Certification (mk.sh/runc.sh/parse.py, mvp_tab_certw, universe-only): C1 17 new queries -> 11 true, 6 false;
C2 2 new -> 2 true. Fixed point: cert4.txt = 302 true pairs, false4.txt = 23 false pairs (false2 + 6).
RECALL run: every uncertified query of every conjunct is in false4.

- diag8.v: `DIAG=keys` prints, per entry, the container name and the first failing sub-check of
  `mvp_args_capb_n13` at Le (r11 = first arg failing against the uninstantiated parameter, 999 none;
  dgo = i*10+c in the dependent pass, c: 1 is_assumption, 2 dtype_wb, 3 ddeps_okb, 4 arg; tel = mvp_cap_tel_wb).

Results (cert4 + FALSEF=false4 unless stated): run9.out (conjuncts 6 11 7 1), run9_recall.out (args with every
query true: same 10 failures), cf9.out (first failing capb sub-check: 2 args, 5 lead_yb, 7 atl), arg10.out
(sopenz13 sub-step per failing arg: 6 = final comparison, 5 = inference), keys.out (DIAG=keys),
P16.out (Rocq, verified, 1735 s, 4.8 GB; built with mkp.sh cert4.txt + runp.sh).
The `DIAG=pr` term dumps (190 KB) are not committed; rerun `DIAG=pr:<args>/999`.
See the "RESUME HERE (run 115" block of NESTED_MODEL_HANDOFF.md for the numbers and their reading.
