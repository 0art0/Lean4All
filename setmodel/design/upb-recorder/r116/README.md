# run 116: recorder after the n14 arm (raise through nested template inductives) and the n15 dependent pass

Untrusted tooling, same layout as r115 (Rec3.v = head3.v + body3.v + diag3.v diag4.v diag5.v diag5b.v diag6.v
diag7.v diag8.v diag9.v diag10.v + ext3.v, concatenated by hand before each build; main3.ml; run_build4.sh /
build4.sh). All scripts hard-code `<scratch>/r116/...` paths. Changes against r115:
- head3.v imports `NestedMvpConvRup NestedMvpArgSOpenZ14 NestedMvpBornN14 NestedMvpArgSOpenD15 NestedMvpBornN15`;
  `acb15` = `mvp_args_capb_n15`. Codes 7/10 use `acb15`; code 11 = raw n14 argument arm (`mvp_arg_capb_n14`).
- conversion oracle `mvp_copy_dv8` (NestedMvpConvRup.v, d8 = d7, else rupd, else c7 (d6u, else rupd)).
- diag5b.v: `rud` / `rupd`, conjunct-by-conjunct mirror of `mvp_ru` / `mvp_cv_rup` (printed after APPCODE as `RUD`).
- diag8.v: `DIAG=keys` now follows the n15 dependent pass (`mvp_dtype_cvb`, `mvp_dsafe_cvb`).
- diag9.v: `DIAG=t2:<entries>`, per parameter the bits of `mvp_dtype_wb`, `mvp_ddeps_okb`, `mvp_dsafe_argb`
  and the argument arm, per capture binder the bits of `mvp_cap_binder_okb` / `_wb`; `ifa` = failing leaf of
  `mvp_infer_app`. `DIAG=occ:<w>` (w mod 10: 0 All, 1 All3, 2 All2, 3 prod, else sigT; w >= 10 also on the
  elaborated block): every occurrence of that container in the constructor arguments of the block.
- diag10.v: `DIAG=t4:<entries>`, per index of the key's container the declared sort and the sort inferred with
  `mvp_copy_cv` and with `mvp_copy_dv8`; per capture binder the conversion-aware check of its type.
- main3.ml: every DIAG oracle uses the certified answers (optimistic only with RECALL=1). After a DIAG run the
  conjunct list of argv2 is still executed: pass `99`, the "index out of bounds" after the output is harmless.
- Never include conjunct 5 (keyb_k) in a run: it does not finish in 9 minutes.

Certification (mk.sh / runc.sh / parse.py, `mvp_tab_certw`, universe-only): cert/p1.txt = 11 new queries after
the n14 arm, cert/C1.out -> 5 true, 6 false (cert/r1.txt, cert/f1.txt). Fixed point: cert5.txt = 307 true pairs,
false5.txt = 29 false pairs; with n14 and with n15 the certified-only run and the RECALL run agree and the only
uncertified queries are the 6 new false ones.

Results (cert5): m3.out (RECALL + false5) and m3c.out (certified only), conjuncts 6 7 11 8 9 with the n15 build;
keys15.out (DIAG=keys); cf15.out (first failing capb sub-check at Le: 2 args, 5 lead_yb, 6 copy_indices_wb,
7 beta key); t2_cut600.out (DIAG=t2 for 27 28 29 39 55 56 57 30 13, taken with the n14 build, lines cut at 600
characters); t4.out (DIAG=t4 for 29 39 55 56 57); occ10.out (the only direct occurrence of `All` in the block);
pr15_cut1500.out (the four remaining failing arguments, lines cut); P17.out (Rocq, verified, 1708 s, 4.8 GB;
built with `mkp.sh cert5.txt` + `runp.sh P17`).
gen/: the generators that produced NestedMvpArgSOpenZ14.v, NestedMvpBornN14.v, NestedMvpArgSOpenD15.v and
NestedMvpBornN15.v from their predecessors (run from setmodel/theories). pa.sh: the Print Assumptions comparison.
See the "RESUME HERE (run 116" block of NESTED_MODEL_HANDOFF.md for the numbers and their reading.
