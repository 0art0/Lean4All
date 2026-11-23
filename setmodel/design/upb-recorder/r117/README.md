# Recorder, run 117

Untrusted native recorder for the born acceptance on the real block of
`PCUICTyping.typing` (same layout as `../r116/README.md`, read it first).
All scripts hard-code `<scratchpad>/r117/rec`, `/cert`, `/q`; adjust the
paths before reuse.  `mk.sh` needs `<scratchpad>/r111/p8/P8.v`.

## Build
`Rec3.v` = `cat head3.v body3.v diag3.v diag4.v diag5.v diag5b.v diag6.v
diag7.v diag8.v diag9.v diag10.v diag11.v diag12.v diag13.v diag14.v ext3.v`;
`zsh run_build4.sh` (Rocq part about 50 s and 4.6 GB, OCaml part about
15 min, executable 75 MB).  Run as
`(ulimit -s unlimited; [RECALL=1] [DIAG=..] FALSEF=false10.txt ./rec4.exe cert10.txt <conjuncts>)`;
with a `DIAG` mode pass the conjunct `99` (an "index out of bounds"
exception at the end is harmless).

## New in run 117
- `diag11.v`: `capfxu` (the parametric cap of T3 at the oracle d8),
  `cffxu` (its first failing sub-check, `DIAG=cfx`), `keytu` (one sub-check
  of keyb on one key, `DIAG=keyt:all|i,j,..`, `KSUB=c,..`; sub-checks
  0 `atl_n3 None`, 1 icontainer, 2 npars, 3 copy order, 4 `mvp_s2_key_okb`,
  5 beta at `ue = None`, 6 beta at `ue = Some (mvp_levels md cmd)`).
- `diag12.v`: `DIAG=keyf:<keys>` (`KSUB=c,..`), the components of the beta
  test per constructor field of a key: 0 redex, 13 `mvp_beta_src`,
  1 `mvp_beta_single`, 2-4 `mvp_beta_okb` under three open-argument
  oracles, 5 `mvp_beta_redb`, 6 `alt_r9`, 7 `copyb`, 8 `ccopyb`,
  9 `lccopyb`, 10 `lcupb`, 12 the whole field test (result 1/0, 7 = no
  redex, 8 = out of range).
- `diag13.v`: terms.  `DIAG=str:kfs:i/j/n,..` (beta field n of constructor
  j of key i and its reduct), `str:lde:e,..` (lead restriction of the cap
  on entry e, failing positions with argument / expected / inferred type),
  `str:alk:i,..` (allb on key i: the three conjuncts of
  `mvp_born_fieldb_n3u` per failing born field), `str:clk:i,..` (ctors
  lead on key i); `CUT=n` truncates lines.
- `diag14.v`: `DIAG=d8`, the lead check of the cap and allb with the
  oracle `mvp_cv_or mvp_copy_cvy mvp_copy_dv8` instead of the hard-coded
  one.
- `tc/`: a driver calling `mvp_compile` alone on the real block (231 s).
- `mkp18.sh CERT OUT.v` + `runp.sh NAME`: the Rocq probe P18.

## Tables
- `cert7.txt` (320 pairs) / `false7.txt` (31): fixed point for the eleven
  conjuncts of P18 after T1 (and unchanged after T2 / T3).  `cert/new1,2`
  and `r1,2`: the pairs certified for it (13 true, 2 false).
- `cert10.txt` (332) / `false10.txt` (37): the same plus the pairs raised
  by `DIAG=d8` (`cert/new3..5`, `r3..5`: 12 true, 6 false); fixed point for
  that measurement too.  Use this one from now on.

## Results
- `P18.out` (Rocq, verified, 2257 s, 6.0 GB, under cert7):
  `(78, copies_valid [], capb_Le [11;12;14;15;18;29;39], capb_gx at d8
  [11;12;14;15;18], args [], recb [], origs [], (closure [], allb [15;18;
  26;34;36;37;38;39;49;50;55;56;57;62;63;64;65;66;67;69;71], ctors lead
  [9;15;18;20], ctors red [], cons []))`.
- Recorder only: `t1_m3.out` / `t1_m3c.out` (after T1, all-true and
  certified-only runs), `t23_m4c.out` (after T2 / T3), `t23_m5c_cert10.out`
  (same under cert10), `t23_cfx.out` (parametric cap and first failing
  sub-check: 11 12 15 18 code 5 = lead, 14 code 7 = beta key),
  `keys17.out` (the 78 keys, same order as run 116), `keyt.out` (keyb per
  key and sub-check, 1343 s; fails 1 3 11 12 13 14 15 18 beta, 15 16 18
  copy order), `keyf1.out`, `keyf13.out` (per field: 2 x 220 s in
  `mvp_beta_ccopyb` / `mvp_beta_lccopyb`), `tc/tc.out`, `str_*.out`
  (terms of the remaining failures), `d8.out` (lead fails 11 15 18, allb
  fails 15 18 26 34 36 37 38 39 49 50 62-67).
- `t2_timing.txt`: per-file timings of the rebuild before / after T2.
