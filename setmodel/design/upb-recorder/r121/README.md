# Recorder, run 121

Untrusted native recorder for the born acceptance on the real block of
`PCUICTyping.typing` (same layout as `../r119/README.md` and
`../r120/README.md`, read them first).  Only the files that changed since
run 120 are stored here; every other source (`head3.v`, `body3.v`,
`diag3.v` .. `diag23.v`, `build4.sh`) is the one of `../r119/` or
`../r120/`.  All scripts hard-code `<scratchpad>/r121/rec`, `/cert`,
`/q`; adjust the paths before reuse.  `cert/certify.sh` uses
`../r117/parse.py`.

## Build
`gen.sh` assembles `Rec3.v` (`head3z.v body3.v diag3.v .. diag19.v
diag21.v .. diag26.v ext3.v`); `zsh run_build5.sh` (Rocq part about
4 min, OCaml part about 13 min, executable 76 MB).  Run through
`runr.sh OUTNAME KB [ENV=VAL ..] -- args` (`runrb.sh` runs a second
executable `rec4b.exe` side by side).  `tcrun.sh` only type-checks
`Rec3.v`.

## New in run 121
- `diag24.v`: the COMPLETE inventory.  `DIAG=str:inv:<entries>` (at the
  d9 oracle) and `DIAG=str:in1:<entries>` (at the d10 oracle,
  NestedMvpConvD10.v): for each entry every failing sub-check of the cap,
  the ctors lead and the key check, per constructor and field, without
  stopping at the first failure.  `DIAG=str:ivs:<entries>` /
  `str:is1:<entries>`: the one-line summary per entry (which of closure,
  allb, capS, ctors lead / red, cons, key sub-checks, copies_valid,
  recb, origs, args fail).  `DIAG=str:bar:<entry>`: the open beta
  arguments (class c6) one by one, with the stage of `mvp_xoko_g` that
  refuses each, and the same with the projection-aware level test
  (`lvp`) and `mvp_check_cvpi` at the last stage (`xostp`).
- `diag25.v`: the replaced steps of the KK fold (class c5).
  `DIAG=str:kkc:<i>` evaluates the conjuncts of `mvp_nested_cap_okb` on
  the i-th replaced step (i = 0..14); `DIAG=str:kkz:<i>` the same after
  `mvp_zeta_block`.
- `diag26.v`: the acceptance at the d10 oracle (`mvp_born_okb_gul12`,
  `gul12b`, `gul13`, NestedMvpBornL11.v), conjunct by conjunct: `L8=`
  selectors `al11`, `cap11`, `cfl11`, `ct11`, `keys11` (alternatives at
  `msh_mt`), `keys11b` (at `bsh_mt`).
- `diag27.v` (T3 step b): the checks of `NestedMvpBornFields.v` on the real
  table: `L8=` selectors `ct12` (`mvp_born_leadb_x2`, the lead check
  without its first conjunct), `ct12x` (the full `mvp_born_leadb_x`),
  `keys12` / `keys12b` (`mvp_beta_key_okb_gb` at the born view,
  alternatives at `msh_mt` / `bsh_mt`), `bf12b` (per key: beta fields
  refused with the former list, with the born-aware list, and fields where
  the two tests differ).
- `head3z.v`, `ext3.v`, `main3.ml`: the environment variable `ZETA=1`
  (zeta-expand the replaced containers before the KK compile: the
  experiment of inventory section 0, D121-1), and the `str:` diagnostics.
- `mkp25.sh CERT OUT.v [check]`, `p25_tail.v`, `imp25.v`, `runp.sh`: the
  final Rocq probe P25 (below).
- `t1/`: fast Rocq probes of T1 on one index pair / one block
  (`head.v` + one of `B.v` .. `F.v`, compiled by `c.sh`): B, C the d9 /
  dl / d10 oracles on the failing pair of entry 11; D the argument
  contexts of `conv_iota_irrel` in the source block and in the compiled
  target block (29 arguments, lets at 11 12 25 27 28 in the source, none
  in the target); E, F `mvp_copy_lead_gb` of `All_def_type_c` at d9
  (false) and d10 (true).
- `t3edit.py`: the mechanical edit of `NestedMvpCtorTyping.v` for T3
  step (a) (kept for the record; already applied).  `t3b_edit.py`,
  `t3b2_edit.py`, `t3b4_edit_fields.py`, `t3b4_edit_ctor.py`,
  `t3b4_move.py`: the same for the three parts of step (b).
- `timing/`: `t.sh`, `tq.sh` (isolated `rocq c`, before / after
  interleaved), `times.txt`.
- `cert/`: `cert.txt` (384 certified true pairs: the 383 of run 120 and
  the one of round a1), `false.txt` (80 certified false), `r_a1.txt`
  (the requests of round a1), `collect.sh`, `certify.sh`.

## Results (recorder only unless marked)
- `out/inv_a`: the inventory at the start (d9, cert 383): 91 counted
  rows on entries 11 15 18.  `out/f_in1`, `out/b_in1`: at the end (d10,
  cert 384): 88 rows, entry 11 has none.  `out/ivs_all`, `out/f_is1a`,
  `out/f_is1b`: summaries of the 78 entries (only 15 and 18 fail at the
  end).  `out/f_ents`: the entries of the table.
- `out/f_l8.out`: `allb11 []`, `cap11 [15 18]`, `ctors_lead11 [15 18]`,
  `keys11` fails on 1 3 13 15 18, `keys11b` on 15 18.
- `out/g_l12.out` (after the last theory commit): `ctors_lead_x2 []`
  (the lead check without its first conjunct passes on all 78),
  `ctors_lead_x [15 18]`, `ctors_lead11 [15 18]`; `key_okb_gb` fails on
  15 18 at `bsh_mt` and on 1 3 13 15 18 at `msh_mt` (as `keys11b` /
  `keys11`); `BF12B`: on 15 and on 18, 6 beta fields refused with either
  list, no field where the two tests differ, on any key.
- `out/f_c.out`: the raw conjuncts of `chku` (old oracle).
- `out/ba15`, `out/f_bar`: class c6, argument by argument.
- `out/kkc_*`, `out/kkz_*`: class c5, the replaced step of `convSpec0`
  (index 13) and the others.
- `out/z_in1_15`, `out/z_is1_all`: the `ZETA=1` experiment.

## Probe P25 (Rocq-verified)
`bash mkp25.sh cert/cert.txt q/P25.v; nohup zsh runp.sh P25 &`.
`P25 P = ((chku 0, 3, 4, 6, 8, 9, 11), (al11u, capfl11u, ct11u),
(kys11u, kys11bu), (gul12u, gul12bu, gul13u))`: lists of failing entries
per conjunct, then the three acceptance booleans.  Output: `P25.out`.
Result (`Finished transaction in 5847.641 secs`, 6.85 GB, exit 0; launched on
the state of commit `fa0536d12`):

    Some (78, ([], [], [], [], [], [], [], ([], [15; 18], [15; 18]),
      ([(1, [5]); (3, [5]); (13, [5]); (15, [5]); (18, [5])], [(15, [5]); (18, [5])]),
      (false, false, false)))

78 entries;
closure, ctors red, cons, copies_valid, recb, origs, raw args (`chku` 0 3 4 6 8 9 11): no failing entry;
allb at d10 (`al11u`): no failing entry;
cap (`capfl11u`): 15 18;
ctors lead (`ct11u`): 15 18;
key check with the alternatives at `msh_mt` (`kys11u`): 1 3 13 15 18, each on sub-check 5;
at `bsh_mt` (`kys11bu`): 15 18, each on sub-check 5;
`mvp_born_okb_gul12 = false`, `mvp_born_okb_gul12b = false`, `mvp_born_okb_gul13 = false`.
