# Recorder and probes, run 123

Untrusted native recorder for the born acceptance on the real block of
`PCUICTyping.typing` and on `PCUICCumulativitySpec.convSpec0` as a top
block (`TOPC=1`); same layout as `../r119/README.md` .. `../r122/README.md`
(read `../r122/README.md` first).  Only the files that changed since run
122 are stored here; every other source is the one of `../r119/` ..
`../r122/`.  The scripts hard-code `<scratchpad>/r123/rec` and `/cert`.

## Build and run
`gen.sh` assembles `Rec3.v` (the sources of run 122 followed by
`diag29.v`, `diag30.v`, then `ext3.v`); `zsh run_build5.sh` (Rocq step about 3 min,
OCaml build about 15 min, executable 77 MB).  `tcrun.sh diag25.v ..
diag29.v` only type-checks.  Run:

    CERT=<..>/cert/cert397.txt zsh runr.sh NAME 1 [TOPC=1] [RECALL=1] DIAG=str:<mode>:<args> -- 99

(`1` = mode kb; output `out/NAME.out`).  `main3.ml` now counts the oracle
calls: every `STR <mode> <arg> done` line ends with `oracle calls so far N
distinct M`.  The trailing `ALLUN` lines list the queried pairs that are
not in the table of true pairs (answered false; with `RECALL=1` answered
true, which gives an upper bound).

## New in run 123: `diag29.v`
- `str:old:<i>`: the decidable hypotheses of the OLD born step
  (`mvp_born_target_environment`, NestedMvpBornBody.v) on the
  pre-environment block: 0 = `mvp_source_okb`, `mvp_block_okb`, parameters
  are assumptions; 1 = `mvp_indexed_capb`; 2 = `mvp_fields_okb`; 3 =
  `mvp_order_capb`; 4 = `mvp_copy_sorts_okb`; 5 = `mvp_caps_okb`; 6 =
  `mvp_deps_gokb true` / `false`.
- `str:itg`: `nested_mvp_itargetb` on the emitted block, with the failing
  bodies.
- `str:l3b`: per key, the born fields and how many take the lift arm
  (`mvp_born_sortb_n3e` false) or neither arm.
- `str:smm`: for every field `tInd tg j ..` of the emitted block, the
  annotated `decl_sort` against the `ind_sort` of body `j`, by class
  (original or copy on each side), syntactically and with the oracle.
- `str:fin:<i>`: the conjuncts of the final acceptance (`mvp_born_okb_final`
  = the arm `gul15b`): 0 = cardinal of the level set, 1 =
  `mvp_bixk_closedb_n2`, 2 = `mvp_born_allb_n3u`, 3 =
  `mvp_born_ctorsb_n3x2`, 4 = `mvp_born_consb_t`, 5 = `mvp_born_keyb_bgb`,
  6 = `mvp_copies_validb_bsh`, 7 = `mvp_copy_capb_lb_l`, 8 =
  `mvp_origs_validb_bsh`, 9 = the whole arm.

## New in run 123: `diag30.v`, `PREPU=1`
- `PREPU=1`: the born table and the born block are built under the table
  oracle (the checking oracle) instead of the all-true oracle `orc_f`;
  the run prints `PREPU oracle calls N distinct M` and one `PREPUN` line
  per pair asked by the build that is not in the table.
- `str:sam:0` (with `PREPU=1`): the block built under the table oracle
  against the block built under `orc_f` (`same30`): equality of the two
  blocks, number of bodies and of table entries, the differing bodies.

## Results (recorder only unless marked; `out/`)
`q_*` = `typing`, `r_*` = `typing` with `RECALL=1`, `t_*` = `convSpec0` as
a top block.

- `typing`, old-chain hypotheses (`q_old0` .. `q_old6`, `r_old3`,
  `r_old6`): all true except `mvp_order_capb` (false, also with
  `RECALL=1`) and `mvp_deps_gokb false` (the instance at `true` holds).
- `typing`, `q_itg`: `nested_mvp_itargetb` true (1 original body, 82
  copies).
- `typing`, `q_l3b`: 78 keys, 179 born fields, no field on the lift arm,
  none on neither arm.
- `typing`, `q_smm` / `r_smm`: 83 bodies.  References original ->
  original 23 (0 different), original -> copy 24 (ALL syntactically
  different: the original's field is annotated with the lifted sort, the
  copy carries the unlifted one), copy -> original 161 (0 different), copy
  -> copy 276 (2 syntactically different, oracle-equal).  The 20
  comparisons needed for the 24 references (both directions) are not in
  the table; they were certified TRUE in Rocq in this run (`cert/`).
- `typing`, `q_fin0` .. `q_fin9`: every conjunct true; cumulative oracle
  calls / distinct pairs after each conjunct: 0 / 0, 32 / 4, 3665 / 194,
  4817 / 217, 4817 / 217, 10900 / 275, same, 30955 / 315, same; the arm
  alone takes 8.3 s after a preparation of 47 s (233 MB).  Every queried
  pair outside the table is in `cert/false.txt`: the table is a fixed
  point.
- `convSpec0` as a top block (`t_*`): 10 keys; `closedb_n2`, `allb_n3u`,
  `ctorsb_n3x2`, `consb_t`, `copies_validb` true; `keyb_bgb`,
  `copy_capb_lb_l`, `origs_validb`, the arm false (decision D122-1, not
  worked on); old chain: `mvp_block_okb`, `mvp_indexed_capb`,
  `mvp_fields_okb`, `mvp_order_capb`, `mvp_deps_gokb false` false;
  `nested_mvp_itargetb` true; no born field on the lift arm; original ->
  copy 10 references, 3 different; key graph acyclic, maximal rank 2
  (`t_tbk`, `t_ovk`).

- One oracle (`u_*` = `PREPU=1` with `cert397.txt`, `v_*384` = `PREPU=1`
  with the 384 pairs of `../r122/cert/cert.txt`).  With the 397 pairs the
  block built under the checking oracle IS the block built under `orc_f`
  (`mt_eq=1`, 83 / 83 bodies, 78 / 78 table entries); the build asks 1350
  comparisons, 130 distinct, all in the table; every conjunct of the
  acceptance and the arm are true on it (`u_fin`), with the same 30955
  calls / 315 pairs.  With the 384 pairs the block differs on bodies 12,
  13, 28, 29 (the copies of entries 11, 12, 23, 24 take the lifted sort),
  the build asks 4 pairs outside the table, and the acceptance is false
  (`copy_capb_lb_l=0`).  The Rocq-verified counterpart is
  `setmodel/tests-long/TypingAcceptanceOne.v`.

## `cert/`
`cert397.txt`: the adopted table of 397 certified true pairs (identical
to `../r122/cert/cert397.txt`); it is the oracle of
`setmodel/tests-long/TypingAcceptance.v`.  `false.txt`: the 32 certified
false pairs.  `smm_pairs.txt`, `smm_result.txt`: the 23 pairs asked by the
new diagnostics (20 of `str:smm` on `typing`, 1 of `str:old:3`, 2 of
`str:smm` on `convSpec0`), all certified TRUE in Rocq in this run
(`certify_par.sh`, 4 chunks); they are NOT part of the table (the
acceptance never asks them).

## `probes/` (Rocq-verified timings, each appended to the head of the test file)
- `prep_only_tail.v`: the preparation alone in the VM: 1071.95 s, 2.19 GB
  (quiet machine).
- `orc_cost_tail.v`: the list oracle `uo` in the VM: 397 calls on table
  pairs 0.87 s, 397 reverse calls 0.72 s (about 2 ms per call).
- `conj_tail.v`, `run_conj.sh`: one conjunct of the acceptance after the
  preparation (`conj i`: 0 = level set, 1 .. 7 = the conjuncts in the
  order of `str:fin`, with the two `validb` together as 6, 8 = the
  preparation alone); nine runs at the same time, all `c = true`; totals
  in seconds: 1186, 1160, 1245, 1518, 1169, 2057, 1160, 2409, and 1157
  for the preparation (`longtest/timings.txt`).

## `longtest/` (Rocq-verified, `setmodel/tests-long/`)
`timings.txt`: wall time, CPU time, peak memory and the `Qed` time of
each long test (all `EXIT 0`): `TypingAcceptance.v` (two oracles) 4336.6 s
/ 3.21 GB, `TypingAcceptanceOne.v` (one oracle) 4341.0 s / 3.19 GB, the
three parallel parts 2246.6 / 1973.4 / 2309.8 s and their assembly
`TypingAcceptancePar.v` 4.3 s; the monolithic draft of the two-oracle
file 1:13:35.  The runs overlapped on a 32-core machine.
`print_assumptions_par.txt`: `Print Assumptions` of the three theorems of
`TypingAcceptancePar.v` (primitive int / float / string axioms only).
The first version of the test (the arm alone, `Qed` 3588.4 s on a quiet
machine) hung in the next proof and was killed; the cause and the writing
rule are in the header of `TypingAcceptance.v` and in the handoff.
