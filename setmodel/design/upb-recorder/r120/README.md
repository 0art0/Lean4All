# Recorder, run 120

Untrusted native recorder for the born acceptance on the real block of
`PCUICTyping.typing` (same layout as `../r119/README.md`, read it
first).  Only the files that changed since run 119 are stored here; every
other source (`head3.v`, `diag3.v` .. `diag19.v`, `diag21.v`, `diag22.v`,
`p21_tail.v`, `p22_tail.v`, `build4.sh`) is the one of `../r119/`.  All
scripts hard-code `<scratchpad>/r120/rec`, `/cert`, `/q`; adjust the
paths before reuse.  `cert/certify.sh` uses `../r117/parse.py`.

## Build
`gen.sh` assembles `Rec3.v` (`head3.v body3.v diag3.v .. diag19.v
diag21.v diag22.v diag23.v ext3.v`; `diag20.v` is dropped: option B is
now a mode of the theory); `zsh run_build5.sh` (Rocq part about 4 min,
OCaml part about 13 min, executable 76 MB).  Run as
`(ulimit -s unlimited; KB=0|1 [RECALL=1] [CUT=n] [DIAG=..] [L8=..] FALSEF=cert/false.txt ./rec4.exe cert/cert.txt <conjuncts or 99>)`,
or through `runr.sh OUTNAME KB [ENV=VAL ..] -- args`.  `KB=1` builds the
table in the mode of option B (`mvp_ftk = true`, the hybrid rule
`mvp_bixn_key_b` of NestedMvpBornNu.v), `KB=0` in the run 107 mode.
Conjunct 5 of `chku` (the old key check) does not terminate in reasonable
time: run `0,1,2,3,4,6,7,8,9,11`.

## New in run 120
- `body3.v`: `prep {orc} (kb : bool) (_ : unit)`; `ext3.v`: `prepfk`;
  `main3.ml`: the environment variable `KB`, and `DIAG=ents`.
- `diag23.v`: the acceptance with the extended raise check
  (`mvp_cv_d9`, NestedMvpConvRup2.v; `mvp_born_okb_gul10`,
  NestedMvpBornL10.v), conjunct by conjunct: `L8=` selectors `al10`
  (allb), `cap10`, `cfl10` (first failing cap sub-check), `ct10` (ctors
  lead), `keys10` / `keys10b` (key check, alternatives in `msh_mt` /
  `bsh_mt`).  `DIAG=ents`: one line per entry (old/born, number of
  captures, capture sorts, `okb_u`, body sort, copy sort, key).
- `tb.v`: the small-environment comparison of the two modes (test
  environments 0-8 of runs 56/57/84 and the wrappers WA-WD), section 10.2
  of `../../D118-1-copy-sort.md`.
- `cert/collect.sh TAG KB`: one measurement round (all boolean and
  string diagnostics with `RECALL=1`), writes the new uncertified pairs
  to `new_TAG.txt`; `cert/certify.sh TAG` certifies them in Rocq.

## Results before the projection annotation (`out/`, untrusted; lines cut at 700 characters)
- `cert/`: `cert.txt` 383 certified true pairs (377 of run 119 and the 6
  of round b1), `false.txt` 79 certified false pairs.  Rounds: b1
  (hybrid, 6 new pairs, 6 true: `new_b1.txt`, `r_b1.txt`), b2 (hybrid)
  and c2 (moving, control): no new pair, fixed point.
- `rc_*.out` (conjuncts of `chku`, old oracles), `rl8_*.out` (the
  `L8=` selectors), `rd8_*.out`, `rcfx_*.out`, `rents_*.out`
  (`DIAG=ents`): `_b2` hybrid B, `_c2` moving.  The table of section
  10.4 of the design document is read off `rl8_b2.out` / `rl8_c2.out`.
- `timing/`: `B0.txt` / `B1.txt`, isolated compile times of the 43 files
  downstream of `NestedMvpBornBeta2.v` (`cone.txt`) before and after
  option B (`iso.sh`).

## After the projection annotation (commit `302091217`)
- The recorder was rebuilt after the change of the data file and of the
  elaborator.  Round t1 (hybrid): no new pair (`cert/new_t1.txt` is
  empty), the 383 table is still a fixed point.  `out/*_t1.out`: the
  measurements; same failing lists as `_b2`.
- `out/t7_pj9_15.out` (`DIAG=str:pj9:15`): the projection arm of
  `mvp_infer_cvp` on `conv_quot_lift` / `conv_quot_ind` (all conditions
  hold).  `out/t7_ld9_15.out`, `out/t7_ld9_18.out`: the lead of entries
  15 18 (only `conv_iota_irrel` is left).  `out/t3_ld9_11.out`: the lead
  of entries 11 12.  `out/t5_lf9_15.out`: ctors lead of entry 15, per
  constructor the first born field, the lead and the beta fields after
  the first born field.
- `t7/`: `patch.py` (the edits of the three files as exact-string
  replacements, used to validate them in a scratch tree before touching
  the sources), `c.sh` / `cs.sh` (scratch compile against that tree),
  and the Rocq probes with their logs: `PjProbe.v` (which declarations
  and which `tProj` nodes changed, pins, idempotence), `T3Probe.v` /
  `T3b.v` (entries 11 12: the elaborated constructors and the
  conversion checks on the tail of the conclusion index), `T5Probe.v`
  (`conv_iota_irrel`: let-bound arguments and the variables of the
  conclusion indices).
- `timing/P0s.txt`, `P0.txt` (before), `P1s.txt`, `P1.txt` (after):
  isolated compile times of the data file, its safechecker dependants
  (`isos.sh`) and the setmodel elaborator files and tests (`iso.sh`).
- `t6/`: the comparison of `NestedMvpBornCtor`, `NestedMvpBornAll`,
  `NestedMvpBornBody` with their versions before run 119 (`old.sh`
  builds a tree with the eleven old sources; `cmp*.sh` interleave the
  runs; `cmp*.txt` the times).
- `t2b_gen.py`: generated the proofs of `NestedMvpBornMt.v` from those
  of `NestedMvpBornCtor.v`, `NestedMvpBornOld.v`, `NestedMvpBornIdx.v`
  by substitution.

## The Rocq probe P24
`mkp24.sh CERT OUT.v` builds the probe (the preamble of the recorder
and `p24_tail.v`: the acceptances `gul10`, `gul10b`, `gul11` of
NestedMvpBornL10.v / NestedMvpBornMt.v on the table in mode kb);
`runp.sh P24`.  `P24.out`: the result under `cert/cert.txt` (383
pairs).  Order of the tuple: table size; (closure, ctors red, cons,
copies_valid, recb, origs, raw args); (lead alone d8, allb d8, allb
d9); (cap gul9, cap gul10, ctors lead gul9, ctors lead gul10); (key
check `msh_mt` gul9, `bsh_mt` gul9, `msh_mt` gul10, `bsh_mt` gul10);
(gul9, gul10, gul10b, gul11).
