# Recorder, run 118

Untrusted native recorder for the born acceptance on the real block of
`PCUICTyping.typing` (same layout as `../r117/README.md`, read it first).
All scripts hard-code `<scratchpad>/r118/rec`, `/cert`, `/q`; adjust the
paths before reuse.  `certify.sh` uses `../r117/parse.py`.

## Build
`Rec3.v` = `cat head3.v body3.v diag3.v diag4.v diag5.v diag5b.v diag6.v
.. diag18.v ext3.v`; `zsh run_build5.sh` (Rocq part about 4 min, OCaml
part about 13 min, executable 75 MB; `run_build5.sh` stops when the Rocq
step fails, `run_build4.sh` does not).  Run as
`(ulimit -s unlimited; [RECALL=1] [CUT=n] [DIAG=..] FALSEF=cert/false.txt ./rec4.exe cert/cert.txt <conjuncts>)`;
the conjunct list is ONE comma-separated argument; with a `DIAG` mode
pass `99` (an "index out of bounds" exception at the end is harmless).
Without `RECALL` an uncertified universe query answers false; with
`RECALL=1` it answers true and is printed (`ALLUN` lines), and the
collection stops at the first failing field of a constructor.

## New in run 118
- `diag15.v`, `DIAG=l8` with `L8=<comma list>`: `cap` (the per-entry cap
  `mvp_copy_capb_lx_l` of NestedMvpBornLx.v with the lead oracle
  `mvp_copy_cvy8`), `cfl` (its first failing sub-check: 1 closedu, 2 args
  n15, 3 rec_ctors, 4 rec_sorts, 5 lead, 6 indices, 7 beta), `keys` (the
  key check with the `_mt` arms read in `msh_mt`, failing sub-checks per
  key: 1 icontainer, 2 npars, 3 copy order, 4 `mvp_s2_key_okb`, 5 beta),
  `keysh` (`mvp_born_keyb_sh`).  `gul8s` crashes in the recorder: do not
  use.
- `diag15.v` also holds the string diagnostics `DIAG=str:<mode>:<keys>`:
  `ld8` (lead with the oracle cvy8), `ask` (allb per failing born field:
  index conversion, sort, captures, with the sorts), `lfs` (late fields of
  ctors lead), `ord` (copy order), `bk8` (beta alternatives per field).
- `diag16.v`: `str:b16` (beta alternatives per field, old compiled block
  against born block), `str:bld` (beta-lead test).
- `diag17.v`: `L8=keys17` (key check with `mvp_beta_key_okb_wylx` at the
  lead oracle cvy8, block `msh_mt`), `keys17b` (same, alternatives read in
  the born block `bsh_mt`), `keyshx` (`mvp_born_keyb_shx`), `vdiff`.
- `diag18.v`: `L8=vdet`, per old copy the components of `mvp_varity` that
  differ between `mvp_copies` and `bsh_cps` (1 sort, 2 number of captures,
  3 capture types, 4 capture sorts, 5 number of indices, 6 index types,
  7 index sorts, 8 binder names); first line `1000 + #mvp_copies`,
  `[#bsh_cps]`.

## Certification of the universe table
`cert/collect.sh TAG` runs four `RECALL=1` jobs and gathers the
uncertified queries in `new_TAG.txt`; `cert/certify.sh TAG` decides them
in Rocq (`mvp_tab_certw`) and appends to `cert.txt` / `false.txt`.
Final state: `cert/cert.txt` 356 certified pairs, `cert/false.txt` 58
false pairs, fixed point at round 6 (`cert/new_6.txt` has no pair outside
the two files).

## Outputs
- `cert/rl8_6.out` (`L8=cap,cfl,keys,keysh,keys17,keys17b,keyshx,vdiff`),
  `cert/rd8_6.out` (`DIAG=d8`), `cert/rc_6.out` (conjuncts
  `0,1,2,3,4,6,7,8,9,11`), `cert/rcfx_6.out` (`DIAG=cfx`), all `RECALL=1`
  under the final table; `cert/vdet.out`.
- `o_ask.out`, `o_ask15.out`, `o_ask15r.out`, `o_ask34.out` (allb),
  `o_ld8.out` (lead 11 15 18), `o_lfs.out` (ctors lead 9 20), `o_ord.out`
  (copy order 15 16 18), `o_b16.out`, `o_bk8.out`, `o_bld.out` (beta).
  The `o_*` outputs were taken before the last certification rounds:
  their universe bits are reliable only where the pair was certified.
- `mkp19.sh CERT OUT.v` + `runp.sh NAME`: the Rocq probe P19;
  `P19.out` its output (the only Rocq-verified numbers of this run).
- `timing/`: `mk.sh` (timed build), `timing.py` and `timing.txt`
  (before / after table), `pa.sh` (the `Print Assumptions` check).
