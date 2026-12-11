# Run 231: native `typing`-top baseline after the restructuring (measurement only)

Tree: branch setmodel-m6 at 65be74897 (run 230 handoff). Paused baseline (af5ec37b0, run 205-211):
`gate {7,12,15,25} ~25.6 s | cert {} nkeys=41 keyfails={} ~16.4 s` (driver `g top`, oracle uot205+NEW421).
Tags: [M] measured in this run, [I] inferred. All native runs used `OCAMLRUNPARAM=o=120`.

## Result

- [M] **No drift.** The current tree reproduces the paused line bit-for-bit:
  `rdg gate r=true [1111111011110110111111111011111111] fails={7,12,15,25} | rdg cert r=true [1111111111111111111111111111111] fails={} nkeys=41 keyfails={}`.
- [M] The G25 field dump (`g g25`, 47 fields including the printed `t:` terms), the `g b` cross-check
  (`gate_b false`, `cert_b true`) and the gate 7/12 conjunct/key diagnostics are identical to the paused-era
  binaries (`scratch r210/ty-head.exe` pure, `r210/ty.exe` diagnostic), run side by side on the same load.
- [M] No universe renumbering: certificate C205 gives `(2, [true; true])`, and every level named in
  `TypingTopDefs.PT205` (= PT181 ++ PT205x) exists in the quoted environment. No table edit, no theory edit.

## Timings (3 interleaved rounds, same machine, `g top`)

| round | load | r231 gate | r231 cert | load | paused control gate | control cert |
|---|---|---|---|---|---|---|
| 1 | 14.5 | 26.7 s | 16.7 s | 15.5 | 26.3 s | 16.9 s |
| 2 | 16.1 | 27.1 s | 21.1 s | 22.0 | 33.4 s | 16.2 s |
| 3 | 18.6 | 25.7 s | 16.3 s | 14.7 | 26.2 s | 16.7 s |

- [M] The machine was shared (load 14-22 on 32 cores; the paused figures were taken at load 5-6). Round 2 outliers
  (cert 21.1 s / control gate 33.4 s) coincide with load spikes.
- [I] Rounds 1 and 3 put the rebuilt driver within ±0.5 s of the paused binary under identical conditions, so
  the restructuring did not change the native cost. Re-time on a quiet machine before quoting absolute numbers.
- [M] `g b`: gate_b 16.7 s, cert_b 26.7 s (control 16.5 s / 26.7 s).

## Why no drift (causes ruled out)

- [M] PR 19 (6a541e2fb, positivity stored at block level, 2026-12-08 04:57) is an ancestor of the pause commit
  af5ec37b0 (12:23 the same day): the paused baseline already included it.
- [M] af5ec37b0..HEAD changes no file defining the quoted universes (EnvironmentTyping.v, BasicAst.v,
  PCUICTyping.v, PCUICCumulativitySpec.v, Universes.v, Environment.v, All_Forall.v). The only common/pcuic
  change is 6fa483ece (UniverseState.v, a universe-comparison shortcut lemma). The quoted environment
  (`safechecker/theories/nested-checker/PCUICNativeTypingData.v`) is unchanged since before the pause.
- [M] Universe check `design/r231/U231.v.txt` (run with `c.sh U231.v` after copying to `$S/ty/`):
  `(1957, 422, [])`, i.e. 1957 level occurrences in 422 pairs and none missing from
  `global_levels (universes typing_environment)`. The names from the brief are present and used:
  PCUICTyping.118 (34 occurrences in TypingTopDefs.v), PCUICCumulativitySpec.911 and .920 (13 each),
  BasicAst.625 (150), List.970 (9). PT205x is exactly `(PCUICTyping.118, PCUICCumulativitySpec.911)` and
  `(PCUICTyping.118, PCUICCumulativitySpec.920)`.
- [M] `design/r205/C205.v.txt` gives `(2, [true; true])` in 13.1 s, 2.49 GB.
- [M] The run 227 pruning and the merges did not change what the driver reaches. The DFS lists the same 191 DEF
  constants as the paused (r210) list.out, `assumptions.out` lists only primitive int/float/string axioms, and
  extraction places absorbed modules as submodules of their hosts.

## Rebuild steps that worked

Environment: `eval $(opam env --switch=rocq-dev --set-switch)`,
`export OCAMLPATH=/home/rocq4lean/wt-setmodel-m6/template:$OCAMLPATH`.

1. [M] `timeout 3000 make -j8` gave exit 0, recompiling about 270 theory files in about 11 min.
   `make -f Makefile.rocq -q real-all` gave 0.
2. [M] The long-test objects were stale (`make -q` = 1, 74 recompiles). I ran
   `rm -f tests-long/*.vo; timeout 4000 make -j8 long-test-typing long-test-cs`: exit 0, 2284 s wall
   (concurrent with the native build), 5.06 GB peak.
3. [M] The native driver: `mkdir -p $S; cp design/r231/build.sh.txt $S/build.sh; S=$S bash $S/build.sh 8`
   (here `S=/tmp/claude-1004/s/154336136332/scratchpad/r231`). It produces `$S/ty.exe`.
   - DFS: 15-21 s, 3.1 GB, 191 DEF, no OPQ.
   - Extraction: 67-73 s, 5.9 GB.
   - Cold native compile: 1474 s (first attempt) / 1634 s (second, full recompile) wall, 13.7-13.9 GB peak.
     Machine at start: 99 GB available, load ~4-10.
4. [M] Recipe change (driver/archive issue, fixed in `design/r231/`). The r185 build script combined with the
   r205 TyList fails at the final `main.cmx` with "This variant expression is expected to have type bool"
   (`TyExt.rocq_X_ty_run_scope ()`).
   - Cause: since r187, every `ty_run_*` in TyList takes the extra `z` (ZCN) flag, but `r185/main.ml.txt`
     predates it. The matching `main.ml` (r205, with Dbg-based modes) existed only in scratch.
   - Archived now:
     - `r231/main.ml.txt` (r205 main.ml);
     - `r231/Dbg.ml.txt` (= r186/Dbg.ml.txt);
     - `r231/gen.py.txt`: the r185 gen.py with the r205 root list, adding ty_run_zchg/gate_t/keyt/kfields/lokdbg,
       which main.ml calls;
     - `r231/build.sh.txt`: r185 c.sh/mk.sh/exthead.v, r205 TyList.v, plus the r231 files above. It deletes
       stale `ext/*.ml{,i}` that are absent from the new extraction (absorbed modules).
   - [M] Adding the roots changes the extracted `Nat.ml`, so the first build after the switch is a full
     recompile (~27 min). Later TyList/main changes are incremental again.
   - [M] Not re-tested: `r185/exthead.v.txt`'s head-only build (`head`/`exthead` modes). The archived
     `exthead.v` is used as the extraction header and compiles.
5. [M] Diagnostic binary (not used for the baseline line): `S=$S bash design/r231/diag.sh.txt` (about 1 min on
   top of a built `$S/ty/ext`). Then run `OCAMLRUNPARAM=o=120 R210GUL=1 R231G15=1 $S/dg/ty.exe g top`.
   - It applies the Compile/L12/Share/Target hunks of `r210/hacks.diff.txt` (they apply cleanly; L12 at offset
     -1) and a new R231G15 print wrapper around `mvp_born_ctor_chkb2` (NestedMvpBornBodiesFinalU2).
   - Its gate/cert line equals the pure line.

## Failing sets in detail (current tree)

### Gate 25 (xokb[0]): 47 failing fields [M]

All 47 are cls=fixed and noR=true. Counts are field × occurrences, from `ty.exe g g25`. The class labels follow
R210-globalconv-unlock.md [I].

| class | n | fields |
|---|---|---|
| A2 | 8 | conv_App q21, conv_Lambda q19, conv_LetIn q18, conv_Prod q17 (×2 each) |
| A (conv) | 12 | conv_beta q14, conv_upA_beta q16, conv_up_Prod q8, conv_up_dom q8, conv_zeta q9, conv_η_fun q9 (×2 each) |
| A (copy-instantiation) | 3 | localenv_cons_abs q6, localenv_cons_def q7, All_cons q5 |
| C | 16 | conv_Case q25 ×2, conv_Case q27 ×2, conv_Fix q16 ×2, conv_CoFix q16 ×2, conv_fix_up q8 ×2, conv_cofix_up q8 ×2, conv_ctx_inst_ass q10, conv_prims_array q6, conv_prims_array q7, All2_cons q7 |
| C2 | 2 | case_side_info q12, All2i_cons q13 |
| E | 2 | All_cons q4 ×2 (FixObligation prod) |
| existT | 4 | existT q4 ×2, existT q6 ×2 |

Notes:
- [M] A-class total = 15 (12 + 3) and E = 2, sum 47. The brief's "A 16" (from R210 "A (16)") overcounts by
  one: 8+16+16+2+2+4 = 48. The field list itself is identical to the paused binary's.
- [I] The C rows split as follows: 12 conv_Case/Fix/CoFix/fix_up/cofix_up fields are removable by conversion
  into prod copies; 4 are intrinsic (conv_ctx_inst_ass q10, conv_prims_array q6/q7, All2_cons q7).
- [I] E and existT need unpack.
- [M] First field: convSpec0 ctor 8 conv_App q21, a `lift_typing0`-headed premise.

### Gates 7 / 12 (stepchk[2] / stepchk[7], `mvp_born_okb_final` over b / bo) [M]

Per gate evaluation:
- `R210GUL closed=true allb=true ctorsb=true consb=true kb=false copies=false capb=false origs=true`.
  The failing conjuncts are **kb, copies, capb**.
- `R210GUL2 capsok=true copiesin=false capbT=false copiesrec=true capsclosed=true`.

kb failures (`R210KB`, all with `capatl=false icnu=npars=order=s2=true beta=false`):
- key#36 `prod/2`: cause C.
- key#15 and key#18 `convSpec0/5`: the same β-redex as gate 15.

copies and capb:
- copies fails at `R210CV convSpec0/conv_App q=21 CONST notgt=false` (the A2 lift_typing0 field).
- capb fails at `R210CAPB entry fail convSpec0/5`.

[M] These lines are identical to the paused-era diagnostic binary run without variant flags. The only
difference is printer truncation depth, which changes the printed terms. (The archived r210/g7g12-diag.txt
"p1g" section is the P1 variant, where gate 15 is closed, so keys 15/18 do not appear there.)

### Gate 15 (stepchk[10], `mvp_born_keys_chkb2`) [M]

There is exactly one failing ctor check:
`R231G15 key=convSpec0/5 ind=convSpec0 ctor#21=conv_iota_irrel nargs=24 g=15 lead_inst=false`.
- The failing conjunct is `mvp_lead_instb_g`.
- The second index is `iota_red 0 #17 ((λ x:term. rev (up[BasicAst.625→List.970] term) (make_projections …)) …)`.
  This is the let-bound `get_proj` λ substituted in by ZCN, a β-redex whose λ is typed at `list@{List.970}`
  against the application's `list@{BasicAst.625}`. It is the same redex as run 210 / handoff T2.

## What was not measured

- Absolute timings on a quiet machine. Load was 14-22 here, while the paused numbers were taken at load 5-6.
  Only the side-by-side comparison with the paused binary is meaningful.
- The `head`/`exthead` head-only build modes of r185 were not rebuilt.
- PA10 (Print Assumptions baseline) was not re-run. Extraction assumptions were checked (primitive axioms only).
- No variant (P1/let-keep/δ/unpack) was re-measured; only the plain `g top` and the diagnostics above.
