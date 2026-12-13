# Run 262: cumulative (≤) container theory

Base f72248f80 (run 261 docs). Commits (author tabareau, no trailer):
0d6ec87ab (T1 + T2 self-under-tUp), a662b932a (T4), docs.
Claims are marked [m] measured, [i] inferred, [g] guess.

## Counts

| state | typing | convSpec0 | term | registered containers (typing env, `Meas3`) |
|---|---|---|---|---|
| base (run 261) | 204/229 | 574/661 | 58/63 | option; t_; list |
| after T1 (0d6ec87ab) | 204/229 | 574/661 | 58/63 | All3; All; All2; sigT; option; t_; list; prod |
| after T4 (a662b932a) | 204/229 | **638/661** | 58/63 | same 8 |

All [m]: design/r262/Meas3-T1.out.txt, Meas3-T4.out.txt (script Meas3.v.txt,
unchanged from design/r261/Meas3.v.txt).

## T0: prototype, GO (with a different shape than planned)

The R261 diagnosis "no φ gives the = direction" was an artefact of the
measurement closure: `clos_cs φ s0` only adds `l ≤ u0` for `l` in the downset
of `s0`, so it can never prove an upward fact `s0 ≤ x` (`leqcb` is not
transitive). Closing relative to the larger side (`clos_cs φ t` to prove
`s ≤ t`) shows that for every container use in the three blocks the
container sort σ, the block sort s0 and the family leaf sort sP are EQUAL
under φ [m, design/r262/P2.out.txt]. So no level-generic ccomp is needed:
the ccomp stays at the container level, and the only genuine ≤ are

- non-family parameter sorts ≤ container sort (All: `Type@{77} ≤ max(Set,77,78)`),
- the inner product sorts of the family type (`s2` in `pi_okb`, P3 shows
  this is the ONLY blocker of All/All2/All2i/... at the right p1) [m, P3.out.txt],
- container sort of a nested inner container ≤ the outer sort (`list@{77}` in All).

The DOWN direction (family conclusion ≥ container level, used by `hG1` /
`pi_tel_lam`) is the only one that needs a semantic fact; it is threaded as a
guard (`GG`, `cleaf`) checked at the USE site under φ.

## T1: landed (0d6ec87ab)

- ModelContOk: `lsubkb` (increment-aware ⊆), `lvl_leb s s0` (= or ⊆), with
  `lvl_leb_le v s s0 : lvl_leb s s0 -> lvl v s <= lvl v s0` and `lvl_leb_in`
  (cumulativity of `interp_sort`). `qsortsb` uses `lvl_leb` (UP only, so ≤ is
  enough). `fsmallb`/`fields_smallb`/`fields_hfsF/G` take an instance-aware
  oracle `ok : inductive -> Instance.t -> nat -> bool`.
- ModelContainerFam: `hG1` (ContInvF and GenF) takes a guard `GG w`;
  `fib_lfp_ccF`, `ccomp_famN`, `ccomp_fam_gen` take `(hw : GG (subst_instance_valuation u v))`.
  The ccomp data (`Paths ⨯ oneS`, B, g) does not depend on the guard.
- ModelContAuto: `prod_okb`/`prod_okb_lvl` removed; new `topsort`, `pi_leaf`,
  `famsL` (leaf sort of the family param type), `lvl_cod_le`, `pi_leaf_lt`;
  `lvl_super` moved here from ModelNestedAuto (same statement).
  `pi_okb`: product `negb Prop s2 && lvl_leb (topsort B) s2`, leaf
  `negb Prop s && lvl_leb s s0`. `pi_tel_typ`/`pi_tel_lam` take
  `n <= lvl w (pi_leaf t)`; `famc_hG1` takes `lvl w s0 <= lvl w famsL`;
  `fam_ccomp`/`fam_ccomp_env` take `(hw : lvl (siv u v) s0 <= lvl (siv u v) famsL)`.
- ModelNestedAuto:
  - `cleaf c v := lvl v c.(ce_s0) <= lvl v (famsL c.(ce_md) c.(ce_p1) c.(ce_s0))`;
    `cont_ok.co_cc` guard is `G (siv u v) /\ cleaf c (siv u v)`.
  - `ccompG_dec` builds the guarded ccomp from a decidable guard (empty data
    on the other branch); `reg_cont` uses it with `le_dec`.
  - `ce_okb cs s0 ind u n := (p1 <? n) && lvl_leb (subst_instance_sort u ce_s0) s0`
    (cumulativity; the old `ce_s0 == s0 && closedu_sort` is gone).
  - `lvl_eqccb φ s t` (lvl_eqcb, or ≤ both ways each under its own `clos_cs`),
    `cuseb φ c uc s0 := lvl_eqccb φ σ s0 && lvl_leqcb (clos_cs φ L) σ L`
    replaces the `lvl_eqcb` conjunct of `contb_atP`; `cuseb_lvl`, `cuseb_leaf`
    are sound under `satisfies v φ` via `clos_cs_sat`.
- Registration stays guard-free (`cs_env : cont_env (fun _ => True) …`):
  the brief's `cont_env (mono_sat φ)` was NOT needed for the containers that
  now register, and is the blocker for the rest (see below).
- Tests: new tests/Mutual/ModelContCumulTests.v (real All+list env registers
  `[All,1,0; list,0,0]` with `cont_ok`, All2 registers, prod registers; for
  All2i, All_local_env, ctx_inst, conv_ctx_inst, All_local_env_c,
  All_def_type_c the exact failing check is pinned by `vm_compute` equalities
  `*_detail`). ModelContNooccTests: `rp_noreg` → `rp_reg` (prod now registers,
  p1 ∈ {0,1}), `rp_cs = [(0,1)]`. ModelFamTests adapted (ok arity, `GG`, `le_n`).

## T2

- Self under a level-changing tUp: landed in T1 (deviation: folded into the
  T1 commit). `selfb`/`self_G` match on `strip_up t`; `interp_strip_up0`
  (tUp is transparent to interp).
- Nested field whose container is ≤ the block: covered by `ce_okb` ≤ and `cuseb`.
- occ:app (delta through `lift_typing0`, `on_obligation`, …): NOT landed.
  The one typing All use is `All (Up fix_obligation) (λ… on_obligation (λ.. Up(typing …)) …)`
  [m, P5.out.txt]: the self sits under the constant `on_obligation`; the
  automation would need a body oracle plus the ModelFamExt delta lemmas
  (`qacc_delta`, `qacc_famC2`) wired into `field_okb`. Not attempted [i: large].

## T3: NOT landed

branch/predicate have no family parameter (`bodyF` = 0); term's list use is
`list (branch (Up term))` (two-level nesting through unregistered branch) [m, P5].
case_side_conditions/case_branch_typing/conv_prims additionally fail
`Q:qty:prod` (non-sort parameter) [m, P3].

## T4: landed (a662b932a)

`fsmall2b`: `tApp … u _ => constb t || fsmall2b u` and
`tLambda _ _ _ A _ b => fsmall2b A && fsmall2b b`; soundness through new
`app_small n F a : F ∈ 𝕍 n -> app F a ∈ 𝕍 n` and `lam_small`. No
β-reduction. convSpec0 574 → 638 [m]. The 10 remaining `free-notsmall:app`
are the λ-redex heads [i: R261 classification 64/10, and exactly 64 were gained].

## Why the remaining registrations fail [m, design/r262/P4.out.txt, P8.v.txt, ModelContCumulTests]

| container | best p1 | failing checks |
|---|---|---|
| All2i | 2 | `nat` parameter (qsortsb), family domain `nat` (`fsmallb`) |
| All_local_env, All_local_env_c | 0 | fields/domains `context`, `judgment`, `term`, … (not `fsmallb`) |
| ctx_inst, conv_ctx_inst, All_def_type_c, All_def_body_c | 0 | same, plus Q-sorts |
| primitive_typing_hyps, case_side_conditions | 1 | fields, Q (`qty:prod`), pi, noocc |
| branch, predicate | – | no family parameter |

All except branch/predicate need the environment oracle (`fsmall2b` with
`bf_of`/`cst_find`) inside registration. That oracle is sound only under
`env_model` of the prefix and `mono_sat` of its constraints, while ContInvF/GenF
use `hfs`/`hok` at every valuation (`ΦF_maps`, `NwF_small`, and
`Nest_sub_lfpF` via `hmaps` at `wa w'`). Threading `G w` through ContInvF
(`NFF := G w -> …`, every `forall w` hypothesis under `G w`) and giving
`cs_env` the prefix `env_model` is the next step; it is a refactor of the
whole container stack and of `cs_env`/`shape_env_autoc` [i]. DECISION NEEDED.

## Perf [m] (o=120, 3 interleaved rounds, load ≈1)

T1: every file within ±2% (design/r262/perf-T1.txt; TOTAL 225.04 → 225.07 s).
T4: every file within ±1.4% (perf-T4.txt; TOTAL 181.80 → 181.99 s).
