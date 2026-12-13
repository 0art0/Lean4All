# Run 261: the environment model as smallness oracle

Base a3ac25db1. Tags: [m] measured, [i] inferred, [g] guess.

## Counts (design/r261/MeasC-T1c.out.txt, script Meas3.v.txt) [m]

| Block | run 260 | after T1 |
|---|---|---|
| typing | 35/229 | 204/229 |
| convSpec0 | 80/661 | 574/661 |
| term | 28/63 | 58/63 |

Registered containers: [option; t_; list], unchanged. Intermediate step with the
earlier-block oracle only, before the closure and the constants (Meas-T1a.out.txt): 40 / 95 / 35.
After adding the closure (MeasC-T1b.out.txt): 98 / 375 / 35.

## T1 (commit 59d98de87): what landed

1. `shape_env` (ModelBlocks.v) now puts the per-declaration shape under the
   model of the prefix:
   `(supported_decl kn mdecl /\ (env_model (mk_global_env univs rest retro) -> GMB.shape_decl … rest)) /\ shape_env univs retro rest`.
   `env_model_wf_pos` passes its induction hypothesis. Its statement is unchanged, and so are
   `env_model_wf(_gen)`, `env_model_wf_nested(c)`, `shape_env_auto(c)` and `nested_shape_auto`.
2. Earlier inductives (ModelNestedAuto `bndb`, new `bsmallb`; Section hypothesis `hbsm`):
   a relevant earlier block with a constructor or an elimination and empty local constraints is
   bounded by `𝕍 (lvl (sub u w) idecl.(ind_sort))` when `lvl_leqcb φ (subst_instance_sort u sort) s0`.
   The bound is proved from `env_model rest` in ModelNestedShapeC `bf_of_small`
   (`em_sub` + `gm_small`, union over `{y ∈ oneS | pars_fit}`; no excluded middle).
   `ind_find` now stops at a same-named constant, so a hit is a `declared_minductive`.
3. Constants (new Mutual/ModelConstSmall.v; `constb`, `cokb`, `hcf` in ModelNestedAuto):
   a field `c a1 … ak` with `c` monomorphic, `#|u| = 0`, and `cst_type = Π^k (relevant codomains) Sort s'`
   with `s'` propositional or `≤ s0`, is small. Proof: `gm_type` gives `g_const ∈ interp cst_type`
   (ModelNestedShapeC `cst_find_type`); `ctyb_sound`/`chead_sound` peel the applications with
   `Sm_guard` (the same union trick).
4. Transitive level closure (new Mutual/ModelSatClos.v): `downset φ u0` collects the levels
   below `u0` by well-founded recursion on the number of unused constraints (each constraint
   fires once; `Acc lt`, no counter), and `clos_cs φ s0` adds `l ≤ u0` for each one.
   `clos_cs_sat : satisfies v φ -> satisfies v (clos_cs φ s0)`. `nested_okcb` uses
   `clos_cs φ (blk_sort mdecl)`. Needed because the one-step `lvl_leqcb` cannot see
   `BasicAst.625 ≤ All_Forall.78 = PCUICTyping.118` (BFS depth up to 3 below the block levels).
   In the typing env the downset of 118 has 116 levels, and `clos_cs` costs about 0.5 s under vm_compute.

Changed existing statements: design/r261/stmts-T1.txt (`shape_env`, `nested_okgb`, `nested_okb`,
`nested_shape_gen`, `nested_okcb`, `ind_find`, `nested_shape_autoc`, `bndb`, `fsmall2b`, Section
Block Contexts: new `cdf`, `hbsm`, `hcf`).

## T2 (guarded registration): not landed, and the guard alone would not help

Probes P6/P7/P8 run `famc_okb`'s conjuncts on every candidate `p1` of All, All2, All2i,
All_local_env, ctx_inst, conv_ctx_inst, prod, branch and predicate, with level checks under
`clos_cs φ s0` [m]. All of np/body/Pkn/lvleq/Pu/sinst/nprop/pos/wfm pass. Every candidate fails
some of these:
- `qs` (`qsortsb`): each non-family parameter sort must equal the container sort. Measured is
  only ≤, because the container sort is the max of the parameter levels. For example, All has
  `Type@{77} ≤ max(Set,77,78)`, All2 has `217, 218 ≤ max(Set,217,218,219)`, and prod has
  `lvar 0, lvar 1 ≤ max(lvar 0, lvar 1)`.
- `pi` (`pi_okb`/`prod_okb`): the family type's codomain must be exactly `super s0` and its
  conclusion exactly `s0`. Measured: All p1=1 conclusion `78` is EQphi to `max(Set,77,78)` (the
  only equality), while its domain/codomain are only LEphi. All2, All2i, All_local_env, ctx_inst
  and conv_ctx_inst have conclusions and codomains that are only LEphi, and some are NO
  (All_local_env/ctx_inst/conv_ctx_inst: the `context`/`term` domains sit at `super s0` only
  under ≤).
- `fs` (`fields_smallb` uses `fsmallb`: tRel/tInd only): the free fields of the containers are
  `term`, `list`, `t`, `aname` and `context`, which need the T1 oracle (fsmall2b with
  bf/cdf/φ) instead of `fsmallb`.
- `bodyF`: branch and predicate have no family parameter (not family containers).

Missing constraints: the `=` direction for each of these level pairs (e.g. `All_Forall.78 ≤ All_Forall.77`
for All; `lvar 1 ≤ lvar 0` and the reverse for prod, impossible for a polymorphic block). No φ
contains them, so the fix is semantic, not a guard [i]. `ModelContainerFam`/`ccomp_fam_gen` must
accept parameter sorts ≤ s0 and a codomain ≤ super s0 (cumulativity through `setPi_incl`/`univ_le_incl`),
and `fields_smallb` must take the T1 oracle. Under the guard design from this run, `NFF w j args x := (G w -> old)`
keeps `lfp_sub_NFF` unguarded, all `forall w` hypotheses take `G w`, and `cs_env` gets
`G := mono_sat (snd univs)` (fixed across prefixes). Without the ≤ generalisation it registers
nothing [i]. DECISION NEEDED: approve the ≤ (cumulative) container theory as the next step.

## T3 (occ:app): not attempted

Remaining: typing 4, convSpec0 6, term 3. As in R258, the self is under a level-changing `tUp` inside a
container use [i]. This depends on T2.

## Remaining failing fields [m]

- typing (25): occ:app 4; unregistered All_local_env_c 9, ctx_inst 3, All_def_type_c 2,
  All_def_body_c 2, All 1, case_side_conditions 1, case_branch_typing 1, primitive_typing_hyps 1, convSpec0 1.
- convSpec0 (87): free-notsmall:app 74, occ:app 6, unregistered conv_ctx_inst 4, conv_prims 1,
  free-notsmall:prod 2. The app fields are headed by a bound variable or a λ-redex
  (`app(app(app(app(rel))))`, `app(app(app(lam)))`), not by a constant [i, from P1 at the T1b state].
- term (5): occ:app 3, unregistered predicate 1, cont-bad:list(level) 1.
