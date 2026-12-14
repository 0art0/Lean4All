# Run 263: container registration through the environment oracle

Base 2dfc30216. Commit d4fc94b87 (T0+T1). Tags: [m] measured, [i] inferred, [g] guess.

## Counts (typing environment, design/r263/Meas4.v.txt, output Meas4-T1.out.txt) [m]

| state | typing | convSpec0 | term | registered containers |
|---|---|---|---|---|
| base (run 262) | 204/229 | 638/661 | 58/63 | All3; All; All2; sigT; option; t_; list; prod |
| after T1 (d4fc94b87) | **220/229** | **642/661** | 58/63 | All3; conv_ctx_inst; All_local_env; All; All_def_body_c; All_def_type_c; All2i; All2; ctx_inst; All_local_env_c; sigT; def; context_decl; option; binder_annot; t_; list; prod (18) |

Registration `(p1, nq)` [m, design/r263/Q3.out.txt]: All_local_env (0,0), All_local_env_c (0,0),
ctx_inst (0,1), conv_ctx_inst (0,1), All_def_type_c (0,1), All_def_body_c (0,2), All2i (2,1),
def (0,1), context_decl (0,1), binder_annot (0,0), prod (0,1).
Not registered: primitive_typing_hyps, case_side_conditions, case_branch_typing, conv_prims,
branch, predicate, convSpec0.

## What changed

* T0 (prototyped directly in tree, not out-of-tree: deviation). Guard threaded through
  ContInvF/GenF (ModelContainerFam): `Context (H) (hH : gclosed H)`; `hmaps`, `hacc`, `hPokF`,
  `hfs`, `hqs` hold under `H w`; `NFH w := H w -> NFF w` replaces `NFF` in the least-fixpoint
  argument (`NFH_inv`, `NFH_closed`); `hGH : forall w, GG w -> H w`.
  The access data of the family container is explicit (`famN_B`, `famN_g`, `famN_acc`), so
  `ccompG_famN`/`ccompG_fam_gen` build a `ccompG (GG w)` whose data needs no guard proof;
  `ccomp_famN`/`ccomp_fam_gen` keep their statements (via `ccomp_at`). `ccompG` moved from
  ModelNestedAuto to ModelContainerFam.
* Generic oracle (ModelContOk/ModelContAuto): `fs_sound gb nw H fs`, `fields_smallgb fs`,
  `pi_okgb fs`, `qsortsgb fs` (a parameter is a small sort OR its type passes `fs`),
  `famc_okgb fs`; `fields_smallb ok`, `pi_okb ok`, `famc_okb ok` are the `fsmallb ok` instances
  with unchanged statements. `fam_ccompG_envg`, `fam_small_envg`, `fam_heqg` take `H`/`hfs0`.
* Registration (ModelNestedAuto): `regfs xo rest cs kn s0` with `xo : option UnivConstraintSet.t`;
  `None` is the run-262 check, `Some φ` adds `fsmall2b kn cs s0 (clos_cs φ s0) (bf_of rest)
  (cst_find rest)`. `reg_okb`/`reg_find`/`reg_ofx`/`cs_ofx`/`cont_okbx` take `xo` (and `rest`);
  `reg_of`, `cs_of`, `cont_okb`, `cs_env` are the `None` instances with unchanged statements.
  Oracle soundness: `orc_ok G rest` (bsmall blocks of `bf_of rest` and `cst_find` constants under
  `G w`), `tails_ok xo G decls := forall k, xo <> None -> orc_ok G (skipn (S k) decls)`,
  `cons_ok xo G`; `regfs_sound`; `cs_envx xo G hGc hφ decls : cont_okbx xo decls -> tails_ok xo G
  decls -> cont_env G (genv_of decls) (cs_ofx xo decls)`. `ind_find`, `bf_of`, `bf_of_ok`,
  `cst_find` moved here from ModelNestedShapeC.
* Environment (ModelBlocks): the `shape_env` premise is now the env_model of every tail of the
  prefix, `(forall k, env_model (mk_global_env univs (skipn k rest) retro))`;
  `env_model_wf_pos` (statement unchanged) proves all tails by induction.
  `nested_shape_gen` gains `xo`, `cons_ok` and `tails_ok` premises; `nested_shape_autoc` takes all
  tail models and `cont_okbx (Some (snd univs))`, discharging `tails_ok` with `bf_of_small` and
  `cst_find_type` at `hm k`. `nested_shape_auto`, `shape_env_auto`, `env_model_wf(_gen/_pos)`,
  `env_model_wf_nested` unchanged.
* `cs_ofx` computes the tail once (`let cs := cs_ofx xo rest`): the old `cs_of` evaluated it twice
  per block, exponential under vm_compute [m: Q3 timed out at 3000 s before, 615 s after].
* Test tests/Mutual/ModelContOracleTests.v: vm_compute equalities on the real quoted
  declarations (`ale_oreg`, `alec_oreg`, `ci_oreg`, `cci_oreg`, `adt_oreg`, `adb_oreg`, `a2i_oreg`,
  `noorc_oreg` = none of them registers without the oracle).

## Still failing [m] (classes from Meas4-T1.out.txt)

* typing: occ:app 4, case_side_conditions 1, case_branch_typing 1, primitive_typing_hyps 1,
  convSpec0 1, cont-bad:All(level) 1.
* convSpec0: free-notsmall:app 10 (λ-redex heads), occ:app 6, free-notsmall:prod 2, conv_prims 1.
* term: occ:app 3, predicate 1, cont-bad:list(level) 1.
* Container checks that fail with the oracle [m, Meas5 before qsortsgb; rerun not done after]:
  primitive_typing_hyps, case_side_conditions, case_branch_typing, conv_prims: Q-params of
  product/constant/inductive type and `pi-leaf`; branch, predicate: no family parameter, pi-leaf.

## Not done

T2 (occ:app), T3 (no-family-parameter containers, convSpec0 as container), T4 (λ-redex) were
not started (budget). Full-environment oracle registration costs 615 s under vm_compute [m];
per-container checks in the test take 3–18 s [m].
