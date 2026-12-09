# Run 218: Core/Mutual boundary build (step 3, increments 3a-3e)

Base 689060858. Commits: 6929d45a7 (3a), c5df09060 (3b), 917794e43 (3c), c338cc2c2 (3d), d9e8b1519 (3e), plus a docs commit.
Total over theories/tests/_RocqProject.in: 33 files changed, 234 insertions, 34 deletions. No public statement changed. PA10 is byte-identical after every commit.

## Increments

- **3a**: removed unused imports. Core/ModelSound loses `ConsistencySpec` and `PCUICStructuralGuard`, and gains `From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.`. Core/NestedUnaryObservations loses `From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.`.
- **3b**: `cofix_guard_false` (which uses the structural guard) is removed from ModelSound and replaced by
  `Definition cofix_prems Γ mfix : Type := (All_local_env (lift_typing1 TPΓ) Γ × cofix_guard Σ Γ mfix × All (on_def_type (lift_typing1 TPΓ) Γ) mfix × All (on_def_body (lift_typing1 TPΓ) (fix_context mfix) Γ) mfix × wf_cofixpoint Σ mfix)%type.`
  `Context (hcofix : forall Γ mfix, cofix_prems Γ mfix -> False).`
  The 3 cofix cases (type_CoFix, conv_CoFix, Parametric type_CoFix) apply `hcofix`. The 4 `model_sound_par` clients each get one bullet, `intros Γ0 mfix0 [_ [hcg _]]. exact (PCUICGuardCorrectProofs.structural_cofix_guard_false _ _ _ hcg).`: Mutual/ModelGlobal (2), Nested/ModelGenericBlocks (1), Nested/ModelRealizedEnvironment (1).
- **3c**: `{gc : GuardChecker}` binders added to `proj_inv`, `par_stmt`, `Section Sound` and `Section ParTel`.
- **3d**: the records and `model_sound_rec` (below), at the end of the ModelSound functor. Mutual/ModelGlobal gets `concrete_const_interp`, `concrete_decl_facts` and `concrete_ind_fix_interp`. `sound_in_fix_par` (same statement) is now proved by `model_sound_rec` applied to the three instances; there is no proof twin.
- **3e**: the global `Existing Instances` of the structural guard moved from Core/ModelPCUICLemmas to the new file `theories/Mutual/Instance/GuardInst.v`, registered in `_RocqProject.in`. `From MetaRocq.SetModel Require Import GuardInst.` was added to Mutual/ModelRecursive (the first Mutual chain file) and to the 24 files that load ModelPCUICLemmas without ModelRecursive: tests/Nested/ModelNestedProjectionMutual, Mutual/ModelFibreSmall, Nested/{ModelNestedParameterLets, ModelNestedSourceIndexGuard, ModelNestedUniformTelescope, NestedMvpArgUp, NestedMvpBodyCheck, NestedMvpBorn{Arity,Body,Ctor,FieldCk,FieldCkC,Fields,Idx,IxC,IxW,Old,Strip,StripC,Typing}, NestedMvpCopyZ, NestedMvpCtorTyping, NestedMvpNpOnCtor, NestedMvpOrigSortU}. No file moved, so there are no stale outputs. tests-long and tools/ are unchanged. ModelNestedEnv.v and ModelNestedEnvTests.v are unchanged, including their Require lines.

## Records (Core/ModelSound.v, inside the functor)

```coq
Section Rec.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).

(** Constants and quotients: the section hypotheses of [Sound] on them. *)
Record const_interp : Type := {
  ci_const : forall c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext Σ cb.(cst_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    g.(g_const) c u v ∈ interp g v γ (subst_instance u cb.(cst_type));
  ci_delta : forall c cb b u v γ, declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    g.(g_const) c u v ≡ interp g v γ (subst_instance u b);
  ci_quot : forall c cb k u v, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    g.(g_const) c u v ≡ quot_val g (subst_instance_valuation u v) k cb.(cst_type);
  ci_quot_ty : forall c cb k, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    exists q m e, cb.(cst_type) = quot_type q m e k;
  ci_quot_lift : forall c cb u v, declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    lift_ok g (subst_instance_valuation u v) cb.(cst_type) }.

(** The owner's record: every inductive type (its type, constructors,
    case, projections) and every accepted (co)fixpoint has an
    interpretation.  No positivity or concrete guard notion occurs; [gc]
    is the abstract guard class [typing] is parametrised by. *)
Record ind_fix_interp : Type := {
  (* inductive types *)
  ri_ind : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args;
  ri_ind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) ->
    x ∈ g.(g_ind) ind u v args ->
    pars_fit g mdecl (subst_instance_valuation u v) args ∧ x ∈ ind_sem g mdecl idecl u v args ∧
    projs_ok idecl x;
  ri_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl -> consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort));
  ri_var : forall ind mdecl idecl vr u u' v args, declared_inductive Σ ind mdecl idecl ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    satisfies v (global_ext_constraints Σ) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    pars_fit g mdecl (subst_instance_valuation u' v) args ->
    g.(g_ind) ind u v args ≡ g.(g_ind) ind u' v args;
  (* constructors and case *)
  ri_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args;
  ri_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv;
  ri_small : forall ind mdecl idecl k cdecl u v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    tsmall g (subst_instance_valuation u v) (lvl (subst_instance_valuation u v) idecl.(ind_sort))
      (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv);
  ri_single_args : forall ind mdecl idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    all_in (fun x => x ≡ ∅) bs;
  (* projections *)
  ri_field_prop : forall ind mdecl idecl cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    nth j bs ∅ ≡ ∅;
  (* accepted fixpoints and cofixpoints *)
  ri_fix : forall Γ mfix, fix_prems Σ g Γ mfix ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))));
  ri_cofix : forall Γ mfix, cofix_prems Σ g Γ mfix -> False }.

(** Syntactic facts about the declarations (they hold of every declaration
    the kernel accepts; no model content, no positivity, no guard). *)
Record decl_facts : Type := {
  df_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  df_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  df_irr_prop : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  df_proj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  df_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  df_free : PrimitiveFree Σ }.

(** Core soundness from the three records: a repackaging of
    [model_sound_par]. *)
Theorem model_sound_rec :
  genv_ok g -> const_interp -> decl_facts -> ind_fix_interp -> sound_par Σ g.
Proof.
  intros hg [] [] [].
  apply (model_sound_par Σ g hg); assumption.
Qed.

End Rec.
```

## Concrete instance (Mutual/ModelGlobal.v)

```coq
Lemma concrete_const_interp {cf : checker_flags} (Σ : global_env) φ :
  env_model Σ -> const_interp (Σ, φ) (genv_of Σ.(declarations)).
Lemma concrete_decl_facts {cf : checker_flags} (Σ : global_env) φ :
  env_model Σ -> decl_facts (Σ, φ).
Lemma concrete_ind_fix_interp {cf : checker_flags} (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  fix_blocks (Σ, φ) (genv_of Σ.(declarations)) ->
  ind_fix_interp (Σ, φ) (genv_of Σ.(declarations)).
(* unchanged statement, proof = model_sound_rec applied to the three *)
Lemma sound_in_fix_par {cf : checker_flags} (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  fix_blocks (Σ, φ) (genv_of Σ.(declarations)) ->
  sound_par (Σ, φ) (genv_of Σ.(declarations)).
```

## Deviation: the cofix field stays `-> False` (decision 2)

The general form "every accepted cofixpoint has an interpretation" is not reachable within ~150 lines of ModelSound. The model's fragment excludes cofixpoints entirely:
- `wfm` (Core/ModelInterp.v) returns `false` on `tCoFix`;
- `interp` sends `tCoFix` to `∅`;
- `Pty` requires `wfm … t`;
- `conv_cofix_proj` and `conv_cofix_up` are discharged because `wfm (mkApps (tCoFix …) …)` is false.

An interpretation field would first need `wfm`/`interp` to admit tCoFix, which affects every wfm lemma and the cofix conversion cases in ModelInterp, ModelAbsSem and ModelSound. That work is far beyond the ModelSound budget. So `ri_cofix : forall Γ mfix, cofix_prems Σ g Γ mfix -> False` is kept, as decision 2's fallback allows. The concrete instance discharges it through the structural guard.

## Core-dependency check (after 3e)

Script: `design/r218/coredep.py.txt`. It follows the transitive SetModel Requires of every theories/Core file. Output (`design/r218/coredep.out.txt`):

```
# final tree (d9e8b1519)
core files checked: 19  with Mutual/Nested deps: 0
# base (689060858)
CORE theories/Core/ModelLfp.v -> ['theories/Mutual/Instance/SupportedSpec.v']
CORE theories/Core/ModelSound.v -> ['theories/Mutual/Instance/SupportedSpec.v']
CORE theories/Core/ModelWfRec.v -> ['theories/Mutual/Instance/SupportedSpec.v']
core files checked: 19  with Mutual/Nested deps: 3
```
`grep -rn "StructuralGuard\|structural_guard\|GuardInst" theories/Core/` prints nothing.

## Stop at 3e: 3f/3g not landed (brief stop rule)

Estimate: 3f is about 300-400 lines (inversion about 130, already compiled; trivial instance about 150; decl_facts from wf). 3g by the independent route needs a constants-only environment induction that recreates the constant/quotient part of `env_model_cons`: decl_ok, genv agreement under extension, `interp_genv_fresh`, `interp_closed`, `instance_valuation_satisfies`, wfm/declared_name weakening. It also needs `df_closed` for arity blocks. That is 600-1000+ lines, so 3f+3g likely exceeds 1200. The 3g statement also has an open choice (below).

### Compiled in scratch (archived `design/r218/InvFix.v.txt`, about 130 lines, no admit)

```coq
Section Inv.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ).
Lemma typed_ind_declared Γ i u args T :
  Σ ⨾ Γ ⊢ tInd i u args : T -> ∑ md id, declared_inductive Σ i md id.
Lemma decompose_up_wf_local t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> wf_local Σ (decompose_prod_assum_up Γ t).1.
Lemma decompose_up_typed t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> ∑ T', Σ ⨾ (decompose_prod_assum_up Γ t).1 ⊢ (decompose_prod_assum_up Γ t).2 : T'.
Lemma check_one_fix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_fix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Lemma check_one_cofix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_cofix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Lemma wf_fixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_fixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn Finite = true.
Lemma wf_cofixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_cofixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn CoFinite = true.
End Inv.
```
This is the zero-body inversion (decision 3), with no extra hypothesis. The block named by an accepted (co)fixpoint has a body (declared_inductive), so under the trivial criterion (every block is `arities_decl`, so `ind_kelim = None`) `check_recursivity_kind` is false. `hnofix`/`hnocofix` therefore become theorems for any `{gc}{gcc}`.

### Proposed 3f statements (file depends only on Core + PCUIC)

```coq
#[export] Instance no_positivity : PositivityCriterion := {| positive_inductive _ _ _ := False |}.
#[export] Instance no_positivity_stable : @PositivityStable no_positivity.
(* in a functor over IZFU, Include/Import of ModelSound *)
Definition g_triv (Σ : global_env_ext) gconst : genv :=
  mk_genv gconst (fun _ _ _ _ => ∅) (triv_ctor Σ) (fun _ _ _ _ _ _ => []).
Lemma triv_ind_fix_interp {cf} {gc} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) gconst :
  @wf no_positivity cf gc Σ -> ind_fix_interp Σ (g_triv Σ gconst).
Lemma triv_decl_facts {cf} {gc} {gcc} (Σ : global_env_ext) :
  @wf no_positivity cf gc Σ -> Σ.1.(retroknowledge) = Retroknowledge.empty -> decl_facts Σ.
```

### Proposed 3g statement (theories/Core/ModelNoInductives.v)

```coq
(** CIC without inductive types has a set model. *)
Lemma consistency_no_inductives {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp) (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext no_positivity cf gc Σ -> safe_axioms_decls em ac Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```
Open choice for the owner: keep quotient constants (they need `ci_quot*`, i.e. the quot_val part of env_model_cons, which is the largest piece of the constants-only induction), or state the corollary for `axiom_free` environments without quotients (`forall kn cb, declared_constant Σ kn cb -> cb.(cst_quot) = None`), which shrinks 3g by about a third. In both versions, note that `safe_axioms_decls` is defined in the root ConsistencySpec (which Exports Mutual/Instance/SupportedSpec) and `em_hyp`/`ac_hyp` in Mutual/ModelAxioms. A Core-only corollary must therefore restate them in Core, or drop them and assume `axiom_free` (simplest; proposed default; `axiom_free` is also defined in ConsistencySpec, so it would be restated in Core: a 3-line definition).

## Verification (every commit; `design/r218/verify.txt`)

`timeout make -j8` 0, `make -f Makefile.rocq -q real-all` 0, `make -j8 tests` 0, coverage prints only the RelevanceSketch line, PA10 byte-identical. Build walls (rebuild after a Core change, nearly full): 3a 746 s, 3b 737 s, 3c 778 s, 3e 769 s, at load 0.7-3.3. Reference full build at r216: 823.6 s. 3d's make reports 1 s because its build ran just before the script, with 0 errors. Final tree long tests: exit 0, 2074 s, load 2.40 -> 1.04 (`design/r218/long-tests.txt`).

## Perf (interleaved base 689060858 vs new, 3 rounds; `design/r218/perf-3c.txt`, `perf-final.txt`)

| file | after 3c (load 1.1-2.3) | final (load 1.0-1.3) |
|---|---|---|
| Core/ModelSound.v | 13.31 -> 13.37 s (+0.5%) | 12.76 -> 12.85 s (+0.7%) |
| Nested/ModelNestedEnv.v | 21.98 -> 21.99 s (+0.0%) | 21.10 -> 21.25 s (+0.7%) |
| tests/Nested/ModelNestedEnvTests.v | 111.68 -> 112.45 s (+0.7%) | 106.77 -> 107.24 s (+0.4%) |

## Follow-up (run 219): 3f and 3g landed

Both landed in `theories/Core/ModelNoInductives.v`. Exact statements, PA and deviations are in `design/R219-no-inductives.md`. Records and the concrete instance are unchanged (above).

```coq
Theorem triv_ind_fix_interp_gen (Σr : global_env_ext) (Σ : global_env) gconst :
  wf Σr -> wf Σ -> (forall kn m, declared_minductive Σr kn m -> declared_minductive Σ kn m) ->
  ind_fix_interp Σr (g_triv Σ gconst).
Corollary triv_ind_fix_interp (Σ : global_env_ext) gconst :
  wf Σ -> ind_fix_interp Σ (g_triv Σ gconst).
Theorem triv_decl_facts (Σ : global_env_ext) :
  wf Σ -> Σ.1.(retroknowledge) = Retroknowledge.empty ->
  (forall ind m id, declared_inductive Σ ind m id -> tclosed (declared_name Σ) 0 (List.rev m.(ind_params))) ->
  decl_facts Σ.
Theorem consistency_no_inductives (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext no_positivity cf gc Σ -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```

(sections: `{cf} {gc} {gcc}`, local instances `no_positivity`, `no_positivity_stable`; `g_triv Σ gconst := mk_genv gconst (fun _ _ _ _ => ∅) (triv_ctor Σ) (fun _ _ _ _ _ _ => [])`.)

Core-dependency check after run 219: `core files checked: 20  with Mutual/Nested deps: 0`. Perf: `design/r219/perf-final.txt`.
