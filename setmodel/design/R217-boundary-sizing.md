# R217: sizing of step 3 (the Core/Mutual boundary record), scratch only

Run 217, 2026-12-09, base 3ab190bd6. **No theory or test file in the repository was changed.** Every experiment was run on copies in the session scratch directory. They are archived under `design/r217/` as `.txt` files: diffs against the repository files, the new scratch files and the scripts. Scratch files contain no Admitted and no Axiom.

Tags: **[M]** measured or compiled, **[I]** inferred from reading, **[G]** guess. The machine was shared; load averages are given next to the timings.

## 0. What was compiled [M]

| Experiment | Files | Result |
|---|---|---|
| e1 | `ModelSoundG` = Core/ModelSound made generic in `{gc : GuardChecker}`. `cofix_guard_false` becomes a section hypothesis `hcofix`. The ConsistencySpec and PCUICStructuralGuard imports are dropped. | compiles, 12.9 s |
| e2 | The Mutual Include chain (ModelLfp, ModelWfRec, ModelRecursive, ModelW, ModelRel, ModelFix, ModelFixOk, ModelAbsTyped, ModelFixSol, ModelFixType, ModelGlobal) on top of e1, with the global instance still in Core | all compile; the only proof edit is 2 bullets plus 1 Require in ModelGlobal |
| e3 | Core with **no** guard instance and no positivity import: ModelPCUICLemmas (instance removed), NestedUnaryObservations (unused import removed), ModelInterp, ModelAbsSyntax, ModelTelescope, ModelInductive, ModelCase, ModelAbsSem, ModelQuot, ModelSound (= e1 plus the record section) | all compile. `Print Instances GuardChecker` is empty, and `Print Libraries` lists no PCUICStructuralGuard, PCUICGuardCorrectProofs, ConsistencySpec or SupportedSpec (`r217/HCheck.*`) |
| e4 | The e2 chain on top of e3. The global instance moves to a new file `GuardInst` (2 lines), which GModelRecursive Requires. | all compile |
| record | `const_interp`, `ind_fix_interp` (the owner's record) and `decl_facts`, plus `model_sound_rec`, appended to the e3 ModelSound | compiles; `model_sound_rec` is proved by `intros hg [] [] []; apply model_sound_par; assumption` |
| concrete instance | `ConcreteInstance.v.txt`: the three records for `genv_of` under `env_model` + `fix_blocks`, and `sound_in_fix_par'` via `model_sound_rec` | compiles, 3.5 s; it consists of the existing bullets of `sound_in_fix_par`, reordered |
| trivial instance | `TrivialInstance.v.txt`: `g_triv`, `g_triv_ok`, and `triv_ind_fix_interp` under "every block is an arity block", with hypotheses `hnofix`/`hnocofix` | compiles |

The Nested/ and tests/ clients were not compiled against the generic Core. Neither was the full build, PA10, or the long tests.

## Q1. The record

Section `Sound` of ModelSound has these hypotheses (lines at 3ab190bd6). They are sorted into three groups:

| Hypothesis | Line | Shape | Group |
|---|---|---|---|
| hconst hdelta hquot hquot_ty hquot_lift | 639-655 | interpretation of constants and quotients | `const_interp` (not in the owner's record) |
| hind | 909 | `g_ind ≡ ind_sem` (informative) | **ind_fix_interp** |
| hind_sub | 914 | members of `g_ind` are in `ind_sem` and satisfy `projs_ok` | **ind_fix_interp** |
| hempty | 919 | a non-informative `g_ind` lies in its sort | **ind_fix_interp** |
| hctor | 924 | `g_ctor ≡ ctor_sem` | **ind_fix_interp** |
| hbranch | 928 | `g_branch ≡ branch_sem` | **ind_fix_interp** |
| hclosed | 931 | `ind_closed (declared_name Σ)`, syntactic | decl_facts |
| hsmall | 933 | `tsmall` of the constructor telescope, semantic smallness | **ind_fix_interp** |
| hsingle_ctors | 1292 | Prop elimination to Type implies one constructor, syntactic | decl_facts |
| hsingle_args | 1297 | fields of such a constructor are `∅`, semantic | **ind_fix_interp** |
| hirr_prop | 1780 | Irrelevant implies a propositional sort, syntactic | decl_facts |
| hproj_rec | 1996 | projections imply one constructor and `on_projections`, syntactic | decl_facts |
| hfield_prop | 2001 | propositional fields of records are `∅`, semantic | **ind_fix_interp** |
| hfix | 2195 | every `fix_prems` fixpoint has a unique solution | **ind_fix_interp** |
| (new) hcofix | e1:2204 | `cofix_prems Γ mfix -> False` | **ind_fix_interp** |
| huniq | 2673 | `declared_minductive` is functional (environment freshness) | decl_facts |
| hfree | 2674 | `PrimitiveFree Σ` | decl_facts |
| hvar | 3191 | `g_ind` respects variance | **ind_fix_interp** |

The Parametric section adds `irr own hown`. These are not boundary hypotheses: `sound_par` quantifies over them.

Findings:
- Every `ind_fix_interp` field has the shape "`g` interprets X" or "the interpretation is small or is `∅`". **None mentions positivity** [M: the record compiles in e3, where no positivity library is loaded except PCUICPositivityDefault, which upstream PCUIC loads transitively].
- `hfix` and `hcofix` mention guards **only through `fix_prems`/`cofix_prems`**. Those contain `fix_guard`, `cofix_guard` and `guard_obligations` of the *abstract* class `gc` that `typing` is parametrised by, plus `wf_fixpoint`/`wf_cofixpoint` (PCUIC, not guard-specific) [M]. This is unavoidable: they restate the premises of `type_Fix`/`type_CoFix`. No concrete guard occurs.
- The 6 decl_facts fields are syntactic facts about accepted declarations. They hold for any criterion and carry no model content [I]. They could stay as separate hypotheses or get their own record (the scratch does the latter). Merging them into the owner's record is possible but hides that they need no model. I recommend keeping them separate (decision D-A).
- Possible merges [I]:
  - `hind` and `hind_sub` could be merged into one "`g_ind` equals the restriction of `ind_sem` to `projs_ok`".
  - `hsingle_args` and `hfield_prop` could become one "propositional fields are `∅`" field.
  - Not done: merging would change proofs.
- `hcofix` could later be generalised to "cofixpoints are interpreted". With the structural guard, `False` is the only instance there is [I].

The record as compiled (appended to the scratch `HModelSound.v` before `End`; `fix_prems`/`cofix_prems` are the Section Sound definitions, closed over `Σ g`):

```coq
Section Rec.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).

(** Constants and quotients: unchanged section hypotheses (not part of the
    owner's record, they are not about inductives or fixpoints). *)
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

(** Core soundness parametrised by the record: a pure repackaging of
    [model_sound_par]. *)
Theorem model_sound_rec :
  genv_ok g -> const_interp -> decl_facts -> ind_fix_interp -> sound_par Σ g.
Proof.
  intros hg [] [] [].
  apply (model_sound_par Σ g hg); assumption.
Qed.

End Rec.
```

Records are generative. The record must therefore live in the Core functor (here: at the end of ModelSound) so that every Include sees the same type [M: the first draft `R1Record-firstdraft.v.txt`, a separate functor, worked only for its own instance].

## Q2. The three guard ties

| Tie | What is used | Cheapest change | Measured cost |
|---|---|---|---|
| `cofix_guard_false` (ModelSound:196-199), used at type_CoFix :3381, conv_CoFix :3567 and Parametric type_CoFix :4240 | `PCUICGuardCorrectProofs.structural_cofix_guard_false`, at the global instance | Section hypothesis `hcofix : forall Γ mfix, cofix_prems Γ mfix -> False`. `cofix_prems` = the premises of type_CoFix (wf_local, cofix_guard, def types, def bodies, wf_cofixpoint). The 3 one-liners become about 4-line proofs that convert the TPX premises with the existing `wfl_tp`/`def_types_tp`/`def_bodies_tp` (`_pp` in Parametric) and apply `hcofix`. | [M] 3 proofs repaired, about +20 lines in ModelSound; 2 one-line bullets in ModelGlobal |
| `PabsT0`/`PabsT`/`PArgs` (:689-733) and the `pabs_*` lemmas (:2287-2663) | Only the *syntax* function `FixShape.abstract` (SafeChecker/GuardChecker/PCUICFixShape), not the GuardChecker class or instance | **None needed.** PabsT0 is already guard-generic. The only change is to import `PCUICFixShape` directly, since it used to come in through the dropped PCUICStructuralGuard import. | [M] 0 proofs changed |
| global `structural_guard_checker` instance (ModelPCUICLemmas:12-13) | Picked up implicitly by every `typing` occurrence in Core | Add `{gc : GuardChecker}` to the contexts of Section Sound and ParTel, and to the top-level `proj_inv` (:287) and `par_stmt` (:613). `own_stmt` does not mention typing. Delete the instance lines from ModelPCUICLemmas. | [M] 0 proofs changed, 4 binders added |

Totals for ModelSound [M]: 39 diff lines (26 added) without the record section. Of these, 3 proof scripts changed (the cofix cases) and 2 statements gained a `{gc}` binder. Beyond those 3, no proof was broken by the genericity.

Earlier estimates were too high. R215 S9 put this at "high risk, 1-3k lines" and S10 called it "research". With gc generic, the ModelSound part is about 40 lines. The cost lies in the instance move for downstream files (Q4).

## Q3. The import tie

- [M glob] ModelSound uses nothing from ConsistencySpec or SupportedSpec: the glob shows only the library reference.
- [M] e1/e3 compile without it.
- The one indirect dependency was `FixShape.abstract`, which came from PCUICStructuralGuard (ModelSound:8), not from ConsistencySpec. It is replaced by `From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.`
- [M] `Core/NestedUnaryObservations.v:7` imports `PCUICPositivityDefault PCUICWeakeningEnvTyp` and uses neither (glob). Dropping the line compiles.
- No other Core file requires a root, Mutual or Instance file [M grep]. **Nothing needs to move into Core.** Mutual files that need SupportedSpec (ModelBlocks) or SupportedPositivity (ModelRecursive, ModelRelBlock) keep their imports. That is the Mutual -> Instance direction, which the layering allows.

## Q4. Genericity in the guard checker

- [M] ModelSound states and proves everything for an arbitrary section variable `{gc : GuardChecker}`. `About model_sound` shows `forall {cf} {gc : PCUICGuard.GuardChecker} Σ g, …` (e1 CheckG).
- [M] Downstream, with the instance still global in Core (e2): the whole Mutual chain compiles unchanged except for the 2 `hcofix` bullets in ModelGlobal. These are in `sound_in_fix_par` and in the `model_sound_par` use near :2097, each `- intros Γ0 mfix0 [_ [hcg _]]. exact (PCUICGuardCorrectProofs.structural_cofix_guard_false _ _ _ hcg).` One Require was added.
- [I] The other `model_sound_par` applications (Nested/ModelGenericBlocks.v:1004, Nested/ModelRealizedEnvironment.v:339) need the same one bullet each. 8 non-Core sites mention `model_sound_par`; only these 4 apply it.
- [M] With the instance removed from Core (e3/e4): the Mutual chain compiles once the 2-line `GuardInst` file (`#[global] Existing Instances structural_guard_checker structural_guard_checker_correct`) is Required by ModelRecursive, the first Mutual file of the chain.
- [M script, closure.py] Of the 242 non-Core theories/tests files that load ModelPCUICLemmas, **24 do not load ModelRecursive**, so they would lose the instance:
  - tests/Nested/ModelNestedProjectionMutual
  - Mutual/ModelFibreSmall
  - ModelNestedParameterLets, ModelNestedSourceIndexGuard, ModelNestedUniformTelescope
  - NestedMvpArgUp, NestedMvpBodyCheck, NestedMvpBorn{Arity,Body,Ctor,FieldCk,FieldCkC,Fields,Idx,IxC,IxW,Old,Strip,StripC,Typing}, NestedMvpCopyZ, NestedMvpCtorTyping, NestedMvpNpOnCtor, NestedMvpOrigSortU

  About 19 of them mention typing (coarse grep). Each needs one Require of the instance file [I]. These are mechanical but unverified.
- Public theorems [I]: their statements use `typing`/`wf_ext` with the implicit `gc` resolved by instance search. Root Consistency and NestedEnvConsistency load Mutual, hence `GuardInst`, so the elaborated statements stay the same term. The proofs then instantiate `model_sound_par` at the structural instance. The only new constant they depend on is `structural_cofix_guard_false`, which is already in their closure through the old `cofix_guard_false`. Print Assumptions should therefore stay byte-identical. **Not measured** (PA10 was not run).

## Q5. Mutual side: the concrete instance

[M] `ConcreteInstance.v.txt` proves `concrete_const_interp`, `concrete_decl_facts` and `concrete_ind_fix_interp` for `genv_of Σ.(declarations)` under `env_model Σ` and `fix_blocks`. The proofs are **exactly the 23 bullets of `sound_in_fix_par`**, reordered by a script; no new proof was needed. `ri_fix` comes from `fix_blocks`, and `ri_cofix` from `structural_cofix_guard_false`. So the concrete instance is a pure repackaging.

What is missing [I]:
- (a) `env_model` has no fixpoint field: `hfix` is supplied by the separate `fix_blocks` (`fix_blocks_of_checks`, ModelGlobal:1108). To make the record exactly "env_model ⇒ record", `fix_blocks` either becomes a hypothesis of the instance (as in the scratch) or is folded into a lemma `env_model -> fix_blocks` (it already exists in effect, through `sound_in_checked`).
- (b) `em_*` and the record fields are not in the same order, which is cosmetic.
- (c) `decl_facts` are currently proved inside the env induction (`env_model_cons`). Separating them from the model part would be a proof change and is not needed.

## Q6. Trivial instance

The trivial criterion is `positive_inductive _ _ _ := False` (an empty `PositivityCriterion`, EnvironmentTyping.v:1292). With it, `on_inductive_positive : (arities_decl mdecl = mdecl) + positive_inductive …` (EnvironmentTyping.v:2336-2350) forces the left disjunct. `arities_body` (Environment.v:1461-1470) then gives `ind_ctors = []`, `ind_kelim = None` and `ind_projs = []` for every body [I].

What was proved in scratch [M, `TrivialInstance.v.txt`]: `g_triv := mk_genv gconst (fun _ _ _ _ => ∅) triv_ctor (fun _ _ _ _ _ _ => [])`, where `triv_ctor` looks up `ctor_sem`. Then `g_triv_ok`, and `triv_ind_fix_interp : ind_fix_interp Σ g_triv` under these hypotheses:
- `harity` (every declared body has no ctors, kelim None, no projs);
- `huniq`;
- `hnofix`/`hnocofix` (fix_prems / cofix_prems are uninhabited).

The individual fields:
- ri_ind and ri_ind_sub are vacuous, since `ind_informative` is false.
- ri_empty holds because `∅ ∈ interp_sort` (new 1-line lemma).
- ri_var holds by reflexivity.
- ri_ctor uses the lookup and `huniq`.
- ri_branch, ri_small, ri_single_args and ri_field_prop are vacuous: no constructors, kelim None, no projections.

Fixpoints and cofixpoints [I], from reading `wf_fixpoint_gen` and `wf_cofixpoint_gen` (PCUICCumulativitySpec.v:718-759) and `check_recursivity_kind` (:660-669):
- `mfix = []` gives `map_option_out [] = Some []`, which is false.
- Otherwise the block `ind` must satisfy `forallb (is_allowed_ind_elimination kelim sSProp) bodies`. That is false for any nonempty arity block (`is_allowed_ind_elimination None _ = false`, Universes.v:2183-2188).
- **Gap: a block with no bodies passes** (`forallb [] = true`; `check_no_projections` also passes). Ruling it out needs an inversion lemma: the recursive argument's type is `tInd` of that block, possibly behind smashed lets. It is typed by `on_def_type`, and typing `tInd` needs `nth_error [] i = Some _`, which is impossible. Estimated 150-400 lines [G], or zero lines if the corollary assumes every block has at least one body (decision D-C).
- `hnofix` and `hnocofix` therefore remain hypotheses in the scratch.

Still missing for a full corollary [I]:
- `const_interp` (constants need the env induction, i.e. the constant part of `env_model_cons`);
- `decl_facts`: closed and uniq from wf; irr_prop from `ind_relevance_compat`; single_ctors and proj_rec are vacuous; free comes from the hypothesis on retroknowledge.

There are two routes:
- **Route A (cheap, [I] about 50-150 lines):** derive the corollary from the existing concrete theorem. An arity-only env satisfies `only_supported`: `variant_decl` and `sprop_elim_proofs` are vacuous without ctors. `plain_positivity` needs the params to be block-free, which takes one lemma from wf. A wf env under the trivial criterion is wf under the default criterion; this needs one monotonicity lemma for `on_global_env` in `pc`, since only `on_inductive_positive` mentions `pc` [I]. This route still depends on Mutual.
- **Route B (independent of Mutual, [G] 400-900 lines):** run an env induction for constants only, a copy of the constant/quotient part of `env_model_cons`, plus the fixpoint inversion above.

Corollary statement (proposed, not compiled):

```coq
Theorem consistency_no_inductives {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext cf trivial_positivity Σ ->            (* every inductive block is an arity block *)
  (forall kn m, declared_minductive Σ kn m -> m.(ind_bodies) <> []) ->  (* D-C; drop with the inversion lemma *)
  safe_axioms_decls em ac Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```

Here `typing` uses the structural guard instance. Under Route B it can be stated for any `gc` such that fixpoints satisfy `wf_fixpoint`, which they do by type_Fix.

## Q7. Performance and elaboration

Two interleaved rounds per file, wall s ("O" = repo original compiled to scratch, "G" = e2, "H" = e3/e4) [M, `r217/perf.out.txt`]:

| File | O r1 | G r1 | H r1 | O r2 | G r2 | H r2 | Load |
|---|---|---|---|---|---|---|---|
| ModelSound | 12.99 | 15.61* | 17.40* | 12.85 | 12.96 | 12.95 | 2.0-2.2 |
| ModelFixOk | 8.58 | 7.93 | 7.87 | 7.99 | 8.05 | 8.00 | 2.1-2.3 |
| ModelFixType | 16.30 | 15.88 | 16.07 | 15.96 | 16.03 | 16.05 | 2.1-2.3 |
| ModelGlobal | 7.77 | 7.74 | 7.74 | 7.73 | 7.75 | 7.82 | 2.2-2.4 |

\* Round 1 was disturbed: an earlier O/G-only pair measured 12.74/12.92 and 12.78/13.06 (load 1.7-2.25), i.e. +1.4% and +2.2%.

ModelSound costs +0.1% to +2% for the generic version; the downstream files are within noise. Max RSS was unchanged (about 1.17 GB). Instance search saw no elaboration change in the chain: no proof needed `@`-annotations [M]. The "high risk" of R215 S9 did not materialise for Core and the Mutual chain. The protected files (ModelNestedEnv, ModelNestedEnvTests) were not timed because they were not built against the change.

## Q8. Plan for the real build

Each increment is verified independently: `make -j8`, `real-all -q`, `make -j8 tests`, coverage, PA10 byte-identical, protected perf within 3% (3 rounds), and long tests at the end of the group.

| # | Increment | Files | Lines [I/G] | Proofs changed? |
|---|---|---|---|---|
| 3a | Drop unused imports: ConsistencySpec and PCUICStructuralGuard in ModelSound (add PCUICFixShape); PositivityDefault/WeakeningEnvTyp in NestedUnaryObservations | 2 | ~4 | no (pure) |
| 3b | `hcofix` replaces `cofix_guard_false`: `cofix_prems` def, 3 cofix cases, plus 1 bullet in each of the 4 `model_sound_par` applications (ModelGlobal ×2, ModelGenericBlocks, ModelRealizedEnvironment) | 4 | ~35 | yes (3 + 4 small scripts) |
| 3c | `{gc : GuardChecker}` in Section Sound/ParTel, `proj_inv` and `par_stmt` (the instance stays global) | 1 | ~4 | no (statements gain an implicit binder) |
| 3d | Records `ind_fix_interp`/`decl_facts`/`const_interp` and `model_sound_rec` at the end of ModelSound; the concrete instance lemmas in ModelGlobal; optionally re-prove `sound_in_fix_par` through them | 2 | ~130 + ~100 | new proofs only; existing ones unchanged |
| 3e | Move the global instance out of Core: new `Mutual/GuardInst.v` (or into ModelRecursive), Required by ModelRecursive and by the 24 files listed in Q4 | ~27 | ~30 | no (pure Require plumbing); highest risk for elaboration in Nested, perf must be checked |
| 3f | Trivial instance: the record proof (as in scratch) | 1 new | ~120 | new |
| 3g | Trivial corollary, Route A or B (see Q6), plus the `ind_bodies <> []` decision | 1-2 new | A: 50-150, B: 400-900 [G] | new |

3a, 3c and 3e change no proof. 3b changes 7 small proof scripts. 3d, 3f and 3g only add proofs.

## Decisions for the owner

- **D-A:** One record or three? The owner's record holds the 11 inductive and fixpoint fields, `decl_facts` holds 6 syntactic facts, and the constants stay apart. Alternatives: merge everything into one record, or keep `decl_facts` as plain hypotheses.
- **D-B:** Should `ri_cofix` be stated as `False` (all the structural guard gives) or as "every accepted cofixpoint has an interpretation" (more general, but no instance proves it today)?
- **D-C:** For the trivial corollary, should empty mutual blocks (`ind_bodies = []`) be excluded by hypothesis, or should the 150-400 line inversion lemma be paid for?
- **D-D:** Trivial corollary via Route A (cheap, depends on Mutual) or Route B (independent, about 10x more)?
- **D-E:** Where should the moved instance live (`Mutual/GuardInst.v` or ModelRecursive)? Is it acceptable that 24 Nested/tests files gain a Require line?
- **D-F:** Should `hind`+`hind_sub` and `hsingle_args`+`hfield_prop` be merged (a proof change, optional)?

## Not determined

- PA10 and the full build/tests/long tests on any of the changes: no repo build was made.
- Compilation of the 24 Nested/tests files without the Core instance, and of the 2 Nested `model_sound_par` sites with the `hcofix` bullet.
- Timing of the protected files under the change.
- The fixpoint/cofixpoint vacuity proof for the trivial instance, and its constants part.
- The `on_global_env` monotonicity in `pc` (Route A).
