(* Distributed under the terms of the MIT license. *)
(** * Realized environment models (generic mutual layer)

    A semantic environment for source declarations need not be the old
    recursive [genv_of]. Keep its complete obligations explicit, and derive
    typing/conversion soundness for a mutual-first realization.  Run 220:
    moved here from [Nested/ModelRealizedEnvironment.v] (the record and its
    generic consequences) and [Nested/ModelNestedGenv.v] (the plain block
    step [block_step] and its instance agreement). *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelBlocks.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape.
Module ModelRealizedEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlocks.ModelBlocks Z C.
Import L.
Set Default Goal Selector "!".
(** The realized model: at any [g], the premise of [gm_sub] and [gm_rec]
    is the universe constraints.  Run 221: an instance of [genv_model]; its
    fields keep their names and statements. *)
Definition realized_env_model {cf : checker_flags} (Σ : global_env) (g : genv) : Type :=
  genv_model (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) Σ g.
Definition rm_ok {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_ok _ _ _ r.
Definition rm_wfm {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_wfm _ _ _ r.
Definition rm_type {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_type _ _ _ r.
Definition rm_body {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_body _ _ _ r.
Definition rm_quot {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_quot _ _ _ r.
Definition rm_quot_ty {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_quot_ty _ _ _ r.
Definition rm_quot_lift {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_quot_lift _ _ _ r.
Definition rm_ind {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_ind _ _ _ r.
Definition rm_empty {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_empty _ _ _ r.
Definition rm_noctors {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_noctors _ _ _ r.
Definition rm_ctor {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_ctor _ _ _ r.
Definition rm_branch {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_branch _ _ _ r.
Definition rm_closed {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_closed _ _ _ r.
Definition rm_udecl {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_udecl _ _ _ r.
Definition rm_small {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_small _ _ _ r.
Definition rm_single_ctors {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_single_ctors _ _ _ r.
Definition rm_single_args {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_single_args _ _ _ r.
Definition rm_irr {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_irr _ _ _ r.
Definition rm_proj_rec {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_proj_rec _ _ _ r.
Definition rm_field_prop {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_field_prop _ _ _ r.
Definition rm_uniq {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_uniq _ _ _ r.
Definition rm_prim_free {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_prim_free _ _ _ r.
Definition rm_recarg {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_recarg _ _ _ r.
Definition rm_idxcl {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_idxcl _ _ _ r.
Definition rm_cidx {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_cidx _ _ _ r.
Definition rm_var {cf : checker_flags} Σ g (r : realized_env_model Σ g) := gm_var _ _ _ r.
Definition rm_sub {cf : checker_flags} Σ g (r : realized_env_model Σ g) :
  forall φ ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints (Σ, φ)) ->
    x ∈ g.(g_ind) ind u v args ->
    Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x) :=
  fun φ ind mdecl idecl u v args x hd => gm_sub _ _ _ r ind mdecl idecl u v args x hd φ.
Definition rm_rec {cf : checker_flags} Σ g (r : realized_env_model Σ g) :
  forall φ kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> satisfies v (global_ext_constraints (Σ, φ)) ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x,
      x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
      Box (P j a x) :=
  fun φ kn mdecl u v P hd => gm_rec _ _ _ r kn mdecl u v P hd φ.

Definition ordinary_realized_environment {cf : checker_flags} Σ (modeled : env_model Σ) :
 realized_env_model Σ (genv_of Σ.(declarations)) :=
  gm_weaken (fun _ _ _ => True) _ (fun _ _ _ _ => I) Σ _ (env_gm Σ modeled).


Lemma realized_indices {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
  ind_informative idecl -> consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σ, φ)) -> x ∈ g.(g_ind) ind u v args ->
  Box (tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
         (penv g (subst_instance_valuation u v) mdecl (firstn mdecl.(ind_npars) args))
         (skipn mdecl.(ind_npars) args)).
Proof. exact (gm_indices _ (fun _ _ _ h => h) Σ g φ Σ0). Qed.

Theorem realized_sound_in_par {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
 realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) -> sound_par (Σ, φ) g.
Proof. exact (gm_sound_in_par _ (fun _ _ _ h => h) shape_guard_sound Σ g φ Σ0). Qed.
Theorem realized_sound_in {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
 realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
 (forall Γ t T, (Σ, φ) ⨾ Γ ⊢ t : T -> Pty (Σ, φ) g Γ t T) ×
 (forall Γ  t u A, (Σ, φ) ⨾ Γ ⊢ t ≡ u : A -> Pcm (Σ, φ) g Γ  t u A).
Proof. exact (gm_sound_in _ (fun _ _ _ h => h) shape_guard_sound Σ g φ Σ0). Qed.

(** These consistency consequences require the complete semantic contract.
    They do not claim that arbitrary nested declarations already construct it. *)
Theorem realized_consistency {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σ : global_env_ext) g
 (modeled : realized_env_model Σ.1 g) na s t :
 wf_ext Σ -> Sort.is_propositional s = true ->
 Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
 destruct Σ as [base φ]. cbn in modeled |- *.
 intros [wellformed legal] propositional typed.
 destruct (realized_sound_in base g φ base modeled wellformed eq_refl) as [sound conversion].
 destruct (sound [] _ _ typed) as [_ [semantic]].
 destruct legal as [[_ [_ [v valid]]]].
 have member := semantic v (fun _ => ∅) valid ttS. cbn in member. rw propositional in member.
 assert (empty_sort : ∅ ∈ interp_sort v s).
 { rw interp_sort_prop; [exact propositional|]. apply empty_in_power. }
 have contradiction := propPi_app _ _ _ ∅ member empty_sort. cbn in contradiction.
 destruct (ZFinempty _ contradiction).
Qed.
Theorem realized_empty_inductive {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σ : global_env_ext) g
 (modeled : realized_env_model Σ.1 g) ind md body u args t :
 wf_ext Σ -> declared_inductive Σ.1 ind md body -> body.(ind_ctors) = [] ->
 Σ ⨾ [] ⊢ t : tInd ind u args -> False.
Proof.
 destruct Σ as [base φ]. cbn in modeled |- *.
 intros [wellformed legal] declared empty typed.
 destruct (realized_sound_in base g φ base modeled wellformed eq_refl) as [sound conversion].
 destruct (sound [] _ _ typed) as [_ [semantic]].
 destruct legal as [[_ [_ [v valid]]]].
 have member := semantic v (fun _ => ∅) valid ttS.
 destruct (rm_noctors _ _ modeled ind md body u v _ _ declared empty member) as [contradiction].
 destruct contradiction.
Qed.

End ModelRealizedEnv.
