(* Distributed under the terms of the MIT license. *)
(** Concrete structural laws for the ordinary nested positivity criterion.
    The abstract interface lives in Common.EnvironmentTyping and is re-exported
    by PCUICAst. No normalization or semantic positivity claim is made here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Export PCUICNestedPositivity.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".

Lemma positivity_step_lookup (Σ Σ' : global_env) φ Γ t u :
  lookup_agree Σ Σ' ->
  positivity_step (Σ, φ) Γ t u -> positivity_step (Σ', φ) Γ t u.
Proof.
  intros agreement step.
  destruct agreement as [_ lookup _ _].
  assert (inductive : forall ind md id, lookup_inductive Σ ind = Some (md, id) ->
    lookup_inductive Σ' ind = Some (md, id)).
  { intros ind md idecl. unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
    destruct (lookup_env Σ (inductive_mind ind)) as [d|] eqn:found; [|discriminate].
    rw (lookup _ _ found). exact (fun h => h). }
  induction step.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; [|eassumption..]. now apply lookup.
  - eapply pos_iota; [|eassumption..]. now apply inductive.
  - eapply pos_cofix_proj; eassumption.
  - eapply pos_proj; eassumption.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; eassumption.
  - apply pos_up_app.
  - eapply pos_up_case; [|eassumption..]. now apply inductive.
  - apply pos_up_proj.
  - eapply pos_up_fix_arg; eassumption.
  - now apply pos_step_app.
  - eapply pos_step_case; [|eassumption..]. now apply inductive.
  - now apply pos_step_proj.
Qed.

Lemma positivity_reduction_lookup (Σ Σ' : global_env) φ Γ t u :
  lookup_agree Σ Σ' ->
  positivity_reduction (Σ, φ) Γ t u -> positivity_reduction (Σ', φ) Γ t u.
Proof.
  intros agreement red. induction red.
  - apply pos_red_refl.
  - eapply pos_red_step; [|eassumption].
    eapply positivity_step_lookup; eassumption.
Qed.

Lemma positivity_lookup_fresh (Σ Σ' : global_env) name :
  lookup_agree Σ Σ' -> lookup_env Σ' name = None -> lookup_env Σ name = None.
Proof.
  intros [_ lookup _ _] fresh.
  destruct (lookup_env Σ name) as [d|] eqn:found; [|reflexivity].
  pose proof (kept := lookup name d found). now rewrite fresh in kept.
Qed.

(** Opt-in, as every positivity instance is; import this module where the
    nested criterion is meant. *)
#[export] Instance nested_positivity_stable :
  @PositivityStable nested_positivity_criterion.
Proof.
  constructor.
  - intros Σ Σ' φ kn md i T agreement positive.
    eapply nested_positive_constructor_impl; [| | |exact positive].
    + intros. now eapply positivity_reduction_lookup.
    + intros. now eapply lookup_agree_declared_inductive.
    + intros. now eapply positivity_lookup_fresh.
  - intros Σ kn source target i T universes arities positive.
    eapply nested_positive_constructor_block_transport; eassumption.
Qed.
