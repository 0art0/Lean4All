(* Distributed under the terms of the MIT license. *)
(** Capture representatives computed without a normalization oracle. Only
    leading lets whose result cache is a sort are contracted. In a typed
    input these are types/propositions, not proofs. No constant, case,
    fixpoint or proof body is unfolded. Recursion follows the original let
    body; substitution is performed after the recursive call. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICClosed PCUICOnFreeVars
 PCUICPositivityReduction PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureReduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint capture_type_zeta (t : term) : term :=
 match t with
 | tLetIn _ _ b _ body (tSort _) => subst [b] 0 (capture_type_zeta body)
 | _ => t
 end.
Lemma capture_type_zeta_nonsort na s b A body T : isSort T = false ->
 capture_type_zeta (tLetIn na s b A body T) = tLetIn na s b A body T.
Proof. destruct T; cbn; intro nonsort; try reflexivity; discriminate. Qed.
Definition capture_type_roots roots := map capture_type_zeta roots.
Definition capture_type_prune Γ roots protected :=
 capture_prune Γ (capture_type_roots roots) protected.

Lemma capture_type_zeta_reduction Σ Γ : forall t,
 positivity_reduction Σ Γ t (capture_type_zeta t).
Proof.
 fix normalize 1. intro t. destruct t; try apply pos_red_refl.
 destruct t4; try apply pos_red_refl.
 eapply pos_red_step; [apply pos_zeta|].
 apply nested_positivity_reduction_substitution. apply normalize.
Qed.
Lemma capture_type_zeta_scoped k t : closedn k t -> closedn k (capture_type_zeta t).
Proof.
 intro scoped. exact (positivity_reduction_closed (empty_global_env, Monomorphic_ctx) [] t
   (capture_type_zeta t) (capture_type_zeta_reduction _ [] t) k scoped).
Qed.
Lemma capture_type_roots_reduction Σ Γ roots :
 All2 (positivity_reduction Σ Γ) roots (capture_type_roots roots).
Proof. induction roots; constructor; [apply capture_type_zeta_reduction|exact IHroots]. Qed.
Lemma capture_type_roots_scoped k roots :
 forallb (closedn k) roots -> forallb (closedn k) (capture_type_roots roots).
Proof.
 intro scoped. apply All_forallb, All_map. eapply All_impl; [now apply forallb_All|].
 intros t ht. now apply capture_type_zeta_scoped.
Qed.

Record capture_type_plan Γ roots protected := {
 ctp_mask : list bool;
 ctp_computed : capture_type_prune Γ roots protected = Some ctp_mask
}.
Definition capture_type_plan_total Γ roots protected :
 closedn_ctx 0 Γ -> forallb (closedn #|Γ|) roots -> capture_type_plan Γ roots protected.
Proof.
 intros context_scope root_scope.
 destruct (capture_type_prune Γ roots protected) as [mask|] eqn:computed.
 - exact {| ctp_mask := mask; ctp_computed := computed |}.
 - destruct (capture_prune_total Γ (capture_type_roots roots) protected context_scope
     (capture_type_roots_scoped #|Γ| roots root_scope)) as [mask success].
   change (capture_type_prune Γ roots protected = Some mask) in success.
   rw computed in success. discriminate.
Defined.
Theorem capture_type_plan_restore Σ Γ roots protected (plan : capture_type_plan Γ roots protected) :
 ((closedn_ctx 0 (capture_context (ctp_mask _ _ _ plan) Γ) = true) *
  All2 (fun original compiled =>
    ((closedn (capture_count (ctp_mask _ _ _ plan)) compiled = true) *
     positivity_reduction Σ Γ original (rename (capture_up (ctp_mask _ _ _ plan)) compiled))%type)
    roots (map (capture_term (ctp_mask _ _ _ plan)) (capture_type_roots roots)))%type.
Proof.
 pose proof (ctp_computed _ _ _ plan) as computed.
 split; [exact (fst (capture_prune_scope _ _ _ _ computed))|].
 eapply capture_prune_reducts_restore; [apply capture_type_roots_reduction|exact computed].
Qed.
