(* Distributed under the terms of the MIT license. *)
(** * Reduction certificates in a realized model (item 3, option N-B)

    A reduct computed by a certificate of [NestedMvpNorm] has the same
    denotation as the term it comes from, in every realized model of the
    environment and under every valuation satisfying the context; the term
    denotes an element of its type.  This is the semantic layer of the
    normalizing gate arm: it is obtained from the typed conversion
    [mvp_nred_sound] and the soundness of typed conversion in a realized
    model ([realized_sound_in]); no hypothesis is added to the ones the
    environment step already has (a well-formed environment and its model). *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedMvpNorm ModelRealizedEnvironment.
Module ModelNestedNorm (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRealizedEnvironment.ModelRealizedEnvironment Z C.
Import L.
Set Default Goal Selector "!".

Theorem mvp_nred_model {cf : checker_flags} (Σ : global_env) (g : genv) φ c Γ t t' Ty :
  realized_env_model Σ g -> wf Σ ->
  (Σ, φ) ;;; Γ |- t : Ty -> mvp_nred (lookup_env Σ) c t = Some t' ->
  Pcm (Σ, φ) g Γ t t' Ty.
Proof.
  intros modeled wfΣ ht hr.
  destruct (realized_sound_in Σ g φ Σ modeled wfΣ eq_refl) as [_ conversion].
  apply conversion.
  exact (mvp_nred_sound (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct))
           (gcc := structural_guard_checker_correct) (lookup_env Σ) (Σ, φ) wfΣ (fun k => eq_refl) c Γ t t' Ty ht hr).
Qed.

(** The two readings separately: equal denotations, and membership of the
    redex in its type. *)
Corollary mvp_nred_interp {cf : checker_flags} (Σ : global_env) (g : genv) φ c Γ t t' Ty :
  realized_env_model Σ g -> wf Σ ->
  (Σ, φ) ;;; Γ |- t : Ty -> mvp_nred (lookup_env Σ) c t = Some t' ->
  forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx g v γ Γ ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  intros modeled wfΣ ht hr v γ hv hγ.
  destruct (mvp_nred_model Σ g φ c Γ t t' Ty modeled wfΣ ht hr) as [h].
  exact (sndS (h v γ hv hγ)).
Qed.

End ModelNestedNorm.
