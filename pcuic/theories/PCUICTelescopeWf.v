(* Distributed under the terms of the MIT license. *)
(** * Telescopes are well formed contexts

    Inversion of annotated products and lets, followed by iteration over a
    telescope. These facts require no typing boundary or conversion-boundary theorem.
    Upstream the main lemma is [PCUICArities.isType_it_mkProd_or_LetIn_wf_local],
    and PCUICArities.v is not built on this branch. *)
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICEquality PCUICInduction.

From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion}.


Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Section TelescopeWfLocal.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The body of a well typed let is typed in its definition context, even
    when the last typing rule changes the type of the whole let. *)
Lemma inversion_LetIn_body {Γ} {na : aname} {sd b B t A T} :
  Σ ;;; Γ |- tLetIn na sd b B t A : T -> ∑ A, Σ ;;; Γ ,, vdef na sd b B |- t : A.
Proof using All.
  intros H. depind H.
  - eexists. eassumption.
  - eauto.
Qed.

Lemma inversion_Prod_codom {Γ na sA sB A B T} :
  Σ ;;; Γ |- tProd na sA sB A B : T ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB.
Proof using Type.
  clear wfΣ. intro h. depind h; eauto.
Qed.

(** A telescope over a well typed body is a well formed context.  Upstream this
    is [PCUICArities.isType_it_mkProd_or_LetIn_wf_local], which this branch does
    not have (PCUICSpine.v and PCUICArities.v are not built here).  The
    induction is from the OUTERMOST binder in, and the inversions of [tProd]
    and [tLetIn] carry exactly the declaration [wf_local] wants; the CODOMAIN's
    type is left open, which is what lets the [tLetIn] case go through, its
    inversion producing a type that is not a sort. *)
Lemma it_mkProd_or_LetIn_wf_local (Δ : context) :
  forall Γ s B T, Σ ;;; Γ |- it_mkProd_or_LetIn Δ s B : T -> wf_local Σ (Γ ,,, Δ).
Proof using All.
  induction Δ using ctx_length_rev_ind; intros Γ0 s B T h.
  - exact (typing_wf_local h).
  - rename Γ into Δ0. rename X into IH.
    rw it_mkProd_or_LetIn_app in h.
    rw /app_context -app_assoc.
    destruct d as [na [b|] ty ds]; cbn in h.
    + destruct (inversion_LetIn_body h) as (A & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ _ hbody).
    + pose proof (hbody := inversion_Prod_codom h).
      exact (IH Δ0 ltac:(len; lia) _ _ _ _ hbody).
Qed.

(** The same induction, reading off the BODY's typing rather than the context's
    well formedness.  The body's type is again left open, and that is enough
    for a body that is a sort: [PCUICValidity.inversion_Sort_wf] then says the
    sort is well formed, which is what an [arity_spine] into a sort asks for. *)
Lemma it_mkProd_or_LetIn_body (Δ : context) :
  forall Γ s B T, Σ ;;; Γ |- it_mkProd_or_LetIn Δ s B : T ->
    ∑ T', Σ ;;; Γ ,,, Δ |- B : T'.
Proof using All.
  induction Δ using ctx_length_rev_ind; intros Γ0 s B T h.
  - exists T. exact h.
  - rename Γ into Δ0. rename X into IH.
    rw it_mkProd_or_LetIn_app in h.
    rw /app_context -app_assoc.
    destruct d as [na [b|] ty ds]; cbn in h.
    + destruct (inversion_LetIn_body h) as (A & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ _ hbody).
    + pose proof (hbody := inversion_Prod_codom h).
      exact (IH Δ0 ltac:(len; lia) _ _ _ _ hbody).
Qed.
End TelescopeWfLocal.

End AbstractPositivity.

Set Default Goal Selector "!".
