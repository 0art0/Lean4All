(* Distributed under the terms of the MIT license. *)
(** * Telescopes are well formed contexts

    Four inversions, split out of Conversion/PCUICChainProdInj.v so that they
    can also be used BELOW PCUICConstructSpine.v, which that file imports.
    Upstream the main lemma is [PCUICArities.isType_it_mkProd_or_LetIn_wf_local],
    and PCUICArities.v is not built on this branch. *)
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICEquality PCUICValidity PCUICValidityFull PCUICInduction.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Section TelescopeWfLocal.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The BODY of a well typed [tLetIn], in the extended context; the companion
    of [PCUICValidity.inversion_LetIn_decl], which gives the declaration.  The
    body's type is left open, since [type_LetIn] concludes at a [tLetIn] and a
    sorting of the whole is only chain-connected to it. *)
Lemma inversion_LetIn_body {Γ} {na : aname} {b B t T} :
  Σ ;;; Γ |- tLetIn na b B t : T -> ∑ A, Σ ;;; Γ ,, vdef na b B |- t : A.
Proof using All.
  intros H. depind H.
  - eexists. eassumption.
  - eauto.
Qed.

(** A telescope over a well typed body is a well formed context.  Upstream this
    is [PCUICArities.isType_it_mkProd_or_LetIn_wf_local], which this branch does
    not have (PCUICSpine.v and PCUICArities.v are not built here).  The
    induction is from the OUTERMOST binder in, and the inversions of [tProd]
    and [tLetIn] carry exactly the declaration [wf_local] wants; the CODOMAIN's
    type is left open, which is what lets the [tLetIn] case go through, its
    inversion producing a type that is not a sort. *)
Lemma it_mkProd_or_LetIn_wf_local (Δ : context) :
  forall Γ B T, Σ ;;; Γ |- it_mkProd_or_LetIn Δ B : T -> wf_local Σ (Γ ,,, Δ).
Proof using All.
  induction Δ using ctx_length_rev_ind; intros Γ0 B T h.
  - exact (typing_wf_local h).
  - rename Γ into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in h.
    rewrite /app_context -app_assoc.
    destruct d as [na [b|] ty]; cbn in h.
    + destruct (inversion_LetIn_body h) as (A & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
    + destruct (inversion_Prod_codom h) as (s2 & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
Qed.

(** The same induction, reading off the BODY's typing rather than the context's
    well formedness.  The body's type is again left open, and that is enough
    for a body that is a sort: [PCUICValidity.inversion_Sort_wf] then says the
    sort is well formed, which is what an [arity_spine] into a sort asks for. *)
Lemma it_mkProd_or_LetIn_body (Δ : context) :
  forall Γ B T, Σ ;;; Γ |- it_mkProd_or_LetIn Δ B : T ->
    ∑ T', Σ ;;; Γ ,,, Δ |- B : T'.
Proof using All.
  induction Δ using ctx_length_rev_ind; intros Γ0 B T h.
  - exists T. exact h.
  - rename Γ into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in h.
    rewrite /app_context -app_assoc.
    destruct d as [na [b|] ty]; cbn in h.
    + destruct (inversion_LetIn_body h) as (A & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
    + destruct (inversion_Prod_codom h) as (s2 & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
Qed.
End TelescopeWfLocal.
