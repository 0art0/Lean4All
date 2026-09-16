(* Distributed under the terms of the MIT license. *)
(** * The legacy algorithmic conversion is incomplete at blocked irrelevant matches

    [PCUICNormalLegacy.whne] classifies two kinds of match on an IRRELEVANT
    inductive as neutral: [whne_tCase_irrel], a singleton match whose deep
    type test fails, and [whne_tCase_empty], a match on an empty inductive.
    The neutral layer [conv_ne] of PCUICAlgoConv.v has no rule for either:
    its only match rule, [cn_Case], demands [inductive_relevance = Relevant].

    So such a match is not related to ITSELF at a type that leaves the whnf
    layer no escape, that is a relevant type in weak head normal form which is
    neither a product ([cd_eta_fun]) nor an applied inductive
    ([cd_eta_record], [cd_ne_ind]).  A type variable is the typical case:
    [cast (h : A = B) a : B], with [h] a variable and [A], [B] distinct
    variables, is a singleton match on an irrelevant equality whose return
    type and branch type differ, hence blocked, at the relevant neutral type
    [B].  [cumul_Refl] relates it to itself, so [SpecImpliesAlgoStatement]
    fails there.

    [legacy_algo_no_self_comparison] below is the machine checked core: no
    algorithmic derivation relates such a match to itself.  The hybrid
    relation of PCUICAlgoConvHybrid.v repairs exactly this with
    [hcn_Case_irrel], which is why completeness is pursued there. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICCumulativitySpec PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICAlgoConv
     PCUICAlgoConvProps PCUICOpenStatements.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section LegacyIncomplete.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma conv_ne_tCase_relevant {Γ pb ci p c brs u A} :
  Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] u ▹ A ->
  inductive_relevance Σ ci.(ci_ind) = Some Relevant.
Proof. intro h. depelim h. assumption. Qed.

Lemma conv_ne_whnf_tCase_relevant {Γ pb ci p c brs u A} :
  Σ ;;; Γ ⊢ tCase ci p c brs ~W[pb] u ▹ A ->
  inductive_relevance Σ ci.(ci_ind) = Some Relevant.
Proof. intro h. depelim h. exact (conv_ne_tCase_relevant c0). Qed.

(** At the whnf layer a match is related only through the neutral layer,
    unless the type is irrelevant, a product or an applied inductive. *)
Lemma conv_whnf_tCase_relevant {Γ pb ci p c brs u A} :
  Σ ;;; Γ ⊢ tCase ci p c brs ≤D[pb] u : A ->
  (is_irrelevant typing Σ Γ A -> False) ->
  (forall na B C, A <> tProd na B C) ->
  (forall i univ args, A <> mkApps (tInd i univ) args) ->
  inductive_relevance Σ ci.(ci_ind) = Some Relevant.
Proof.
  intros h hirr hprod hind. depelim h.
  all: try exact (conv_ne_whnf_tCase_relevant c0).
  all: try (exfalso; exact (hind _ _ _ eq_refl)).
  all: try (exfalso; exact (hirr i)).
  all: try (exfalso; exact (hprod _ _ _ eq_refl)).
  (* the left subject of [cd_Ind] and [cd_Construct] is an application spine *)
  all: exfalso; match goal with H : tCase _ _ _ _ = mkApps _ ?l |- _ =>
    destruct l using rev_ind;
    [discriminate H|rewrite mkApps_app in H; discriminate H] end.
Qed.

Context {wfΣ : wf Σ} (hTest : IrrelevantCaseTestConsistent Σ).

(** The obstruction.  A neutral match on an irrelevant inductive, at a relevant
    weak head normal type that is neither a product nor an applied inductive,
    is not algorithmically related to itself. *)
Theorem legacy_algo_no_self_comparison {Γ pb ci p c brs A} :
  whne Σ Γ (tCase ci p c brs) ->
  inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
  whnf Σ Γ A ->
  (is_irrelevant typing Σ Γ A -> False) ->
  (forall na B C, A <> tProd na B C) ->
  (forall i univ args, A <> mkApps (tInd i univ) args) ->
  Σ ;;; Γ ⊢ tCase ci p c brs ≤A[pb] tCase ci p c brs : A -> False.
Proof using wfΣ hTest.
  intros hne hirrel wA hrel hprod hind h. depelim h.
  pose proof (eB := red_typed_at_whnf (hTest := hTest) wA r). subst B.
  pose proof (et := red_typed_at_whnf (hTest := hTest) (whnf_ne _ _ _ hne) r0).
  subst t'.
  rewrite (conv_whnf_tCase_relevant c0 hrel hprod hind) in hirrel.
  discriminate.
Qed.

(** Hence (O8) fails as soon as such a match is well typed. *)
Corollary legacy_spec_implies_algo_refuted {Γ ci p c brs A} :
  wf_local Σ Γ ->
  Σ ;;; Γ |- tCase ci p c brs : A ->
  whne Σ Γ (tCase ci p c brs) ->
  inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
  whnf Σ Γ A ->
  (is_irrelevant typing Σ Γ A -> False) ->
  (forall na B C, A <> tProd na B C) ->
  (forall i univ args, A <> mkApps (tInd i univ) args) ->
  SpecImpliesAlgoStatement -> False.
Proof using wfΣ hTest.
  intros wfΓ ht hne hirrel wA hrel hprod hind hO8.
  apply (legacy_algo_no_self_comparison (pb := Conv) hne hirrel wA hrel hprod hind).
  apply (hO8 Σ Γ Conv _ _ A wfΣ wfΓ).
  exact (cumul_Refl typing Σ Γ Conv _ A ht).
Qed.

End LegacyIncomplete.
