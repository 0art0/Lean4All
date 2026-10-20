(* Distributed under the terms of the MIT license. *)
(** Neutral projections retain both source contexts and descend through
    their original scrutinee certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialOrder TemplateConversionPrincipalOrder PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Definition template_split_neutral_progress Γ Δ t u : Prop :=
 exists answer, graph body (split_neutral Γ Δ t u) (Some answer).

Lemma template_split_neutral_shortcut Γ Δ t u
 (shortcut : template_partial_shortcut t u = true) :
 graph body (split_neutral Γ Δ t u) (Some true).
Proof.
 apply (orec_returns_graph body (split_neutral Γ Δ t u)).
 change (orec_returns body (TemplateSplit.neutral_step declarations universes Γ Δ t u) (Some true)).
 unfold TemplateSplit.neutral_step. rw shortcut. constructor.
Qed.

Lemma template_split_neutral_projection_step Γ Δ (p q : projection) c d
 (continued : eqb p q = true -> template_split_neutral_progress Γ Δ c d) :
 template_split_neutral_progress Γ Δ (Ast.tProj p c) (Ast.tProj q d).
Proof.
 destruct (template_partial_shortcut (Ast.tProj p c) (Ast.tProj q d)) eqn:shortcut.
 - exists true. now apply template_split_neutral_shortcut.
 - destruct (eqb p q) eqn:projections.
   + destruct (continued eq_refl) as [answer execution]. exists answer.
     apply template_split_projection; assumption.
   + exists false.
     apply (orec_returns_graph body (split_neutral Γ Δ (Ast.tProj p c) (Ast.tProj q d))).
     change (orec_returns body (TemplateSplit.neutral_step declarations universes Γ Δ
       (Ast.tProj p c) (Ast.tProj q d)) (Some false)).
     unfold TemplateSplit.neutral_step. rw shortcut projections. constructor.
Qed.
End Graphs.

Section Certificates.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Theorem template_split_certified_projection_progress Γ Δ p u pars s c q v args r d
 n m A B sc sd
 (left : C.deep_neutral Σ Γ (tProj p u pars s c) n A sc)
 (right : C.deep_neutral Σ Δ (tProj q v args r d) m B sd)
 (earlier : forall Ξ Ω x y residual,
   template_principal_represents
     (principal_core (partial_neutral_between Ξ Ω x y)) residual ->
   template_partial_evidence_lt residual
     ([pack_comparison_certificate left; pack_comparison_certificate right], 0) ->
   template_split_neutral_progress declarations universes
     (trans_local Ξ) (trans_local Ω) (trans x) (trans y)) :
 template_split_neutral_progress declarations universes (trans_local Γ) (trans_local Δ)
   (trans (tProj p u pars s c)) (trans (tProj q v args r d)).
Proof.
 apply template_split_neutral_projection_step. intro same.
 assert (represented : template_partial_represents
   (partial_neutral_between Γ Δ (tProj p u pars s c) (tProj q v args r d))
   ([pack_comparison_certificate left; pack_comparison_certificate right], 0)).
 { split; [|reflexivity]. exists n, m, A, B, sc, sd, left, right. reflexivity. }
 assert (supported : ∥ {certificates & template_partial_neutral_between_represents (Σ := Σ) Γ Δ
   (tProj p u pars s c) (tProj q v args r d) certificates} ∥).
 { apply sq. exists [pack_comparison_certificate left; pack_comparison_certificate right].
   exact (proj1 represented). }
 destruct (template_partial_neutral_between_projection_lower Γ Δ p u pars s c q v args r d supported)
   as [_ select].
 destruct (select _ represented) as [residual [selected smaller]].
 exact (earlier Γ Δ c d residual selected smaller).
Qed.
End Certificates.
