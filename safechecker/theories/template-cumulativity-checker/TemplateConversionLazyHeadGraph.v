(* Distributed under the terms of the MIT license. *)
(** Compositional execution rules for positive lazy head search. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionLazyDeltaCorrectness
 TemplateConversionDeltaFree TemplateConversionDeltaFocusStrictNext
 TemplateConversionLazyHead.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.

Module TemplateLazyHeadGraph.
Section Execution.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison)
 `{backend : template_split_backend declarations universes}
 (argument_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)).
Local Opaque TemplateDeltaFree.run TemplateDeltaStrictNext.next_after_probe
 TemplateLazyHead.arguments_only.
Local Notation body := (@TemplateLazyHead.step declarations universes backend argument_compare).
Local Notation probe := (TemplateLazyHead.arguments_only declarations universes argument_compare).

Lemma observe_returns {A} (p : partial A) a (computed : p ↦ a) :
 orec_returns body (TemplateLazyHead.observe p) a.
Proof.
 destruct computed as [ready computed]. unfold TemplateLazyHead.observe.
 eapply returns_guard with (h:=ready). rewrite computed. constructor.
Qed.

Lemma step_enter Γ t u l r accepted answer
 (left : @TemplateDeltaFree.expose declarations universes backend Γ t ↦ Some l)
 (right : @TemplateDeltaFree.expose declarations universes backend Γ u ↦ Some r)
 (shortcut : template_partial_shortcut l r = false)
 (compared : probe Γ l r ↦ accepted)
 (continued : match accepted with
  | Some true => answer = Some true
  | _ => match TemplateDeltaStrictNext.next_after_probe declarations universes (l,r) with
    | Some next => graph body (Γ,next) answer
    | None => answer = None
    end
  end) : graph body (Γ,(t,u)) answer.
Proof.
 unfold graph, TemplateLazyHead.step. apply orec_returns_graph.
 eapply orec_returns_bind; [exact (observe_returns _ _ left)|]. cbn beta iota zeta.
 eapply orec_returns_bind; [exact (observe_returns _ _ right)|]. cbn beta iota zeta.
 rewrite shortcut. eapply orec_returns_bind; [exact (observe_returns _ _ compared)|].
 destruct accepted as [[|]|]; cbn beta iota zeta in continued |- *.
 - subst answer. constructor.
 - destruct (TemplateDeltaStrictNext.next_after_probe declarations universes (l,r)) as [next|].
   + econstructor; [exact continued|constructor].
   + subst answer. constructor.
 - destruct (TemplateDeltaStrictNext.next_after_probe declarations universes (l,r)) as [next|].
   + econstructor; [exact continued|constructor].
   + subst answer. constructor.
Qed.

Lemma step_shortcut Γ t u l r
 (left : @TemplateDeltaFree.expose declarations universes backend Γ t ↦ Some l)
 (right : @TemplateDeltaFree.expose declarations universes backend Γ u ↦ Some r)
 (shortcut : template_partial_shortcut l r = true) :
 graph body (Γ,(t,u)) (Some true).
Proof.
 unfold graph, TemplateLazyHead.step. apply orec_returns_graph.
 eapply orec_returns_bind; [exact (observe_returns _ _ left)|]. cbn beta iota zeta.
 eapply orec_returns_bind; [exact (observe_returns _ _ right)|]. cbn beta iota zeta.
 rewrite shortcut. constructor.
Qed.
End Execution.
End TemplateLazyHeadGraph.
