(* Distributed under the terms of the MIT license. *)
(** The paired lazy-head loop terminates by the retained evaluators' expanded
    execution work.  Definition heights select a side and are not a measure. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionDeltaFree TemplateConversionDeltaFreeTotality
 TemplateConversionDeltaFreeProgress TemplateConversionDeltaFreePrefixWork
 TemplateConversionDeltaFreePrefixWorkComplete TemplateConversionDeltaFocusStrictNext
 TemplateConversionLazyHead TemplateConversionLazyHeadGraph
 TemplateConversionLazyHeadDomain TemplateConversionLazyHeadArguments
 TemplateConversionDeltaFocusStrictProgress.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource UntypedConversionSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaSoundness.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Lia Arith.Wf_nat ssreflect ssrbool.
Local Open Scope nat_scope.

Module TemplateLazyHeadTotality.
Section Bounded.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison)
 (backend : template_split_backend declarations universes)
 (argument_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
 (quotient_opaque : TemplateDeltaFreeTotality.quotient_bodies_opaque declarations).
Local Abbreviation body := (@TemplateLazyHead.step declarations universes backend argument_compare).
Local Abbreviation head_work := (@TemplateDeltaFreeProgress.head_work declarations universes backend).
Local Abbreviation exposed := (@TemplateDeltaFree.expose declarations universes backend).
Local Abbreviation next := (TemplateDeltaStrictNext.next_after_probe declarations universes).
Local Abbreviation probe := (TemplateLazyHead.arguments_only declarations universes argument_compare).

Context (domain : Ast.Env.context -> Ast.term -> Ast.term -> Prop)
 (domain_expose : forall Γ t u left right,
   domain Γ t u -> exposed Γ t ↦ Some left -> exposed Γ u ↦ Some right ->
   domain Γ left right)
 (domain_next : forall Γ left right next_pair,
   domain Γ left right -> next (left,right) = Some next_pair -> domain Γ next_pair.1 next_pair.2)
 (probe_ready : forall Γ left right,
   domain Γ left right -> exists accepted, probe Γ left right ↦ accepted)
 (next_work : forall Γ left right next_pair endpoint_left endpoint_right left_work right_work,
   next (left,right) = Some next_pair ->
   head_work Γ left endpoint_left left_work ->
   head_work Γ right endpoint_right right_work ->
   exists next_left_work next_right_work,
    head_work Γ next_pair.1 endpoint_left next_left_work /\
    head_work Γ next_pair.2 endpoint_right next_right_work /\
    next_left_work + next_right_work < left_work + right_work).

Lemma bounded_total (budget : nat) : forall Γ t u endpoint_left endpoint_right (left_work right_work : nat),
 left_work + right_work = budget -> domain Γ t u ->
 head_work Γ t endpoint_left left_work -> head_work Γ u endpoint_right right_work ->
 exists answer, graph body (Γ,(t,u)) answer.
Proof.
 induction budget using lt_wf_ind.
 intros Γ t u endpoint_left endpoint_right left_work right_work budget_eq suitable initial_left initial_right.
 destruct (TemplateDeltaFreePrefixWorkComplete.retained_head_prefix
   declarations universes backend quotient_opaque Γ t endpoint_left left_work initial_left)
   as [left [remaining_left [opaque_left [related_left [replay_left bound_left]]]]].
 destruct (TemplateDeltaFreePrefixWorkComplete.retained_head_prefix
   declarations universes backend quotient_opaque Γ u endpoint_right right_work initial_right)
   as [right [remaining_right [opaque_right [related_right [replay_right bound_right]]]]].
 have computed_left : exposed Γ t ↦ Some left.
 { exact (proj1 (computational_pfix_graph_iff
     (@TemplateDeltaFree.step declarations universes backend)
     (request_whnf Γ t) (Some left)) opaque_left). }
 have computed_right : exposed Γ u ↦ Some right.
 { exact (proj1 (computational_pfix_graph_iff
     (@TemplateDeltaFree.step declarations universes backend)
     (request_whnf Γ u) (Some right)) opaque_right). }
 have exposed_domain : domain Γ left right :=
   domain_expose Γ t u left right suitable computed_left computed_right.
 destruct (template_partial_shortcut left right) eqn:shortcut.
 - exists (Some true). exact (@TemplateLazyHeadGraph.step_shortcut
     declarations universes backend argument_compare Γ t u left right computed_left computed_right shortcut).
 - destruct (probe_ready Γ left right exposed_domain) as [accepted computed_probe].
   assert (continue : forall answer,
     (match accepted with
      | Some true => answer = Some true
      | _ => match next (left,right) with
        | Some next_pair => graph body (Γ,next_pair) answer
        | None => answer = None end
      end) -> graph body (Γ,(t,u)) answer).
   { intros answer continued. exact (@TemplateLazyHeadGraph.step_enter
       declarations universes backend argument_compare Γ t u left right accepted answer
       computed_left computed_right shortcut computed_probe continued). }
   destruct accepted as [[|]|].
   + exists (Some true). apply continue. reflexivity.
   + destruct (next (left,right)) as [next_pair|] eqn:scheduled.
     * destruct (next_work Γ left right next_pair endpoint_left endpoint_right
         remaining_left remaining_right scheduled replay_left replay_right)
         as [next_left [next_right [replayed_left [replayed_right smaller]]]].
       destruct (H (next_left + next_right) ltac:(lia) Γ next_pair.1 next_pair.2 endpoint_left endpoint_right
         next_left next_right eq_refl (domain_next Γ left right next_pair exposed_domain scheduled)
         replayed_left replayed_right) as [answer recursive].
       exists answer. apply continue. now destruct next_pair.
     * exists None. apply continue. reflexivity.
   + destruct (next (left,right)) as [next_pair|] eqn:scheduled.
     * destruct (next_work Γ left right next_pair endpoint_left endpoint_right
         remaining_left remaining_right scheduled replay_left replay_right)
         as [next_left [next_right [replayed_left [replayed_right smaller]]]].
       destruct (H (next_left + next_right) ltac:(lia) Γ next_pair.1 next_pair.2 endpoint_left endpoint_right
         next_left next_right eq_refl (domain_next Γ left right next_pair exposed_domain scheduled)
         replayed_left replayed_right) as [answer recursive].
       exists answer. apply continue. now destruct next_pair.
     * exists None. apply continue. reflexivity.
Qed.

Theorem run_total Γ t u endpoint_left endpoint_right left_work right_work :
 domain Γ t u -> head_work Γ t endpoint_left left_work -> head_work Γ u endpoint_right right_work ->
 exists answer, @TemplateLazyHead.run declarations universes backend argument_compare Γ t u ↦ answer.
Proof.
 intros suitable initial_left initial_right.
 destruct (bounded_total (left_work + right_work) Γ t u endpoint_left endpoint_right
   left_work right_work eq_refl suitable initial_left initial_right) as [answer execution].
 exists answer. exact (proj1 (computational_pfix_graph_iff body (Γ,(t,u)) answer) execution).
Qed.
End Bounded.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 (source : untyped_source_contract Σ declarations backend)
 (argument_compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
 (argument_sound : forall Γ t u, argument_compare Γ t u ↦ Some true ->
   lazy_delta_comparison_sound (Σ:=Σ) Γ t u)
 (argument_ready : forall Γ t u A B s r,
   typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
   lazy_delta_base_types Σ Γ A B ->
   exists answer : bool, argument_compare (trans_local Γ) (trans t) (trans u) ↦ Some answer).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation source_domain := (TemplateLazyHeadDomain.domain (Σ:=Σ)).

Theorem source_total Γ t u : source_domain Γ t u ->
 exists answer, @TemplateLazyHead.run declarations universes backend argument_compare Γ t u ↦ answer.
Proof.
 intro suitable.
 destruct (TemplateLazyHeadDomain.domain_head_work source Γ t u suitable)
   as [endpoint_left [endpoint_right [left_work [right_work [left_run right_run]]]]].
 pose proof (TemplateDeltaFreeTotality.translated_quotient_bodies_opaque wfΣ
   (source_constants Σ declarations backend source)) as quotient_opaque.
 refine (run_total declarations universes backend argument_compare quotient_opaque source_domain
   _ _ _ _ Γ t u endpoint_left endpoint_right left_work right_work suitable left_run right_run).
 - exact (TemplateLazyHeadDomain.domain_expose wfΣ hInj hHeads hNorm hComparison source).
 - exact (TemplateLazyHeadDomain.domain_next wfΣ source).
 - intros current left right ready.
   exact (TemplateLazyHeadArguments.arguments_only_ready wfΣ hInj hHeads hNorm hComparison
     argument_compare argument_sound argument_ready current left right
     (TemplateLazyHeadDomain.domain_arguments current left right ready)).
 - intros current left right [next_left next_right] final_left final_right work_left work_right
     scheduled replay_left replay_right.
   exact (TemplateDeltaStrictFocusProgress.next_decreases declarations universes backend
     current left right next_left next_right final_left final_right work_left work_right
     scheduled replay_left replay_right).
Qed.

Theorem source_typed_total Γ t u A B :
 typing Σ Γ t A -> typing Σ Γ u B -> is_relevant typing Σ Γ A -> is_relevant typing Σ Γ B ->
 lazy_delta_base_types Σ Γ A B ->
 exists answer, @TemplateLazyHead.run declarations universes backend argument_compare
   (trans_local Γ) (trans t) (trans u) ↦ answer.
Proof.
 intros typed_left typed_right relevant_left relevant_right comparable.
 apply source_total. exact (TemplateLazyHeadDomain.domain_initial Γ t u A B
   typed_left typed_right relevant_left relevant_right comparable).
Qed.
End Source.
End TemplateLazyHeadTotality.
