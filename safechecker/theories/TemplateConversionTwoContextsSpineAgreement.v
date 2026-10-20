(* Distributed under the terms of the MIT license. *)
(** Accepted spine prefixes justify the common typing of the next argument.
    Reduction and recursive calls retain the original certificates and contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComparisonSteps.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionRank TemplateConversionPartial TemplateConversionPartialOrder TemplateConversionTypeOrigins
 TemplateConversionSpine TemplateConversionPositive PCUICSafeConversionView PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsSpines TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutral
 TemplateConversionTwoContextsGlobalHeads TemplateConversionTwoContextsProgress TemplateSyntaxEquality PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Typing.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_split_conversion_heterogeneous Γ t u A
 (converted : ∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :
 template_heterogeneous_conversion Σ Γ t u.
Proof.
 intros B D left right. destruct converted as [converted]. apply sq.
 exact (conversion_retype wfΣ converted left).
Qed.

Lemma template_split_spine_argument_common Γ Δ h k na sa sb D E nb sc sd F G sT sU b
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (heads : template_heterogeneous_conversion Σ Γ h k)
 (left : typing Σ Γ h (tProd na sa sb D E))
 (right : typing Σ Δ k (tProd nb sc sd F G))
 (sorted_left : typing Σ Γ (tProd na sa sb D E) (tSort sT))
 (sorted_right : typing Σ Δ (tProd nb sc sd F G) (tSort sU))
 (domain : typing Σ Γ D (tSort sa)) (argument : typing Σ Δ b F) :
 eq_binder_annot na nb /\ ∥ typing Σ Γ b D ∥.
Proof.
 destruct contexts as [contexts].
 pose proof (right_common := context_conversion_typing (wfΣ := wfΣ) contexts (typing_wf_local left) right).
 pose proof (sorted_common := context_conversion_typing (wfΣ := wfΣ) contexts (typing_wf_local left) sorted_right).
 pose proof (argument_common := context_conversion_typing (wfΣ := wfΣ) contexts (typing_wf_local left) argument).
 destruct (heads _ _ left right_common) as [converted].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 right_common sorted_left).
 destruct (property1_product_injective hInj Γ na nb sa sc sb sd D F E G sT sU sT
   sorted_left sorted_common types) as [names [_ [_ [_ [_ [domains codomains]]]]]].
 split; [exact names|]. apply sq.
 eapply type_Cumul; [exact argument_common|exact domain|now apply cumul_Sym].
Qed.
End Typing.

Definition template_split_spine_arguments_agree {cf : checker_flags} {Σ : global_env_ext}
 Γ (args bs : list app_annot) : Prop :=
 ∥ All2 (fun a b => template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) args bs ∥.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).
Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_spine_arguments_agreement (args : list app_annot) :
 forall h T n R (left : C.deep_spine Σ Γ h T args n R)
 k U bs m S (right : C.deep_spine Σ Δ k U bs m S),
 template_heterogeneous_conversion Σ Γ h k ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ) (trans T) (trans U)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) bs)) (Some answer) /\
   (answer = true <-> template_split_spine_arguments_agree (Σ := Σ) Γ args bs) /\
   (All2 (fun a b => template_partial_shortcut (trans a.(aa_arg)) (trans b.(aa_arg)) = true) args bs ->
     answer = true).
Proof.
 induction args as [|a args ih]; intros h T n R left k U bs m S right heads bounded;
   destruct bs as [|b bs].
 - exists true. split; [constructor|]. split; [|reflexivity].
   split; [intro; apply sq; constructor|reflexivity].
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - destruct (template_split_spine_view_of wfΣ _ _ _ _ _ _ _ left)
     as [na sa sb D E sT nD nx nxs sortedL redL stopL relevanceL argL restL smallerL productL headL appliedL].
   destruct (template_split_spine_view_of wfΣ _ _ _ _ _ _ _ right)
     as [nb sc sd F G sU nF ny nys sortedR redR stopR relevanceR argR restR smallerR productR headR appliedR].
   pose (queryL := ({| head_task_end := tProd na sa sb D E;
     head_task_red := redL; head_task_stop := stopL |} : template_head_task (Σ := Σ) Γ T)).
   pose (queryR := ({| head_task_end := tProd nb sc sd F G;
     head_task_red := redR; head_task_stop := stopR |} : template_head_task (Σ := Σ) Δ U)).
   assert (lowerL : template_partial_evidence_lt
     (template_task_forest (task_head Γ T queryL), template_task_syntax (task_head Γ T queryL)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redL + csize stopL < comparison_forest_size evidence.1). lia. }
   assert (lowerR : template_partial_evidence_lt
     (template_task_forest (task_head Δ U queryR), template_task_syntax (task_head Δ U queryR)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redR + csize stopR < comparison_forest_size evidence.1). lia. }
   pose proof (exposedL := earlier_heads Γ T queryL lowerL sT sortedL).
   pose proof (exposedR := earlier_heads Δ U queryR lowerR sU sortedR).
   pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ argL).
   pose proof (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ argR).
   pose proof (domain := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argL)).
   destruct (template_split_spine_argument_common wfΣ hInj Γ Δ h k na sa sb D E nb sc sd F G sT sU
     b.(aa_arg) contexts heads headL headR productL productR domain typedR) as [names common].
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true).
   { change (na.(binder_relevance) = nb.(binder_relevance)) in names. rw names. apply ReflectEq.eqb_refl. }
   assert (argument_lower : csize argL + csize argR < comparison_forest_size evidence.1) by lia.
   destruct (template_split_retained_argument_agreement declarations evidence earlier_values
     Γ Δ a.(aa_arg) b.(aa_arg) D F sa sc nD nF nx ny argL argR contexts common argument_lower)
     as [answer [compared correct]].
   assert (argument : graph body
     (split_compare (trans_local Γ) (trans D) (template_relevance_sort na.(binder_relevance))
       (trans_local Δ) (trans F) (template_relevance_sort nb.(binder_relevance))
       (trans a.(aa_arg)) (trans b.(aa_arg))) (Some answer)).
   { eapply template_split_compare_relevance; [symmetry; exact relevanceL|symmetry; exact relevanceR|exact compared]. }
   assert (argument_iff : answer = true <-> template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)).
   { split.
     - intro yes. apply (template_split_conversion_heterogeneous wfΣ _ _ _ D). now apply correct.
     - intro related. apply correct. destruct common as [common]. exact (related _ _ typedL common). }
   destruct answer.
   + pose proof (argument_converted := proj1 argument_iff eq_refl).
     pose proof (applied := template_application_heterogeneous_conversion wfΣ hInj heads argument_converted).
     assert (rest_bound : csize restL + csize restR <= comparison_forest_size evidence.1) by lia.
     destruct (ih _ _ _ _ restL _ _ _ _ _ restR applied rest_bound) as [last [continued [agrees shortcuts]]].
     exists last. split.
     * cbn [map]. eapply template_split_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|].
       rw -(trans_subst E [a.(aa_arg)] 0) -(trans_subst G [b.(aa_arg)] 0). exact continued.
     * split.
       -- rw agrees. split.
          ++ intros [tail]. apply sq. constructor; assumption.
          ++ intros [all]. depelim all. exact (sq all).
       -- intro all. depelim all. apply shortcuts. assumption.
   + exists false. split.
     * cbn [map]. eapply template_split_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|constructor].
     * split.
       -- split; [discriminate|]. intros [all]. depelim all.
          apply (proj2 argument_iff). assumption.
       -- intro all. depelim all.
          eapply template_split_shortcut_answer; [exact compared|assumption].
Qed.
End Agreement.

Lemma template_split_stopped_application_shortcut h g xs ys
 (left : template_surface_step (Ast.tApp h xs) = None)
 (right : template_surface_step (Ast.tApp g ys) = None)
 (accepted : template_partial_shortcut (Ast.tApp h xs) (Ast.tApp g ys) = true) :
 (template_partial_shortcut h g = true) *
   All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 unfold template_partial_shortcut at 1 in accepted. fold template_partial_shortcut in accepted.
 rw left right in accepted.
 destruct (eqb_template_term (Ast.tApp h xs) (Ast.tApp g ys)) eqn:identical.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
   injection identical as -> ->. split; [apply template_partial_shortcut_reflexive|].
   clear left right accepted. induction ys as [|y ys ih]; [constructor|].
   constructor; [apply template_partial_shortcut_reflexive|exact ih].
 - destruct (template_partial_shortcut h g) eqn:heads; [|discriminate accepted].
   split; [reflexivity|]. apply template_split_shortcut_list. exact accepted.
Qed.

Lemma template_split_application_heads_false declarations universes Γ Δ h g xs ys
 (shortcut : template_partial_shortcut (Ast.tApp h xs) (Ast.tApp g ys) = false)
 (heads : graph (TemplateSplit.step declarations universes) (split_neutral Γ Δ h g) (Some false)) :
 graph (TemplateSplit.step declarations universes)
   (split_neutral Γ Δ (Ast.tApp h xs) (Ast.tApp g ys)) (Some false).
Proof.
 apply (orec_returns_graph _ (split_neutral _ _ _ _)).
 change (orec_returns (TemplateSplit.step declarations universes)
   (TemplateSplit.neutral_step declarations universes Γ Δ (Ast.tApp h xs) (Ast.tApp g ys)) (Some false)).
 unfold TemplateSplit.neutral_step. rw shortcut.
 apply template_split_and_false. apply template_split_neutral. exact heads.
Qed.

Lemma template_split_spine_declarative_components {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) Γ h k args bs (left : isApp h = false) (right : isApp k = false)
 (agreement : ∥ declarative_neutral_agree Σ Γ (mkApps h args) (mkApps k bs) ∥) :
 ∥ declarative_neutral_agree Σ Γ h k ∥ /\ template_split_spine_arguments_agree (Σ := Σ) Γ args bs.
Proof.
 destruct agreement as [agreement].
 pose proof (decomposed := declarative_agreement_decompose_app_rec agreement [] [] All2_nil).
 change (declarative_neutral_agree Σ Γ (decompose_app (mkApps h args)).1
   (decompose_app (mkApps k bs)).1 *
   All2 (spine_entry_declarative_agreement Σ Γ) (decompose_app (mkApps h args)).2
     (decompose_app (mkApps k bs)).2) in decomposed.
 rw (decompose_app_mkApps h args ltac:(now rw left))
   (decompose_app_mkApps k bs ltac:(now rw right)) in decomposed.
 split; [exact (sq decomposed.1)|]. apply sq.
 eapply All2_impl; [exact decomposed.2|]. intros a b related.
 destruct related.2.2.2.2.2 as [A converted].
 exact (template_split_conversion_heterogeneous wfΣ _ _ _ A (sq converted)).
Qed.

Section Applications.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_spine_application_agreement h T args n R
 (left : C.deep_spine Σ Γ h T args n R) k U bs m S
 (right : C.deep_spine Σ Δ k U bs m S)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (left_head : isApp h = false) (right_head : isApp k = false)
 (left_prefix : template_origin_prefix h = []) (right_prefix : template_origin_prefix k = [])
 (left_nonempty : args <> []) (right_nonempty : bs <> [])
 (left_stopped : template_surface_step (trans (mkApps h args)) = None)
 (right_stopped : template_surface_step (trans (mkApps k bs)) = None)
 (heads : template_split_neutral_agreement (Σ := Σ) declarations Γ Δ h k)
 (inferredL : graph body (split_local (request_infer (trans_local Γ) (trans h))) (Some (trans T)))
 (inferredR : graph body (split_local (request_infer (trans_local Δ) (trans k))) (Some (trans U))) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (mkApps h args) (mkApps k bs).
Proof.
 intro related.
 pose proof (erasedL := template_trans_application_spine h args left_head left_prefix left_nonempty).
 pose proof (erasedR := template_trans_application_spine k bs right_head right_prefix right_nonempty).
 rw erasedL in left_stopped. rw erasedR in right_stopped.
 destruct (heads related) as [answer [compared [positive negative]]].
 destruct answer.
 - pose proof (head_conversion := positive eq_refl).
   destruct (template_split_spine_arguments_agreement wfΣ hInj declarations Γ Δ contexts evidence
     earlier_heads earlier_values args h T n R left k U bs m S right head_conversion bounded)
     as [answer [arguments [correct shortcuts]]].
   exists answer. split.
   + rw erasedL erasedR.
     destruct (template_partial_shortcut (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
       (Ast.tApp (trans k) (map (fun b => trans b.(aa_arg)) bs))) eqn:shortcut.
     * destruct (template_split_stopped_application_shortcut _ _ _ _ left_stopped right_stopped shortcut)
         as [_ argument_shortcuts].
       pose proof (yes := shortcuts (All2_map_inv argument_shortcuts)). subst answer.
       apply template_split_neutral_shortcut. exact shortcut.
     * eapply template_split_application; eassumption.
   + split.
     * intro yes. destruct (proj1 correct yes) as [arguments_converted].
       exact (template_mkApps_heterogeneous_conversion wfΣ hInj head_conversion arguments_converted).
     * intros no agreed.
       destruct (template_split_spine_declarative_components wfΣ Γ h k args bs left_head right_head agreed)
         as [_ args_agree].
       pose proof (yes := proj2 correct args_agree). congruence.
 - exists false. split.
   + rw erasedL erasedR. apply template_split_application_heads_false; [|exact compared].
     destruct (template_partial_shortcut (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
       (Ast.tApp (trans k) (map (fun b => trans b.(aa_arg)) bs))) eqn:shortcut; [|reflexivity].
     destruct (template_split_stopped_application_shortcut _ _ _ _ left_stopped right_stopped shortcut)
       as [head_shortcut _].
     pose proof (accepted := template_split_neutral_shortcut declarations (template_constraint_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans h) (trans k) head_shortcut).
     discriminate (graph_functional body _ _ _ compared accepted).
   + split; [discriminate|]. intros no agreed.
     apply (negative eq_refl).
     exact (proj1 (template_split_spine_declarative_components wfΣ Γ h k args bs left_head right_head agreed)).
Qed.
End Applications.
