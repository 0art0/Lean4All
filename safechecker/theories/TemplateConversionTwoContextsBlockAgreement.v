(* Distributed under the terms of the MIT license. *)
(** Recursive declarations are compared at their independently established
    sorts, before the two recursive body contexts are related. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCases PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionContextualJoint TemplateConversionPartialOrder
 TemplateConversionPositive TemplateConversionContexts PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsProgress
 TemplateConversionTwoContextsBlocks TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsRelevance TemplateConversionTranslation PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module B := TemplateBasicAst.

Section Types.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_retained_type_agreement Γ Δ A B s r n m
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Δ B m r)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (smaller : csize left + csize right < comparison_forest_size evidence.1)
 (earlier : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child) :
 exists answer, graph body
   (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans A) (trans B)) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥).
Proof.
 pose (child := template_contextual_types wfΣ Γ Δ A B s r
   (sq (C.deep_type_has_type Σ _ _ _ _ left))
   (sq (C.deep_type_has_type Σ _ _ _ _ right)) contexts).
 pose (forest := [pack_comparison_certificate left; pack_comparison_certificate right]).
 assert (selected : template_partial_represents (partial_comparison (simulation_types child)) (forest, 0)).
 { exact (template_contextual_types_represents wfΣ _ _ _ _ _ _ _ _ left right contexts). }
 assert (lower : template_partial_evidence_lt (forest, 0) evidence).
 { left. change (csize left + (csize right + 0) < comparison_forest_size evidence.1). lia. }
 pose proof (computed := earlier child (forest, 0) selected lower).
 exists (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison child)).
 split; [exact computed|].
 change (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison child) = true <->
   template_type_origin_conversion child).
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison child) as [yes|error no];
   cbn; split; intros; try assumption; try reflexivity; try discriminate; contradiction.
Qed.
End Types.

Section Lists.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Lemma template_split_mfix_list_agreement Γ Ξ Δ Ω
 (evidence : template_partial_evidence (Σ := Σ))
 (check : B.def Ast.term -> B.def Ast.term -> TemplateSplit.action bool)
 (relation : BasicAst.def sort term -> BasicAst.def sort term -> Prop)
 (entry : forall d e nT nTl nx nU nUl ny
   (typeL : C.deep_type Σ Γ d.(dtype) nT d.(dsort))
   (valueL : C.deep_normal Σ (Γ ,,, Ξ) d.(dbody) nx (lift0 #|Ξ| d.(dtype)) nTl d.(dsort))
   (typeR : C.deep_type Σ Δ e.(dtype) nU e.(dsort))
   (valueR : C.deep_normal Σ (Δ ,,, Ω) e.(dbody) ny (lift0 #|Ω| e.(dtype)) nUl e.(dsort)),
   on_def_type (lift_typing1 (typing Σ)) Γ d ->
   on_def_type (lift_typing1 (typing Σ)) Δ e ->
   csize typeL + csize valueL + csize typeR + csize valueR < comparison_forest_size evidence.1 ->
   exists answer, exec (check (template_erased_definition d) (template_erased_definition e)) (Some answer) /\
     (answer = true <-> relation d e)) :
 forall ds n (left : C.deep_mfix Σ Γ Ξ ds n) es m (right : C.deep_mfix Σ Δ Ω es m),
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_type (lift_typing1 (typing Σ)) Δ) es ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.compare_list check
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
   (answer = true <-> ∥ All2 relation ds es ∥).
Proof.
 intro ds. induction ds as [|d ds ih]; intros n left es m right typedL typedR bounded;
   destruct es as [|e es].
 - exists true. split; [constructor|]. split; [intros; apply sq; constructor|reflexivity].
 - exists false. split; [constructor|]. split; [discriminate|intros [pairs]; depelim pairs].
 - exists false. split; [constructor|]. split; [discriminate|intros [pairs]; depelim pairs].
 - depelim left. depelim right. depelim typedL. depelim typedR.
   assert (entry_lower : csize left1 + csize left2 + csize right1 + csize right2 < comparison_forest_size evidence.1).
   { change (S (csize left1 + csize left2 + csize left3) +
       S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct (entry _ _ _ _ _ _ _ _ left1 left2 right1 right2 o o0 entry_lower)
     as [answer [first correct]].
   cbn [map TemplateSplit.compare_list]. destruct answer.
   + assert (tail_bound : csize left3 + csize right3 <= comparison_forest_size evidence.1).
     { change (S (csize left1 + csize left2 + csize left3) +
         S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
     destruct (ih _ left3 _ _ right3 typedL typedR tail_bound) as [last [rest rest_correct]].
     exists last. split; [apply template_split_and_true; assumption|]. split.
     * intro accepted. destruct (proj1 rest_correct accepted) as [tail].
       apply sq. constructor; [exact (proj1 correct eq_refl)|exact tail].
     * intros [pairs]. depelim pairs. apply (proj2 rest_correct). now apply sq.
   + exists false. split; [apply template_split_and_false; exact first|]. split; [discriminate|].
     intros [pairs]. depelim pairs. exact (proj2 correct r).
Qed.
End Lists.

Section TypePass.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_split_definition_type_relation Γ (d e : BasicAst.def sort term) : Prop :=
 d.(rarg) = e.(rarg) /\ eq_binder_annot d.(dname) e.(dname) /\
 ∥ cumulSpec0 typing Σ Γ Conv d.(dtype) e.(dtype) (tSort d.(dsort)) ∥.

Theorem template_split_recursive_types_agreement Γ Ξ Δ Ω ds es n m
 (left : C.deep_mfix Σ Γ Ξ ds n) (right : C.deep_mfix Σ Δ Ω es m)
 (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
 (typedR : All (on_def_type (lift_typing1 (typing Σ)) Δ) es)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ))
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child) :
 exists answer, orec_returns body (TemplateSplit.compare_list
   (fun d e => if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)
     then TemplateSplit.types (trans_local Γ) (trans_local Δ) d.(B.dtype) e.(B.dtype)
     else TemplateSplit.pure (Some false))
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
 (answer = true <-> ∥ All2 (template_split_definition_type_relation Γ) ds es ∥).
Proof.
 unshelve eapply (template_split_mfix_list_agreement declarations (template_constraint_universes Σ)
   Γ Ξ Δ Ω evidence _ (template_split_definition_type_relation Γ) _
   ds n left es m right typedL typedR bounded).
 intros d e nT nTl nx nU nUl ny typeL valueL typeR valueR declL declR smaller.
 cbn [template_erased_definition B.rarg B.dname B.dtype].
 destruct (Nat.eqb d.(rarg) e.(rarg) &&
   eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)) eqn:metadata.
 - apply andb_true_iff in metadata as [indices names].
   apply Nat.eqb_eq in indices. apply ReflectEq.eqb_eq in names.
   destruct (template_split_retained_type_agreement wfΣ hInj hNorm hComparison declarations evidence
     Γ Δ _ _ _ _ _ _ typeL typeR contexts ltac:(lia) earlier) as [answer [computed correct]].
   exists answer. split; [apply template_split_compare; exact computed|].
   unfold template_split_definition_type_relation. split.
   + intro yes. exact (conj indices (conj names (proj1 correct yes))).
   + intros [_ [_ converted]]. exact (proj2 correct converted).
 - exists false. split; [constructor|]. split; [discriminate|].
   intros [indices [names converted]]. change (d.(dname).(binder_relevance) = e.(dname).(binder_relevance)) in names.
   rw indices names Nat.eqb_refl ReflectEq.eqb_refl in metadata. discriminate.
Qed.

Lemma template_split_definition_types Γ ds es
 (own : All (on_def_type (lift_typing1 (typing Σ)) Γ) es)
 (paired : ∥ All2 (template_split_definition_type_relation Γ) ds es ∥) :
 ∥ definition_type_relation (Σ := Σ) Γ ds es ∥.
Proof.
 destruct paired as [paired]. apply All2_sq.
 eapply All2_impl; [exact (All2_All_mix_right own paired)|].
 intros d e [[index [names [types]]] typed].
 destruct (def_type_typing (sq typed)) as [sorted].
 pose proof (common := (cumul_typing wfΣ _ Conv _ _ _ types).2).
 apply sq. exact (types, (common, (names, sort_of_type_unique wfΣ hNorm hInj common sorted))).
Qed.
End TypePass.

Section BodyPass.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations)
 (evidence : template_partial_evidence (Σ := Σ))
 (Γ Δ : context) (block block' : mfixpoint)
 (contexts : ∥ conv_ctx Σ (Γ ,,, fix_context block) (Δ ,,, fix_context block') ∥)
 (common_contexts : ∥ cumul_ctx Σ (Γ ,,, fix_context block) (Γ ,,, fix_context block') ∥)
 (local : ∥ wf_local Σ (Γ ,,, fix_context block) ∥)
 (lengths : #|fix_context block'| = #|fix_context block|).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Variable earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Definition template_split_definition_body_check (d e : B.def Ast.term) : TemplateSplit.action bool :=
 TemplateSplit.compare
   (template_fix_context (map template_erased_definition block) ++ trans_local Γ)
   (Ast.lift #|block| 0 d.(B.dtype)) (template_relevance_sort d.(B.dname).(binder_relevance))
   (template_fix_context (map template_erased_definition block') ++ trans_local Δ)
   (Ast.lift #|block'| 0 e.(B.dtype)) (template_relevance_sort e.(B.dname).(binder_relevance))
   d.(B.dbody) e.(B.dbody).

Lemma template_split_recursive_body_entry d e nT nTl nx nU nUl ny
 (typeL : C.deep_type Σ Γ d.(dtype) nT d.(dsort))
 (valueL : C.deep_normal Σ (Γ ,,, fix_context block) d.(dbody) nx
   (lift0 #|fix_context block| d.(dtype)) nTl d.(dsort))
 (typeR : C.deep_type Σ Δ e.(dtype) nU e.(dsort))
 (valueR : C.deep_normal Σ (Δ ,,, fix_context block') e.(dbody) ny
   (lift0 #|fix_context block'| e.(dtype)) nUl e.(dsort))
 (declL : on_def_type (lift_typing1 (typing Σ)) Γ d)
 (declR : on_def_type (lift_typing1 (typing Σ)) Δ e)
 (commonType : on_def_type (lift_typing1 (typing Σ)) Γ e)
 (commonBody : on_def_body (lift_typing1 (typing Σ)) (fix_context block') Γ e)
 (types : template_split_definition_type_relation (Σ := Σ) Γ d e)
 (smaller : csize valueL + csize valueR < comparison_forest_size evidence.1) :
 exists answer, exec (template_split_definition_body_check
   (template_erased_definition d) (template_erased_definition e)) (Some answer) /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv d.(dtype) e.(dtype) (tSort d.(dsort)) ×
   cumulSpec0 typing Σ (Γ ,,, fix_context block) Conv d.(dbody) e.(dbody)
     (lift0 #|fix_context block| d.(dtype)) ×
   (d.(rarg) = e.(rarg)) × eq_binder_annot d.(dname) e.(dname) ×
   compare_sort Σ Conv d.(dsort) e.(dsort) ∥).
Proof.
 destruct types as [index [names [types]]].
 pose (left_type := C.deep_type_has_type Σ _ _ _ _ typeL).
 pose (left_body := C.deep_normal_soundness Σ _ _ _ _ _ _ valueL).
 destruct (def_type_typing (sq commonType)) as [right_type].
 pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
   (cumul_typing wfΣ _ Conv _ _ _ types).2 right_type).
 pose (metadata := sq (index, (names, sorts))).
 pose proof (moved := def_body_moved (sq wfΣ) metadata common_contexts local lengths
   (sq left_type) (sq left_body) (sq types) (def_body_typing (sq commonBody))).
 destruct (template_split_retained_argument_agreement declarations evidence earlier
   _ _ _ _ _ _ _ _ _ _ _ _ valueL valueR contexts moved smaller)
   as [answer [computed correct]].
 exists answer. split.
 - unfold template_split_definition_body_check.
   apply template_split_compare.
   cbn [template_erased_definition B.dname B.dtype B.dbody].
   rw -!fix_context_length -!trans_lift.
   assert (contextL : trans_local (Γ ,,, fix_context block) =
     template_fix_context (map template_erased_definition block) ++ trans_local Γ).
   { unfold trans_local at 1. rw map_app. now rw -trans_fix_context. }
   assert (contextR : trans_local (Δ ,,, fix_context block') =
     template_fix_context (map template_erased_definition block') ++ trans_local Δ).
   { unfold trans_local at 1. rw map_app. now rw -trans_fix_context. }
   rw -contextL -contextR. eapply template_split_compare_relevance;
     [symmetry; exact (template_binder_relevance_sort declL)
     |symmetry; exact (template_binder_relevance_sort declR)|exact computed].
 - split.
   + intro accepted. destruct (proj1 correct accepted) as [bodies].
     exact (sq (types, (bodies, (index, (names, sorts))))).
   + intros [entry]. apply (proj2 correct). exact (sq entry.2.1).
Qed.

Theorem template_split_recursive_bodies_agreement :
 forall ds n (left : C.deep_mfix Σ Γ (fix_context block) ds n)
   es m (right : C.deep_mfix Σ Δ (fix_context block') es m),
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_type (lift_typing1 (typing Σ)) Δ) es ->
 All (on_def_type (lift_typing1 (typing Σ)) Γ) es ->
 All (on_def_body (lift_typing1 (typing Σ)) (fix_context block') Γ) es ->
 ∥ All2 (template_split_definition_type_relation (Σ := Σ) Γ) ds es ∥ ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.compare_list template_split_definition_body_check
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
 (answer = true <-> ∥ definition_body_relation (Σ := Σ) Γ block ds es ∥).
Proof.
 intro ds. induction ds as [|d ds ih]; intros n left es m right typedL typedR commonTypes commonBodies [types] bounded;
   depelim types.
 - exists true. split; [constructor|]. split; [intro; apply sq; constructor|reflexivity].
 - depelim left. depelim right. depelim typedL. depelim typedR. depelim commonTypes. depelim commonBodies.
   assert (smaller : csize left2 + csize right2 < comparison_forest_size evidence.1).
   { change (S (csize left1 + csize left2 + csize left3) +
       S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct (template_split_recursive_body_entry _ _ _ _ _ _ _ _
     left1 left2 right1 right2 o o0 o1 o2 t smaller) as [answer [first correct]].
   cbn [map TemplateSplit.compare_list]. destruct answer.
   + assert (tail_bound : csize left3 + csize right3 <= comparison_forest_size evidence.1).
     { change (S (csize left1 + csize left2 + csize left3) +
         S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
     destruct (ih _ left3 _ _ right3 typedL typedR commonTypes commonBodies (sq types) tail_bound)
       as [last [rest rest_correct]].
     exists last. split; [apply template_split_and_true; assumption|]. split.
     * intro accepted. destruct (proj1 rest_correct accepted) as [tail].
       destruct (proj1 correct eq_refl) as [head]. apply sq. now constructor.
     * intros [pairs]. depelim pairs. apply (proj2 rest_correct). now apply sq.
   + exists false. split; [apply template_split_and_false; exact first|]. split; [discriminate|].
     intros [pairs]. depelim pairs. apply (proj2 correct). now apply sq.
Qed.
End BodyPass.

Section Blocks.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_recursive_block_agreement Γ Δ ds es n m
 (left : C.deep_mfix Σ Γ (fix_context ds) ds n)
 (right : C.deep_mfix Σ Δ (fix_context es) es m)
 (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
 (typedR : All (on_def_type (lift_typing1 (typing Σ)) Δ) es)
 (commonTypes : All (on_def_type (lift_typing1 (typing Σ)) Γ) es)
 (commonBodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es)
 (localL : wf_local Σ (Γ ,,, fix_context ds))
 (localR : wf_local Σ (Γ ,,, fix_context es))
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ))
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 exists answer, orec_returns body
   (TemplateSplit.recursive_block (trans_local Γ) (trans_local Δ)
     (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
 (answer = true <-> ∥ cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
   (compare_sort Σ Conv) Γ ds es ∥).
Proof.
 destruct (template_split_recursive_types_agreement wfΣ hInj hNorm hComparison declarations
   Γ (fix_context ds) Δ (fix_context es) ds es n m left right typedL typedR contexts
   evidence bounded earlier_types) as [answer [types_run types_correct]].
 destruct answer.
 - pose proof (types := proj1 types_correct eq_refl).
   pose proof (relation := template_split_definition_types wfΣ hInj hNorm _ _ _ commonTypes types).
   pose proof (common_contexts := recursive_contexts_conv (sq wfΣ) (sq localL) relation).
   assert (body_contexts : ∥ conv_ctx Σ (Γ ,,, fix_context ds) (Δ ,,, fix_context es) ∥).
   { destruct common_contexts as [common_contexts].
     destruct (origin_contexts_same_extension (fix_context es) contexts (sq localR)) as [extended].
     apply sq. exact (conv_ctx_trans (wfΣ := wfΣ) localL localR common_contexts extended). }
   assert (lengths : #|fix_context es| = #|fix_context ds|).
   { rw !fix_context_length. destruct types as [types]. symmetry. exact (All2_length types). }
   assert (cumulative_contexts : ∥ cumul_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context es) ∥).
   { destruct common_contexts as [common_contexts]. exact (sq (conv_ctx_cumul_ctx common_contexts)). }
   destruct (template_split_recursive_bodies_agreement wfΣ hInj hNorm declarations evidence
     Γ Δ ds es body_contexts cumulative_contexts (sq localL) lengths earlier_values
     ds n left es m right typedL typedR commonTypes commonBodies types bounded)
     as [answer [bodies_run bodies_correct]].
   exists answer. split.
   + unfold TemplateSplit.recursive_block. apply template_split_and_true; [exact types_run|].
     cbn [template_split_definition_body_check] in bodies_run.
     rw !length_map. exact bodies_run.
   + exact bodies_correct.
 - exists false. split.
   + unfold TemplateSplit.recursive_block. apply template_split_and_false. exact types_run.
   + split; [discriminate|]. intros [converted]. apply (proj2 types_correct).
     apply sq. eapply All2_impl; [exact converted|].
     intros d e [types [bodies [index [names sorts]]]].
     exact (conj index (conj names (sq types))).
Qed.
End Blocks.
