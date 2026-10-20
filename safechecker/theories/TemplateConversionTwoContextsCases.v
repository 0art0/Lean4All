(* Distributed under the terms of the MIT license. *)
(** Case comparison follows the retained parameter, scrutinee, return and
    branch certificates, preserving both source contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICGlobalEnv
 PCUICConversionBoundary PCUICEquality PCUICCases PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder
 TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionCase TemplateConversionCasePositive
 TemplateConversionCaseTelescope PCUICConversionCongruence PCUICCertifiedComparisonOrder
 PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsNeutralAgreement
 TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsTelescopeArguments TemplateConversionTwoContextsDeclaredArguments
 TemplateConversionTwoContextsProgress TemplateConversionTwoContextsBlockAgreement TemplateConversionTwoContextsRecords
 TemplateConversionTwoContextsSpineAgreement TemplateConversionTwoContextsCaseScrutinees
 TemplateConversionTwoContextsCaseBranches TemplateConversionTwoContextsNeutralMismatch PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_case_operation universes Γ Δ ci md id rawmd rawid
 (p p' : predicate term) c c' brs brs' : TemplateSplit.action bool :=
 TemplateSplit.and_then (TemplateSplit.pure (universes.(template_instance_compare) p.(puinst) p'.(puinst))) (fun _ =>
 TemplateSplit.and_then
   (TemplateSplit.and_then
     (TemplateSplit.telescope (trans_local Γ) (trans_local Δ) [] []
       (trans_local (List.rev (ind_telescope md id p.(puinst))))
       (trans_local (List.rev (ind_telescope md id p'.(puinst))))
       (map trans (p.(pparams) ++ p.(pindices))) (map trans (p'.(pparams) ++ p'.(pindices))))
     (fun _ => TemplateSplit.compare (trans_local Γ)
       (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
       (subst_instance_sort p.(puinst) id.(ind_sort)) (trans_local Δ)
       (trans (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
       (subst_instance_sort p'.(puinst) id.(ind_sort)) (trans c) (trans c')))
   (fun _ => TemplateSplit.and_then
     (TemplateSplit.types (trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
       (trans_local (Δ ,,, case_predicate_context ci.(ci_ind) md id p')) (trans p.(preturn)) (trans p'.(preturn)))
     (fun _ => template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
       (template_erased_predicate p) (template_erased_predicate p') 0
       (map template_erased_branch brs) (map template_erased_branch brs')))).

Section Graphs.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_case_graph Γ Δ ci p p' c c' brs brs' T U md id rawmd rawid result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typedL : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (typedR : ∥ typing Σ Δ (tCase ci p' c' brs') U ∥)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (one : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd,rawid))
 (shortcut : template_partial_shortcut (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs')) = false)
 (computed : exec (template_split_case_operation universes Γ Δ ci md id rawmd rawid p p' c c' brs brs') result) :
 graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs'))) result.
Proof.
 destruct (case_node_data (sq wfΣ) declared typedL) as [[_ [_ [sideL _]]]].
 destruct (case_node_data (sq wfΣ) declared typedR) as [[_ [_ [sideR _]]]].
 destruct (case_predicate_cache (sq wfΣ) declared typedL) as [cacheL].
 destruct (case_predicate_cache (sq wfΣ) declared typedR) as [cacheR].
 assert (names : TemplateSplit.context_relevances (map decl_name p.(pcontext)) (map decl_name p'.(pcontext)) = true).
 { apply template_split_context_relevances_names. eapply alpha_eq_trans;
     [exact cacheL|now apply alpha_eq_symmmetric]. }
 apply (orec_returns_graph body (split_neutral _ _ _ _)).
 change (exec (TemplateSplit.neutral_step declarations universes (trans_local Γ) (trans_local Δ)
   (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs'))) result).
 unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw ReflectEq.eqb_refl.
 unfold TemplateSplit.case_step. rw lookup.
 cbn [TemplateSplit.bind TemplateSplit.pure orec_bind].
 unfold template_split_case_operation in computed.
 rw (template_inductive_telescope_trans _ _ _ _ _ p.(puinst) block one)
   (template_inductive_telescope_trans _ _ _ _ _ p'.(puinst) block one).
 change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))).
 change (Ast.pinvert (template_erased_predicate p')) with (Some (map trans p'.(pindices))).
 cbn beta iota.
 rw names (template_predicate_context_source wfΣ declared sideL block one)
   (template_predicate_context_source wfΣ declared sideR block one).
 cbn [TemplateSplit.bind TemplateSplit.pure orec_bind].
 rw (template_translated_sort _ _ _ _ _ _ one).
 rw -!map_app.
 cbv beta iota zeta delta [template_split_case_branches TemplateSplit.bind TemplateSplit.pure orec_bind
   Ast.pinvert Ast.pparams Ast.puinst Ast.preturn template_erased_predicate template_erased_branch] in computed |- *.
 rw -!map_app.
 exact computed.
Qed.
End Graphs.

Section Irrelevance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_split_inductive_irrelevant_sort ind md id inst
 (declared : declared_inductive Σ ind md id) (irrelevant : id.(ind_relevance) = Irrelevant) :
 Sort.is_sprop (subst_instance_sort inst id.(ind_sort)) = true.
Proof.
 assert (rel : relevance_of_sort (subst_instance_sort inst id.(ind_sort)) = Irrelevant).
 { rw relevance_subst_eq -irrelevant. exact (ind_relevance_compat (on_declared_inductive declared).2). }
 destruct (subst_instance_sort inst id.(ind_sort)); reflexivity || discriminate rel.
Qed.

Lemma template_split_case_irrelevant_scrutinees declarations Γ Δ ci p p' c c' brs brs' T U md id
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (left : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (right : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
 (indices : ∥ cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥)
 (irrelevant : id.(ind_relevance) = Irrelevant) :
 graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_compare (trans_local Γ) (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
     (subst_instance_sort p.(puinst) id.(ind_sort))
     (trans_local Δ) (trans (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
     (subst_instance_sort p'.(puinst) id.(ind_sort)) (trans c) (trans c')) (Some true) /\
 ∥ cumulSpec0 typing Σ Γ Conv c c'
   (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥.
Proof.
 pose proof (flagL := template_split_inductive_irrelevant_sort _ _ _ p.(puinst) declared irrelevant).
 pose proof (flagR := template_split_inductive_irrelevant_sort _ _ _ p'.(puinst) declared irrelevant).
 split.
 - apply (orec_returns_graph _ (split_compare _ _ _ _ _ _ _ _)).
   change (orec_returns (TemplateSplit.step declarations (template_constraint_universes Σ))
     (TemplateSplit.compare_step declarations (template_constraint_universes Σ)
       (trans_local Γ) (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
       (subst_instance_sort p.(puinst) id.(ind_sort)) (trans_local Δ)
       (trans (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
       (subst_instance_sort p'.(puinst) id.(ind_sort)) (trans c) (trans c')) (Some true)).
   unfold TemplateSplit.compare_step. rw flagL flagR.
   destruct (template_partial_shortcut _ _); constructor.
 - destruct (case_scrutinee (sq wfΣ) declared left) as [typedL].
   destruct (template_split_case_right_scrutinee wfΣ instances declared left right indices) as [typedR].
   destruct (case_scrutinee_sorting (sq wfΣ) declared left) as [sorted].
   apply sq. apply cumul_PI; [exact typedL|exact typedR|].
   exists (subst_instance_sort p.(puinst) id.(ind_sort)). split; [exact sorted|].
   destruct (subst_instance_sort p.(puinst) id.(ind_sort)); reflexivity || discriminate flagL.
Qed.
End Irrelevance.

Section Scrutinees.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.

Theorem template_split_retained_case_scrutinees Γ Δ ci p p' c c' brs brs' T U md id
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typedL : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (typedR : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
 (own : ∥ typing Σ Δ (tCase ci p' c' brs') U ∥)
 (indices : ∥ cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥)
 boundL boundR
 (requestsL : forall q : view_problem (Σ := Σ), case_scrutinee_component Γ ci p c id q ->
   exists certificate, view_problem_represents q certificate /\ comparison_certificate_size certificate < boundL)
 (requestsR : forall q : view_problem (Σ := Σ), case_scrutinee_component Δ ci p' c' id q ->
   exists certificate, view_problem_represents q certificate /\ comparison_certificate_size certificate < boundR)
 evidence (bounded : boundL + boundR <= comparison_forest_size evidence.1)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, typing Σ Ξ V S ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
     (subst_instance_sort p.(puinst) id.(ind_sort))
     (trans_local Δ) (trans (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
     (subst_instance_sort p'.(puinst) id.(ind_sort)) (trans c) (trans c')) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv c c'
     (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥).
Proof.
 destruct id.(ind_relevance) eqn:relevance.
 2: { destruct (template_split_case_irrelevant_scrutinees wfΣ declarations Γ Δ ci p p' c c' brs brs' T U md id
       instances declared typedL typedR indices relevance) as [computed converted].
      exists true. split; [exact computed|]. split; [intros; exact converted|reflexivity]. }
 pose (typedC := case_scrutinee (sq wfΣ) declared typedL).
 pose (typedC' := case_scrutinee (sq wfΣ) declared own).
 pose (sortedC := case_scrutinee_sorting (sq wfΣ) declared typedL).
 pose (sortedC' := case_scrutinee_sorting (sq wfΣ) declared own).
 pose (qL := {| problem_context := Γ; problem_left := c; problem_right := c;
   problem_type := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices));
   problem_sort := subst_instance_sort p.(puinst) id.(ind_sort); problem_kind := CompareNeutral;
   problem_left_typed := typedC; problem_right_typed := typedC; problem_type_sorted := sortedC |}).
 pose (qR := {| problem_context := Δ; problem_left := c'; problem_right := c';
   problem_type := tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices));
   problem_sort := subst_instance_sort p'.(puinst) id.(ind_sort); problem_kind := CompareNeutral;
   problem_left_typed := typedC'; problem_right_typed := typedC'; problem_type_sorted := sortedC' |}).
 destruct (requestsL qL (or_introl (conj relevance eq_refl))) as [certL [repL smallerL]].
 destruct (requestsR qR (or_introl (conj relevance eq_refl))) as [certR [repR smallerR]].
 change (exists n A s (normal : C.deep_neutral Σ Γ c n A s), certL = pack_comparison_certificate normal) in repL.
 change (exists n A s (normal : C.deep_neutral Σ Δ c' n A s), certR = pack_comparison_certificate normal) in repR.
 destruct repL as [n [A [s [left ->]]]]. destruct repR as [m [B [r [right ->]]]].
 assert (nonrecord : eta_record id = false).
 { destruct (case_node_data (sq wfΣ) declared typedL) as [[_ [_ [side _]]]].
   destruct side as [_ _ _ _ _ _ _ _ _ noeta _ _]. exact noeta. }
 pose proof (case_scrutinee_positive (sq wfΣ) declared typedL relevance) as [positiveL].
 pose proof (case_scrutinee_positive (sq wfΣ) declared own relevance) as [positiveR].
 pose proof (template_split_case_right_scrutinee wfΣ instances declared typedL typedR indices) as [common].
 destruct typedC as [typedC], typedC' as [typedC'], sortedC as [sortedC], sortedC' as [sortedC'].
 eapply (template_split_case_neutral_scrutinees wfΣ hInj hNorm hComparison translated
   Γ Δ c c' ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))
   p'.(puinst) (p'.(pparams) ++ p'.(pindices)) md id s r n m A B left right
   contexts declared nonrecord typedC typedC' common sortedC sortedC' positiveL positiveR
   (case_scrutinee_nonproof (sq wfΣ) declared typedL relevance)
   (case_scrutinee_nonproof (sq wfΣ) declared own relevance) evidence);
   [|exact earlier_heads|exact earlier_neutrals].
 change (certified_derivation_size _ left < boundL) in smallerL.
 change (certified_derivation_size _ right < boundR) in smallerR. lia.
Qed.
End Scrutinees.


Lemma template_split_case_instances_of_agreement {cf : checker_flags} {Σ : global_env_ext}
 Γ ci p p' c c' brs brs'
 (agreement : ∥ declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') ∥) :
 cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst).
Proof.
 destruct agreement as [agreement]. depelim agreement.
 match goal with pred : cumul_predicate _ _ _ _ _ _ _ |- _ => exact pred.2.1 end.
Qed.

Section CaseAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).
Local Abbreviation csize cert := (certified_derivation_size _ cert).

Theorem template_split_certified_cases_agreement Γ Δ ci p p' c c' brs brs' n m A B s r
 (left : C.deep_neutral Σ Γ (tCase ci p c brs) n A s)
 (right : C.deep_neutral Σ Δ (tCase ci p' c' brs') m B r)
 (shortcut : template_partial_shortcut (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs')) = false)
 evidence (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, typing Σ Ξ V S ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
 intro contexts.
 pose (typedL := sq (C.normal_derivation_typing Σ _ left)).
 pose (own := sq (C.normal_derivation_typing Σ _ right)).
 assert (typedR : ∥ typing Σ Γ (tCase ci p' c' brs') B ∥).
 { destruct own as [typedR], contexts as [contexts], typedL as [typedL]. apply sq.
   exact (context_conversion_typing (wfΣ := wfΣ) contexts (typing_wf_local typedL) typedR). }
 destruct (ComputationalSoundness.annotated_case_parts (C.normal_derivation_typing Σ _ left))
   as [ps [md [id [declared [parts rest]]]]].
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block one] lookup]]].
 assert (run_case : forall result,
   exec (template_split_case_operation universes Γ Δ ci md id rawmd rawid p p' c c' brs brs') result ->
   graph body (split_neutral (trans_local Γ) (trans_local Δ)
     (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs'))) result).
 { intros result computed. eapply template_split_case_graph; eassumption. }
 destruct (forallb2 (normal_universe_eqb Σ) p.(puinst) p'.(puinst)) eqn:instance_test.
 2: { exists false. split.
      - apply run_case. unfold template_split_case_operation.
        apply template_split_and_false.
        change (exec (TemplateSplit.pure (Some (forallb2 (normal_universe_eqb Σ) p.(puinst) p'.(puinst)))) (Some false)).
        rw instance_test. constructor.
      - split; [discriminate|]. intros no agreement.
        pose proof (instances := template_split_case_instances_of_agreement Γ ci p p' c c' brs brs' agreement).
        apply normal_instance_eqb_spec in instances.
        pose proof (comparison := template_constraint_instance_eqb Σ p.(puinst) p'.(puinst)).
        cbn [template_constraint_universes template_instance_compare] in comparison.
        rw instance_test instances in comparison. discriminate. }
 assert (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
 { apply normal_instance_eqb_spec.
   pose proof (comparison := template_constraint_instance_eqb Σ p.(puinst) p'.(puinst)).
   cbn [template_constraint_universes template_instance_compare] in comparison.
   rw instance_test in comparison. now injection comparison. }
 assert (instance_graph : exec (TemplateSplit.pure (universes.(template_instance_compare) p.(puinst) p'.(puinst))) (Some true)).
 { change (exec (TemplateSplit.pure (Some (forallb2 (normal_universe_eqb Σ) p.(puinst) p'.(puinst)))) (Some true)).
   rw instance_test. constructor. }
 pose proof (retained_neutral_case_requests (sq wfΣ) (sq hInj) (sq hNorm) _ left md id declared)
   as [[nargs [argsL sizeArgsL]] [[nret [retL sizeRetL]] [[nbranches [branchesL sizeBranchesL]] requestsL]]].
 pose proof (retained_neutral_case_requests (sq wfΣ) (sq hInj) (sq hNorm) _ right md id declared)
   as [[margs [argsR sizeArgsR]] [[mret [retR sizeRetR]] [[mbranches [branchesR sizeBranchesR]] requestsR]]].
 destruct (case_telescope_wf (sq wfΣ) declared typedL) as [localL].
 destruct (case_telescope_wf (sq wfΣ) declared own) as [localR].
 destruct (template_split_case_right_parameters wfΣ instances declared typedL typedR) as [commonArgs].
 assert (argsBound : csize argsL + csize argsR <= comparison_forest_size evidence.1).
 { change (csize argsL < csize left) in sizeArgsL. change (csize argsR < csize right) in sizeArgsR. lia. }
 destruct (template_split_declared_arguments_from_shared_order wfΣ hInj hNorm declarations Γ Δ contexts evidence
   earlier_values _ _ _ _ nargs margs argsL argsR Sort.type0 (tSort Sort.type0) Sort.type0 (tSort Sort.type0)
   localL localR commonArgs argsBound) as [argAnswer [argGraph [argCorrect argShortcuts]]].
 assert (argument_graph : exec (TemplateSplit.telescope (trans_local Γ) (trans_local Δ) [] []
   (trans_local (List.rev (ind_telescope md id p.(puinst))))
   (trans_local (List.rev (ind_telescope md id p'.(puinst))))
   (map trans (p.(pparams) ++ p.(pindices))) (map trans (p'.(pparams) ++ p'.(pindices)))) (Some argAnswer)).
 { destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 _)) argsL) as [walkL sizeL].
   destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 _)) argsR) as [walkR sizeR].
   apply (template_split_telescope_from_arguments declarations universes Γ Δ _ _ [] [] _ _ nargs margs walkL walkR
     Sort.type0 (tSort Sort.type0) Sort.type0 (tSort Sort.type0) argAnswer).
   - unfold ind_telescope. apply template_split_instance_telescope_shape.
   - now rw !subst_empty. }
 destruct argAnswer.
 2: { exists false. split.
      - apply run_case. unfold template_split_case_operation. apply template_split_and_true; [exact instance_graph|].
        apply template_split_and_false. apply template_split_and_false. exact argument_graph.
      - split; [discriminate|]. intros no agreement.
        pose proof (case_parameters_of_agreement (sq wfΣ) eq_refl declared agreement) as [walk].
        assert (yes : false = true).
        { apply argCorrect. apply sq. exact (cumul_ctx_inst_impl walk (fun _ _ _ d => d.1)). }
        discriminate yes. }
 pose proof (indices := proj1 argCorrect eq_refl).
 assert (typedIndices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥).
 { destruct indices as [walk]. apply sq. exact (cumul_ctx_inst_impl walk
     (fun a b T converted => (converted,cumul_typing wfΣ Γ Conv a b T converted))). }
 assert (requestsL' : forall q : view_problem (Σ := Σ), case_scrutinee_component Γ ci p c id q ->
   exists certificate, view_problem_represents q certificate /\ comparison_certificate_size certificate < csize left).
 { intros q component. exact (requestsL q component). }
 assert (requestsR' : forall q : view_problem (Σ := Σ), case_scrutinee_component Δ ci p' c' id q ->
   exists certificate, view_problem_represents q certificate /\ comparison_certificate_size certificate < csize right).
 { intros q component. exact (requestsR q component). }
 destruct (template_split_retained_case_scrutinees wfΣ hInj hNorm hComparison translated
   Γ Δ ci p p' c c' brs brs' A B md id contexts instances declared typedL typedR own indices
   (csize left) (csize right) requestsL' requestsR' evidence bounded earlier_heads earlier_neutrals)
   as [scrutAnswer [scrutGraph scrutCorrect]].
 destruct scrutAnswer.
 2: { exists false. split.
      - apply run_case. unfold template_split_case_operation. apply template_split_and_true; [exact instance_graph|].
        apply template_split_and_false. apply template_split_and_true; [exact argument_graph|].
        apply template_split_compare. exact scrutGraph.
      - split; [discriminate|]. intros no agreement.
        pose proof (case_scrutinee_of_agreement (sq wfΣ) eq_refl (case_scrutinee (sq wfΣ) declared typedL) agreement) as converted.
        discriminate (proj2 scrutCorrect converted). }
 pose proof (scrutinees := proj1 scrutCorrect eq_refl).
 assert (returnContexts : ∥ conv_ctx Σ
   (Γ ,,, case_predicate_context ci.(ci_ind) md id p) (Δ ,,, case_predicate_context ci.(ci_ind) md id p') ∥).
 { pose proof (case_predicate_ctx_conv (sq wfΣ) instances declared typedL typedR typedIndices) as [predicates].
   pose proof (case_return (sq wfΣ) declared typedL) as [returnL].
   pose proof (case_return (sq wfΣ) declared typedR) as [returnR].
   pose proof (origin_contexts_same_extension _ contexts (typing_context (case_return (sq wfΣ) declared typedR))) as [extended].
   apply sq. exact (conv_ctx_trans (wfΣ := wfΣ) (typing_wf_local returnL) (typing_wf_local returnR) predicates extended). }
 assert (retBound : csize retL + csize retR < comparison_forest_size evidence.1).
 { change (csize retL < csize left) in sizeRetL. change (csize retR < csize right) in sizeRetR. lia. }
 destruct (template_split_retained_type_agreement wfΣ hInj hNorm hComparison declarations evidence _ _ _ _ _ _ nret mret
   retL retR returnContexts retBound earlier_types) as [retAnswer [retGraph retCorrect]].
 assert (prefix : forall result,
   exec (TemplateSplit.and_then
     (TemplateSplit.types (trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
       (trans_local (Δ ,,, case_predicate_context ci.(ci_ind) md id p')) (trans p.(preturn)) (trans p'.(preturn)))
     (fun _ => template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
       (template_erased_predicate p) (template_erased_predicate p') 0
       (map template_erased_branch brs) (map template_erased_branch brs'))) result ->
   graph body (split_neutral (trans_local Γ) (trans_local Δ)
     (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs'))) result).
 { intros result tail. apply run_case. unfold template_split_case_operation.
   apply template_split_and_true; [exact instance_graph|].
   apply template_split_and_true; [|exact tail].
   apply template_split_and_true; [exact argument_graph|]. apply template_split_compare. exact scrutGraph. }
 destruct retAnswer.
 2: { exists false. split.
      - apply prefix. apply template_split_and_false, template_split_compare. exact retGraph.
      - split; [discriminate|]. intros no agreement.
        pose proof (case_returns_of_agreement (sq wfΣ) eq_refl declared typedL agreement) as converted.
        discriminate (proj2 retCorrect converted). }
 pose proof (returns := proj1 retCorrect eq_refl).
 assert (sorts : compare_sort Σ Conv p.(psort) p'.(psort)).
 { pose proof (case_predicate_ctx_conv (sq wfΣ) instances declared typedL typedR typedIndices) as [predicates].
   pose proof (case_return (sq wfΣ) declared typedL) as [returnL].
   pose proof (case_return (sq wfΣ) declared typedR) as [returnR].
   destruct returns as [converted].
   exact (sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ converted).2
     (context_conversion_typing (wfΣ := wfΣ) predicates (typing_wf_local returnL) returnR)). }
 assert (branchesBound : csize branchesL + csize branchesR <= comparison_forest_size evidence.1).
 { change (csize branchesL < csize left) in sizeBranchesL. change (csize branchesR < csize right) in sizeBranchesR. lia. }
 destruct (template_split_case_branches_agreement wfΣ hInj hNorm declarations Γ Δ contexts ci md id
   p p' c c' brs brs' A B instances sorts typedL typedR own declared typedIndices returns rawmd rawid block one
   evidence earlier_values brs brs' 0 id.(ind_ctors) nbranches mbranches branchesL branchesR
   (case_branches_declared declared (case_right_branches (sq wfΣ) eq_refl declared typedL))
   (case_right_branches (sq wfΣ) eq_refl declared typedR)
   (case_right_branches (sq wfΣ) eq_refl declared own) branchesBound)
   as [answer [branchesGraph branchesCorrect]].
 exists answer. split.
 - apply prefix. apply template_split_and_true; [apply template_split_compare; exact retGraph|exact branchesGraph].
 - split.
   + intro yes. pose proof (converted := case_frame_conversion (sq wfΣ) instances sorts declared typedL typedR
       typedIndices scrutinees returns (proj1 branchesCorrect yes)).
     exact (template_split_conversion_heterogeneous wfΣ _ _ _ A converted).
   + intros no agreement.
     pose proof (case_branches_of_agreement eq_refl agreement) as converted.
     pose proof (yes := proj2 branchesCorrect converted). congruence.
Qed.
End CaseAgreement.

Definition template_split_case_heads (t u : term) : bool :=
 match t, u with tCase _ _ _ _, tCase _ _ _ _ => true | _, _ => false end.

Theorem template_split_retained_cases_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (heads : template_split_case_heads t u = true)
 (metadata : template_split_neutral_metadata_mismatch t u = false)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, typing Σ Ξ V S ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 destruct t; try discriminate heads; destruct u; try discriminate heads.
 cbn [template_split_neutral_metadata_mismatch] in metadata.
 apply Bool.negb_false_iff in metadata. apply ReflectEq.eqb_eq in metadata. subst.
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 eapply (template_split_certified_cases_agreement wfΣ hInj hNorm hComparison translated
   Γ Δ _ _ _ _ _ _ _ n m A B s r left right shortcut evidence).
 - rw forest. change (certified_derivation_size _ left + certified_derivation_size _ right <=
     certified_derivation_size _ left + (certified_derivation_size _ right + 0)). lia.
 - exact earlier_heads.
 - exact earlier_types.
 - exact earlier_values.
 - exact earlier_neutrals.
Qed.
