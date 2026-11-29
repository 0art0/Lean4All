From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionBackend.
(* Distributed under the terms of the MIT license. *)
(** The two-context checker: cases, recursive blocks, values and eta.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTwoContextsCases] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICGlobalEnv PCUICConversionBoundary PCUICEquality PCUICCases PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks TemplateConversionOrigins TemplateConversionPartialProofs TemplateConversionFoundations TemplateConversionAgreements PCUICConversionCongruence PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionSplitNeutrals TemplateConversionSplitTypes.
From MetaRocq.Utils Require PartialFixpoint.
From Partial Require Util Partial PFix.
From Equations Require Equations.
From Stdlib Require ssreflect Lia.

(** A typing at a sort that is not SProp makes the typed type relevant. *)
Ltac nonproof_relevant h e :=
  eexists; split; [exact h|constructor; clear -e;
    lazymatch type of e with Universes.Sort.is_sprop ?s = false => destruct s; first [reflexivity|discriminate e] end].

(** Every sort is relevant: it lives in its successor, which is never SProp. *)
Ltac sort_relevant typed :=
  lazymatch type of typed with PCUICTyping.typing ?Σ ?Γ _ (PCUICAst.tSort ?v) =>
    exists (Universes.Sort.super v); split;
    [apply (PCUICTyping.type_Sort Σ Γ v (PCUICTyping.typing_wf_local typed));
     eapply PCUICWfUniverses.typing_wf_sort; [eassumption|exact typed]
    |constructor; destruct v; reflexivity] end.
Module TemplateConversionTwoContextsCases.
Arguments existT {A P}.
(** Case comparison follows the retained parameter, scrutinee, return and
    branch certificates, preserving both source contexts. *)
Import utils.
Import config BasicAst Universes Reflect.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICGlobalEnv PCUICConversionBoundary PCUICEquality PCUICCases PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst.
Import PCUICContextConversionTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionAgreements.TemplateConversionCasePositive TemplateConversionAgreements.TemplateConversionCaseTelescope PCUICConversionCongruence PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsTelescopes TemplateConversionSplitTypes.TemplateConversionTwoContextsTelescopeArguments TemplateConversionSplitNeutrals.TemplateConversionTwoContextsDeclaredArguments TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitTypes.TemplateConversionTwoContextsBlockAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsRecords TemplateConversionSplitNeutrals.TemplateConversionTwoContextsSpineAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsCaseScrutinees TemplateConversionSplitTypes.TemplateConversionTwoContextsCaseBranches TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_case_graph Γ Δ ci p p' c c' brs brs' T U md id rawmd rawid result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typedL : ∥ Σ ⨾ Γ ⊢ tCase ci p c brs : T ∥)
 (typedR : ∥ Σ ⨾ Δ ⊢ tCase ci p' c' brs' : U ∥)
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
 apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend.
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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_split_inductive_irrelevant_sort ind md id inst
 (declared : declared_inductive Σ ind md id) (irrelevant : id.(ind_relevance) = Irrelevant) :
 Sort.is_sprop (subst_instance_sort inst id.(ind_sort)) = true.
Proof.
 assert (rel : relevance_of_sort (subst_instance_sort inst id.(ind_sort)) = Irrelevant).
 { rw relevance_subst_eq -irrelevant. exact (ind_relevance_compat (on_declared_inductive declared).2). }
 destruct (subst_instance_sort inst id.(ind_sort)); reflexivity || discriminate rel.
Qed.

Lemma template_split_case_irrelevant_scrutinees declarations
 `{backend : template_split_backend declarations (template_universes Σ)} Γ Δ ci p p' c c' brs brs' T U md id
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (left : ∥ Σ ⨾ Γ ⊢ tCase ci p c brs : T ∥)
 (right : ∥ Σ ⨾ Γ ⊢ tCase ci p' c' brs' : U ∥)
 (indices : ∥ conv_ctx_inst (fun Ξ a b A => Σ ⨾ Ξ ⊢ a ≡ b : A) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥)
 (irrelevant : id.(ind_relevance) = Irrelevant) :
 graph (@template_split_body declarations (template_universes Σ) backend)
   (split_compare (trans_local Γ) (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
     (subst_instance_sort p.(puinst) id.(ind_sort))
     (trans_local Δ) (trans (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
     (subst_instance_sort p'.(puinst) id.(ind_sort)) (trans c) (trans c')) (Some true) /\
 ∥ Σ ⨾ Γ ⊢ c ≡ c' :
   tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ∥.
Proof.
 pose proof (flagL := template_split_inductive_irrelevant_sort _ _ _ p.(puinst) declared irrelevant).
 pose proof (flagR := template_split_inductive_irrelevant_sort _ _ _ p'.(puinst) declared irrelevant).
 split.
 - apply (orec_returns_graph _ (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
   change (orec_returns (@template_split_body declarations (template_universes Σ) backend)
     (TemplateSplit.compare_step declarations (template_universes Σ)
       (trans_local Γ) (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
       (subst_instance_sort p.(puinst) id.(ind_sort)) (trans_local Δ)
       (trans (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
       (subst_instance_sort p'.(puinst) id.(ind_sort)) (trans c) (trans c')) (Some true)).
   unfold TemplateSplit.compare_step. rw flagL flagR.
   destruct (template_partial_shortcut _ _); constructor.
 - destruct (case_scrutinee (sq wfΣ) declared left) as [typedL].
   destruct (template_split_case_right_scrutinee wfΣ instances declared left right indices) as [typedR].
   destruct (case_scrutinee_sorting (sq wfΣ) declared left) as [sorted].
   apply sq. apply conv_PI; [exact typedL|exact typedR|].
   exists (subst_instance_sort p.(puinst) id.(ind_sort)). split; [exact sorted|].
   constructor. destruct (subst_instance_sort p.(puinst) id.(ind_sort)); reflexivity || discriminate flagL.
Qed.
End Irrelevance.

Section Scrutinees.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.

Theorem template_split_retained_case_scrutinees Γ Δ ci p p' c c' brs brs' T U md id
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typedL : ∥ Σ ⨾ Γ ⊢ tCase ci p c brs : T ∥)
 (typedR : ∥ Σ ⨾ Γ ⊢ tCase ci p' c' brs' : U ∥)
 (own : ∥ Σ ⨾ Δ ⊢ tCase ci p' c' brs' : U ∥)
 (indices : ∥ conv_ctx_inst (fun Ξ a b A => Σ ⨾ Ξ ⊢ a ≡ b : A) Γ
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
   forall S, Σ ⨾ Ξ ⊢ V : S -> is_relevant typing Σ Ξ S ->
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
   (answer = true <-> ∥ Σ ⨾ Γ ⊢ c ≡ c' :
     tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ∥).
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
 eapply (template_split_case_neutral_scrutinees wfΣ hInj hHeads hNorm hComparison translated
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


Lemma template_split_case_instances_of_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 Γ ci p p' c c' brs brs'
 (agreement : ∥ declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') ∥) :
 cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst).
Proof.
 destruct agreement as [agreement]. depelim agreement.
 match goal with pred : chain_predicate _ _ _ _ _ |- _ => exact (unbox pred.2.1) end.
Qed.

Section CaseAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.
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
   forall S, Σ ⨾ Ξ ⊢ V : S -> is_relevant typing Σ Ξ S ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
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
   exact (EC.ctx_moves_typing wfΣ contexts typedR). }
 destruct (ComputationalSoundness.annotated_case_parts (C.normal_derivation_typing Σ _ left))
   as [ps [md [id [declared [parts rest]]]]].
 destruct (template_view_eliminable _ _ translated _ _ _ declared
   (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ (C.normal_derivation_typing Σ _ left) declared))
   as [rawmd [rawid [[block one] lookup]]].
 assert (run_case : forall result,
   exec (template_split_case_operation universes Γ Δ ci md id rawmd rawid p p' c c' brs brs') result ->
   graph body (split_neutral (trans_local Γ) (trans_local Δ)
     (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs'))) result).
 { intros result computed. eapply template_split_case_graph; eassumption. }
 destruct (forallb2 (normal_universe_eqb Σ) p.(puinst) p'.(puinst)) eqn:instance_test.
 2: { exists false. split.
      - apply run_case. unfold template_split_case_operation.
        apply template_backend_and_false.
        change (exec (TemplateSplit.pure (Some (forallb2 (normal_universe_eqb Σ) p.(puinst) p'.(puinst)))) (Some false)).
        rw instance_test. constructor.
      - split; [discriminate|]. intros no agreement.
        pose proof (instances := template_split_case_instances_of_agreement Γ ci p p' c c' brs brs' agreement).
        apply normal_instance_eqb_spec in instances.
        pose proof (comparison := template_universes_instance_eqb Σ p.(puinst) p'.(puinst)).
        change ((template_universes Σ).(template_instance_compare) p.(puinst) p'.(puinst))
          with (Some (forallb2 (normal_universe_eqb Σ) p.(puinst) p'.(puinst))) in comparison.
        rw instance_test instances in comparison. discriminate. }
 assert (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
 { apply normal_instance_eqb_spec.
   pose proof (comparison := template_universes_instance_eqb Σ p.(puinst) p'.(puinst)).
   change ((template_universes Σ).(template_instance_compare) p.(puinst) p'.(puinst))
     with (Some (forallb2 (normal_universe_eqb Σ) p.(puinst) p'.(puinst))) in comparison.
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
      - apply run_case. unfold template_split_case_operation. apply template_backend_and_true; [exact instance_graph|].
        apply template_backend_and_false. apply template_backend_and_false. exact argument_graph.
      - split; [discriminate|]. intros no agreement.
        pose proof (case_parameters_of_agreement (sq wfΣ) eq_refl declared agreement) as [walk].
        assert (yes : false = true).
        { apply argCorrect. apply sq. exact (conv_ctx_inst_impl walk (fun _ _ _ d => d.1)). }
        discriminate yes. }
 pose proof (indices := proj1 argCorrect eq_refl).
 assert (typedIndices : ∥ conv_ctx_inst (typed_conv (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥).
 { destruct indices as [walk]. apply sq. exact (conv_ctx_inst_impl walk
     (fun a b T converted => (converted,conv_typing wfΣ Γ  a b T converted))). }
 assert (requestsL' : forall q : view_problem (Σ := Σ), case_scrutinee_component Γ ci p c id q ->
   exists certificate, view_problem_represents q certificate /\ comparison_certificate_size certificate < csize left).
 { intros q component. exact (requestsL q component). }
 assert (requestsR' : forall q : view_problem (Σ := Σ), case_scrutinee_component Δ ci p' c' id q ->
   exists certificate, view_problem_represents q certificate /\ comparison_certificate_size certificate < csize right).
 { intros q component. exact (requestsR q component). }
 destruct (template_split_retained_case_scrutinees wfΣ hInj hHeads hNorm hComparison translated
   Γ Δ ci p p' c c' brs brs' A B md id contexts instances declared typedL typedR own indices
   (csize left) (csize right) requestsL' requestsR' evidence bounded earlier_heads earlier_neutrals)
   as [scrutAnswer [scrutGraph scrutCorrect]].
 destruct scrutAnswer.
 2: { exists false. split.
      - apply run_case. unfold template_split_case_operation. apply template_backend_and_true; [exact instance_graph|].
        apply template_backend_and_false. apply template_backend_and_true; [exact argument_graph|].
        apply template_backend_compare. exact scrutGraph.
      - split; [discriminate|]. intros no agreement.
        pose proof (case_scrutinee_of_agreement (sq wfΣ) eq_refl (case_scrutinee (sq wfΣ) declared typedL) agreement) as converted.
        discriminate (proj2 scrutCorrect converted). }
 pose proof (scrutinees := proj1 scrutCorrect eq_refl).
 assert (returnContexts : ∥ EC.ctx_moves (Σ := Σ)
   (Γ ,,, case_predicate_context ci.(ci_ind) md id p) (Δ ,,, case_predicate_context ci.(ci_ind) md id p') ∥).
 { pose proof (case_predicate_ctx_conv (sq wfΣ) instances declared typedL typedR typedIndices) as [predicates].
   pose proof (case_return (sq wfΣ) declared typedL) as [returnL].
   pose proof (case_return (sq wfΣ) declared typedR) as [returnR].
   pose proof (origin_contexts_same_extension (sq wfΣ) _ contexts (typing_context (case_return (sq wfΣ) declared typedR))) as [extended].
   apply sq. exact (EC.ctx_moves_trans (EC.ctx_moves_of_conv wfΣ (typing_wf_local returnL) (typing_wf_local returnR) predicates) extended). }
 assert (retBound : csize retL + csize retR < comparison_forest_size evidence.1).
 { change (csize retL < csize left) in sizeRetL. change (csize retR < csize right) in sizeRetR. lia. }
 destruct (template_split_retained_type_agreement wfΣ hInj hHeads hNorm hComparison declarations evidence _ _ _ _ _ _ nret mret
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
   apply template_backend_and_true; [exact instance_graph|].
   apply template_backend_and_true; [|exact tail].
   apply template_backend_and_true; [exact argument_graph|]. apply template_backend_compare. exact scrutGraph. }
 destruct retAnswer.
 2: { exists false. split.
      - apply prefix. apply template_backend_and_false, template_backend_compare. exact retGraph.
      - split; [discriminate|]. intros no agreement.
        pose proof (case_return_chain_of_agreement (sq wfΣ) eq_refl declared typedL agreement) as converted.
        discriminate (proj2 retCorrect converted). }
 pose proof (chained := proj1 retCorrect eq_refl).
 assert (returnRmoved : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p'.(preturn) (tSort p'.(psort)) ∥).
 { pose proof (case_predicate_ctx_conv (sq wfΣ) instances declared typedL typedR typedIndices) as [predicates].
   pose proof (case_return (sq wfΣ) declared typedL) as [returnL].
   pose proof (case_return (sq wfΣ) declared typedR) as [returnR].
   exact (sq (context_conversion_typing (wfΣ := wfΣ) predicates (typing_wf_local returnL) returnR)). }
 pose (raised := case_raised_returns_of_chain (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) chained (case_return (sq wfΣ) declared typedL) returnRmoved).
 pose (returns := fst raised). pose (raised_common := snd raised).
 assert (branchesBound : csize branchesL + csize branchesR <= comparison_forest_size evidence.1).
 { change (csize branchesL < csize left) in sizeBranchesL. change (csize branchesR < csize right) in sizeBranchesR. lia. }
 destruct (template_split_case_branches_agreement wfΣ hInj hNorm hComparison declarations Γ Δ contexts ci md id
   p p' c c' brs brs' A B instances typedL typedR own declared typedIndices returns raised_common rawmd rawid block one
   evidence earlier_values brs brs' 0 id.(ind_ctors) nbranches mbranches branchesL branchesR
   (case_branches_declared declared (case_right_branches (sq wfΣ) eq_refl declared typedL))
   (case_right_branches (sq wfΣ) eq_refl declared typedR)
   (case_right_branches (sq wfΣ) eq_refl declared own) branchesBound)
   as [answer [branchesGraph branchesCorrect]].
 exists answer. split.
 - apply prefix. apply template_backend_and_true; [apply template_backend_compare; exact retGraph|exact branchesGraph].
 - split.
   + intro yes. pose proof (converted := case_raised_conversion (sq wfΣ) instances declared typedL typedR
       typedIndices scrutinees returns raised_common (proj1 branchesCorrect yes)).
     exact (template_split_conversion_heterogeneous wfΣ _ _ _ A converted).
   + intros no agreement.
     pose proof (case_branches_of_agreement eq_refl agreement) as converted.
     pose proof (yes := proj2 branchesCorrect converted). congruence.
Qed.
End CaseAgreement.

Definition template_split_case_heads (t u : term) : bool :=
 match t, u with tCase _ _ _ _, tCase _ _ _ _ => true | _, _ => false end.

Theorem template_split_retained_cases_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 `{backend : template_split_backend declarations (template_universes Σ)}
 {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}
 (translated : template_environment_view Σ declarations)
 Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (heads : template_split_case_heads t u = true)
 (metadata : template_split_neutral_metadata_mismatch t u = false)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, Σ ⨾ Ξ ⊢ V : S -> is_relevant typing Σ Ξ S ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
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
 eapply (template_split_certified_cases_agreement wfΣ hInj hHeads hNorm hComparison translated
   Γ Δ _ _ _ _ _ _ _ n m A B s r left right shortcut evidence).
 - rw forest. change (certified_derivation_size _ left + certified_derivation_size _ right <=
     certified_derivation_size _ left + (certified_derivation_size _ right + 0)). lia.
 - exact earlier_heads.
 - exact earlier_types.
 - exact earlier_values.
 - exact earlier_neutrals.
Qed.
End TemplateConversionTwoContextsCases.

(** * [TemplateConversionTwoContextsCofixAgreement] *)
Module TemplateConversionTwoContextsCofixAgreement.
Arguments existT {A P}.
(** Cofixpoint values compare their retained recursive blocks at positive
    types. Both passes descend in the same certificate forest. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsBlockAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionPartialProofs.TemplateConversionPartialSimulation TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel TemplateConversionHeadRanks.TemplateConversionRank PartialFixpoint.
Import Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Cofixpoints.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_cofix_agreement (parent : origin_view_problem (Σ := Σ)) ds es idx idx'
 (shape : parent.(origin_request).(problem_left) = tCoFix ds idx)
 (right_shape : parent.(origin_request).(problem_right) = tCoFix es idx')
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as [left]. rw shape in left.
 pose proof parent.(origin_request).(problem_right_typed) as [common]. rw right_shape in common.
 pose proof parent.(request_origin).(origin_right_typed) as [own]. rw right_shape in own.
 pose proof (contexts := parent.(request_origin).(origin_contexts)).
 destruct (positive_type_head (sq wfΣ) positive) as [headL [nonfunctionL nonrecordL]].
 destruct (positive_type_head (sq wfΣ) own_positive) as [headR [nonfunctionR nonrecordR]].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [representedL representedR]]]] syntax].
 assert (left_bound : comparison_certificate_size certL <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certL <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 assert (right_bound : comparison_certificate_size certR <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) certL evidence value nonproof representedL left_bound headL earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) certR evidence value own_nonproof representedR right_bound headR earlier_heads).
 assert (block : exists answer,
   graph body (split_neutral (trans_local parent.(origin_request).(problem_context))
     (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix ds idx)) (trans (tCoFix es idx')))
     (Some answer) /\
   (answer = true <-> ∥ convSpec0 typing Σ parent.(origin_request).(problem_context)
     (tCoFix ds idx) (tCoFix es idx') parent.(origin_request).(problem_type) ∥)).
 { rw shape right_shape in shortcut.
   assert (agrees : ∥ convSpec0 typing Σ parent.(origin_request).(problem_context)
     (tCoFix ds idx) (tCoFix es idx') parent.(origin_request).(problem_type) ∥ ->
     ∥ declarative_neutral_agree Σ parent.(origin_request).(problem_context) (tCoFix ds idx) (tCoFix es idx') ∥).
   { intros [converted]. destruct positive as [positive]. apply sq.
     exact (comparison_neutral_injectivity hComparison _ _ _ _ positive
       (doh_cofix Σ _ ds idx []) (doh_cofix Σ _ es idx' []) converted). }
   destruct (Nat.eqb idx idx') eqn:indices.
   - apply Nat.eqb_eq in indices. subst idx'.
     destruct (cofix_block_data (sq wfΣ) (sq left)) as [[typesL bodiesL]].
     destruct (cofix_block_data (sq wfΣ) (sq own)) as [[typesR bodiesR]].
     destruct (cofix_block_data (sq wfΣ) (sq common)) as [[commonTypes commonBodies]].
     destruct (cofix_block_context_wf (sq wfΣ) (sq left)) as [localL].
     destruct (cofix_block_context_wf (sq wfΣ) (sq common)) as [localR].
     assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context)
       parent.(origin_request).(problem_left) (tCoFix ds idx) ∥).
     { rw shape. apply sq. constructor. }
     assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context)
       parent.(origin_request).(problem_right) (tCoFix es idx) ∥).
     { rw right_shape. apply sq. constructor. }
     destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent.(origin_request) (tCoFix ds idx)
       ds idx [] eq_refl value nonproof traceL headL nonfunctionL nonrecordL certL representedL))
       as [nfL [blockL smallerL]].
     destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) (origin_problem parent.(request_origin)) (tCoFix es idx)
       es idx [] eq_refl value own_nonproof traceR headR nonfunctionR nonrecordR certR representedR))
       as [nfR [blockR smallerR]].
     assert (bounded : csize blockL + csize blockR <= comparison_forest_size evidence.1).
     { rw forest. change (csize blockL + csize blockR <=
         comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
       change (csize blockL < comparison_certificate_size certL) in smallerL.
       change (csize blockR < comparison_certificate_size certR) in smallerR. lia. }
     destruct (template_split_recursive_block_agreement wfΣ hInj hHeads hNorm hComparison declarations
       _ _ ds es nfL nfR blockL blockR typesL typesR commonTypes commonBodies localL localR contexts
       evidence bounded earlier_types earlier_values) as [answer [computed correct]].
     exists answer. split.
     + apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
       change (orec_returns body (TemplateSplit.neutral_step declarations (template_universes Σ)
         (trans_local parent.(origin_request).(problem_context))
         (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix ds idx)) (trans (tCoFix es idx))) (Some answer)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw Nat.eqb_refl. exact computed.
     + split.
       * intro accepted. exact (cofix_chain_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) eq_refl (sq left) (sq common) (proj1 correct accepted)).
       * intro converted. destruct (agrees converted) as [agreement]. depelim agreement.
         exact (proj2 correct (sq c)).
   - exists false. split.
     + apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
       change (orec_returns body (TemplateSplit.neutral_step declarations (template_universes Σ)
         (trans_local parent.(origin_request).(problem_context))
         (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix ds idx)) (trans (tCoFix es idx'))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw indices. constructor.
     + split; [discriminate|]. intro converted. destruct (agrees converted) as [agreement].
       depelim agreement. rw Nat.eqb_refl in indices. discriminate. }
 destruct block as [answer [computed correct]].
 exists answer. split.
 - rw shape right_shape.
   destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonprod nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonprod own_nonrecord].
   eapply template_split_neutral_value_step.
   + now rw nonproof.
   + exact nonprod.
   + exact own_nonprod.
   + exact nonrecord.
   + exact own_nonrecord.
   + exact I.
   + exact I.
   + exact type_left.
   + exact type_right.
   + exact (template_partial_simulate_cofix declarations (template_universes Σ)
       (model := template_split_local_model declarations (template_universes Σ)) _ ds idx []).
   + exact (template_partial_simulate_cofix declarations (template_universes Σ)
       (model := template_split_local_model declarations (template_universes Σ)) _ es idx' []).
   + exact computed.
 - rw shape right_shape. exact correct.
Qed.
End Cofixpoints.

Record template_split_cofix_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_cofix_left_block : mfixpoint;
 split_cofix_right_block : mfixpoint;
 split_cofix_left_index : nat;
 split_cofix_right_index : nat;
 split_cofix_left_shape : parent.(origin_request).(problem_left) =
   tCoFix split_cofix_left_block split_cofix_left_index;
 split_cofix_right_shape : parent.(origin_request).(problem_right) =
   tCoFix split_cofix_right_block split_cofix_right_index;
 split_cofix_positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥;
 split_cofix_own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥
}.

Definition template_split_cofix_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_cofix_frame parent).
Proof.
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison))).
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tCoFix ds idx => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tCoFix es idx' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 exact (Some {| split_cofix_left_shape := shape; split_cofix_right_shape := right_shape;
   split_cofix_positive := positive; split_cofix_own_positive := own_positive |}).
Defined.

Theorem template_split_cofix_frame_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}
 (translated : template_environment_view Σ declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_cofix_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof. destruct frame. eapply template_split_cofix_agreement; eassumption. Qed.
End TemplateConversionTwoContextsCofixAgreement.

(** * [TemplateConversionTwoContextsRecursiveAgreement] *)
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
Module TemplateConversionTwoContextsRecursiveAgreement.
Arguments existT {A P}.
(** Recursive heads share the block comparison proof, including heads
    selected from application spines. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsBlockAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts TemplateConversionSimulations.TemplateConversionSyntactic TemplateConversionSimulations.TemplateConversionSpine TemplateConversionFoundations.TemplateConversionComparison PartialFixpoint.
Import Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RecursiveHeads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_recursive_block_conversion Γ ds es idx is_cofix
 (block : ∥ chain_mfixpoint Σ Γ ds es ∥) :
 template_heterogeneous_conversion Σ Γ
   (template_recursive_source is_cofix ds idx) (template_recursive_source is_cofix es idx).
Proof.
 intros A B left right. destruct is_cofix; cbn [template_recursive_source] in *.
 - exact (cofix_chain_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) eq_refl (sq left) (sq right) block).
 - exact (fix_chain_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) eq_refl (sq left) (sq right) block).
Qed.

Theorem template_split_recursive_head_agreement Γ Δ is_cofix ds es idx idx' A B nfL nfR
 (left : Σ ⨾ Γ ⊢ template_recursive_source is_cofix ds idx : A)
 (right : Σ ⨾ Δ ⊢ template_recursive_source is_cofix es idx' : B)
 (blockL : C.deep_mfix Σ Γ (fix_context ds) ds nfL)
 (blockR : C.deep_mfix Σ Δ (fix_context es) es nfR)
 evidence (bounded : csize blockL + csize blockR <= comparison_forest_size evidence.1)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (template_recursive_source is_cofix ds idx) (template_recursive_source is_cofix es idx').
Proof.
 destruct (template_partial_shortcut (trans (template_recursive_source is_cofix ds idx))
   (trans (template_recursive_source is_cofix es idx'))) eqn:shortcut.
 { assert (stuckL : template_stuck_shape (template_recursive_source is_cofix ds idx) = true) by (destruct is_cofix; reflexivity).
   assert (stuckR : template_stuck_shape (template_recursive_source is_cofix es idx') = true) by (destruct is_cofix; reflexivity).
   exact (template_split_shortcut_neutral_agreement wfΣ hInj hHeads hNorm hComparison declarations _ _ _ _ stuckL stuckR shortcut). }
 intro contexts.
 assert (common : ∥ typing Σ Γ (template_recursive_source is_cofix es idx') B ∥).
 { destruct contexts as [contexts]. apply sq. exact (EC.ctx_moves_typing wfΣ contexts right). }
 destruct common as [common].
 destruct (Nat.eqb idx idx') eqn:indices.
 - apply Nat.eqb_eq in indices. subst idx'.
   assert (dataL : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
     All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|exact (fix_block_data (sq wfΣ) (sq left))]. }
   assert (dataR : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) es *
     All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Δ) es ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|exact (fix_block_data (sq wfΣ) (sq right))]. }
   assert (dataCommon : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
     All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq common))|exact (fix_block_data (sq wfΣ) (sq common))]. }
   assert (localL : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
   { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
   assert (localR : ∥ wf_local Σ (Γ ,,, fix_context es) ∥).
   { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq common))|exact (fix_block_context_wf (sq wfΣ) (sq common))]. }
   destruct dataL as [[typesL bodiesL]], dataR as [[typesR bodiesR]], dataCommon as [[commonTypes commonBodies]],
     localL as [localL], localR as [localR].
   destruct (template_split_recursive_block_agreement wfΣ hInj hHeads hNorm hComparison declarations
     Γ Δ ds es nfL nfR blockL blockR typesL typesR commonTypes commonBodies localL localR contexts
     evidence bounded earlier_types earlier_values) as [answer [computed correct]].
   exists answer. split.
   + destruct is_cofix; apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tCoFix ds idx)) (trans (tCoFix es idx))) (Some answer)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw Nat.eqb_refl. exact computed.
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tFix ds idx)) (trans (tFix es idx))) (Some answer)).
     all: unfold TemplateSplit.neutral_step; rw shortcut; cbn [trans]; rw Nat.eqb_refl; exact computed.
   + split.
     * intro accepted. exact (template_split_recursive_block_conversion Γ ds es idx is_cofix (proj1 correct accepted)).
     * intros rejected [agreement]. destruct is_cofix; cbn [template_recursive_source] in agreement;
         depelim agreement; pose proof (proj2 correct (sq c)); congruence.
 - exists false. split.
   + destruct is_cofix; apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tCoFix ds idx)) (trans (tCoFix es idx'))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw indices. constructor.
     * change (orec_returns body (TemplateSplit.neutral_step declarations (template_universes Σ)
         (trans_local Γ) (trans_local Δ) (trans (tFix ds idx)) (trans (tFix es idx'))) (Some false)).
     all: unfold TemplateSplit.neutral_step; rw shortcut; cbn [trans]; rw indices; constructor.
   + split; [discriminate|]. intros no [agreement]. destruct is_cofix;
       cbn [template_recursive_source] in agreement; depelim agreement;
       rw Nat.eqb_refl in indices; discriminate.
Qed.
End RecursiveHeads.
End TemplateConversionTwoContextsRecursiveAgreement.

(** * [TemplateConversionTwoContextsRecursiveSpines] *)
From MetaRocq.PCUIC Require PCUICAstUtils.
From MetaRocq.SafeChecker Require TemplateConversionComparisonRanks.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module TemplateConversionTwoContextsRecursiveSpines.
Arguments existT {A P}.
(** Applied recursive heads retain the selected declaration and the exact
    incoming type of their original spine certificate. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionSimulations.TemplateConversionSpine TemplateConversionAgreements.TemplateConversionPositive TemplateSyntaxEquality TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICSafeConversionView PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsReader TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsSpineAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsRecursiveAgreement TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionComparison PCUICConversionCongruence TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Selectors.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_split_fix_spine_requests j (cert : C.certified_derivation Σ j) : Prop :=
 match j with
 | C.nj_neutral Γ t _ _ _ =>
   match decompose_app t with
   | (tFix ds idx,args) => exists decl n T (walk : C.deep_spine Σ Γ (tFix ds idx) decl.(dtype) args n T),
       nth_error ds idx = Some decl /\ ∥ Σ ⨾ Γ ⊢ tFix ds idx : decl.(dtype) ∥ /\ csize walk < csize cert
   | _ => True end
 | _ => True end.

Lemma template_split_retained_fix_spine j (cert : C.certified_derivation Σ j) :
 template_split_fix_spine_requests j cert.
Proof.
 induction cert; cbn [template_split_fix_spine_requests] in *; try exact I.
 - destruct (decompose_app (tApp na sA sB A B f a)) as [h args] eqn:shape.
   destruct h; try exact I. exfalso.
   pose proof (f_equal fst shape) as heads.
   change (head (mkApp (mk_app_annot na sA sB A B a) f) = tFix mfix idx) in heads.
   rw head_tapp in heads. unfold PCUICNormalSyntax.isFixApp in e. rw heads in e. discriminate.
 - rw (decompose_app_mkApps (tFix mfix idx) args eq_refl).
   exists decl, nargs, A, cert3. split; [assumption|]. split.
   + apply sq. eapply type_Fix; try eassumption;
       try (apply All_def_type_c_of; eassumption); try (apply All_def_body_c_of; eassumption).
     exact (typing_wf_local t).
   + change (csize cert3 < S (csize cert1 + csize cert2 + csize cert3)). lia.
 - unfold template_split_fix_spine_requests in *.
   destruct (decompose_app t) as [h spine] eqn:shape. destruct h; try exact I.
   destruct IHcert as [decl [normal_args [result_type [walk [selected [typed smaller]]]]]].
   exists decl, normal_args, result_type, walk. split; [exact selected|]. split; [exact typed|].
   change (csize walk < S (csize cert)). lia.
 - unfold template_split_fix_spine_requests in *.
   destruct (decompose_app t) as [h spine] eqn:shape. destruct h; try exact I.
   destruct IHcert1 as [decl [normal_args [result_type [walk [selected [typed smaller]]]]]].
   exists decl, normal_args, result_type, walk. split; [exact selected|]. split; [exact typed|].
   change (csize walk < S (csize cert1 + csize cert2)). lia.
Qed.
End Selectors.

Section FixSpines.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_fix_application_agreement Γ Δ ds es idx idx' args bs
 (nonempty : args <> []) (nonempty' : bs <> []) evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ
   (mkApps (tFix ds idx) args) (mkApps (tFix es idx') bs)) evidence)
 (earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
   forall s, Σ ⨾ Ξ ⊢ T : tSort s ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (mkApps (tFix ds idx) args) (mkApps (tFix es idx') bs).
Proof.
 intro contexts.
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 pose proof (blocksL := retained_neutral_fix_requests _ left).
 pose proof (blocksR := retained_neutral_fix_requests _ right).
 unfold neutral_fix_requests in blocksL, blocksR.
 rw (decompose_app_mkApps (tFix ds idx) args eq_refl) in blocksL.
 rw (decompose_app_mkApps (tFix es idx') bs eq_refl) in blocksR.
 destruct blocksL as [[nfL [blockL smallerL]] _].
 destruct blocksR as [[nfR [blockR smallerR]] _].
 pose proof (spineL := template_split_retained_fix_spine _ left).
 pose proof (spineR := template_split_retained_fix_spine _ right).
 unfold template_split_fix_spine_requests in spineL, spineR.
 rw (decompose_app_mkApps (tFix ds idx) args eq_refl) in spineL.
 rw (decompose_app_mkApps (tFix es idx') bs eq_refl) in spineR.
 destruct spineL as [decl [nargs [T [walkL [selectedL [[typedL] lowerL]]]]]].
 destruct spineR as [decl' [nbs [U [walkR [selectedR [[typedR] lowerR]]]]]].
 assert (block_bound : csize blockL + csize blockR <= comparison_forest_size evidence.1).
 { rw forest. change (csize blockL + csize blockR <= csize left + (csize right + 0)).
   change (csize blockL < csize left) in smallerL.
   change (csize blockR < csize right) in smallerR. lia. }
 assert (spine_bound : csize walkL + csize walkR <= comparison_forest_size evidence.1).
 { rw forest. change (csize walkL + csize walkR <= csize left + (csize right + 0)). lia. }
 pose proof (heads := template_split_recursive_head_agreement wfΣ hInj hHeads hNorm hComparison declarations
   Γ Δ false ds es idx idx' decl.(dtype) decl'.(dtype) nfL nfR
   typedL typedR blockL blockR evidence block_bound earlier_types earlier_values).
 apply (template_split_spine_application_agreement wfΣ hInj hNorm declarations Γ Δ contexts evidence
   earlier_heads earlier_values (tFix ds idx) decl.(dtype) args nargs T walkL
   (tFix es idx') decl'.(dtype) bs nbs U walkR spine_bound
   eq_refl eq_refl eq_refl eq_refl nonempty nonempty').
 - rw (template_trans_application_spine (tFix ds idx) args eq_refl eq_refl nonempty). reflexivity.
 - rw (template_trans_application_spine (tFix es idx') bs eq_refl eq_refl nonempty'). reflexivity.
 - exact heads.
 - apply (template_split_immediate_inference declarations (template_universes Σ)
     (trans_local Γ) (trans (tFix ds idx)) _ I eq_refl).
   exact (template_immediate_trans_fix declarations Γ ds idx decl selectedL).
 - apply (template_split_immediate_inference declarations (template_universes Σ)
     (trans_local Δ) (trans (tFix es idx')) _ I eq_refl).
   exact (template_immediate_trans_fix declarations Δ es idx' decl' selectedR).
 - exact contexts.
Qed.
End FixSpines.

Definition template_split_applied_fixpoints (t u : term) : bool :=
 match decompose_app t, decompose_app u with
 | (tFix _ _,_ :: _), (tFix _ _,_ :: _) => true
 | _,_ => false end.

Theorem template_split_retained_fix_spines_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 `{backend : template_split_backend declarations (template_universes Σ)} Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (heads : template_split_applied_fixpoints t u = true)
 (earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
   forall s, Σ ⨾ Ξ ⊢ T : tSort s ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 unfold template_split_applied_fixpoints in heads.
 destruct (decompose_app t) as [h args] eqn:left_shape.
 destruct (decompose_app u) as [k bs] eqn:right_shape.
 destruct h; try discriminate heads; destruct k; try discriminate heads.
 all: destruct args as [|a args]; try discriminate heads; destruct bs as [|b bs]; try discriminate heads.
 pose proof (decompose_app_inv left_shape) as left_source.
 pose proof (decompose_app_inv right_shape) as right_source.
 rw left_source right_source in represented |- *.
 exact (template_split_fix_application_agreement wfΣ hInj hHeads hNorm hComparison declarations
   Γ Δ _ _ _ _ (a :: args) (b :: bs) ltac:(discriminate) ltac:(discriminate) evidence represented
   earlier_heads earlier_types earlier_values).
Qed.
End TemplateConversionTwoContextsRecursiveSpines.

(** * [TemplateConversionTwoContextsCofixSpines] *)
Module TemplateConversionTwoContextsCofixSpines.
Arguments existT {A P}.
(** Cofixpoint application spines retain their declared incoming type and
    descend through the same order as block comparisons. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICGlobalEnv.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionSimulations.TemplateConversionSpine TemplateConversionAgreements.TemplateConversionPositive TemplateSyntaxEquality TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsReader TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsSpineAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsRecursiveAgreement TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionComparison PCUICConversionCongruence TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionTwoContextsRecursiveSpines TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionPartialProofs.TemplateConversionPartialSimulation TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Selectors.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_split_cofix_spine_requests Γ ds idx args (certificate : comparison_certificate (Σ := Σ)) : Prop :=
 exists decl n T (walk : C.deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args n T),
   nth_error ds idx = Some decl /\ ∥ Σ ⨾ Γ ⊢ tCoFix ds idx : decl.(dtype) ∥ /\
   csize walk < comparison_certificate_size certificate.

Definition template_split_cofix_value_spine j (cert : C.certified_derivation Σ j) : Prop :=
 match j with
 | C.nj_normal_whnf Γ t _ A _ _ =>
   (match A with tUp _ _ _ | tProd _ _ _ _ _ => False | _ => True end) ->
   (forall i u params md id, A = tInd i u params -> declared_inductive Σ i md id -> eta_record id = false) ->
   match decompose_app t with
   | (tCoFix ds idx,args) => template_split_cofix_spine_requests Γ ds idx args (pack_comparison_certificate cert)
   | _ => True end
 | _ => True end.

Lemma template_split_retained_cofix_spine j (cert : C.certified_derivation Σ j) :
 template_split_cofix_value_spine j cert.
Proof.
 induction cert; cbn [template_split_cofix_value_spine] in *; try exact I.
 all: try solve [intros nonfunction nonrecord; exact I].
 - intros impossible nonrecord. contradiction.
 - intros nonfunction nonrecord. exfalso.
   specialize (nonrecord ind u params mdecl idecl eq_refl (declared_constructor_inductive' d)). congruence.
 - intros nonfunction nonrecord. rw (decompose_app_mkApps (tCoFix mfix idx) args eq_refl).
   exists decl, nargs, T, cert3. split; [assumption|]. split.
   + apply sq. eapply type_CoFix; try eassumption;
       try (apply All_def_type_c_of; eassumption); try (apply All_def_body_c_of; eassumption).
     exact (typing_wf_local t).
   + change (csize cert3 < S (csize cert1 + csize cert2 + csize cert3 + csize cert4)). lia.
 - intros nonfunction nonrecord.
   pose proof (PCUICNormalComplete.normal_derivation_neutral_whne wfΣ cert2) as neutral.
   pose proof (cofix_head_not_neutral _ _ neutral) as forbidden.
   destruct (decompose_app t) as [h args]; destruct h; try exact I. contradiction.
 - intros impossible nonrecord. contradiction.
Qed.

Lemma template_split_cofix_spine_weaken Γ ds idx args child parent
 (bound : comparison_certificate_size child <= comparison_certificate_size parent) :
 template_split_cofix_spine_requests Γ ds idx args child ->
 template_split_cofix_spine_requests Γ ds idx args parent.
Proof.
 intros [decl [n [T [walk [selected [typed smaller]]]]]].
 exists decl, n, T, walk. split; [exact selected|]. split; [exact typed|]. lia.
Qed.
End Selectors.

Section Retained.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_split_retained_cofix_source_spine (parent : view_problem (Σ := Σ)) ds idx args
 (shape : parent.(problem_left) = mkApps (tCoFix ds idx) args)
 (value : parent.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(problem_context) parent.(problem_type) ∥)
 certificate (represented : view_problem_represents parent certificate) :
 template_split_cofix_spine_requests parent.(problem_context) ds idx args certificate.
Proof.
 destruct (positive_type_head (sq wfΣ) positive) as [type_value [nonfunction nonrecord]].
 assert (head : ∥ C.whnf Σ parent.(problem_context) (mkApps (tCoFix ds idx) args) ∥).
 { apply sq. apply C.dn_whnf_cofix_app. }
 assert (trace : ∥ C.whred Σ parent.(problem_context) parent.(problem_left) (mkApps (tCoFix ds idx) args) ∥).
 { rw shape. apply sq. constructor. }
 destruct parent as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [same [n [normal ->]]]]].
 - destruct (retained_value_head (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     Γ t (mkApps (tCoFix ds idx) args) A ns n nA normal (eq_trans relevance nonproof)
     type_value trace head) as [endpoint below].
   pose proof (template_split_retained_cofix_spine wfΣ _ endpoint nonfunction nonrecord) as requests.
   unfold template_split_cofix_value_spine in requests.
   rw (decompose_app_mkApps (tCoFix ds idx) args eq_refl) in requests.
   eapply template_split_cofix_spine_weaken; [|exact requests].
   apply Nat.lt_le_incl. exact below.
 - cbn in same. subst A.
   destruct (retained_type_head (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     Γ t (mkApps (tCoFix ds idx) args) S n normal trace head) as [endpoint below].
   pose proof (type_whnf_not_cofix _ _ _ _ endpoint) as impossible.
   rw (decompose_app_mkApps (tCoFix ds idx) args eq_refl) in impossible. contradiction.
Qed.
End Retained.

Section CofixSpines.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_cofix_application_agreement (parent : origin_view_problem (Σ := Σ)) ds es idx idx' args bs
 (nonempty : args <> []) (nonempty' : bs <> [])
 (shape : parent.(origin_request).(problem_left) = mkApps (tCoFix ds idx) args)
 (right_shape : parent.(origin_request).(problem_right) = mkApps (tCoFix es idx') bs)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as [left]. rw shape in left.
 pose proof parent.(origin_request).(problem_right_typed) as [common]. rw right_shape in common.
 pose proof parent.(request_origin).(origin_right_typed) as [own]. rw right_shape in own.
 pose proof (contexts := parent.(request_origin).(origin_contexts)).
 destruct (positive_type_head (sq wfΣ) positive) as [headL [nonfunctionL nonrecordL]].
 destruct (positive_type_head (sq wfΣ) own_positive) as [headR [nonfunctionR nonrecordR]].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [representedL representedR]]]] syntax].
 assert (left_bound : comparison_certificate_size certL <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certL <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 assert (right_bound : comparison_certificate_size certR <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) certL evidence value nonproof representedL left_bound headL earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) certR evidence value own_nonproof representedR right_bound headR earlier_heads).
 destruct (template_split_retained_cofix_source_spine wfΣ hInj hHeads hNorm hComparison
   parent.(origin_request) ds idx args shape value nonproof positive certL representedL)
   as [decl [nargs [T [walkL [selectedL [[typedL] lowerL]]]]]].
 destruct (template_split_retained_cofix_source_spine wfΣ hInj hHeads hNorm hComparison
   (origin_problem parent.(request_origin)) es idx' bs right_shape value own_nonproof own_positive certR representedR)
   as [decl' [nbs [U [walkR [selectedR [[typedR] lowerR]]]]]].
 assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) (mkApps (tCoFix ds idx) args) ∥).
 { rw shape. apply sq. constructor. }
 assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) (mkApps (tCoFix es idx') bs) ∥).
 { rw right_shape. apply sq. constructor. }
 destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(origin_request) (mkApps (tCoFix ds idx) args) ds idx args
   (decompose_app_mkApps (tCoFix ds idx) args eq_refl) value nonproof traceL
   headL nonfunctionL nonrecordL certL representedL)) as [nfL [blockL smallerL]].
 destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   (origin_problem parent.(request_origin)) (mkApps (tCoFix es idx') bs) es idx' bs
   (decompose_app_mkApps (tCoFix es idx') bs eq_refl) value own_nonproof traceR
   headR nonfunctionR nonrecordR certR representedR)) as [nfR [blockR smallerR]].
 assert (block_bound : csize blockL + csize blockR <= comparison_forest_size evidence.1).
 { rw forest. change (csize blockL + csize blockR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   change (csize blockL < comparison_certificate_size certL) in smallerL.
   change (csize blockR < comparison_certificate_size certR) in smallerR. lia. }
 assert (spine_bound : csize walkL + csize walkR <= comparison_forest_size evidence.1).
 { rw forest. change (csize walkL + csize walkR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 pose proof (heads := template_split_recursive_head_agreement wfΣ hInj hHeads hNorm hComparison declarations
   _ _ true ds es idx idx' decl.(dtype) decl'.(dtype) nfL nfR
   typedL typedR blockL blockR evidence block_bound earlier_types earlier_values).
 assert (neutral : template_split_neutral_agreement (Σ := Σ) declarations
   parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
   (mkApps (tCoFix ds idx) args) (mkApps (tCoFix es idx') bs)).
 { apply (template_split_spine_application_agreement wfΣ hInj hNorm declarations _ _ contexts evidence
     (fun Ξ V query smaller v typed => earlier_heads Ξ V query smaller (tSort v) typed ltac:(sort_relevant typed))
     earlier_values (tCoFix ds idx) decl.(dtype) args nargs T walkL
     (tCoFix es idx') decl'.(dtype) bs nbs U walkR spine_bound
     eq_refl eq_refl eq_refl eq_refl nonempty nonempty').
   - rw (template_trans_application_spine (tCoFix ds idx) args eq_refl eq_refl nonempty). reflexivity.
   - rw (template_trans_application_spine (tCoFix es idx') bs eq_refl eq_refl nonempty'). reflexivity.
   - exact heads.
   - apply (template_split_immediate_inference declarations (template_universes Σ)
       (trans_local parent.(origin_request).(problem_context)) (trans (tCoFix ds idx)) _ I eq_refl).
     exact (template_immediate_trans_cofix declarations _ ds idx decl selectedL).
   - apply (template_split_immediate_inference declarations (template_universes Σ)
       (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix es idx')) _ I eq_refl).
     exact (template_immediate_trans_cofix declarations _ es idx' decl' selectedR). }
 destruct (neutral contexts) as [answer [computed [accepts rejects]]].
 exists answer. split.
 - rw shape right_shape.
   destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonprod nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonprod own_nonrecord].
   eapply template_split_neutral_value_step.
   + now rw nonproof.
   + exact nonprod.
   + exact own_nonprod.
   + exact nonrecord.
   + exact own_nonrecord.
   + rw (template_trans_application_spine (tCoFix ds idx) args eq_refl eq_refl nonempty). exact I.
   + rw (template_trans_application_spine (tCoFix es idx') bs eq_refl eq_refl nonempty'). exact I.
   + exact type_left.
   + exact type_right.
   + exact (template_partial_simulate_cofix declarations (template_universes Σ)
       (model := template_split_local_model declarations (template_universes Σ)) _ ds idx args).
   + exact (template_partial_simulate_cofix declarations (template_universes Σ)
       (model := template_split_local_model declarations (template_universes Σ)) _ es idx' bs).
   + exact computed.
 - split.
   + intro yes. rw shape right_shape. exact (accepts yes _ _ left common).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     rw shape right_shape in converted. destruct converted as [converted], positive as [positive]. apply sq.
     exact (comparison_neutral_injectivity hComparison _ _ _ _ positive
       (doh_cofix Σ _ ds idx args) (doh_cofix Σ _ es idx' bs) converted).
Qed.
End CofixSpines.

Record template_split_cofix_spines_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_cofix_spines_left_block : mfixpoint;
 split_cofix_spines_right_block : mfixpoint;
 split_cofix_spines_left_index : nat;
 split_cofix_spines_right_index : nat;
 split_cofix_spines_left_arguments : list app_annot;
 split_cofix_spines_right_arguments : list app_annot;
 split_cofix_spines_left_nonempty : split_cofix_spines_left_arguments <> [];
 split_cofix_spines_right_nonempty : split_cofix_spines_right_arguments <> [];
 split_cofix_spines_left_shape : parent.(origin_request).(problem_left) =
   mkApps (tCoFix split_cofix_spines_left_block split_cofix_spines_left_index) split_cofix_spines_left_arguments;
 split_cofix_spines_right_shape : parent.(origin_request).(problem_right) =
   mkApps (tCoFix split_cofix_spines_right_block split_cofix_spines_right_index) split_cofix_spines_right_arguments;
 split_cofix_spines_positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥;
 split_cofix_spines_own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥
}.

Definition template_split_cofix_spines_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_cofix_spines_frame parent).
Proof.
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison))).
 destruct (decompose_app parent.(origin_request).(problem_left)) as [h args] eqn:left_shape.
 destruct (decompose_app parent.(origin_request).(problem_right)) as [k bs] eqn:right_shape.
 refine (match h as h0 return decompose_app parent.(origin_request).(problem_left) = (h0,args) -> _ with
 | tCoFix ds idx => fun shape => _ | _ => fun _ => None end left_shape).
 refine (match k as k0 return decompose_app parent.(origin_request).(problem_right) = (k0,bs) -> _ with
 | tCoFix es idx' => fun right_shape' => _ | _ => fun _ => None end right_shape).
 destruct args as [|a args]; [exact None|]. destruct bs as [|b bs]; [exact None|].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 refine (Some {| split_cofix_spines_left_shape := decompose_app_inv shape;
   split_cofix_spines_right_shape := decompose_app_inv right_shape';
   split_cofix_spines_positive := positive; split_cofix_spines_own_positive := own_positive |}); discriminate.
Defined.

Theorem template_split_cofix_spines_frame_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}
 (translated : template_environment_view Σ declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_cofix_spines_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct frame as [ds es idx idx' args bs nonempty nonempty' shape right_shape positive own_positive].
 exact (template_split_cofix_application_agreement wfΣ hInj hHeads hNorm hComparison translated
   parent ds es idx idx' args bs nonempty nonempty' shape right_shape positive own_positive
   value nonproof shortcut evidence represented earlier_heads earlier_types earlier_values).
Qed.
End TemplateConversionTwoContextsCofixSpines.

(** * [TemplateConversionTwoContextsOpaqueValues] *)
From MetaRocq.Template Require AstUtils.
Module TemplateConversionTwoContextsOpaqueValues.
Arguments existT {A P}.
(** Opaque values include cofixpoints. Head mismatch proofs lift to value
    comparisons using only the retained weak-head queries. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch TemplateConversionFoundations.TemplateConversionTranslation PartialFixpoint.
Import Util Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_opaque_shape {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t
 (opaque : ∥ declarative_opaque_head Σ Γ t ∥) :
 ∥ C.whnf Σ Γ t ∥ /\
 (match trans t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end).
Proof.
 destruct opaque as [opaque]. destruct opaque as [t neutral|ds idx args|p].
 - split; [exact (sq (C.dn_whnf_ne Σ Γ t neutral))|].
   exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ neutral)).
 - split; [apply sq; apply C.dn_whnf_cofix_app|].
   rw trans_mkApps. cbn [trans]. destruct args; exact I.
 - split; [exact (sq (C.dn_whnf_prim Σ Γ p))|].
   destruct p as [? []]; exact I.
Qed.

Section OpaqueValues.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Let body := @template_split_body declarations (template_universes Σ) backend.

Theorem template_split_positive_opaque_value_agreement (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥)
 (opaque : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) ∥)
 (own_opaque : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) ∥)
 (neutral : template_split_neutral_agreement (Σ := Σ) declarations
   parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_right))
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct (neutral parent.(request_origin).(origin_contexts)) as [answer [computed [accepts rejects]]].
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (left_bound : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (left_type_head := proj1 (positive_type_head (sq wfΣ) positive)).
 pose proof (right_type_head := proj1 (positive_type_head (sq wfΣ) own_positive)).
 destruct (template_split_opaque_shape _ _ opaque) as [left_normal left_shape].
 destruct (template_split_opaque_shape _ _ own_opaque) as [right_normal right_shape].
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_type_head earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_type_head earlier_heads).
 pose proof (term_left := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_normal earlier_heads).
 pose proof (term_right := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_normal earlier_heads).
 exists answer. split.
 - destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonproduct nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonproduct own_nonrecord].
   eapply template_split_neutral_value_step; try eassumption. now rw nonproof.
 - split.
   + intro yes. destruct parent.(origin_request).(problem_left_typed) as [typed_left].
     destruct parent.(origin_request).(problem_right_typed) as [typed_right].
     exact (accepts yes _ _ typed_left typed_right).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     pose proof (common := origin_opaque_common (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
       parent nonproof own_positive own_opaque).
     destruct positive as [positive], opaque as [opaque], common as [common], converted as [converted].
     exact (sq (comparison_neutral_injectivity hComparison _ _ _ _ positive opaque common converted)).
Qed.
End OpaqueValues.

Record template_split_opaque_mismatch_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_opaque_positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥;
 split_opaque_own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥;
 split_opaque_head : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) ∥;
 split_opaque_own_head : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) ∥;
 split_opaque_mismatch :
   template_split_neutral_metadata_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) ||
   template_split_applied_head_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true
}.

Definition template_split_opaque_mismatch_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_opaque_mismatch_frame parent).
Proof.
 destruct (template_split_neutral_metadata_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) ||
   template_split_applied_head_mismatch parent.(origin_request).(problem_left) parent.(origin_request).(problem_right))
   eqn:mismatch; [|exact None].
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison))).
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   _ parent.(origin_request).(problem_left_typed)) as [opaque|]; [|exact None].
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   _ parent.(request_origin).(origin_right_typed)) as [own_opaque|]; [|exact None].
 exact (Some {| split_opaque_positive := positive; split_opaque_own_positive := own_positive;
   split_opaque_head := opaque; split_opaque_own_head := own_opaque; split_opaque_mismatch := mismatch |}).
Defined.

Theorem template_split_opaque_mismatch_frame_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}
 (translated : template_environment_view Σ declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_opaque_mismatch_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct frame as [positive own_positive opaque own_opaque mismatch].
 apply (template_split_positive_opaque_value_agreement wfΣ hInj hHeads hNorm hComparison translated
   parent evidence represented value nonproof positive own_positive opaque own_opaque); [|exact earlier_heads].
 apply Bool.orb_true_iff in mismatch as [metadata|applications].
 - exact (template_split_neutral_metadata_rejection declarations _ _ _ _ shortcut metadata).
 - exact (template_split_applied_head_rejection wfΣ declarations _ _ _ _ shortcut applications).
Qed.
End TemplateConversionTwoContextsOpaqueValues.

(** * [TemplateConversionTwoContextsConstructorMismatch] *)
Module TemplateConversionTwoContextsConstructorMismatch.
Arguments existT {A P}.
(** A constructor and an opaque value reject before reading arguments. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionSimulations.TemplateConversionSpine TemplateSyntaxEquality TemplateConversionComparisonRanks.TemplateConversionNeutralProgress PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionSplitNeutrals.TemplateConversionTwoContextsApplications TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypes TemplateConversionSplitNeutrals.TemplateConversionTwoContextsSpineAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsOpaqueValues PartialFixpoint.
Import Util Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RawMismatch.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_constructor_opaque_spine_graph Γ Δ reverse i k inst args h bs
 (opaque : template_split_opaque_spine_head h = true)
 (shortcut : template_partial_shortcut
   (if reverse then trans (mkApps h bs) else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans (mkApps h bs)) = false) :
 graph body (split_neutral Γ Δ
   (if reverse then trans (mkApps h bs) else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans (mkApps h bs))) (Some false).
Proof.
 destruct reverse; rw trans_mkApps in shortcut |- *;
 destruct h; try discriminate opaque; destruct args as [|a args]; destruct bs as [|b bs];
 cbn [trans map Ast.mkApps] in shortcut |- *.
 all: try solve [lazymatch goal with |- graph _ (split_neutral ?G ?D ?x ?y) _ =>
   apply (orec_returns_graph body (split_neutral G D x y)); try template_split_unfold backend;
   change (orec_returns body (TemplateSplit.neutral_step declarations universes G D x y) (Some false));
   unfold TemplateSplit.neutral_step; rw shortcut; constructor end].
 all: eapply template_split_application_heads_false; [exact shortcut|].
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend;
   cbn [TemplateSplit.step TemplateSplit.neutral_step template_partial_shortcut eqb_template_term TemplateSyntaxEquality.template_physical_shortcut template_surface_step]; constructor.
Qed.

Theorem template_split_constructor_opaque_graph {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 Γ Δ reverse Ξ i k inst args t (opaque : ∥ declarative_opaque_head Σ Ξ t ∥)
 (shortcut : template_partial_shortcut
   (if reverse then trans t else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans t) = false) :
 graph body (split_neutral Γ Δ
   (if reverse then trans t else trans (tConstruct i k inst args))
   (if reverse then trans (tConstruct i k inst args) else trans t)) (Some false).
Proof.
 destruct opaque as [opaque]. destruct opaque as [t neutral|ds idx bs|p].
 3: { destruct p as [tag m]; destruct m as [i'|f'|s'|a']; destruct args as [|a args]; destruct reverse;
      cbn [trans trans_prim map Ast.mkApps] in shortcut |- *;
      lazymatch goal with |- graph _ (split_neutral ?G ?D ?x ?y) _ =>
        apply (orec_returns_graph body (split_neutral G D x y)); try template_split_unfold backend;
        change (orec_returns body (TemplateSplit.neutral_step declarations universes G D x y) (Some false));
        unfold TemplateSplit.neutral_step; rw shortcut; constructor end. }
 - pose proof (template_certified_source_neutral_head _ _ neutral) as source.
   unfold template_source_neutral_type_head, head in source.
   destruct (decompose_app t) as [h bs] eqn:spine. cbn [fst] in source.
   rw (decompose_app_inv spine) in shortcut |- *.
   apply template_split_constructor_opaque_spine_graph; [destruct h; reflexivity || contradiction source|exact shortcut].
 - apply template_split_constructor_opaque_spine_graph; [reflexivity|exact shortcut].
Qed.
End RawMismatch.

Lemma template_split_opaque_source_tag {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t
 (opaque : ∥ declarative_opaque_head Σ Γ t ∥) : source_head_tag t = 5 \/ source_head_tag t = 6 \/ source_head_tag t = 7.
Proof.
 destruct opaque as [opaque]. destruct opaque as [t neutral|ds idx args|p].
 3: { right; right. reflexivity. }
 - right; left. exact (neutral_source_head_tag _ _ neutral).
 - left. apply cofix_source_head_tag.
Qed.

Section Rejection.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_exposed_positive_rejection (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (headL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (headR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (shapeL : match trans parent.(origin_request).(problem_left) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (shapeR : match trans parent.(origin_request).(problem_right) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (computed : graph body (split_neutral (trans_local parent.(origin_request).(problem_context))
   (trans_local parent.(request_origin).(origin_context)) (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) (Some false))
 (rejected : ∥ Σ ⨾ parent.(origin_request).(problem_context) ⊢
   parent.(origin_request).(problem_left) ≡ parent.(origin_request).(problem_right) : parent.(origin_request).(problem_type) ∥ -> False)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (left_bound : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <= comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <= comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (left_type_head := proj1 (positive_type_head (sq wfΣ) positive)).
 pose proof (right_type_head := proj1 (positive_type_head (sq wfΣ) own_positive)).
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_type_head earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_type_head earlier_heads).
 pose proof (term_left := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound headL earlier_heads).
 pose proof (term_right := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound headR earlier_heads).
 exists false. split.
 - destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonproduct nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonproduct own_nonrecord].
   eapply template_split_neutral_value_step; try eassumption. now rw nonproof.
 - split; [discriminate|]. intro converted. contradiction (rejected converted).
Qed.
End Rejection.

Inductive template_split_constructor_mismatch_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type :=
| split_constructor_left_mismatch i k inst args :
    parent.(origin_request).(problem_left) = tConstruct i k inst args ->
    ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ ->
    ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥ ->
    ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥ ->
    template_split_constructor_mismatch_frame parent
| split_constructor_right_mismatch i k inst args :
    parent.(origin_request).(problem_right) = tConstruct i k inst args ->
    ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ ->
    ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥ ->
    ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ ->
    template_split_constructor_mismatch_frame parent.

Definition template_split_constructor_mismatch_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_constructor_mismatch_frame parent).
Proof.
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison))).
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 assert (right_view : option (template_split_constructor_mismatch_frame parent)).
 { refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
   | tConstruct i k inst args => fun shape => _ | _ => fun _ => None end eq_refl).
   destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
     _ parent.(origin_request).(problem_left_typed)) as [opaque|]; [|exact None].
   exact (Some (split_constructor_right_mismatch parent i k inst args shape positive own_positive opaque)). }
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tConstruct i k inst args => fun shape => _ | _ => fun _ => right_view end eq_refl).
 destruct (guarded_opaque_head_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   _ parent.(request_origin).(origin_right_typed)) as [opaque|]; [|exact None].
 exact (Some (split_constructor_left_mismatch parent i k inst args shape positive own_positive opaque)).
Defined.

Theorem template_split_constructor_mismatch_frame_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}
 (translated : template_environment_view Σ declarations)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_constructor_mismatch_frame parent)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct frame as [i k inst args shape positive own_positive opaque|i k inst args shape positive own_positive opaque].
 - destruct (template_split_opaque_shape _ _ opaque) as [headR shapeR].
   assert (headL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥).
   { rw shape. apply sq. apply C.dn_whnf_construct. }
   assert (shapeL : match trans parent.(origin_request).(problem_left) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end).
   { rw shape. cbn [trans]. destruct args; exact I. }
   assert (computed : graph (@template_split_body declarations (template_universes Σ) backend)
     (split_neutral (trans_local parent.(origin_request).(problem_context)) (trans_local parent.(request_origin).(origin_context))
       (trans parent.(origin_request).(problem_left)) (trans parent.(origin_request).(problem_right))) (Some false)).
   { rw shape in shortcut |- *. exact (template_split_constructor_opaque_graph declarations (template_universes Σ)
       _ _ false parent.(request_origin).(origin_context) i k inst args _ opaque shortcut). }
   eapply (template_split_exposed_positive_rejection wfΣ hInj hNorm translated parent evidence represented value nonproof
     positive own_positive headL headR shapeL shapeR computed); [|exact earlier_heads].
   intro converted.
   pose proof (commonR := origin_whnf_common (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent nonproof own_positive headR).
   assert (distinct : PCUICSafeConversionView.var_pair (Σ := Σ) (PCUICChainCollapse.lift_core parent.(origin_request).(problem_left)) (PCUICChainCollapse.lift_core parent.(origin_request).(problem_right)) -> False).
   { rw shape. intros (?&?&?&?&?&?&?&?&eL&?). discriminate eL. }
   pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ _ _ _ _ parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed)
     parent.(origin_request).(problem_type_sorted) nonproof positive headL commonR distinct converted).
   rw shape in tags. change (4 = source_head_tag parent.(origin_request).(problem_right)) in tags.
   destruct (template_split_opaque_source_tag _ _ opaque) as [other|[other|other]]; rw other in tags; discriminate.
 - destruct (template_split_opaque_shape _ _ opaque) as [headL shapeL].
   assert (headR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥).
   { rw shape. apply sq. apply C.dn_whnf_construct. }
   assert (shapeR : match trans parent.(origin_request).(problem_right) with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end).
   { rw shape. cbn [trans]. destruct args; exact I. }
   assert (computed : graph (@template_split_body declarations (template_universes Σ) backend)
     (split_neutral (trans_local parent.(origin_request).(problem_context)) (trans_local parent.(request_origin).(origin_context))
       (trans parent.(origin_request).(problem_left)) (trans parent.(origin_request).(problem_right))) (Some false)).
   { rw shape in shortcut |- *. exact (template_split_constructor_opaque_graph declarations (template_universes Σ)
       _ _ true parent.(origin_request).(problem_context) i k inst args _ opaque shortcut). }
   eapply (template_split_exposed_positive_rejection wfΣ hInj hNorm translated parent evidence represented value nonproof
     positive own_positive headL headR shapeL shapeR computed); [|exact earlier_heads].
   intro converted.
   pose proof (commonR := origin_whnf_common (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent nonproof own_positive headR).
   assert (distinct : PCUICSafeConversionView.var_pair (Σ := Σ) (PCUICChainCollapse.lift_core parent.(origin_request).(problem_left)) (PCUICChainCollapse.lift_core parent.(origin_request).(problem_right)) -> False).
   { rw shape. intros (?&?&?&?&?&?&?&?&?&eR&?). discriminate eR. }
   pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ _ _ _ _ parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed)
     parent.(origin_request).(problem_type_sorted) nonproof positive headL commonR distinct converted).
   rw shape in tags. change (source_head_tag parent.(origin_request).(problem_left) = 4) in tags.
   destruct (template_split_opaque_source_tag _ _ opaque) as [other|[other|other]]; rw other in tags; discriminate.
Qed.
End TemplateConversionTwoContextsConstructorMismatch.

(** * [TemplateConversionTwoContextsFunctionAgreement] *)
From MetaRocq.PCUIC Require PCUICClosed.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateConversionPrincipalReaders.
Module TemplateConversionTwoContextsFunctionAgreement.
Arguments existT {A P}.
(** Function eta preserves the decision when entering each operand's own
    binder context. The body comparison uses strictly smaller certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICClosed.
Import PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionPrincipalReaders.TemplateConversionOriginPrefixes TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateSyntaxEquality.
Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Functions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.

Lemma template_split_function_conversion_iff (parent : origin_view_problem (Σ := Σ))
 na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' :
 let child := origin_function_body (sq wfΣ) (sq hInj) (sq hNorm) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' in
 ∥ Σ ⨾ child.(origin_request).(problem_context) ⊢
     child.(origin_request).(problem_left) ≡ child.(origin_request).(problem_right) :
     child.(origin_request).(problem_type) ∥ <->
 ∥ Σ ⨾ parent.(origin_request).(problem_context) ⊢
     parent.(origin_request).(problem_left) ≡ parent.(origin_request).(problem_right) :
     parent.(origin_request).(problem_type) ∥.
Proof.
 intro child.
 pose proof parent.(origin_request).(problem_left_typed) as ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu.
 pose proof parent.(origin_request).(problem_type_sorted) as hs. rw shape in ht, hu, hs.
 pose proof (annotation := origin_function_annotation (sq wfΣ) (sq hInj) (sq hNorm) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA).
 split.
 - intro bodies. rw shape. apply (eta_fun_conversion (sq wfΣ) hs ht hu).
   destruct bodies as [bodies], annotation as [annotation].
   pose proof (eta_expansion_typing (Σ := Σ) (sq wfΣ) hs ht) as [bodyTyped]. apply sq.
   eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) bodyTyped)|exact bodies|].
   now apply conv_Sym.
 - intro converted. rw shape in converted.
   pose proof (eta_fun_conversion_inverse (sq wfΣ) hs ht hu converted) as [bodyConv].
   destruct annotation as [annotation].
   pose proof (eta_expansion_typing (Σ := Σ) (sq wfΣ) hs ht) as [bodyTyped]. apply sq.
   eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) bodyTyped)|exact bodyConv|exact annotation].
Qed.
End Functions.

(** Product metadata selects function eta independently of subject reduction.
    This classifier is used only in the proof. *)
Record template_split_function_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 function_left_name : aname;
 function_left_domain_sort : sort;
 function_left_codomain_sort : sort;
 function_left_domain : term;
 function_left_codomain : term;
 function_right_name : aname;
 function_right_domain_sort : sort;
 function_right_codomain_sort : sort;
 function_right_domain : term;
 function_right_codomain : term;
 function_left_shape : parent.(origin_request).(problem_type) =
   tProd function_left_name function_left_domain_sort function_left_codomain_sort
     function_left_domain function_left_codomain;
 function_right_shape : parent.(request_origin).(origin_type) =
   tProd function_right_name function_right_domain_sort function_right_codomain_sort
     function_right_domain function_right_codomain;
 function_names : eq_binder_annot function_left_name function_right_name;
 function_domains : relevance_of_sort function_left_domain_sort = relevance_of_sort function_right_domain_sort;
 function_left_domain_wf : wf_sort Σ function_left_domain_sort;
 function_right_domain_wf : wf_sort Σ function_right_domain_sort;
 function_codomains : relevance_of_sort function_left_codomain_sort = relevance_of_sort function_right_codomain_sort;
 function_right_codomain_wf : wf_sort Σ function_right_codomain_sort
}.

Definition template_split_function_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_function_frame parent).
Proof.
 refine (match parent.(origin_request).(problem_type) as A return
   parent.(origin_request).(problem_type) = A -> _ with
 | tProd na sa sb A B => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as A return
   parent.(request_origin).(origin_type) = A -> _ with
 | tProd nb sa' sb' A' B' => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_relevance_agree (Σ := Σ) na sa sb nb sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
 exact (Some {| function_left_shape := shape; function_right_shape := own_shape;
   function_names := annots; function_domains := sortsA;
   function_left_domain_wf := wsA; function_right_domain_wf := wsA';
   function_codomains := sortsB; function_right_codomain_wf := wsB' |}).
Defined.
End TemplateConversionTwoContextsFunctionAgreement.

(** * [TemplateConversionTwoContextsValueTypeReduction] *)
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
Module TemplateConversionTwoContextsValueTypeReduction.
Arguments existT {A P}.
(** Reducing an assigned type preserves the comparison of its subjects.
    Both type readers follow traces retained by the original certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICAlphaAdmissible.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeReduction PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_partial_problem_type_head {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (p : view_problem (Σ := Σ)) certificate
 (kind : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate) :
 exists query : template_head_task (Σ := Σ) p.(problem_context) p.(problem_type),
   template_head_task_size query < comparison_certificate_size certificate.
Proof.
 unfold view_problem_represents in represented. rw kind in represented.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [shape [n [normal ->]]]]].
 - destruct (template_retained_value_heads _ normal (eq_trans relevance nonproof))
     as [[query lower] _]. exists query. exact lower.
 - destruct (template_retained_type_head _ normal) as [query lower].
   pose proof (certified_derivation_size_positive _ query.(head_task_red)).
   pose proof (certified_derivation_size_positive _ query.(head_task_stop)).
   rw shape. exists {| head_task_end := tSort S; head_task_red := C.dn_red_refl Σ _ _;
     head_task_stop := C.dn_whnf_sort Σ _ S |}.
   change (2 < certified_derivation_size _ normal).
   unfold template_head_task_size in lower. lia.
Qed.

Lemma template_split_head_first_step {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ A
 (query : template_head_task (Σ := Σ) Γ A)
 (reduces : C.whnf Σ Γ A -> False) :
 exists B (step : C.whred1 Σ Γ A B) (tail : template_head_task (Σ := Σ) Γ B),
   tail.(head_task_end) = query.(head_task_end) /\
   template_head_task_size tail < template_head_task_size query.
Proof.
 destruct query as [endpoint trace stopped]. unfold C.whred in trace. depelim trace.
 - contradiction (reduces stopped).
 - exists u, trace1, {| head_task_end := endpoint; head_task_red := trace2; head_task_stop := stopped |}.
   split; [reflexivity|].
   change (certified_derivation_size _ trace2 + certified_derivation_size _ stopped <
     S (certified_derivation_size _ trace1 + certified_derivation_size _ trace2) +
       certified_derivation_size _ stopped). lia.
Qed.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_type_head_left_prefix Γ Δ A B C s r t u endpoint answer
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (original : graph body (split_local (request_whnf Γ A)) (Some endpoint))
 (residual : graph body (split_local (request_whnf Γ C)) (Some endpoint))
 (compared : graph body (split_compare Γ C s Δ B r t u) (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 apply orec_graph_returns in compared. TemplateConversionSplitNeutrals.template_backend_unfold_in backend compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ C s Δ B r t u) (Some answer)) in compared.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
 unfold TemplateSplit.compare_step in compared |- *. rw shortcut nonproof in compared |- *.
 destruct (template_native_disjoint t u) in compared |- *; [exact compared|].
 destruct (template_split_bind_inv declarations universes _ _ _ compared)
   as [[failed impossible]|[exposed [read tail]]]; [discriminate impossible|].
 pose proof (same := graph_functional body (split_local (request_whnf Γ C)) _ _
   (template_split_call_inv declarations universes (split_local (request_whnf Γ C)) _ read) residual).
 injection same as ->. eapply template_backend_bind; [apply template_backend_head; exact original|exact tail].
Qed.

Lemma template_split_type_head_right_prefix Γ Δ A B C s r t u endpoint answer
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (original : graph body (split_local (request_whnf Δ B)) (Some endpoint))
 (residual : graph body (split_local (request_whnf Δ C)) (Some endpoint))
 (compared : graph body (split_compare Γ A s Δ C r t u) (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 apply orec_graph_returns in compared. TemplateConversionSplitNeutrals.template_backend_unfold_in backend compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ C r t u) (Some answer)) in compared.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
 unfold TemplateSplit.compare_step in compared |- *. rw shortcut nonproof in compared |- *.
 destruct (template_native_disjoint t u) in compared |- *; [exact compared|].
 destruct (template_split_bind_inv declarations universes _ _ _ compared)
   as [[failed impossible]|[exposed [read tail]]]; [discriminate impossible|].
 eapply template_backend_bind; [exact read|].
 destruct (template_split_bind_inv declarations universes _ _ _ tail)
   as [[failed impossible]|[exposed' [read' worker]]]; [discriminate impossible|].
 pose proof (same := graph_functional body (split_local (request_whnf Δ C)) _ _
   (template_split_call_inv declarations universes (split_local (request_whnf Δ C)) _ read') residual).
 injection same as ->. eapply template_backend_bind; [apply template_backend_head; exact original|exact worker].
Qed.
End Execution.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Variable earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
 template_partial_evidence_lt
   (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
 forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Lemma template_split_earlier_type_reduct child
 (lower : origin_forest_lt child parent)
 (kind : child.(origin_request).(problem_kind) = CompareValue) :
 template_split_value_agreement declarations child.
Proof.
 destruct lower as [_ select]. destruct (select evidence.1 (proj1 represented)) as [forest [selected smaller]].
 exact (earlier_values child (forest,0) kind (conj selected eq_refl) (or_introl smaller)).
Qed.

Lemma template_split_type_query_graph Γ A (query : template_head_task (Σ := Σ) Γ A)
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 s (typed : Σ ⨾ Γ ⊢ A : tSort s) :
 graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans query.(head_task_end))).
Proof.
 apply (earlier_heads Γ A query) with (T := tSort s); [|exact typed|sort_relevant typed].
 left. cbn [fst]. now rw template_task_forest_size.
Qed.

Lemma template_split_reducing_left_assigned_type
 (query : template_head_task (Σ := Σ) parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type))
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 (reduces : C.whnf Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) -> False) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_head_first_step _ _ query reduces) as [A [step [tail [same smaller]]]].
 destruct parent.(origin_request).(problem_type_sorted) as [source].
 pose proof (computational := certified_head_derivation_computation wfΣ hNorm hInj hHeads
   (certified_type_computation wfΣ hNorm hInj hHeads hComparison)
   (certified_args_computation wfΣ hNorm hInj hHeads hComparison) _ step _ source).
 destruct (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads computational source)
   as [target conversion].
 pose (sorted := sq target). pose (converted := sq conversion).
 assert (left : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) A ∥).
 { destruct parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   exact (type_Conv Σ _ _ _ _ _ subject target conversion). }
 assert (right : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) A ∥).
 { destruct parent.(origin_request).(problem_right_typed) as [subject]. apply sq.
   exact (type_Conv Σ _ _ _ _ _ subject target conversion). }
 pose (child := origin_after_left_type_step parent A left right sorted).
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 pose (lower := origin_after_left_type_step_lower (sq wfΣ) (sq hInj) (sq hNorm) parent A left right sorted
   (sq step) converted value nonproof supported).
 destruct (template_split_earlier_type_reduct child lower eq_refl) as [answer [computed correct]].
 pose proof (run := template_split_type_query_graph _ _ query bound _ source).
 assert (tail_bound : template_head_task_size tail < comparison_forest_size evidence.1) by lia.
 pose proof (run_tail := template_split_type_query_graph _ _ tail tail_bound _ target).
 rw same in run_tail.
 assert (flags : Sort.is_sprop parent.(origin_request).(problem_sort) &&
   Sort.is_sprop parent.(request_origin).(origin_sort) = false) by now rw nonproof.
 exists answer. split.
 - exact (template_split_type_head_left_prefix declarations universes _ _ _ _ _ _ _ _ _ _ answer
     shortcut flags run run_tail computed).
 - rw correct. split; intros [comparison].
   + destruct parent.(origin_request).(problem_left_typed) as [subject].
     apply sq. exact (conversion_retype wfΣ comparison subject).
   + destruct left as [subject]. apply sq. exact (conversion_retype wfΣ comparison subject).
Qed.

Lemma template_split_reducing_right_assigned_type
 (query : template_head_task (Σ := Σ) parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type))
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 (reduces : C.whnf Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) -> False) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_head_first_step _ _ query reduces) as [A [step [tail [same smaller]]]].
 destruct parent.(request_origin).(origin_type_sorted) as [source].
 pose proof (computational := certified_head_derivation_computation wfΣ hNorm hInj hHeads
   (certified_type_computation wfΣ hNorm hInj hHeads hComparison)
   (certified_args_computation wfΣ hNorm hInj hHeads hComparison) _ step _ source).
 destruct (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads computational source)
   as [target conversion].
 pose (sorted := sq target). pose (converted := sq conversion).
 assert (typed : ∥ typing Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) A ∥).
 { destruct parent.(request_origin).(origin_right_typed) as [subject]. apply sq.
   exact (type_Conv Σ _ _ _ _ _ subject target conversion). }
 pose (child := origin_after_right_type_step parent A typed sorted).
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 pose (lower := origin_after_right_type_step_lower (sq wfΣ) (sq hInj) (sq hNorm) parent A typed sorted
   (sq step) converted value nonproof supported).
 destruct (template_split_earlier_type_reduct child lower value) as [answer [computed correct]].
 pose proof (run := template_split_type_query_graph _ _ query bound _ source).
 assert (tail_bound : template_head_task_size tail < comparison_forest_size evidence.1) by lia.
 pose proof (run_tail := template_split_type_query_graph _ _ tail tail_bound _ target).
 rw same in run_tail.
 assert (flags : Sort.is_sprop parent.(origin_request).(problem_sort) &&
   Sort.is_sprop parent.(request_origin).(origin_sort) = false) by now rw nonproof.
 exists answer. split.
 - exact (template_split_type_head_right_prefix declarations universes _ _ _ _ _ _ _ _ _ _ answer
     shortcut flags run run_tail computed).
 - exact correct.
Qed.

Theorem template_split_value_assigned_types_agreement
 (stopped : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ->
   C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ->
   template_split_value_agreement declarations parent) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 destruct (template_partial_problem_type_head parent.(origin_request) left value nonproof repL)
   as [queryL boundL].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_type_head (origin_problem parent.(request_origin)) right value own_nonproof repR)
   as [queryR boundR].
 assert (left_bound : template_head_task_size queryL < comparison_forest_size evidence.1).
 { rw forest. change (template_head_task_size queryL <
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : template_head_task_size queryR < comparison_forest_size evidence.1).
 { rw forest. change (template_head_task_size queryR <
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct (eq_dec parent.(origin_request).(problem_type) queryL.(head_task_end)) as [sameL|differentL].
 - destruct (eq_dec parent.(request_origin).(origin_type) queryR.(head_task_end)) as [sameR|differentR].
   + apply stopped; [rw sameL; exact queryL.(head_task_stop)|rw sameR; exact queryR.(head_task_stop)].
   + apply (template_split_reducing_right_assigned_type queryR right_bound).
     intro normal. apply differentR.
     exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) normal queryR.(head_task_red) queryR.(head_task_stop)).
 - apply (template_split_reducing_left_assigned_type queryL left_bound).
   intro normal. apply differentL.
   exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) normal queryL.(head_task_red) queryL.(head_task_stop)).
Qed.
End Agreement.
End TemplateConversionTwoContextsValueTypeReduction.

(** * [TemplateConversionTwoContextsValueReduction] *)
Module TemplateConversionTwoContextsValueReduction.
Arguments existT {A P}.
(** Subject reduction at types without eta compares weak-head endpoints.
    Recursive comparisons use the strictly smaller retained endpoint forest. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitTypes.TemplateConversionTwoContextsTelescopeArguments TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeReduction TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsValueTypeReduction TemplateConversionSplitTypes.TemplateConversionTwoContextsValueEndpoints PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Execution.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_noneta_worker_of_comparison Γ Δ A B s r t u answer
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left_nonproduct : template_split_not_product A) (right_nonproduct : template_split_not_product B)
 (left_nonrecord : template_split_nonrecord declarations A) (right_nonrecord : template_split_nonrecord declarations B)
 (typeL : graph body (split_local (request_whnf Γ A)) (Some A))
 (typeR : graph body (split_local (request_whnf Δ B)) (Some B))
 (termL : graph body (split_local (request_whnf Γ t)) (Some t))
 (termR : graph body (split_local (request_whnf Δ u)) (Some u))
 (compared : graph body (split_compare Γ A s Δ B r t u) (Some answer)) :
 exec (template_split_type_worker universes Γ Δ t u) (Some answer).
Proof.
 apply orec_graph_returns in compared. TemplateConversionSplitNeutrals.template_backend_unfold_in backend compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)) in compared.
 unfold TemplateSplit.compare_step in compared.
 destruct (template_partial_shortcut t u) eqn:shortcut.
 - pose proof (same := orec_returns_ret_inv body _ _ compared). injection same as <-.
   apply template_split_type_worker_shortcut. exact shortcut.
 - rw nonproof (template_native_disjoint_stopped declarations universes Γ t u termL) in compared.
   pose proof (first := template_split_known_head_inv declarations universes Γ A A _ _ typeL compared).
   pose proof (second := template_split_known_head_inv declarations universes Δ B B _ _ typeR first).
   rw (template_split_nonproduct_match A B _ _ _ left_nonproduct right_nonproduct) in second.
   pose proof (third := template_split_known_head_inv declarations universes Γ t t _ _ termL second).
   pose proof (worker := template_split_known_head_inv declarations universes Δ u u _ _ termR third).
   unfold template_split_nonrecord in left_nonrecord, right_nonrecord.
   destruct (AstUtils.decompose_app A) as [h args]. destruct (AstUtils.decompose_app B) as [k bs].
   cbn [fst] in left_nonrecord, right_nonrecord.
   fold (template_split_record_head declarations h) (template_split_record_head declarations k) in worker.
   rw left_nonrecord right_nonrecord in worker. exact worker.
Qed.

Lemma template_split_noneta_comparison_prefix Γ Δ A B s r t u t' u' answer
 (shortcut : template_partial_shortcut t u = false)
 (binary : template_native_disjoint t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left_nonproduct : template_split_not_product A) (right_nonproduct : template_split_not_product B)
 (left_nonrecord : template_split_nonrecord declarations A) (right_nonrecord : template_split_nonrecord declarations B)
 (typeL : graph body (split_local (request_whnf Γ A)) (Some A))
 (typeR : graph body (split_local (request_whnf Δ B)) (Some B))
 (termL : graph body (split_local (request_whnf Γ t)) (Some t'))
 (termR : graph body (split_local (request_whnf Δ u)) (Some u'))
 (stoppedL : graph body (split_local (request_whnf Γ t')) (Some t'))
 (stoppedR : graph body (split_local (request_whnf Δ u')) (Some u'))
 (compared : graph body (split_compare Γ A s Δ B r t' u') (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
 unfold TemplateSplit.compare_step. rw shortcut nonproof binary.
 eapply template_backend_bind; [apply template_backend_head; exact typeL|].
 eapply template_backend_bind; [apply template_backend_head; exact typeR|].
 rw (template_split_nonproduct_match A B _ _ _ left_nonproduct right_nonproduct).
 eapply template_backend_bind; [apply template_backend_head; exact termL|].
 eapply template_backend_bind; [apply template_backend_head; exact termR|].
 pose proof (worker := template_split_noneta_worker_of_comparison Γ Δ A B s r t' u' answer nonproof
   left_nonproduct right_nonproduct left_nonrecord right_nonrecord typeL typeR stoppedL stoppedR compared).
 unfold template_split_nonrecord in left_nonrecord, right_nonrecord.
 destruct (AstUtils.decompose_app A) as [h args]. destruct (AstUtils.decompose_app B) as [k bs].
 cbn [fst] in left_nonrecord, right_nonrecord.
 fold (template_split_record_head declarations h) (template_split_record_head declarations k).
 rw left_nonrecord right_nonrecord. exact worker.
Qed.
End Execution.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Variable earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
 template_partial_evidence_lt
   (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
 forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Lemma template_split_subject_head_graph Γ t (query : template_head_task (Σ := Σ) Γ t)
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 T (typed : Σ ⨾ Γ ⊢ t : T) (relevant : is_relevant typing Σ Γ T) :
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))).
Proof.
 apply (earlier_heads Γ t query) with (T := T); [|exact typed|exact relevant].
 left. cbn [fst]. now rw template_task_forest_size.
Qed.

Lemma template_split_stopped_assigned_type_graph (p : view_problem (Σ := Σ)) certificate
 (kind : p.(problem_kind) = CompareValue) (relevant : Sort.is_sprop p.(problem_sort) = false)
 (selected : view_problem_represents p certificate)
 (bound : comparison_certificate_size certificate <= comparison_forest_size evidence.1)
 (normal : C.whnf Σ p.(problem_context) p.(problem_type)) :
 graph body (split_local (request_whnf (trans_local p.(problem_context)) (trans p.(problem_type))))
   (Some (trans p.(problem_type))).
Proof.
 destruct (template_partial_problem_type_head p certificate kind relevant selected) as [query smaller].
 destruct p.(problem_type_sorted) as [typed].
 assert (query_bound : template_head_task_size query < comparison_forest_size evidence.1) by lia.
 pose proof (computed := template_split_subject_head_graph _ _ query query_bound _ typed ltac:(sort_relevant typed)).
 pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
   (C.dn_red_refl Σ _ _) normal). now rw same in computed.
Qed.

Theorem template_split_reducing_noneta_values_agreement
 (typeL : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (typeR : C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (left_nonproduct : template_split_not_product (trans parent.(origin_request).(problem_type)))
 (right_nonproduct : template_split_not_product (trans parent.(request_origin).(origin_type)))
 (left_nonrecord : template_split_nonrecord declarations (trans parent.(origin_request).(problem_type)))
 (right_nonrecord : template_split_nonrecord declarations (trans parent.(request_origin).(origin_type)))
 (reduces : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ->
   C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) -> False) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct (template_native_disjoint (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) eqn:binary.
 { exact (template_split_native_value_agreement wfΣ hInj hHeads hNorm declarations parent nonproof binary). }

 pose proof represented as retained.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 assert (boundL : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (boundR : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (query_boundL : template_head_task_size queryL < comparison_forest_size evidence.1) by lia.
 assert (query_boundR : template_head_task_size queryR < comparison_forest_size evidence.1) by lia.
 destruct (template_split_retained_value_endpoints wfΣ hInj hNorm parent evidence retained value nonproof queryL queryR)
   as [typedL [typedR [convertedR endpoints]]].
 cbn zeta in endpoints. destruct endpoints as [residual [selected [bounded [strict conversion]]]].
 pose (child := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR).
 assert (lower : template_partial_evidence_lt (residual,0) evidence).
 { apply strict.
   destruct (eq_dec parent.(origin_request).(problem_left) queryL.(head_task_end)) as [sameL|differentL]; [|now left].
   destruct (eq_dec parent.(origin_request).(problem_right) queryR.(head_task_end)) as [sameR|differentR]; [|now right].
   exfalso. apply reduces; [rw sameL; exact queryL.(head_task_stop)|rw sameR; exact queryR.(head_task_stop)]. }
 destruct (earlier_values child (residual,0) eq_refl selected lower) as [answer [computed correct]].
 destruct parent.(origin_request).(problem_left_typed) as [sourceL].
 destruct parent.(request_origin).(origin_right_typed) as [sourceR].
 destruct parent.(origin_request).(problem_type_sorted) as [hrelL].
 assert (relL : is_relevant typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type)).
 { nonproof_relevant hrelL nonproof. }
 destruct parent.(request_origin).(origin_type_sorted) as [hrelR].
 assert (relR : is_relevant typing Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)).
 { nonproof_relevant hrelR own_nonproof. }
 pose proof (runL := template_split_subject_head_graph _ _ queryL query_boundL _ sourceL relL).
 pose proof (runR := template_split_subject_head_graph _ _ queryR query_boundR _ sourceR relR).
 pose (stopL := {| head_task_end := queryL.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryL.(head_task_end); head_task_stop := queryL.(head_task_stop) |}).
 pose (stopR := {| head_task_end := queryR.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryR.(head_task_end); head_task_stop := queryR.(head_task_stop) |}).
 assert (stop_boundL : template_head_task_size stopL < comparison_forest_size evidence.1).
 { pose proof (certified_derivation_size_positive _ queryL.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopL head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryL.(head_task_stop) < comparison_forest_size evidence.1). lia. }
 assert (stop_boundR : template_head_task_size stopR < comparison_forest_size evidence.1).
 { pose proof (certified_derivation_size_positive _ queryR.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopR head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryR.(head_task_stop) < comparison_forest_size evidence.1). lia. }
 destruct typedL as [endL]. destruct typedR as [endR].
 pose proof (stoppedL := template_split_subject_head_graph _ _ stopL stop_boundL _ endL relL).
 pose proof (stoppedR := template_split_subject_head_graph _ _ stopR stop_boundR _ endR relR).
 pose proof (runTypeL := template_split_stopped_assigned_type_graph parent.(origin_request) left value nonproof repL boundL typeL).
 pose proof (runTypeR := template_split_stopped_assigned_type_graph (origin_problem parent.(request_origin)) right value own_nonproof repR boundR typeR).
 assert (flags : Sort.is_sprop parent.(origin_request).(problem_sort) &&
   Sort.is_sprop parent.(request_origin).(origin_sort) = false) by now rw nonproof.
 exists answer. split.
 - exact (template_split_noneta_comparison_prefix declarations
     (trans_local parent.(origin_request).(problem_context)) (trans_local parent.(request_origin).(origin_context))
     (trans parent.(origin_request).(problem_type)) (trans parent.(request_origin).(origin_type))
     parent.(origin_request).(problem_sort) parent.(request_origin).(origin_sort)
     (trans parent.(origin_request).(problem_left)) (trans parent.(origin_request).(problem_right))
     (trans queryL.(head_task_end)) (trans queryR.(head_task_end)) answer
     shortcut binary flags left_nonproduct right_nonproduct left_nonrecord right_nonrecord runTypeL runTypeR runL runR stoppedL stoppedR computed).
 - rw correct. symmetry. exact conversion.
Qed.
End Agreement.

Definition template_split_noneta_type declarations (A : Ast.term) : bool :=
 match A with Ast.tProd _ _ _ => false | _ =>
   negb (template_split_record_head declarations (AstUtils.decompose_app A).1) end.

Lemma template_split_noneta_type_spec declarations A
 (noneta : template_split_noneta_type declarations A = true) :
 template_split_not_product A /\ template_split_nonrecord declarations A.
Proof.
 unfold template_split_noneta_type in noneta. destruct A; try discriminate noneta.
 all: split; [exact I|now apply Bool.negb_true_iff in noneta].
Qed.

Definition template_split_noneta_assigned_types {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 declarations (parent : origin_view_problem (Σ := Σ)) : bool :=
 template_split_noneta_type declarations (trans parent.(origin_request).(problem_type)) &&
 template_split_noneta_type declarations (trans parent.(request_origin).(origin_type)).

Definition template_split_subjects_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 declarations (parent : origin_view_problem (Σ := Σ)) : Prop :=
 template_split_noneta_assigned_types declarations parent = false \/
 (∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ /\
  ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥).

Theorem template_split_value_subjects_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 declarations
 `{backend : template_split_backend declarations (template_universes Σ)} (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (typeL : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (typeR : C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (exposed : template_split_subjects_ready declarations parent -> template_split_value_agreement declarations parent) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_noneta_assigned_types declarations parent) eqn:noneta.
 2: { apply exposed. now left. }
 unfold template_split_noneta_assigned_types in noneta.
 apply Bool.andb_true_iff in noneta as [leftNoneta rightNoneta].
 destruct (template_split_noneta_type_spec _ _ leftNoneta) as [leftNonproduct leftNonrecord].
 destruct (template_split_noneta_type_spec _ _ rightNoneta) as [rightNonproduct rightNonrecord].
 assert (reduction : (C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ->
   C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) -> False) ->
   template_split_value_agreement declarations parent).
 { intro reduces. exact (template_split_reducing_noneta_values_agreement wfΣ hInj hHeads hNorm declarations
     parent evidence represented value nonproof shortcut earlier_heads earlier_values
     typeL typeR leftNonproduct rightNonproduct leftNonrecord rightNonrecord reduces). }
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 destruct (eq_dec parent.(origin_request).(problem_left) queryL.(head_task_end)) as [sameL|differentL].
 - destruct (eq_dec parent.(origin_request).(problem_right) queryR.(head_task_end)) as [sameR|differentR].
   + apply exposed. right. split; apply sq; [rw sameL; exact queryL.(head_task_stop)|rw sameR; exact queryR.(head_task_stop)].
   + apply reduction. intros headL headR. apply differentR.
     exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) headR queryR.(head_task_red) queryR.(head_task_stop)).
 - apply reduction. intros headL headR. apply differentL.
   exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) headL queryL.(head_task_red) queryL.(head_task_stop)).
Qed.
End TemplateConversionTwoContextsValueReduction.

(** * [TemplateConversionTwoContextsEtaCoverage] *)
From MetaRocq.SafeChecker Require PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From Stdlib Require Logic.Eqdep_dec.
Module TemplateConversionTwoContextsEtaCoverage.
Arguments existT {A P}.
(** Constructor agreement of the two assigned types makes eta dispatch
    exhaustive. Residual value requests therefore have exposed subjects. *)
Import utils.
Import config BasicAst Universes Reflect.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionTwoContexts TemplateConversionTwoContextsFunctionAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsRecords TemplateConversionSplitTypes.TemplateConversionTwoContextsConstructors TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypes TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsValueReduction PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
Import Equations.
Import ssreflect Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_noneta_type_complete declarations A
 (nonproduct : template_split_not_product A) (nonrecord : template_split_nonrecord declarations A) :
 template_split_noneta_type declarations A = true.
Proof. destruct A; try contradiction nonproduct; now apply Bool.negb_true_iff. Qed.

Lemma template_split_neutral_type_noneta {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 declarations Γ A (neutral : C.whne Σ Γ A) :
 template_split_noneta_type declarations (trans A) = true.
Proof.
 pose proof (template_certified_source_neutral_head _ _ neutral) as source.
 unfold template_source_neutral_type_head, head in source.
 destruct (decompose_app A) as [h args] eqn:spine. cbn [fst] in source.
 rw (decompose_app_inv spine) trans_mkApps.
 destruct h; try contradiction source; destruct args; reflexivity.
Qed.

Section Views.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_split_function_view_present (parent : origin_view_problem (Σ := Σ))
 na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : relevance_of_sort sa = relevance_of_sort sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : relevance_of_sort sb = relevance_of_sort sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb') :
 template_split_function_view parent <> None.
Proof.
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts osorts]].
 cbn in shape, own_shape. subst T U.
 unfold template_split_function_view. cbn [origin_request request_origin problem_type origin_type].
 destruct (binder_relevance_agree (Σ := Σ) na sa sb nb sa' sb')
   as [[names [domains [wfA [wfA' [codomains [wfB wfB']]]]]]|] eqn:metadata; [discriminate|].
 exfalso. exact (binder_relevance_agree_present annots sortsA sortsB wsA wsA' wsB wsB' metadata).
Qed.

Lemma template_split_record_view_present (parent : origin_view_problem (Σ := Σ))
 ind inst args inst' args' md id cd
 (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true) :
 template_split_record_view parent <> None.
Proof.
 assert (lookup : lookup_inductive Σ ind = Some (md,id)).
 { unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
   rw (conv_boundary_ind_lookup (wfΣ := wfΣ) (proj1 declared)) (proj2 (proj1 declared)). reflexivity. }
 destruct parent as [[Γ t u T s kind ht hu hs] [Δ U r own ownSort contexts osorts]].
 cbn in shape, own_shape. subst T U.
 unfold template_split_record_view. cbn [origin_request request_origin problem_type origin_type].
 eapply boolean_check_progress; [apply ReflectEq.eqb_refl|intro family].
 replace (ReflectEq.eqb_eq ind ind family) with (@eq_refl inductive ind) by
   (apply UIP_dec; exact eq_dec).
 cbn [eq_rect_r].
 eapply option_pair_check_progress; [exact lookup|intro found].
 eapply option_check_progress; [exact (proj2 declared)|intro constructor].
 eapply boolean_check_progress; [exact record|intro recordEvidence].
 discriminate.
Qed.
End Views.

Section Coverage.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.

(** A stuck lift on the common type is peeled: the Template side reads
    [trans (tUp s s' X) = trans X], the sorts keep their relevance, and the
    conversion transfers through retyping (TO_REVIEW note 32, peel). *)
Theorem template_split_value_common_lift_agreement (parent : origin_view_problem (Σ := Σ)) s s' X
 (type_shape : parent.(origin_request).(problem_type) = tUp s s' X)
 (stuck : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (earlier : forall child, child.(origin_request).(problem_kind) = CompareValue -> origin_forest_lt child parent -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 pose (child := origin_peel_common_lift (sq wfΣ) (sq hInj) (sq hNorm) parent s s' X type_shape).
 destruct (earlier child ltac:(cbn; reflexivity) (origin_peel_common_lift_lower (sq wfΣ) (sq hInj) (sq hNorm) parent s s' X type_shape
   stuck value nonproof supported)) as [answer [computed verdict]].
 assert (flag : Sort.is_sprop child.(origin_request).(problem_sort) = Sort.is_sprop parent.(origin_request).(problem_sort)).
 { apply relevance_is_sprop. exact (eq_trans child.(request_origin).(origin_sorts)
     (eq_sym parent.(request_origin).(origin_sorts))). }
 exists answer. split.
 - unfold TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement. rw type_shape.
   eapply TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance.template_split_compare_relevance;
     [exact flag|exact eq_refl|exact computed].
 - rw verdict. pose proof parent.(origin_request).(problem_left_typed) as [source].
   pose proof child.(origin_request).(problem_left_typed) as [inner].
   split; intros [converted]; apply sq.
   + exact (conversion_retype wfΣ converted source).
   + exact (conversion_retype wfΣ converted inner).
Qed.

(** A stuck lift on the origin's own type is peeled the same way; the
    request and its conversion statement are unchanged. *)
Theorem template_split_value_own_lift_agreement (parent : origin_view_problem (Σ := Σ)) s s' Y
 (own_shape : parent.(request_origin).(origin_type) = tUp s s' Y)
 (stuck : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (earlier : forall child, child.(origin_request).(problem_kind) = CompareValue -> origin_forest_lt child parent -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 pose (child := origin_peel_lift (sq wfΣ) (sq hInj) (sq hNorm) parent s s' Y own_shape).
 destruct (earlier child ltac:(cbn; exact value) (origin_peel_lift_lower (sq wfΣ) (sq hInj) (sq hNorm) parent s s' Y own_shape
   stuck value nonproof supported)) as [answer [computed verdict]].
 assert (flag : Sort.is_sprop child.(request_origin).(origin_sort) = Sort.is_sprop parent.(request_origin).(origin_sort)).
 { apply relevance_is_sprop. exact (eq_trans (eq_sym child.(request_origin).(origin_sorts))
     parent.(request_origin).(origin_sorts)). }
 exists answer. split.
 - unfold TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement. rw own_shape.
   eapply TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance.template_split_compare_relevance;
     [exact eq_refl|exact flag|exact computed].
 - exact verdict.
Qed.

Theorem template_split_eta_types_covered (parent : origin_view_problem (Σ := Σ))
 (typeL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (typeR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (core : PCUICChainCollapse.lift_core parent.(origin_request).(problem_type) = parent.(origin_request).(problem_type))
 (ownCore : PCUICChainCollapse.lift_core parent.(request_origin).(origin_type) = parent.(request_origin).(origin_type)) :
 template_split_function_view parent <> None \/ template_split_record_view parent <> None \/
 template_split_noneta_assigned_types declarations parent = true.
Proof.
 pose proof (origin_type_head_agreement (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent typeL typeR core ownCore) as [agreement].
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 depelim agreement.
 - right; right. reflexivity.
 - left.
   destruct (product_annotation_sorts_wf (sq wfΣ) Γ na sA sB A B s hs) as [wsA wsB].
   lazymatch goal with |- template_split_function_view ?p <> None =>
     exact (template_split_function_view_present p na sA sB A B na' sA' sB' A' B'
       eq_refl eq_refl e e0 wsA w e1 wsB w0) end.
 - destruct (eta_record idecl) eqn:record.
   + right; left. destruct (eta_record_inv record) as [cd [ctors [indices fields]]].
     eapply template_split_record_view_present with (md := mdecl) (id := idecl) (cd := cd);
       try reflexivity; try eassumption.
     split; [exact d|]. cbn. now rw ctors.
   + right; right. unfold template_split_noneta_assigned_types.
     apply Bool.andb_true_iff. split; apply template_split_noneta_type_complete.
     * destruct args; exact I.
     * exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ d record).
     * destruct args'; exact I.
     * exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ d record).
 - right; right. unfold template_split_noneta_assigned_types.
   apply Bool.andb_true_iff. split; eapply template_split_neutral_type_noneta; eassumption.
 - exfalso. cbn [PCUICChainCollapse.lift_core] in core.
   apply (f_equal PCUICSize.size) in core. cbn [PCUICSize.size] in core. lia.
 - (* two nodes of a movable block: a movable block is never an eta record *)
   match goal with h : ind_var _ _ _ = Some _ |- _ =>
     destruct (PCUICChainCollapse.ind_var_movable _ _ _ _ h) as [movable _] end.
   assert (record : eta_record idecl = false).
   { unfold ind_movable in movable. destruct (eta_record idecl); [discriminate movable|reflexivity]. }
   match goal with l : PCUICNormalInjectivity.lift_pair _ _ _ _ |- _ => depelim l end.
   2,3,4: exfalso; cbn [PCUICChainCollapse.lift_core] in core, ownCore;
     first [discriminate core | discriminate ownCore].
   right; right. unfold template_split_noneta_assigned_types.
   apply Bool.andb_true_iff. split; apply template_split_noneta_type_complete.
   all: try exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ d record).
   all: cbn [problem_type origin_type origin_request request_origin]; match goal with |- template_split_not_product (trans (tInd _ _ ?a)) => destruct a; exact I end.
Qed.

Theorem template_split_residual_subjects_stopped (parent : origin_view_problem (Σ := Σ))
 (typeL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (typeR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (core : PCUICChainCollapse.lift_core parent.(origin_request).(problem_type) = parent.(origin_request).(problem_type))
 (ownCore : PCUICChainCollapse.lift_core parent.(request_origin).(origin_type) = parent.(request_origin).(origin_type))
 (functions : template_split_function_view parent = None)
 (records : template_split_record_view parent = None)
 (subjects : template_split_subjects_ready declarations parent) :
 ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ /\
 ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥.
Proof.
 destruct (template_split_eta_types_covered parent typeL typeR core ownCore) as [present|[present|noneta]];
   try contradiction.
 destruct subjects as [eta|exposed]; [congruence|exact exposed].
Qed.
End Coverage.
End TemplateConversionTwoContextsEtaCoverage.

(** * [TemplateConversionTwoContextsFixAgreement] *)
Module TemplateConversionTwoContextsFixAgreement.
Arguments existT {A P}.
(** Bare neutral fixpoints use the original block certificates for both
    passes; block rejection refutes declarative neutral head agreement. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsBlockAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch PartialFixpoint.
Import Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Fixpoints.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_fix_block_conversion Γ ds es idx
 (block : ∥ chain_mfixpoint Σ Γ ds es ∥) :
 forall A B, Σ ⨾ Γ ⊢ tFix ds idx : A -> Σ ⨾ Γ ⊢ tFix es idx : B ->
 ∥ Σ ⨾ Γ ⊢ tFix ds idx ≡ tFix es idx : A ∥.
Proof.
 intros A B left right.
 exact (fix_chain_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) eq_refl (sq left) (sq right) block).
Qed.

Theorem template_split_bare_fix_agreement Γ Δ ds es idx evidence
 (represented : template_partial_represents (Σ := Σ)
   (partial_neutral_between Γ Δ (tFix ds idx) (tFix es idx)) evidence)
 (shortcut : template_partial_shortcut (trans (tFix ds idx)) (trans (tFix es idx)) = false)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (tFix ds idx) (tFix es idx).
Proof.
 intro contexts.
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 pose (typedL := C.normal_derivation_typing Σ _ left).
 pose (typedR := C.normal_derivation_typing Σ _ right).
 assert (common : ∥ typing Σ Γ (tFix es idx) B ∥).
 { destruct contexts as [contexts]. apply sq. exact (EC.ctx_moves_typing wfΣ contexts typedR). }
 destruct common as [common].
 destruct (fix_block_data (sq wfΣ) (sq typedL)) as [[typesL bodiesL]].
 destruct (fix_block_data (sq wfΣ) (sq typedR)) as [[typesR bodiesR]].
 destruct (fix_block_data (sq wfΣ) (sq common)) as [[commonTypes commonBodies]].
 destruct (fix_block_context_wf (sq wfΣ) (sq typedL)) as [localL].
 destruct (fix_block_context_wf (sq wfΣ) (sq common)) as [localR].
 destruct (proj1 (retained_neutral_fix_requests _ left)) as [nfL [blockL smallerL]].
 destruct (proj1 (retained_neutral_fix_requests _ right)) as [nfR [blockR smallerR]].
 assert (bounded : csize blockL + csize blockR <= comparison_forest_size evidence.1).
 { rw forest. change (csize blockL + csize blockR <= csize left + (csize right + 0)).
   change (csize blockL < csize left) in smallerL.
   change (csize blockR < csize right) in smallerR. lia. }
 destruct (template_split_recursive_block_agreement wfΣ hInj hHeads hNorm hComparison declarations
   Γ Δ ds es nfL nfR blockL blockR typesL typesR commonTypes commonBodies localL localR contexts
   evidence bounded earlier_types earlier_values) as [answer [computed correct]].
 exists answer. split.
 - apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
   change (orec_returns body (TemplateSplit.neutral_step declarations (template_universes Σ)
     (trans_local Γ) (trans_local Δ) (trans (tFix ds idx)) (trans (tFix es idx))) (Some answer)).
   unfold TemplateSplit.neutral_step. rw shortcut. cbn [trans]. rw Nat.eqb_refl. exact computed.
 - split.
   + intro accepted. exact (template_split_fix_block_conversion Γ ds es idx (proj1 correct accepted)).
   + intros rejected [agreement]. depelim agreement.
     pose proof (proj2 correct (sq c)) as accepted. congruence.
Qed.
End Fixpoints.

Definition template_split_bare_fixpoints (t u : term) : bool :=
 match t, u with tFix _ _, tFix _ _ => true | _, _ => false end.

Theorem template_split_retained_fix_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations
 `{backend : template_split_backend declarations (template_universes Σ)} Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (heads : template_split_bare_fixpoints t u = true)
 (metadata : template_split_neutral_metadata_mismatch t u = false)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 destruct t; try discriminate heads; destruct u; try discriminate heads.
 cbn [template_split_neutral_metadata_mismatch] in metadata.
 apply Bool.negb_false_iff in metadata. apply Nat.eqb_eq in metadata. subst idx0.
 exact (template_split_bare_fix_agreement wfΣ hInj hHeads hNorm hComparison declarations
   Γ Δ _ _ _ evidence represented shortcut earlier_types earlier_values).
Qed.
End TemplateConversionTwoContextsFixAgreement.

(** * [TemplateConversionTwoContextsFunctionReduction] *)
Module TemplateConversionTwoContextsFunctionReduction.
Arguments existT {A P}.
(** Function eta compares the bodies of the retained weak-head endpoints.
    Neither source needs to be weak-head normal before the comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionComparison TemplateConversionAgreements.TemplateConversionPositive TemplateConversionPrincipalReaders.TemplateConversionOriginPrefixes TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionTwoContextsFunctionAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsValueEndpoints TemplateConversionTwoContextsValueReduction TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts PartialFixpoint.
Import Util Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section FunctionReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Theorem template_split_function_subjects_agreement (parent : origin_view_problem (Σ := Σ)) evidence
 na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : relevance_of_sort sa = relevance_of_sort sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : relevance_of_sort sb = relevance_of_sort sb') (wsB' : wf_sort Σ sb')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 pose proof represented as retained.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 destruct (template_split_retained_value_endpoints wfΣ hInj hNorm parent evidence retained value nonproof queryL queryR)
   as [typedL [typedR [convertedR endpoints]]].
 cbn zeta in endpoints. destruct endpoints as [residual [selected [bounded [strict conversion]]]].
 pose (endpoint := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR).
 pose (child := origin_function_body (sq wfΣ) (sq hInj) (sq hNorm) endpoint
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
 assert (supported : origin_forest_supported endpoint).
 { apply sq. exists residual. exact (proj1 selected). }
 pose proof (origin_function_body_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) endpoint
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
   eq_refl nonproof (sq queryL.(head_task_stop)) (sq queryR.(head_task_stop)) supported)
   as [_ select].
 destruct (select residual (proj1 selected)) as [body_forest [body_selected body_smaller]].
 assert (lower : template_partial_evidence_lt (body_forest,0) evidence).
 { left. change (comparison_forest_size body_forest < comparison_forest_size evidence.1).
   unfold comparison_forest_lt in body_smaller. lia. }
 destruct (earlier_values child (body_forest,0) eq_refl (conj body_selected eq_refl) lower)
   as [answer [computed correct]].
 assert (head_lower : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_head_task_size query < comparison_certificate_size left \/
   template_head_task_size query < comparison_certificate_size right ->
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence).
 { intros Γ t query small. left. cbn [fst]. rw template_task_forest_size forest.
   change (template_head_task_size query < comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct parent.(origin_request).(problem_left_typed) as [sourceL].
 destruct parent.(request_origin).(origin_right_typed) as [sourceR].
 destruct parent.(origin_request).(problem_type_sorted) as [hrelL].
 assert (relL : is_relevant typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type)).
 { nonproof_relevant hrelL nonproof. }
 destruct parent.(request_origin).(origin_type_sorted) as [hrelR].
 assert (relR : is_relevant typing Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)).
 { nonproof_relevant hrelR own_nonproof. }
 pose proof (runL := earlier_heads _ _ queryL (head_lower _ _ queryL (or_introl smallerL)) _ sourceL relL).
 pose proof (runR := earlier_heads _ _ queryR (head_lower _ _ queryR (or_intror smallerR)) _ sourceR relR).
 assert (left_flag : Sort.is_sprop parent.(origin_request).(problem_sort) = Sort.is_sprop sb).
 { destruct parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
   exact (template_product_relevance wfΣ hInj hNorm sorted). }
 assert (right_flag : Sort.is_sprop parent.(request_origin).(origin_sort) = Sort.is_sprop sb').
 { destruct parent.(request_origin).(origin_type_sorted) as [sorted]. rw own_shape in sorted.
   exact (template_product_relevance wfΣ hInj hNorm sorted). }
 exists answer. split.
 - change (graph body (split_compare
     (trans_local (parent.(origin_request).(problem_context) ,, vass na sa A)) (trans B) sb
     (trans_local (parent.(request_origin).(origin_context) ,, vass nb sa' A')) (trans B') sb'
     (trans (template_eta_source na sa sb A B queryL.(head_task_end)))
     (trans (template_eta_source nb sa' sb' A' B' queryR.(head_task_end)))) (Some answer)) in computed.
   unfold template_eta_source in computed. rw !template_trans_eta !trans_local_assumption in computed.
   rw shape own_shape. cbn [trans].
   eapply template_backend_function_eta.
   + exact shortcut.
   + now rw nonproof.
   + eapply (template_native_disjoint_function_false wfΣ hNorm hInj).
     now rw shape in sourceL.
   + apply template_backend_whnf_product.
   + apply template_backend_whnf_product.
   + change (na.(binder_relevance) = nb.(binder_relevance)) in annots. now rw annots ReflectEq.eqb_refl.
   + exact runL.
   + exact runR.
   + eapply template_split_compare_relevance; [symmetry; exact left_flag|symmetry; exact right_flag|exact computed].
 - pose proof (body_conversion := template_split_function_conversion_iff wfΣ hInj hNorm endpoint
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
   exact (iff_trans correct (iff_trans body_conversion (iff_sym conversion))).
Qed.
End FunctionReduction.

Theorem template_split_function_frame_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations
 `{backend : template_split_backend declarations (template_universes Σ)} (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (frame : template_split_function_frame parent)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct (template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) eqn:shortcut.
 - exact (template_split_shortcut_value_agreement wfΣ hInj hHeads hNorm hComparison declarations parent shortcut).
 - destruct frame as [na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'].
   exact (template_split_function_subjects_agreement wfΣ hInj hHeads hNorm hComparison declarations parent evidence
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
     value nonproof shortcut represented earlier_heads earlier_values).
Qed.
End TemplateConversionTwoContextsFunctionReduction.

(** * [TemplateConversionTwoContextsOrdinarySpines] *)
From MetaRocq.PCUIC Require PCUICAnnotatedSpine.
Module TemplateConversionTwoContextsOrdinarySpines.
Arguments existT {A P}.
(** Ordinary applications retain each argument and each inferred product
    separately. Their bounds refer to the original certificate, including
    when erasure flattens several annotated application nodes. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAlphaAdmissible.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionPrincipalReaders.TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalSources TemplateConversionPrincipalReaders.TemplateConversionCertifiedReader TemplateConversionFoundations.TemplateConversionInferenceSoundness PCUICSafeConversionView PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsReader TemplateConversionSplitNeutrals.TemplateConversionTwoContextsApplications TemplateConversionSplitNeutrals.TemplateConversionTwoContextsSpineAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionSimulations.TemplateConversionSpine TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionAgreements.TemplateConversionPositive TemplateSyntaxEquality PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Walks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Inductive template_split_ordinary_walk (Γ : context) (bound : nat) :
 term -> term -> list app_annot -> term -> Type :=
| ordinary_walk_nil h T : template_split_ordinary_walk Γ bound h T [] T
| ordinary_walk_cons h T a args R na sa sb D E sT nx nD
 (red : C.whred Σ Γ T (tProd na sa sb D E))
 (argument : C.deep_normal Σ Γ a.(aa_arg) nx D nD sa) :
 typing Σ Γ T (tSort sT) ->
 typing Σ Γ (tProd na sa sb D E) (tSort sT) ->
 typing Σ Γ h (tProd na sa sb D E) ->
 csize red + 1 < bound -> csize argument < bound ->
 template_split_ordinary_walk Γ bound (mkApp a h) (subst0 [a.(aa_arg)] E) args R ->
 template_split_ordinary_walk Γ bound h T (a :: args) R.
Derive Signature for template_split_ordinary_walk.

Lemma template_split_ordinary_walk_weaken Γ bound h T args R
 (walk : template_split_ordinary_walk Γ bound h T args R) bigger :
 bound <= bigger -> template_split_ordinary_walk Γ bigger h T args R.
Proof.
 intro enough. induction walk.
 - constructor.
 - eapply ordinary_walk_cons with (red := red) (argument := argument); try eassumption; lia.
Qed.

Lemma template_split_ordinary_walk_append Γ bound h T args U
 (walk : template_split_ordinary_walk Γ bound h T args U) more R :
 template_split_ordinary_walk Γ bound (mkApps h args) U more R ->
 template_split_ordinary_walk Γ bound h T (args ++ more) R.
Proof.
 induction walk; intro tail; [exact tail|].
 eapply ordinary_walk_cons with (red := red) (argument := argument); try eassumption. now apply IHwalk.
Qed.

Record template_split_ordinary_plan Γ t n A s (cert : C.deep_neutral Σ Γ t n A s) := {
 ordinary_head : term;
 ordinary_arguments : list app_annot;
 ordinary_head_type : term;
 ordinary_result_type : term;
 ordinary_head_form : normal_form;
 ordinary_head_certificate_type : term;
 ordinary_head_sort : sort;
 ordinary_head_certificate : C.deep_neutral Σ Γ ordinary_head ordinary_head_form
   ordinary_head_certificate_type ordinary_head_sort;
 ordinary_head_shape : template_split_application_head ordinary_head = true;
 ordinary_source_shape : t = mkApps ordinary_head ordinary_arguments;
 ordinary_head_source : template_principal_source (Σ := Σ) Γ ordinary_head ordinary_head_type;
 ordinary_source : template_principal_source (Σ := Σ) Γ t ordinary_result_type;
 ordinary_typing : typing Σ Γ t ordinary_result_type;
 ordinary_walk : template_split_ordinary_walk Γ (csize cert) ordinary_head ordinary_head_type
   ordinary_arguments ordinary_result_type;
 ordinary_head_bound : csize ordinary_head_certificate <= csize cert;
 ordinary_head_strict : ordinary_arguments <> [] -> csize ordinary_head_certificate < csize cert
}.
End Walks.

Section Selection.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Local Abbreviation csize c := (certified_derivation_size _ c).
Let model := template_split_reader_model wfΣ translated universes.

Lemma template_split_ordinary_plan_bare Γ t n A s (cert : C.deep_neutral Σ Γ t n A s)
 (ordinary : template_split_application_head t = true) : template_split_ordinary_plan _ _ _ _ _ cert.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ t n A s cert)
   as [T [source typed]].
 refine {| ordinary_head := t; ordinary_arguments := []; ordinary_head_type := T;
   ordinary_result_type := T; ordinary_head_certificate := cert;
   ordinary_head_shape := ordinary; ordinary_source_shape := eq_refl;
   ordinary_head_source := source; ordinary_source := source; ordinary_typing := typed;
   ordinary_walk := ordinary_walk_nil _ _ _ _; ordinary_head_bound := Nat.le_refl _ |}.
 contradiction.
Qed.

Theorem template_split_ordinary_plan_of t : forall Γ n A s (cert : C.deep_neutral Σ Γ t n A s),
 template_split_application_head (head t) = true -> template_split_ordinary_plan _ _ _ _ _ cert.
Proof.
 induction t; intros Γ nf0 X sx cert ordinary;
   try (apply template_split_ordinary_plan_bare; exact ordinary).
 all: try discriminate ordinary.
 (* The application node contributes the last argument to the flattened walk. *)
 change (template_split_application_head (head (mkApp (mk_app_annot na sA sB t1 t2 t4) t3)) = true) in ordinary.
 rw head_tapp in ordinary.
 assert (nonfix : PCUICNormalSyntax.isFixApp t3 = false).
 { unfold PCUICNormalSyntax.isFixApp. destruct (head t3); reflexivity || discriminate ordinary. }
 destruct (template_split_retained_application _ cert na sA sB t1 t2 t3 t4 eq_refl nonfix)
   as [view smaller].
 destruct view as [nb sc sd D E sT nf nx nD nP headcert argcert productcert].
 change (csize headcert + csize argcert < csize cert) in smaller.
 destruct (IHt3 Γ nf (tProd nb sc sd D E) sT headcert ordinary)
   as [h args T R nh Ah sh bare bare_shape source_shape source_h source_f typed_f walk bounded strict].
 destruct (template_model_reader wfΣ hNorm hInj model _ headcert R source_f)
   as [W0 [s00 [[[-> ->]|(?&?&?&eA&_)] [red [[sorted red_bound] reads]]]]]; [|discriminate eA].
 pose proof (product := C.deep_type_has_type Σ _ _ _ _ productcert).
 pose proof (head_typed := C.normal_derivation_typing Σ _ headcert).
 pose proof (whole := C.normal_derivation_typing Σ _ cert).
 destruct (inversion_App_parts whole) as [domain [codomain [function argument]]].
 pose proof (typed := template_application_retyping wfΣ hInj hNorm function argument head_typed).
 assert (path : template_split_ordinary_walk (Σ := Σ) Γ (csize cert) h T
   (args ++ [mk_app_annot na sA sB t1 t2 t4]) (subst0 [t4] E)).
 { apply (template_split_ordinary_walk_append _ _ _ _ _ _
     (template_split_ordinary_walk_weaken _ _ _ _ _ _ walk (csize cert) ltac:(lia))).
   rw -source_shape. eapply ordinary_walk_cons with (red := red) (argument := argcert);
     [exact sorted|exact product|exact head_typed| | |constructor].
   - pose proof (certified_derivation_size_positive _ argcert). lia.
   - eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller]. }
 refine {| ordinary_head := h; ordinary_arguments := args ++ [mk_app_annot na sA sB t1 t2 t4];
   ordinary_head_type := T; ordinary_result_type := subst0 [t4] E;
   ordinary_head_certificate := bare; ordinary_head_shape := bare_shape;
   ordinary_head_source := source_h; ordinary_typing := typed; ordinary_walk := path |}.
 - rw mkApps_app. cbn [mkApps mkApp]. now rw -source_shape.
 - eapply principal_inferred_application; eassumption.
 - lia.
 - intro nonempty. lia.
Qed.
End Selection.

Section WalkView.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).
Record template_split_ordinary_step Γ bound h T a args R := {
 ordinary_step_name : aname;
 ordinary_step_domain_sort : sort;
 ordinary_step_codomain_sort : sort;
 ordinary_step_domain : term;
 ordinary_step_codomain : term;
 ordinary_step_type_sort : sort;
 ordinary_step_argument_form : normal_form;
 ordinary_step_domain_form : normal_form;
 ordinary_step_red : C.whred Σ Γ T (tProd ordinary_step_name ordinary_step_domain_sort
   ordinary_step_codomain_sort ordinary_step_domain ordinary_step_codomain);
 ordinary_step_argument : C.deep_normal Σ Γ a.(aa_arg) ordinary_step_argument_form
   ordinary_step_domain ordinary_step_domain_form ordinary_step_domain_sort;
 ordinary_step_sorted : typing Σ Γ T (tSort ordinary_step_type_sort);
 ordinary_step_product : typing Σ Γ (tProd ordinary_step_name ordinary_step_domain_sort
   ordinary_step_codomain_sort ordinary_step_domain ordinary_step_codomain) (tSort ordinary_step_type_sort);
 ordinary_step_function : typing Σ Γ h (tProd ordinary_step_name ordinary_step_domain_sort
   ordinary_step_codomain_sort ordinary_step_domain ordinary_step_codomain);
 ordinary_step_red_bound : csize ordinary_step_red + 1 < bound;
 ordinary_step_argument_bound : csize ordinary_step_argument < bound;
 ordinary_step_rest : template_split_ordinary_walk (Σ := Σ) Γ bound (mkApp a h)
   (subst0 [a.(aa_arg)] ordinary_step_codomain) args R
}.
Lemma template_split_ordinary_step_of Γ bound h T a args R
 (walk : template_split_ordinary_walk (Σ := Σ) Γ bound h T (a :: args) R) :
 template_split_ordinary_step Γ bound h T a args R.
Proof.
 depelim walk.
 refine {| ordinary_step_type_sort := sT; ordinary_step_red := red; ordinary_step_argument := argument;
   ordinary_step_rest := walk |}; assumption.
Qed.
End WalkView.

Section WalkAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (boundL boundR : nat) (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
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

Theorem template_split_ordinary_arguments_agreement (args : list app_annot) :
 forall h T R (left : template_split_ordinary_walk (Σ := Σ) Γ boundL h T args R)
 k U bs S (right : template_split_ordinary_walk (Σ := Σ) Δ boundR k U bs S),
 template_heterogeneous_conversion Σ Γ h k ->
 boundL + boundR <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ) (trans T) (trans U)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) bs)) (Some answer) /\
   (answer = true <-> template_split_spine_arguments_agree (Σ := Σ) Γ args bs) /\
   (All2 (fun a b => template_partial_shortcut (trans a.(aa_arg)) (trans b.(aa_arg)) = true) args bs ->
     answer = true).
Proof.
 induction args as [|a args ih]; intros h T R left k U bs S right heads bounded;
   destruct bs as [|b bs].
 - exists true. split; [constructor|]. split; [|reflexivity].
   split; [intro; apply sq; constructor|reflexivity].
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - destruct (template_split_ordinary_step_of _ _ _ _ _ _ _ left)
     as [na sa sb D E sT nx nD redL argL sortedL productL headL redBoundL argBoundL restL].
   destruct (template_split_ordinary_step_of _ _ _ _ _ _ _ right)
     as [nb sc sd F G sU ny nF redR argR sortedR productR headR redBoundR argBoundR restR].
   pose proof (relevanceL := template_binder_relevance_sort (inversion_tProd productL).1).
   pose proof (relevanceR := template_binder_relevance_sort (inversion_tProd productR).1).
   pose (queryL := ({| head_task_end := tProd na sa sb D E;
     head_task_red := redL; head_task_stop := C.dn_whnf_prod Σ Γ na sa sb D E |} : template_head_task (Σ := Σ) Γ T)).
   pose (queryR := ({| head_task_end := tProd nb sc sd F G;
     head_task_red := redR; head_task_stop := C.dn_whnf_prod Σ Δ nb sc sd F G |} : template_head_task (Σ := Σ) Δ U)).
   assert (lowerL : template_partial_evidence_lt
     (template_task_forest (task_head Γ T queryL), template_task_syntax (task_head Γ T queryL)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redL + 1 < comparison_forest_size evidence.1). lia. }
   assert (lowerR : template_partial_evidence_lt
     (template_task_forest (task_head Δ U queryR), template_task_syntax (task_head Δ U queryR)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redR + 1 < comparison_forest_size evidence.1). lia. }
   pose proof (exposedL := earlier_heads Γ T queryL lowerL sT sortedL).
   pose proof (exposedR := earlier_heads Δ U queryR lowerR sU sortedR).
   pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ argL).
   pose proof (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ argR).
   pose proof (domain := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argL)).
   destruct (template_split_spine_argument_common wfΣ hInj hNorm Γ Δ h k na sa sb D E nb sc sd F G sT sU
     b.(aa_arg) contexts heads headL headR productL productR domain typedR) as [names common].
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true).
   { change (na.(binder_relevance) = nb.(binder_relevance)) in names. rw names. apply ReflectEq.eqb_refl. }
   assert (argument_lower : csize argL + csize argR < comparison_forest_size evidence.1) by lia.
   destruct (template_split_retained_argument_agreement declarations evidence earlier_values
     Γ Δ a.(aa_arg) b.(aa_arg) D F sa sc nD nF nx ny argL argR contexts common
     (template_split_origin_sorts wfΣ hInj hNorm contexts common (C.deep_normal_soundness Σ _ _ _ _ _ _ argR)
       (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argL))
       (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argR))) argument_lower)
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
     pose proof (applied := template_application_heterogeneous_conversion wfΣ hInj hNorm heads argument_converted).
     destruct (ih _ _ _ restL _ _ _ _ restR applied bounded) as [last [continued [agrees shortcuts]]].
     exists last. split.
     * cbn [map]. eapply template_backend_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|].
       rw -(trans_subst E [a.(aa_arg)] 0) -(trans_subst G [b.(aa_arg)] 0). exact continued.
     * split.
       -- rw agrees. split.
          ++ intros [tail]. apply sq. constructor; assumption.
          ++ intros [all]. depelim all. exact (sq all).
       -- intro all. depelim all. apply shortcuts. assumption.
   + exists false. split.
     * cbn [map]. eapply template_backend_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|constructor].
     * split.
       -- split; [discriminate|]. intros [all]. depelim all.
          apply (proj2 argument_iff). assumption.
       -- intro all. depelim all.
          eapply template_split_shortcut_answer; [exact compared|assumption].
Qed.
End WalkAgreement.

Section WalkApplications.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (boundL boundR : nat) (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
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

Theorem template_split_ordinary_application_agreement h T args R
 (left : template_split_ordinary_walk (Σ := Σ) Γ boundL h T args R) k U bs S
 (right : template_split_ordinary_walk (Σ := Σ) Δ boundR k U bs S)
 (bounded : boundL + boundR <= comparison_forest_size evidence.1)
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
   destruct (template_split_ordinary_arguments_agreement wfΣ hInj hNorm declarations Γ Δ contexts boundL boundR evidence
     earlier_heads earlier_values args h T R left k U bs S right head_conversion bounded)
     as [answer [arguments [correct shortcuts]]].
   exists answer. split.
   + rw erasedL erasedR.
     destruct (template_partial_shortcut (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
       (Ast.tApp (trans k) (map (fun b => trans b.(aa_arg)) bs))) eqn:shortcut.
     * destruct (template_split_stopped_application_shortcut _ _ _ _ left_stopped right_stopped shortcut)
         as [_ argument_shortcuts].
       pose proof (yes := shortcuts (All2_map_inv argument_shortcuts)). subst answer.
       apply template_split_neutral_shortcut. exact shortcut.
     * eapply template_backend_application; eassumption.
   + split.
     * intro yes. destruct (proj1 correct yes) as [arguments_converted].
       exact (template_mkApps_heterogeneous_conversion wfΣ hInj hNorm head_conversion arguments_converted).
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
     pose proof (accepted := template_split_neutral_shortcut declarations (template_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans h) (trans k) head_shortcut).
     discriminate (graph_functional body _ _ _ compared accepted).
   + split; [discriminate|]. intros no agreed.
     apply (negative eq_refl).
     exact (proj1 (template_split_spine_declarative_components wfΣ Γ h k args bs left_head right_head agreed)).
Qed.
End WalkApplications.


Lemma template_split_ordinary_head_not_app h
 (ordinary : template_split_application_head h = true) : isApp h = false.
Proof. destruct h; reflexivity || discriminate ordinary. Qed.
Lemma template_split_ordinary_head_no_prefix h
 (ordinary : template_split_application_head h = true) : template_origin_prefix h = [].
Proof. destruct h; reflexivity || discriminate ordinary. Qed.
Lemma template_split_ordinary_source_nonempty h args
 (ordinary : template_split_application_head h = true) (applied : isApp (mkApps h args) = true) :
 args <> [].
Proof.
 intro same. subst args. cbn [mkApps] in applied.
 rw (template_split_ordinary_head_not_app h ordinary) in applied. discriminate.
Qed.
Lemma template_split_ordinary_source_stopped h args
 (ordinary : template_split_application_head h = true) (nonempty : args <> []) :
 template_surface_step (trans (mkApps h args)) = None.
Proof.
 rw trans_mkApps. destruct args as [|a args]; [contradiction|].
 destruct h; try discriminate ordinary; reflexivity.
Qed.

Section SourceAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.
Let model := template_split_reader_model wfΣ translated universes.
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_certified_ordinary_spines_agreement Γ Δ t u n m A B s r
 (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Δ u m B r)
 (ordinaryL : template_split_application_head (head t) = true)
 (ordinaryR : template_split_application_head (head u) = true)
 (appliedL : isApp t = true) (appliedR : isApp u = true)
 evidence (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall v, Σ ⨾ Ξ ⊢ V : tSort v ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 intro contexts.
 destruct (template_split_ordinary_plan_of wfΣ hInj hNorm translated universes t Γ n A s left ordinaryL)
   as [h args T R nh Ah sh bareL bare_shapeL shapeL source_h source_t typed_t walkL head_boundL head_strictL].
 destruct (template_split_ordinary_plan_of wfΣ hInj hNorm translated universes u Δ m B r right ordinaryR)
   as [k bs U V nk Ak sk bareR bare_shapeR shapeR source_k source_u typed_u walkR head_boundR head_strictR].
 assert (nonemptyL : args <> []).
 { eapply template_split_ordinary_source_nonempty; [exact bare_shapeL|now rw -shapeL]. }
 assert (nonemptyR : bs <> []).
 { eapply template_split_ordinary_source_nonempty; [exact bare_shapeR|now rw -shapeR]. }
 assert (selected : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ h k)
   ([pack_comparison_certificate bareL; pack_comparison_certificate bareR],0)).
 { split; [|reflexivity]. exists nh, nk, Ah, Ak, sh, sk, bareL, bareR. reflexivity. }
 assert (smaller : template_partial_evidence_lt
   ([pack_comparison_certificate bareL; pack_comparison_certificate bareR],0) evidence).
 { left. change (csize bareL + (csize bareR + 0) < comparison_forest_size evidence.1).
   specialize (head_strictL nonemptyL). specialize (head_strictR nonemptyR). lia. }
 pose proof (heads := earlier_neutrals Γ Δ h k _ selected smaller).
 destruct (template_model_reader wfΣ hNorm hInj model _ bareL T source_h)
   as [WL [sWL [exL [traceL [[sortL trace_boundL] readL]]]]].
 destruct (template_model_reader wfΣ hNorm hInj model _ bareR U source_k)
   as [WR [sWR [exR [traceR [[sortR trace_boundR] readR]]]]].
 assert (ready : forall Ξ W (query : template_head_task (Σ := Σ) Ξ W),
   template_head_task_size query < comparison_forest_size evidence.1 ->
   forall w, typing Σ Ξ W (tSort w) -> reader_head model Ξ W query.(head_task_end)).
 { intros Ξ W query lower w typed. apply (earlier_heads Ξ W query) with (v := w); [|exact typed].
   left. cbn [fst]. now rw template_task_forest_size. }
 pose proof (inferredL := readL (comparison_forest_size evidence.1) ltac:(lia) ready).
 pose proof (inferredR := readR (comparison_forest_size evidence.1) ltac:(lia) ready).
 rw shapeL shapeR.
 exact (template_split_ordinary_application_agreement wfΣ hInj hNorm declarations Γ Δ contexts
   (csize left) (csize right) evidence earlier_heads earlier_values h T args R walkL k U bs V walkR bounded
   (template_split_ordinary_head_not_app h bare_shapeL) (template_split_ordinary_head_not_app k bare_shapeR)
   (template_split_ordinary_head_no_prefix h bare_shapeL) (template_split_ordinary_head_no_prefix k bare_shapeR)
   nonemptyL nonemptyR (template_split_ordinary_source_stopped h args bare_shapeL nonemptyL)
   (template_split_ordinary_source_stopped k bs bare_shapeR nonemptyR) heads inferredL inferredR contexts).
Qed.
End SourceAgreement.

Definition template_split_ordinary_applications t u : bool :=
 isApp t && isApp u && template_split_application_head (head t) && template_split_application_head (head u).

Section Dispatch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Let body := @template_split_body declarations (template_universes Σ) backend.

Theorem template_split_ordinary_spines_agreement Γ Δ t u evidence
 (applications : template_split_ordinary_applications t u = true)
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall v, Σ ⨾ Ξ ⊢ V : tSort v ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 unfold template_split_ordinary_applications in applications.
 apply andb_true_iff in applications as [applications ordinaryR].
 apply andb_true_iff in applications as [applications ordinaryL].
 apply andb_true_iff in applications as [appliedL appliedR].
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 apply (template_split_certified_ordinary_spines_agreement wfΣ hInj hNorm translated
   Γ Δ t u n m A B s r left right ordinaryL ordinaryR appliedL appliedR evidence);
   [|exact earlier_heads|exact earlier_values|exact earlier_neutrals].
 rw forest. change (certified_derivation_size _ left + certified_derivation_size _ right <=
   certified_derivation_size _ left + (certified_derivation_size _ right + 0)). lia.
Qed.
End Dispatch.
End TemplateConversionTwoContextsOrdinarySpines.

(** * [TemplateConversionTwoContextsNeutralCoverage] *)
Module TemplateConversionTwoContextsNeutralCoverage.
Arguments existT {A P}.
(** Every retained neutral has a supported outer shape. Application spines
    have either an ordinary head or a fixpoint head. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsApplications TemplateConversionTwoContextsOrdinarySpines TemplateConversionTwoContextsRecursiveSpines TemplateConversionTwoContextsFixAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypes TemplateConversionSplitTypes.TemplateConversionTwoContextsCaseScrutinees TemplateConversionTwoContextsCases TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_simple_neutrals (t u : term) : bool :=
 match template_split_atomic_neutral_tag t, template_split_atomic_neutral_tag u with
 | Some _, Some _ => true | _, _ => false end.

Lemma template_split_application_families t u
 (appliedL : isApp t = true) (appliedR : isApp u = true)
 (sourceL : template_source_neutral_type_head t)
 (sourceR : template_source_neutral_type_head u) :
 template_split_applied_head_mismatch t u = true \/
 template_split_applied_fixpoints t u = true \/ template_split_ordinary_applications t u = true.
Proof.
 unfold template_source_neutral_type_head, head in sourceL, sourceR.
 unfold template_split_applied_head_mismatch, template_split_applied_fixpoints,
   template_split_ordinary_applications, head.
 rw appliedL appliedR. cbn [andb].
 destruct (decompose_app t) as [h args] eqn:left_shape.
 destruct (decompose_app u) as [k bs] eqn:right_shape.
 pose proof (decompose_app_nonnil t h args appliedL left_shape) as nonemptyL.
 pose proof (decompose_app_nonnil u k bs appliedR right_shape) as nonemptyR.
 destruct args as [|a args]; [contradiction|]. destruct bs as [|b bs]; [contradiction|].
 cbn [fst] in sourceL, sourceR |- *.
 destruct h; try contradiction sourceL; destruct k; try contradiction sourceR.
 all: try solve [right; right; reflexivity | right; left; reflexivity].
 all: left; reflexivity.
Qed.

Definition template_split_neutral_outer_shape (t : term) : Prop :=
 match t with
 | tRel _ | tConst _ _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _
 | tProj _ _ _ _ _ | tFix _ _ => True
 | _ => False end.

Lemma template_split_source_neutral_outer t
 (source : template_source_neutral_type_head t) : template_split_neutral_outer_shape t.
Proof. destruct t; exact I || contradiction source. Qed.

Theorem template_split_retained_neutrals_covered {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence) :
 template_split_neutral_metadata_mismatch t u = true \/
 template_split_applied_head_mismatch t u = true \/
 template_split_bare_fixpoints t u = true \/ template_split_case_heads t u = true \/
 template_split_applied_fixpoints t u = true \/
 template_split_simple_neutrals t u = true \/ template_split_ordinary_applications t u = true.
Proof.
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 destruct (template_split_retained_neutral_stop _ left) as [stoppedL _].
 destruct (template_split_retained_neutral_stop _ right) as [stoppedR _].
 pose proof (template_certified_source_neutral_head _ _ stoppedL) as sourceL.
 pose proof (template_certified_source_neutral_head _ _ stoppedR) as sourceR.
 pose proof (template_split_source_neutral_outer _ sourceL) as outerL.
 pose proof (template_split_source_neutral_outer _ sourceR) as outerR.
 destruct (template_split_neutral_metadata_mismatch t u) eqn:metadata; [now left|right].
 destruct t; try contradiction outerL; destruct u; try contradiction outerR.
 all: try discriminate metadata.
 all: try solve [repeat first [left; reflexivity | right]].
 destruct (template_split_application_families (tApp na sA sB t1 t2 t3 t4)
   (tApp na0 sA0 sB0 u1 u2 u3 u4) eq_refl eq_refl sourceL sourceR)
   as [mixed|[recursive|ordinary]].
 - now left.
 - right; right; right; now left.
 - right; right; right; right; now right.
Qed.
End TemplateConversionTwoContextsNeutralCoverage.

From Equations.Prop Require DepElim.
Module TemplateConversionTwoContextsLiterals.
Arguments existT {A P}.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch TemplateConversionFoundations.TemplateConversionTranslation PartialFixpoint.
Import Util Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Import DepElim.
Import PCUICConversionCongruence.
Import PCUICNormalForms.
Import TemplateConversionTwoContextsOpaqueValues.

Record template_split_prim_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_prim_left : prim_val;
 split_prim_right : prim_val;
 split_prim_left_shape : parent.(origin_request).(problem_left) = tPrim split_prim_left;
 split_prim_right_shape : parent.(origin_request).(problem_right) = tPrim split_prim_right;
 split_prim_positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥;
 split_prim_own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥
}.

Definition template_split_prim_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_prim_frame parent).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
   | tPrim p => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
   | tPrim p' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison))).
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 exact (Some {| split_prim_left := p; split_prim_right := p'; split_prim_left_shape := left_shape;
   split_prim_right_shape := right_shape; split_prim_positive := positive; split_prim_own_positive := own_positive |}).
Defined.

Section Literals.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_prim_values_agreement Γ Δ A A' au au' vs0 ws0
 (child : forall v w, In v vs0 -> In w ws0 -> exists answer,
   graph body (split_compare (trans_local Γ) (trans A) (sType au) (trans_local Δ) (trans A') (sType au') (trans v) (trans w)) (Some answer) /\
   (answer = true <-> ∥ Σ ⨾ Γ ⊢ v ≡ w : A ∥)) :
 forall vs ws, (forall v, In v vs -> In v vs0) -> (forall w, In w ws -> In w ws0) ->
 exists answer, exec (TemplateSplit.compare_list
   (TemplateSplit.compare (trans_local Γ) (trans A) (sType au) (trans_local Δ) (trans A') (sType au'))
   (map trans vs) (map trans ws)) (Some answer) /\
 (answer = true <-> ∥ All2 (fun v w => Σ ⨾ Γ ⊢ v ≡ w : A) vs ws ∥).
Proof.
 induction vs as [|v vs IH]; intros [|w ws] inv inw; cbn [map TemplateSplit.compare_list].
 - exists true. split; [unfold TemplateSplit.pure; constructor|]. split; [intros _; exact (sq All2_nil)|reflexivity].
 - exists false. split; [unfold TemplateSplit.pure; constructor|]. split; [discriminate|intros [h]; depelim h].
 - exists false. split; [unfold TemplateSplit.pure; constructor|]. split; [discriminate|intros [h]; depelim h].
 - destruct (child v w (inv v (or_introl eq_refl)) (inw w (or_introl eq_refl))) as [a [ga ca]].
   destruct (IH ws (fun x h => inv x (or_intror h)) (fun x h => inw x (or_intror h))) as [b [gb cb]].
   exists (if a then b else false). split.
   + unfold TemplateSplit.and_then. eapply template_backend_bind; [apply template_backend_compare; exact ga|].
     destruct a; [exact gb|unfold TemplateSplit.pure; constructor].
   + destruct a.
     * split.
       -- intro e. destruct (proj1 ca eq_refl) as [hv]. destruct (proj1 cb e) as [hs]. exact (sq (All2_cons hv hs)).
       -- intros [h]. depelim h. apply (proj2 cb). match goal with t : All2 _ vs ws |- _ => exact (sq t) end.
     * split; [discriminate|]. intros [h]. depelim h. match goal with c : convSpec0 _ _ _  v w _ |- _ => discriminate (proj2 ca (sq c)) end.
Qed.

Lemma template_split_prim_neutral_agreement (parent : origin_view_problem (Σ := Σ)) p p'
 (left_shape : parent.(origin_request).(problem_left) = tPrim p)
 (right_shape : parent.(origin_request).(problem_right) = tPrim p')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (shortcut : template_partial_shortcut (trans (tPrim p)) (trans (tPrim p')) = false)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations
   parent.(origin_request).(problem_context) parent.(request_origin).(origin_context) (tPrim p) (tPrim p').
Proof.
 intro contexts.
 set (Γ := parent.(origin_request).(problem_context)) in *.
 set (Δ := parent.(request_origin).(origin_context)) in *.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rw left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rw right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rw right_shape in own.
 assert (graphN : forall answer,
   exec (TemplateSplit.neutral_step declarations (template_universes Σ) (trans_local Γ) (trans_local Δ) (trans (tPrim p)) (trans (tPrim p'))) (Some answer) ->
   graph body (split_neutral (trans_local Γ) (trans_local Δ) (trans (tPrim p)) (trans (tPrim p'))) (Some answer)).
 { intros answer step. apply (orec_returns_graph body (split_neutral _ _ _ _)). template_split_unfold backend. exact step. }
 assert (agree_inv : forall p'', ∥ declarative_neutral_agree Σ Γ (tPrim p) (tPrim p'') ∥ ->
   ∥ conv_prims (fun Δ t u A => convSpec0 typing Σ Δ  t u A) (compare_universe Σ Conv) Γ p p'' ∥).
 { intros p'' [agree]. destruct (declarative_neutral_prim_left agree) as [q [e prims]]. injection e as e. subst q. exact (sq prims). }
 destruct p as [tag m]; destruct m as [i|fl|st|a]; destruct p' as [tag' m']; destruct m' as [i'|fl'|st'|a'].
 all: unfold TemplateSplit.neutral_step in graphN; rw shortcut in graphN.
 all: repeat match goal with
   | h : context [trans (tPrim (primInt; primIntModel ?x))] |- _ => change (trans (tPrim (primInt; primIntModel x))) with (Ast.tInt x) in h
   | h : context [trans (tPrim (primFloat; primFloatModel ?x))] |- _ => change (trans (tPrim (primFloat; primFloatModel x))) with (Ast.tFloat x) in h
   | h : context [trans (tPrim (primString; primStringModel ?x))] |- _ => change (trans (tPrim (primString; primStringModel x))) with (Ast.tString x) in h
   | h : context [trans (tPrim (primArray; primArrayModel ?x))] |- _ =>
       change (trans (tPrim (primArray; primArrayModel x))) with (Ast.tArray x.(array_universe) (List.map trans x.(array_value)) (trans x.(array_default)) (trans x.(array_type))) in h
   end.
 all: cbv beta iota in graphN.
 all: try solve [exists false; split; [apply graphN; unfold TemplateSplit.pure; constructor|];
   split; [discriminate|]; intros _ agree; destruct (agree_inv _ agree) as [prims]; depelim prims].
 1: { exists (eqb i i'). split; [apply graphN; unfold TemplateSplit.pure; constructor|]. split.
      - intro e. apply ReflectEq.eqb_eq in e. subst i'. intros A B hA hB. exact (prim_refl_conversion (sq hA)).
      - intros e agree. destruct (agree_inv _ agree) as [prims]. depelim prims. rw ReflectEq.eqb_refl in e. discriminate e. }
 1: { exists (eqb fl fl'). split; [apply graphN; unfold TemplateSplit.pure; constructor|]. split.
      - intro e. apply ReflectEq.eqb_eq in e. subst fl'. intros A B hA hB. exact (prim_refl_conversion (sq hA)).
      - intros e agree. destruct (agree_inv _ agree) as [prims]. depelim prims. rw ReflectEq.eqb_refl in e. discriminate e. }
 1: { exists (eqb st st'). split; [apply graphN; unfold TemplateSplit.pure; constructor|]. split.
      - intro e. apply ReflectEq.eqb_eq in e. subst st'. intros A B hA hB. exact (prim_refl_conversion (sq hA)).
      - intros e agree. destruct (agree_inv _ agree) as [prims]. depelim prims. rw ReflectEq.eqb_refl in e. discriminate e. }
 unfold TemplateSplit.and_then in graphN.
 rw (TemplateConversionFoundations.TemplateConversionCase.template_universes_instance_eqb Σ [a.(array_universe)] [a'.(array_universe)]) in graphN.
 cbn [normal_form_eqb normal_instance] in graphN.
 destruct (normal_universe_eqb Σ a.(array_universe) a'.(array_universe)) eqn:eU.
 2: { exists false. split.
      - apply graphN. cbn [andb]. eapply template_backend_bind; [unfold TemplateSplit.pure; constructor|].
        cbv beta iota. unfold TemplateSplit.pure. constructor.
      - split; [discriminate|]. intros _ agree. destruct (agree_inv _ agree) as [prims]. depelim prims.
        match goal with h : eq_universe _ _ _ |- _ =>
          apply (proj2 (normal_universe_eqb_spec _ _ _)) in h; rw h in eU; discriminate eU end. }
 cbn [andb] in graphN.
 assert (supported : origin_forest_supported parent). { apply sq. exists evidence.1. exact (proj1 represented). }
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 assert (traceL : ∥ C.whred Σ Γ parent.(origin_request).(problem_left) (tPrim (primArray; primArrayModel a)) ∥).
 { rw -left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (traceR : ∥ C.whred Σ Δ parent.(origin_request).(problem_right) (tPrim (primArray; primArrayModel a')) ∥).
 { rw -right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (select : forall q (o : view_problem_origin q),
   prim_array_request_component Γ a q -> prim_array_origin_component Δ a' q o ->
   origin_forest_lt {| origin_request := q; request_origin := o |} parent).
 { intros q o left right. apply (origin_forest_components_lower _ parent supported).
   - exact (retained_prim_array_component_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
       parent.(origin_request) a value nonproof positive traceL left_supported q left).
   - exact (retained_prim_array_component_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
       (origin_problem parent.(request_origin)) a' value own_nonproof own_positive traceR right_supported
       (origin_problem o) (prim_array_origin_component_intrinsic _ _ _ _ right)). }
 assert (childOf : forall q (o : view_problem_origin q), prim_array_request_component Γ a q ->
   prim_array_origin_component Δ a' q o -> template_split_value_agreement declarations {| origin_request := q; request_origin := o |}).
 { intros q o left right. destruct (select q o left right) as [_ sel].
   destruct (sel evidence.1 (proj1 represented)) as [forest [selected smaller]].
   refine (earlier _ (forest, 0) _ (conj selected eq_refl) (or_introl smaller)).
   destruct left as [e|[e|[v [_ e]]]]; injection e; intros; assumption. }
 destruct (prim_hyps_of (sq wfΣ) ht) as [[c [cd [hc [hd [hinv [hyps _]]]]]]]. depelim hyps.
 match goal with h : typing _ _ (array_type a) _ |- _ => rename h into htyL end.
 match goal with h : typing _ _ (array_default a) _ |- _ => rename h into hdefL end.
 match goal with h : All _ (array_value a) |- _ => rename h into hvalL end.
 match goal with h : wf_universe Σ (array_universe a) |- _ => rename h into wflL end.
 destruct (prim_hyps_of (sq wfΣ) hu) as [[c' [cd' [hc' [hd' [hinv' [hyps' _]]]]]]]. depelim hyps'.
 match goal with h : typing _ _ (array_type a') _ |- _ => rename h into htyR end.
 match goal with h : typing _ _ (array_default a') _ |- _ => rename h into hdefR end.
 match goal with h : All _ (array_value a') |- _ => rename h into hvalR end.
 destruct (prim_hyps_of (sq wfΣ) own) as [[c'' [cd'' [hc'' [hd'' [hinv'' [hyps'' _]]]]]]]. depelim hyps''.
 match goal with h : typing _ _ (array_type a') _ |- _ => rename h into htyO end.
 match goal with h : typing _ _ (array_default a') _ |- _ => rename h into hdefO end.
 match goal with h : All _ (array_value a') |- _ => rename h into hvalO end.
 match goal with h : wf_universe Σ (array_universe a') |- _ => rename h into wflO end.
 assert (wsL : wf_sort Σ (sType a.(array_universe))) by exact wflL.
 assert (wsO : wf_sort Σ (sType a'.(array_universe))) by exact wflO.
 pose (qT := {| problem_context := Γ; problem_left := a.(array_type); problem_right := a'.(array_type);
   problem_type := tSort (sType a.(array_universe)); problem_sort := Sort.super (sType a.(array_universe));
   problem_kind := CompareValue; problem_left_typed := sq htyL;
   problem_right_typed := retarget_sort (sq wfΣ) (sq htyR) (universe_eqb_sorts eU) wsL;
   problem_type_sorted := sort_of_sort_typing (typing_context (sq htyL)) wsL |}).
 pose (oT := @Build_view_problem_origin _ _ _ qT Δ (tSort (sType a'.(array_universe)))
   (Sort.super (sType a'.(array_universe))) (sq htyO)
   (sort_of_sort_typing (typing_context (sq htyO)) wsO)
   parent.(request_origin).(origin_contexts) eq_refl).
 destruct (childOf qT oT (or_introl eq_refl) (or_introl eq_refl)) as [ansT [graphT corrT]].
 cbn [trans origin_request request_origin problem_context problem_left problem_right problem_type problem_sort origin_context origin_type origin_sort qT oT] in graphT, corrT.
 destruct ansT.
 2: { exists false. split.
      - apply graphN. eapply template_backend_bind; [unfold TemplateSplit.pure; constructor|]. cbv beta iota.
        eapply template_backend_bind; [apply template_backend_compare; exact graphT|]. cbv beta iota.
        unfold TemplateSplit.pure. constructor.
      - split; [discriminate|]. intros _ agree. destruct (agree_inv _ agree) as [prims]. depelim prims.
        match goal with h : convSpec0 _ _ _  (array_type a) _ _ |- _ => discriminate (proj2 corrT (sq h)) end. }
 pose proof (proj1 corrT eq_refl) as convT.
 assert (hdefR' : ∥ typing Σ Γ a'.(array_default) a.(array_type) ∥).
 { destruct convT as [cT]. apply sq. exact (type_Conv Σ _ _ _ _ _ hdefR htyL (conv_Sym _ _ _  _ _ _ cT)). }
 assert (hvalR' : forall w, In w a'.(array_value) -> ∥ typing Σ Γ w a.(array_type) ∥).
 { intros w hw. destruct convT as [cT]. destruct (All_In _ _ _ hw hvalR) as [tw]. apply sq.
   exact (type_Conv Σ _ _ _ _ _ tw htyL (conv_Sym _ _ _  _ _ _ cT)). }
 pose (qD := {| problem_context := Γ; problem_left := a.(array_default); problem_right := a'.(array_default);
   problem_type := a.(array_type); problem_sort := sType a.(array_universe); problem_kind := CompareValue;
   problem_left_typed := sq hdefL; problem_right_typed := hdefR'; problem_type_sorted := sq htyL |}).
 pose (oD := @Build_view_problem_origin _ _ _ qD Δ (a'.(array_type)) (sType a'.(array_universe)) (sq hdefO) (sq htyO) (parent.(request_origin).(origin_contexts)) eq_refl).
 destruct (childOf qD oD (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as [ansD [graphD corrD]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort origin_context origin_type origin_sort qD oD] in graphD, corrD.
 destruct ansD.
 2: { exists false. split.
      - apply graphN. eapply template_backend_bind; [unfold TemplateSplit.pure; constructor|]. cbv beta iota.
        eapply template_backend_bind; [apply template_backend_compare; exact graphT|]. cbv beta iota.
        eapply template_backend_bind; [apply template_backend_compare; exact graphD|]. cbv beta iota.
        unfold TemplateSplit.pure. constructor.
      - split; [discriminate|]. intros _ agree. destruct (agree_inv _ agree) as [prims]. depelim prims.
        match goal with h : convSpec0 _ _ _  (array_default a) _ _ |- _ => discriminate (proj2 corrD (sq h)) end. }
 pose proof (proj1 corrD eq_refl) as convD.
 assert (childV : forall v w, In v a.(array_value) -> In w a'.(array_value) -> exists answer,
   graph body (split_compare (trans_local Γ) (trans a.(array_type)) (sType a.(array_universe)) (trans_local Δ)
     (trans a'.(array_type)) (sType a'.(array_universe)) (trans v) (trans w)) (Some answer) /\
   (answer = true <-> ∥ convSpec0 typing Σ Γ  v w a.(array_type) ∥)).
 { intros v w hv hw. destruct (All_In _ _ _ hv hvalL) as [tv]. destruct (All_In _ _ _ hw hvalO) as [tw].
   pose (qV := {| problem_context := Γ; problem_left := v; problem_right := w; problem_type := a.(array_type);
     problem_sort := sType a.(array_universe); problem_kind := CompareValue; problem_left_typed := sq tv;
     problem_right_typed := hvalR' w hw; problem_type_sorted := sq htyL |}).
   pose (oV := @Build_view_problem_origin _ _ _ qV Δ (a'.(array_type)) (sType a'.(array_universe)) (sq tw) (sq htyO) (parent.(request_origin).(origin_contexts)) eq_refl).
   exact (childOf qV oV (or_intror (or_intror (ex_intro _ v (conj hv eq_refl))))
     (or_intror (or_intror (ex_intro _ w (conj hw eq_refl))))). }
 destruct (template_split_prim_values_agreement Γ Δ a.(array_type) a'.(array_type) a.(array_universe) a'.(array_universe)
   a.(array_value) a'.(array_value) childV a.(array_value) a'.(array_value) (fun _ h => h) (fun _ h => h)) as [ansV [graphV corrV]].
 exists ansV. split.
 - apply graphN. eapply template_backend_bind; [unfold TemplateSplit.pure; constructor|]. cbv beta iota.
   eapply template_backend_bind; [apply template_backend_compare; exact graphT|]. cbv beta iota.
   eapply template_backend_bind; [apply template_backend_compare; exact graphD|]. cbv beta iota.
   exact graphV.
 - split.
   + intro e. destruct (proj1 corrV e) as [cV]. intros A B hA hB.
     destruct (prim_array_conversion (sq wfΣ) ht hu eU convT convD (sq cV)) as [conv].
     exact (sq (PCUICNormalSound.conversion_retype wfΣ conv hA)).
   + intros e agree. destruct (agree_inv _ agree) as [prims]. depelim prims.
     match goal with h : All2 _ (array_value a) (array_value a') |- _ => rw (proj2 corrV (sq h)) in e end. discriminate e.
Qed.

Theorem template_split_prim_frame_agreement (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_prim_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement.template_split_value_agreement declarations parent.
Proof.
 destruct frame as [p p' left_shape right_shape positive own_positive].
 apply (template_split_positive_opaque_value_agreement wfΣ hInj hHeads hNorm hComparison translated
   parent evidence represented value nonproof positive own_positive); [| | |exact earlier_heads].
 - rw left_shape. exact (sq (doh_prim Σ _ _)).
 - rw right_shape. exact (sq (doh_prim Σ _ _)).
 - rw left_shape right_shape.
   apply (template_split_prim_neutral_agreement parent p p' left_shape right_shape value nonproof positive own_positive
     evidence represented); [|exact earlier].
   rw -left_shape -right_shape. exact shortcut.
Qed.
End Literals.

End TemplateConversionTwoContextsLiterals.

Export TemplateConversionTwoContextsCases TemplateConversionTwoContextsCofixAgreement TemplateConversionTwoContextsRecursiveAgreement TemplateConversionTwoContextsRecursiveSpines TemplateConversionTwoContextsCofixSpines TemplateConversionTwoContextsOpaqueValues TemplateConversionTwoContextsConstructorMismatch TemplateConversionTwoContextsFunctionAgreement TemplateConversionTwoContextsValueTypeReduction TemplateConversionTwoContextsValueReduction TemplateConversionTwoContextsEtaCoverage TemplateConversionTwoContextsFixAgreement TemplateConversionTwoContextsFunctionReduction TemplateConversionTwoContextsOrdinarySpines TemplateConversionTwoContextsNeutralCoverage TemplateConversionTwoContextsLiterals.
