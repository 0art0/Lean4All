(* Distributed under the terms of the MIT license. *)
(** Worker and term agreement, weak-head simulation and the verdict theorems of the fuelled checker.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp PCUICInduction PCUICSize.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateMetadataCompleteness.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.

(** * [TemplateConversionWorkerPositive] *)
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness PCUICConversionCongruence TemplateConversionAgreements.
Module TemplateConversionWorkerPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for weak-head comparison steps. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.

Section CompareReadyHeads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Lemma template_compare_ready_sorts {Γ sa sb T U}
 (left : typing Σ Γ (tSort sa) T) (right : typing Σ Γ (tSort sb) U)
 (computed : (template_constraint_universes Σ).(template_sort_compare) sa sb = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tSort sa) (tSort sb) T ∥.
Proof.
 change (Some (normal_sort_eqb Σ sa sb) = Some true) in computed.
 injection computed as accepted. apply normal_sort_eqb_spec in accepted.
 apply sq. eapply conv_retarget; [|exact left].
 eapply cumul_Sort; [exact (typing_wf_local left)| | |exact accepted].
 - exact (conv_boundary_Sort_wf left).
 - exact (conv_boundary_Sort_wf right).
Qed.

End CompareReadyHeads.

End TemplateConversionWorkerPositive.

From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.

(** * [TemplateConversionPositiveHeadAgreement] *)
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICSafeConversionView PCUICSafeConversionHeadComparison PCUICConstructorComparison.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.
Module TemplateConversionPositiveHeadAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative head agreement at positive types. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.

Import TemplateConversionAgreements.TemplateConversionArgumentTypes TemplateConversionAgreements.TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.

Import TemplateConversionAgreements.TemplateConversionGlobalPositive.
Import PCUICSubstCongr.

Import TemplateConversionAgreements.TemplateConversionHeadAgreement PCUICSafeConversionView PCUICSafeConversionHeadComparison PCUICConstructorComparison.
Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification PCUICConstructorObserver.
Module C := TypingCertificates.
Section PositiveHeads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_positive_not_lambda {Γ t A s}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (positive : declarative_positive_type Σ Γ A) : isLambda t = false.
Proof.
 destruct t; try reflexivity. exfalso.
 pose proof (principal := template_source_head_typing wfΣ typed (head_Lambda Σ Γ na sA sB t1 t2 t3)).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sp sorted_product].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ principal typed sorted_product).
 destruct (positive_type_head (sq wfΣ) (sq positive)) as [[normalA] [not_product not_record]].
 destruct (property1_product_left hInj Γ Conv na sA sB t1 t2 A sp s sp
   (C.dn_whnf_prod Σ Γ na sA sB t1 t2) normalA sorted_product sorted types)
   as [na' [sa' [sb' [X [Y [shape rest]]]]]]. subst A. contradiction.
Qed.

Lemma template_whnf_high_tag_opaque {Γ t A s}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (positive : declarative_positive_type Σ Γ A)
 (normal : C.whnf Σ Γ t) (tag : 5 <= source_head_tag t) :
 ∥ declarative_opaque_head Σ Γ t ∥.
Proof.
 pose proof (not_lambda := template_positive_not_lambda typed sorted positive).
 depelim normal; cbn [source_head_tag] in tag; try lia; try discriminate not_lambda.
 - sq. now apply doh_neutral.
 - sq. change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])).
   apply doh_cofix.
 - sq. apply doh_cofix.
Qed.

Lemma template_positive_opaque_agreement {Γ t u A s}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) (positive : declarative_positive_type Σ Γ A)
 (normal_left : C.whnf Σ Γ t) (normal_right : C.whnf Σ Γ u)
 (opaque : declarative_opaque_head Σ Γ t)
 (converted : cumulSpec0 typing Σ Γ Conv t u A) :
 ∥ template_declarative_head_agree Σ Γ t u ∥.
Proof.
 pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ t u A s (sq left) (sq right) (sq sorted) nonproof (sq positive)
   (sq normal_left) (sq normal_right) (sq converted)).
 assert (high : 5 <= source_head_tag t).
 { destruct opaque.
   - rw (neutral_source_head_tag _ _ w). lia.
   - rw cofix_source_head_tag. lia. }
 rw tags in high.
 destruct (template_whnf_high_tag_opaque right sorted positive normal_right high) as [opaque_right].
 sq. apply tdha_neutral.
 exact (comparison_neutral_injectivity hComparison Γ t u A positive opaque opaque_right converted).
Qed.

Lemma template_positive_constructor_type {Γ ind k inst args A s md id cd}
 (declared : declared_constructor Σ (ind,k) md id cd)
 (typed : typing Σ Γ (tConstruct ind k inst args) A) (sorted : typing Σ Γ A (tSort s))
 (normalA : C.whnf Σ Γ A) : ∥ ∑ u params, A = tInd ind u params ∥.
Proof.
 destruct (constructor_at_parameterized_family (wfΣ := wfΣ) declared typed)
   as [instance [count principal]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sp sorted_family].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ principal typed sorted_family).
 destruct (property1_ind_left hInj Γ Conv ind inst _ A sp s sp
   (C.dn_whnf_ind Σ Γ _ _ _) normalA sorted_family sorted types)
   as [u [params [md' [id' [shape rest]]]]]. sq. exists u, params. exact shape.
Qed.

Lemma template_positive_constructor_agreement {Γ ind k inst args u A s md id cd}
 (declared : declared_constructor Σ (ind,k) md id cd)
 (left : typing Σ Γ (tConstruct ind k inst args) A) (right : typing Σ Γ u A)
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (positive : declarative_positive_type Σ Γ A) (normal_right : C.whnf Σ Γ u)
 (converted : cumulSpec0 typing Σ Γ Conv (tConstruct ind k inst args) u A) :
 ∥ template_declarative_head_agree Σ Γ (tConstruct ind k inst args) u ∥.
Proof.
 destruct (positive_type_head (sq wfΣ) (sq positive)) as [[normalA] [not_product not_record]].
 destruct (template_positive_constructor_type declared left sorted normalA) as [[target_inst [params shape]]]. subst A.
 assert (nonrecord : eta_record id = false) by (exact (not_record _ _ _ _ _ eq_refl (proj1 declared))).
 pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ _ u _ s (sq left) (sq right) (sq sorted) nonproof (sq positive)
   (sq (C.dn_whnf_construct Σ Γ _ _ _ _)) (sq normal_right) (sq converted)).
 change (4 = source_head_tag u) in tags. symmetry in tags.
 destruct (source_constructor_tag_shape u tags) as [other_ind [other_k [other_inst [other_args shape]]]]. subst u.
 destruct (typed_constructor_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ _ (sq right))
   as [family [md' [id' [cd' other_declared]]]]. subst other_ind.
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared))
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 other_declared))) as [same_md same_id].
 subst md' id'.
 assert (same_index : other_k = k).
 { destruct (Nat.eq_dec other_k k) as [same|different]; [exact same|]. exfalso.
   exact (distinct_constructors_refuted (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     eq_refl eq_refl declared other_declared nonrecord ltac:(congruence) nonproof
     (sq left) (sq right) (sq sorted) (sq converted)). }
 subst other_k.
 pose proof (left_instance := constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ left).
 pose proof (right_instance := constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ right).
 apply normal_instance_eqb_spec in left_instance. apply normal_instance_eqb_spec in right_instance.
 assert (instances : cmp_universe_instance (compare_universe Σ Conv) inst other_inst).
 { etransitivity; [exact left_instance|now symmetry]. }
 destruct (construct_arguments_conversion_inverse (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   eq_refl eq_refl declared nonrecord nonproof (sq left) (sq right) (sq sorted) (sq converted)) as [arguments].
 sq. apply tdha_constructor; [exact instances|].
 eapply All2_impl; [exact (cumul_ctx_inst_All2 arguments)|]. intros a b [T [compared typed]]. now exists T.
Qed.

Lemma template_nonproduct_type_shape {Γ A s}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (normal : C.whnf Σ Γ A)
 (not_product : match trans A with Ast.tProd _ _ _ => False | _ => True end) :
 ∥ declarative_positive_type Σ Γ A ∥ \/
 ∥ ∑ ind inst params md id cd, (A = tInd ind inst params) *
     (declared_constructor Σ (ind,0) md id cd * (eta_record id = true)) ∥.
Proof.
 destruct (typed_type_head_certificate (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ A s (sq sorted) (sq normal)) as [[n certificate]].
 unfold C.deep_type_whnf in certificate. depelim certificate.
 - left. sq. apply dpt_sort.
 - contradiction not_product.
 - destruct (eta_record idecl) eqn:record.
   + destruct (eta_record_inv record) as [cd [constructors rest]].
     right. sq. exists i, u, args, mdecl, idecl, cd. split; [reflexivity|].
     split; [split; [exact d|now rw constructors]|exact record].
   + left. sq. eapply dpt_ind; [exact d|exact record|].
     apply normal_sort_eqb_spec in e.
     pose proof (same := PCUICNormalComplete.compare_sort_is_prop Conv _ _ e).
     assert (relevant : Sort.is_sprop (subst_instance_sort u idecl.(ind_sort)) = false).
     { change (Sort.is_sprop s = Sort.is_sprop (subst_instance_sort u idecl.(ind_sort))) in same.
       congruence. }
     change (isSortRel (subst_instance_sort u idecl.(ind_sort)) Relevant).
     destruct (subst_instance_sort u idecl.(ind_sort)); try discriminate relevant; reflexivity.
 - left. sq. eapply dpt_neutral; [exact certificate1|exact sorted|].
   destruct s; try discriminate nonproof; reflexivity.
Qed.
End PositiveHeads.
End TemplateConversionPositiveHeadAgreement.

(** * [TemplateConversionWorkerAgreement] *)
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
Module TemplateConversionWorkerAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Completeness on returned results for weak-head comparison steps. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.

Import TemplateConversionWorkerPositive TemplateConversionAgreements.TemplateConversionGlobalAgreement.
Section ReadyHeadAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Lemma template_compare_ready_sorts_agree {Γ sa sb T U answer}
 (left : typing Σ Γ (tSort sa) T) (right : typing Σ Γ (tSort sb) U)
 (converted : cumulSpec0 typing Σ Γ Conv (tSort sa) (tSort sb) T)
 (computed : (template_constraint_universes Σ).(template_sort_compare) sa sb = Some answer) : answer = true.
Proof.
 pose proof (canonical := type_Sort Σ Γ sa (typing_wf_local left) (conv_boundary_Sort_wf left)).
 pose proof (other := type_Sort Σ Γ sb (typing_wf_local right) (conv_boundary_Sort_wf right)).
 pose proof (at_sort := conv_retarget (wfΣ := wfΣ) converted canonical).
 pose proof (equal := property1_sort hInj Γ Conv sa sb (Sort.super sa) (Sort.super sb) (Sort.super sa)
   (TypingCertificates.dn_whnf_sort Σ Γ sa) (TypingCertificates.dn_whnf_sort Σ Γ sb) canonical other at_sort).
 change (Some (normal_sort_eqb Σ sa sb) = Some answer) in computed.
 assert (accepted : normal_sort_eqb Σ sa sb = true) by (now apply normal_sort_eqb_spec).
 rw accepted in computed. now injection computed.
Qed.
End ReadyHeadAgreement.

Import TemplateConversionAgreements.TemplateConversionHeadAgreement PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction.

End TemplateConversionWorkerAgreement.

(** * [TemplateConversionOpaqueHeads] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionOpaqueHeads.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Opaque variable and constant leaves of evaluated Template heads. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionSimulations.TemplateConversionApplication TemplateConversionSimulations.TemplateConversionReduction TemplateSyntaxEquality.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Fixpoint template_head_opaque_leaves (declarations : Ast.Env.global_declarations) (Γ : Ast.Env.context) (t : Ast.term) : Prop :=
 match t with
 | Ast.tRel k => option_map TemplateBasicAst.decl_body (nth_error Γ k) = Some None
 | Ast.tConst kn _ => exists cb, template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb) /\ cb.(Ast.Env.cst_body) = None
 | Ast.tApp f _ => template_head_opaque_leaves declarations Γ f
 | Ast.tProj _ c => template_head_opaque_leaves declarations Γ c
 | _ => True
 end.

Lemma template_opaque_leaves_mkApps declarations Γ t args
 (opaque : template_head_opaque_leaves declarations Γ t) :
 template_head_opaque_leaves declarations Γ (Ast.mkApps t args).
Proof. destruct args, t; exact opaque. Qed.

Section OpaqueApplication.
Context (declarations : Ast.Env.global_declarations)
 (reduce : Ast.Env.context -> Ast.term -> option Ast.term).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_opaque_leaves declarations Γ result.

Lemma template_application_step_opaque Γ f args result
 (opaque : template_head_opaque_leaves declarations Γ f)
 (computed : template_application_step reduce Γ f args = Some result) :
 template_head_opaque_leaves declarations Γ result.
Proof.
 destruct f;
   try (match type of opaque with template_head_opaque_leaves _ _ ?f =>
     change (Some (Ast.mkApps f args) = Some result) in computed;
     injection computed as <-; now apply template_opaque_leaves_mkApps end).
 - destruct args as [|a args]; [injection computed as <-; exact I|].
   exact (reductions _ _ _ computed).
 - cbn [template_application_step] in computed.
   destruct (template_unfold false mfix idx) as [[rarg body]|]; [|discriminate].
   destruct (nth_error args rarg) as [arg|].
   2:{ injection computed as <-. apply template_opaque_leaves_mkApps. exact I. }
   destruct (template_fix_relevance mfix idx) as [[]|]; [|injection computed as <-; (apply template_opaque_leaves_mkApps; exact I)|discriminate].
   destruct (reduce Γ arg) as [arg'|]; [|discriminate].
   destruct (AstUtils.decompose_app arg') as [h values].
   destruct h; try (injection computed as <-; apply template_opaque_leaves_mkApps; exact I).
   exact (reductions _ _ _ computed).
Qed.
End OpaqueApplication.

Import TemplateConversionFoundations.TemplateConversionHeadReduction.

Import config Universes.
Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
Import PCUICDeepNormal.
Import PCUICToTemplate.
Import TemplateConversionFoundations.TemplateConversionEnvironment.

Section OpaqueSourceLeaves.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_opaque_source_rel {Γ k}
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans (tRel k))) :
 PCUICDeepNormal.whne Σ Γ (tRel k).
Proof.
 apply PCUICDeepNormal.dn_whne_rel.
 change (option_map TemplateBasicAst.decl_body (nth_error (map trans_decl Γ) k) = Some None) in opaque.
 rw nth_error_map in opaque.
 destruct (nth_error Γ k) as [[na [body|] A s]|] eqn:selected; try discriminate opaque.
 reflexivity.
Qed.

Lemma template_opaque_source_constant {Γ kn inst A}
 (typed : typing Σ Γ (tConst kn inst) A)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans (tConst kn inst))) :
 ∥ PCUICDeepNormal.whne Σ Γ (tConst kn inst) ∥.
Proof.
 destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
 destruct opaque as [raw [lookup body]].
 rw (template_declared_constant wfΣ translated _ _ declared) in lookup.
 injection lookup as <-.
 change (option_map trans cb.(cst_body) = None) in body.
 assert (source_body : cb.(cst_body) = None).
 { destruct cb.(cst_body) as [value|] eqn:source; [discriminate body|reflexivity]. }
 sq. eapply PCUICDeepNormal.dn_whne_const; eassumption.
Qed.

Definition template_simple_source_head (t : term) : bool :=
 match t with
 | tRel _ | tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _ | tConst _ _
 | tInd _ _ _ | tConstruct _ _ _ _ | tFix _ _ | tCoFix _ _ => true
 | _ => false
 end.

Theorem template_simple_source_whnf {Γ t A}
 (typed : typing Σ Γ t A) (simple : template_simple_source_head t = true)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans t)) :
 ∥ PCUICDeepNormal.whnf Σ Γ t ∥.
Proof.
 destruct t; try discriminate simple;
   try solve [sq; first [apply PCUICDeepNormal.dn_whnf_sort | apply PCUICDeepNormal.dn_whnf_prod |
     apply PCUICDeepNormal.dn_whnf_lambda | apply PCUICDeepNormal.dn_whnf_ind |
     apply PCUICDeepNormal.dn_whnf_construct | apply PCUICDeepNormal.dn_whnf_cofix]].
 - sq. apply PCUICDeepNormal.dn_whnf_ne. exact (template_opaque_source_rel opaque).
 - destruct (template_opaque_source_constant typed opaque) as [neutral].
   sq. now apply PCUICDeepNormal.dn_whnf_ne.
 - sq. apply PCUICDeepNormal.dn_whnf_ne.
   destruct (unfold_fix mfix idx) as [[rarg body]|] eqn:unfolded.
   + change (PCUICDeepNormal.whne Σ Γ (mkApps (tFix mfix idx) [])).
     eapply PCUICDeepNormal.dn_whne_fix_short; [exact unfolded|]. destruct rarg; reflexivity.
   + now apply PCUICDeepNormal.dn_whne_fix_undef.
Qed.
End OpaqueSourceLeaves.
End TemplateConversionOpaqueHeads.

(** * [TemplateConversionWhnfSimulation] *)
Module TemplateConversionWhnfSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Kernel weak-head certificates for successful Template evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICDeepNormal.
Import TemplateConversionOpaqueHeads.

Definition template_whnf_origin {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t A raw : Type :=
 ∑ u, (trans u = raw) * (cumulSpec0 typing Σ Γ Conv t u A * PCUICDeepNormal.whnf Σ Γ u).

Section WhnfHeadSteps.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Lemma template_whnf_origin_self {Γ t A raw}
 (typed : typing Σ Γ t A) (normal : PCUICDeepNormal.whnf Σ Γ t) (erased : trans t = raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof. sq. exists t. exact (erased, (cumul_Refl typing Σ Γ Conv t A typed, normal)). Qed.

Lemma template_whnf_origin_simple_self {Γ t A raw}
 (typed : typing Σ Γ t A) (simple : template_simple_source_head t = true)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans t)) (erased : trans t = raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct (template_simple_source_whnf wfΣ translated typed simple opaque) as [normal].
 exact (template_whnf_origin_self typed normal erased).
Qed.

End WhnfHeadSteps.
End TemplateConversionWhnfSimulation.

(** * [TemplateConversionWhnfCaseShape] *)
From MetaRocq.SafeChecker Require PCUICCertifiedTypeComputation.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonEquivalence.
Module TemplateConversionWhnfCaseShape.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Irrelevant case shape from logical head normalization. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICDeepNormal.
Import TemplateConversionOpaqueHeads.

Import TemplateConversionAgreements.TemplateConversionSingleton PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Import PCUICSafeConversionView PCUICCertifiedHeadComputation.

Section IrrelevantCaseShape.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ).

Theorem template_relevant_irrelevant_case_shape {Γ ci p c brs T source_sort md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (irrelevant : id.(ind_relevance) = Irrelevant) :
 (id.(ind_ctors) = [] /\ brs = []) \/ ∥ D.irrelevant_case_data Σ Γ ci p c brs ∥.
Proof.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
   + right. sq. exact (computational_case_data wfΣ _ _ _ _ _ d).
   + left. split; [|exact e1].
     destruct (declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [same_md same_id].
     now rw -same_id.
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   all: try solve [exfalso; match goal with
     found : declared_inductive Σ ?ind ?md' ?id', relevant : ?id'.(ind_relevance) = Relevant |- _ =>
     exact (PCUICNormalComplete.relevance_absurd wfΣ found declared relevant irrelevant) end].
   all: try solve [right; sq; match goal with data : C.irrelevant_case_data _ _ _ _ _ _ |- _ =>
     exact (computational_case_data wfΣ _ _ _ _ _ data) end].
   all: exfalso; exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
Qed.
End IrrelevantCaseShape.

Import PCUICConversionCongruence.
Section RelevantCaseShape.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Theorem template_relevant_case_scrutinee_shape {Γ ci p c brs T source_sort md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (normal_c : D.whnf Σ Γ c) :
 ∥ D.whne Σ Γ c ∥ \/ ∥ ∑ k inst args, c = tConstruct ci.(ci_ind) k inst args ∥.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq typed)) as [[returned [scrutinee [side branches]]]].
 pose proof (certified_c := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_c _ scrutinee).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   + left. sq. exact (certified_whne_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ normal scrutinee).
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d.(C.ic_declared) relevant d.(C.ic_relevance)).
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d relevant e).
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   + right. sq. exists k, u0, args. reflexivity.
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d.(C.ic_declared) relevant d.(C.ic_relevance)).
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_c reduction1).
Qed.
End RelevantCaseShape.
End TemplateConversionWhnfCaseShape.

(** * [TemplateConversionWhnfApplication] *)
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
Module TemplateConversionWhnfApplication.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certificates for Template application evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.

Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.

Import PCUICSafeConversionView PCUICCertifiedHeadComputation PCUICCertifiedTypeComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
Module C := TypingCertificates.

Section ApplicationRelevance.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).
Lemma template_relevant_application_head {Γ na sa sb A B f a T s}
 (typed : typing Σ Γ (tApp na sa sb A B f a) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false) :
 ∑ sf, typing Σ Γ (tProd na sa sb A B) (tSort sf) * (Sort.is_sprop sf = false).
Proof.
 destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
 assert (cod_relevant : Sort.is_sprop sb = false).
 { destruct (Sort.is_sprop sb) eqn:proof; [|reflexivity].
   exfalso.
   pose proof (principal := template_source_head_typing wfΣ typed
      (head_App Σ Γ na sa sb A B f a)).
   eapply (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed principal).
   - exists s. split; [exact sorted|]. destruct s; try discriminate nonproof; reflexivity.
   - exists sb. split; [exact (substitution0 codomain argument)|].
     destruct sb; try discriminate proof; reflexivity. }
 exists (Sort.sort_of_product sa sb). split.
 - eapply type_Prod; eassumption.
 - destruct sa, sb; try discriminate cod_relevant; reflexivity.
Qed.

Lemma template_relevant_spine_head {Γ f args T s}
 (typed : typing Σ Γ (mkApps f args) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false) :
 ∥ ∑ C sf, typing Σ Γ f C * typing Σ Γ C (tSort sf) * (Sort.is_sprop sf = false) ∥.
Proof.
 induction args as [|a args ih] in f, T, s, typed, sorted, nonproof |- *.
 - sq. exists T, s. exact ((typed, sorted), nonproof).
 - destruct (ih (mkApp a f) T s typed sorted nonproof) as [[X [sx [[first first_sort] first_relevance]]]].
   destruct a as [na sa sb A B value].
   destruct (template_relevant_application_head first first_sort first_relevance) as [sf [product relevant]].
   sq. exists (tProd na sa sb A B), sf. exact ((annotated_app_head first, product), relevant).
Qed.
End ApplicationRelevance.

Section FixWhnfShape.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Lemma template_normalized_fix_argument_whnf {Γ ds idx args T s narg fn a}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false)
 (unfolded : unfold_fix ds idx = Some (narg, fn))
 (selected : nth_error args narg = Some a)
 (normal : D.whnf Σ Γ a.(aa_arg))
 (not_constructor : is_constructor narg (map aa_arg args) = false) :
 ∥ D.whnf Σ Γ (mkApps (tFix ds idx) args) ∥.
Proof.
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument domain].
 pose proof (certified_arg := ComputationalCertification.computational_derivation_certification wfΣ hInj normal _ argument).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction stopped]].
 unfold C.whred in reduction. depelim reduction.
 - sq. exact (certified_whnf_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ stopped typed).
 - exfalso.
   destruct (PCUICNormalComplete.normal_derivation_step_fix_cases _ reduction1
      ds idx args narg fn eq_refl unfolded) as [a' [found [relevance [constructor|[next step]]]]].
   + congruence.
   + rw selected in found. injection found as <-.
     exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_arg step).
Qed.
End FixWhnfShape.

Section FunctionHeadShape.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Lemma template_product_head_not_sort_or_product {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B)) :
 match f with tSort _ | tProd _ _ _ _ _ => False | _ => True end.
Proof.
 destruct (typing_head_chain typed) as [C [canonical chain]].
 pose proof (canonical_typed := template_source_head_typing wfΣ typed canonical).
 destruct f; try exact I.
 all: depelim canonical; exfalso.
 all: destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s product].
 all: destruct (annotated_typing_boundary (wfΣ := wfΣ) canonical_typed) as [r result].
 all: pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed canonical_typed product).
 all: lazymatch type of result with typing _ _ ?Y _ =>
   destruct (property1_product_left hInj Γ Conv na sa sb A B Y s r s
    (C.dn_whnf_prod _ _ _ _ _ _ _) (C.dn_whnf_sort _ _ _) product result types)
    as [na' [sa' [sb' [A' [B' [impossible rest]]]]]]; discriminate impossible end.
Qed.
End FunctionHeadShape.

Lemma template_certified_spine_head_whnf {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ f args :
 C.whnf Σ Γ (mkApps f args) -> C.whnf Σ Γ f.
Proof.
 induction args as [|a args ih] in f |- *; intro normal; [exact normal|].
 specialize (ih (mkApp a f) normal). destruct a as [na sa sb A B value].
 exact (PCUICNormalComplete.application_whnf_function _ _ _ _ _ _ _ _ ih).
Qed.

Lemma template_whne_spine {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ f args :
 D.whne Σ Γ f -> isFixApp f = false -> D.whne Σ Γ (mkApps f args).
Proof.
 intros neutral ordinary. induction args as [|a args ih] in f, neutral, ordinary |- *.
 - exact neutral.
 - apply ih.
   + destruct a. now apply D.dn_whne_app.
   + change (isFixApp (mkApps f [a]) = false).
     unfold isFixApp in ordinary |- *. now rw head_mkApps.
Qed.

Definition template_raw_constructor_head (t : Ast.term) :=
 match t with Ast.tConstruct _ _ _ => true | _ => false end.
Lemma template_source_not_constructor t h args
 (decomposed : AstUtils.decompose_app (trans t) = (h, args))
 (not_constructor : template_raw_constructor_head h = false) : isConstruct_app t = false.
Proof.
 destruct t; try reflexivity.
 cbn [trans] in decomposed.
 lazymatch type of decomposed with
 | AstUtils.decompose_app (Ast.mkApps (Ast.tConstruct ?i ?k ?u) _) = _ =>
   rw (AstUtils.decompose_app_mkApps (Ast.tConstruct i k u) _ eq_refl) in decomposed
 end.
 injection decomposed as <- ignored. discriminate not_constructor.
Qed.

Import TemplateConversionSimulations.TemplateConversionApplication TemplateConversionWhnfSimulation PCUICFixArgumentRelevance.

End TemplateConversionWhnfApplication.

(** * [TemplateConversionErasedHeadOrder] *)
Module TemplateConversionErasedHeadOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Lifting certified head accessibility to erased states. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import PCUICSafeConversionView.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ErasedHeads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} (Σ : global_env_ext) (Γ : context) (A : term).

(** The witness is logical. The represented state contains only Template syntax. *)
Record template_typed_head : Type := {
 template_head_term : Ast.term;
 template_head_source : ∥ ∑ t, typing Σ Γ t A * (trans t = template_head_term) ∥
}.

(** A raw step must work for every well-typed annotation of its source.
    This permits the source annotation to change between successive steps. *)
Definition template_erased_head_step (next current : template_typed_head) : Prop :=
 forall t, typing Σ Γ t A -> trans t = current.(template_head_term) ->
 ∥ ∑ u, TypingCertificates.whred1 Σ Γ t u * typing Σ Γ u A *
   (trans u = next.(template_head_term)) ∥.

Lemma template_erased_head_accessible t
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 forall current, typing Σ Γ t A -> trans t = current.(template_head_term) ->
 Acc template_erased_head_step current.
Proof.
 induction accessible as [t earlier ih]. intros current typed erased.
 constructor. intros next step.
 destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
 exact (ih u (inhabits reduction) next typed_u erased_u).
Qed.

Theorem template_erased_head_well_founded (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false) :
 well_founded template_erased_head_step.
Proof.
 intros current. destruct current.(template_head_source) as [[t [typed erased]]].
 exact (template_erased_head_accessible t
   (certified_normal_weak_head_accessible wfΣ hNorm hInj typed sorted nonproof)
   current typed erased).
Qed.

Corollary template_erased_head_no_fixed_point (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false) current :
 ~ template_erased_head_step current current.
Proof.
 pose proof (accessible := template_erased_head_well_founded wfΣ hNorm hInj s sorted nonproof current).
 intro step. induction accessible as [current earlier ih]. exact (ih current step step).
Qed.

(** Recursive inspection can require the head of a proof subterm. Its parent
    certificate supplies accessibility even though proof erasure alone does not. *)
Record template_supported_head : Type := {
 template_supported_term : Ast.term;
 template_supported_source : ∥ ∑ t, typing Σ Γ t A * (trans t = template_supported_term) *
   Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t ∥
}.

Definition template_supported_head_step (next current : template_supported_head) : Prop :=
 forall t, typing Σ Γ t A -> trans t = current.(template_supported_term) ->
 ∥ ∑ u, TypingCertificates.whred1 Σ Γ t u * typing Σ Γ u A *
   (trans u = next.(template_supported_term)) ∥.

Definition template_supported_head_of_accessible t (typed : typing Σ Γ t A)
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 template_supported_head :=
 {| template_supported_term := trans t; template_supported_source := sq (t; ((typed, eq_refl), accessible)) |}.

Definition template_supported_head_of_certificate (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 t u (typed : typing Σ Γ t A) (reduction : TypingCertificates.whred Σ Γ t u)
 (normal : TypingCertificates.whnf Σ Γ u) : template_supported_head :=
 template_supported_head_of_accessible t typed
   (certified_derivation_weak_head_accessible wfΣ hNorm hInj _ reduction normal).

End ErasedHeads.
End TemplateConversionErasedHeadOrder.

(** * [TemplateConversionWhnfCaseGuard] *)
Module TemplateConversionWhnfCaseGuard.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Kernel neutrality certificates for rejected singleton guards. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICDeepNormal.
Import TemplateConversionOpaqueHeads.

Import TemplateConversionAgreements.TemplateConversionSingleton PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section SingletonRejection.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_singleton_data_fields_whne {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left := C.ic_left_typing certified).
 pose proof (right := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left)).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ left sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ right sorted) as [mS [nr normal_right]].
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right).
 - unfold normal_case_guard. now rw fields.
Qed.

Theorem template_singleton_rejected_whne {Γ ci p c brs T L B}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (guard := template_singleton_guard_correct wfΣ d typed left right compared).
 assert (different : ∥ cumulSpec0 typing Σ (D.ic_context d) Conv
   (D.ic_left d) (D.ic_right d) (tSort p.(psort)) ∥ -> False).
 { intro converted. discriminate ((proj2 guard) converted). }
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left_typed := C.ic_left_typing certified).
 pose proof (right_typed := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left_typed) (typing_wf_sort wfΣ left_typed)).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ left_typed sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ right_typed sorted) as [mS [nr normal_right]].
 assert (unequal : normal_form_eqb Σ nl nr = false).
 { destruct (normal_form_eqb Σ nl nr) eqn:equal; [|reflexivity].
   exfalso. apply different. sq. eapply deep_normal_comparison_sound; eassumption. }
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr); [| |unfold normal_case_guard; now rw unequal Bool.andb_false_r].
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left_typed).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right_typed).
Qed.

Lemma template_rejected_type_comparison_verdict
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ L B source_sort read_sort}
 (left : typing Σ Γ L (tSort source_sort))
 (read_left : typing Σ Γ L (tSort read_sort))
 (computed : compare (trans_local Γ) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 template_verdict Σ Γ (tSort source_sort) L B false.
Proof.
 split; [discriminate|]. intros [converted].
 pose proof (at_read_sort := conv_retarget (wfΣ := wfΣ) converted read_left).
 pose proof (sorted := type_Sort Σ _ read_sort (typing_wf_local read_left) (typing_wf_sort wfΣ read_left)).
 exact (complete _ _ _ _ _ _ sorted read_left
   (cumul_typing wfΣ _ Conv _ _ _ at_read_sort).2 at_read_sort computed).
Qed.

Theorem template_singleton_runtime_rejection_whnf
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ ci p c brs T L B read_sort}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (read_left : typing Σ (D.ic_context d) L (tSort read_sort))
 (computed : compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 ∥ D.whnf Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (verdict := template_rejected_type_comparison_verdict compare complete
   (cumul_typing wfΣ _ Conv _ _ _ left).2 read_left computed).
 destruct (template_singleton_rejected_whne d typed left right verdict) as [neutral].
 sq. now apply D.dn_whnf_ne.
Qed.

Theorem template_singleton_accepted_certified_step {Γ ci p c brs T L B}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
 ∥ C.whred1 Σ Γ (tCase ci p c brs) (D.ic_reduct d) ∥.
Proof.
 pose proof (verdict := template_singleton_guard_correct wfΣ d typed left right compared).
 destruct ((proj1 verdict) eq_refl) as [guard].
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left_typed := C.ic_left_typing certified).
 pose proof (right_typed := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left_typed) (typing_wf_sort wfΣ left_typed)).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ left_typed sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ right_typed sorted) as [mS [nr normal_right]].
 pose proof (equal := (certified_normal_comparison_iff_from_injectivity wfΣ hNorm hInj hComparison
   normal_left normal_right).2 guard).
 sq. change (C.whred1 Σ Γ (tCase ci p c brs) (C.ic_reduct certified)).
 eapply C.dn_iota_irrel with (d := certified) (nl := nl) (nr := nr).
 - exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left).
 - exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right).
 - apply normal_case_guard_intro; [exact fields|exact equal].
Qed.
End SingletonRejection.
End TemplateConversionWhnfCaseGuard.

(** * [TemplateConversionSingletonPreparation] *)
Module TemplateConversionSingletonPreparation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Certified source progress for singleton preparation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.

Import TemplateConversionWhnfCaseGuard TemplateConversionAgreements.TemplateConversionCaseSimulation TemplateConversionErasedHeadOrder PCUICConversionCongruence.
Import PCUICNormalComparisonInduction.
Module C := TypingCertificates.
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Lemma template_trans_case_source t ci rawp rawc rawbrs
 (erased : trans t = Ast.tCase ci rawp rawc rawbrs) :
 ∑ p c brs, (t = tCase ci p c brs) *
   ((template_erased_predicate p = rawp) * ((trans c = rawc) * (map template_erased_branch brs = rawbrs))).
Proof.
 destruct t; cbn [trans] in erased; try discriminate.
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - change (Ast.tCase indn (template_erased_predicate p) (trans t) (map template_erased_branch brs) =
     Ast.tCase ci rawp rawc rawbrs) in erased.
   injection erased as <- <- <- <-. exists p, t, brs. repeat split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma template_map_singleton_source {X Y} (f : X -> Y) xs y
 (erased : map f xs = [y]) : ∑ x, (xs = [x]) * (f x = y).
Proof.
 destruct xs as [|x [|x' xs]]; cbn in erased; try discriminate.
 exists x. split; [reflexivity|now injection erased].
Qed.

End TemplateConversionSingletonPreparation.

(** * [TemplateConversionWhnfSingleton] *)
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalComparison.
Module TemplateConversionWhnfSingleton.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certification of singleton case evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.

Import TemplateConversionWhnfCaseGuard TemplateConversionAgreements.TemplateConversionCaseSimulation TemplateConversionErasedHeadOrder PCUICConversionCongruence.
Import PCUICNormalComparisonInduction.
Module C := TypingCertificates.
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Import TemplateConversionSingletonPreparation TemplateConversionWhnfSimulation PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
Import PCUICComputationalNormalComparison.

Lemma template_certified_step_conversion {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) {Γ t u T}
 (step : C.whred1 Σ Γ t u) (typed : typing Σ Γ t T) : cumulSpec0 typing Σ Γ Conv t u T.
Proof.
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 pose (computed := certified_head_derivation_computation wfΣ hNorm hInj bridge _ step T typed).
 pose (red := D.dn_red_step Σ Γ t u u computed (D.dn_red_refl Σ Γ u)).
 exact (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj red typed).2.
Qed.

End TemplateConversionWhnfSingleton.

(** * [TemplateConversionProjectionRelevance] *)
From MetaRocq.PCUIC Require PCUICIrrelevantFields.
Module TemplateConversionProjectionRelevance.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Relevance of record scrutinees retained by primitive projections. *)
Import utils.
Import config BasicAst Universes.
Import PCUICIrrelevantFields.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.

Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.

Fixpoint template_assumption_sorts (ctx : context) : list sort :=
 match ctx with
 | [] => []
 | d :: tail => match d.(decl_body) with
   | None => d.(decl_sort) :: template_assumption_sorts tail
   | Some _ => template_assumption_sorts tail end
 end.

Lemma template_subst_context_sorts values k ctx :
 map decl_sort (subst_context values k ctx) = map decl_sort ctx.
Proof.
 induction ctx as [|d ctx ih]; [reflexivity|].
 rw subst_context_snoc /= ih. reflexivity.
Qed.

Lemma template_smash_context_sorts acc ctx :
 map decl_sort (smash_context acc ctx) = map decl_sort acc ++ template_assumption_sorts ctx.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in acc |- *.
 - now rw app_nil_r.
 - cbn [smash_context template_assumption_sorts]. rw ih template_subst_context_sorts. reflexivity.
 - cbn [smash_context template_assumption_sorts]. rw ih map_app /= -app_assoc. reflexivity.
Qed.

Lemma template_assumption_sorts_app ctx tail :
 template_assumption_sorts (ctx ++ tail) = template_assumption_sorts ctx ++ template_assumption_sorts tail.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.

Lemma template_assumption_sorts_length ctx :
 #|template_assumption_sorts ctx| = context_assumptions ctx.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.

Lemma template_sorts_local_ctx_assumptions {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) Γ ctx us :
 sorts_local_ctx (lift_typing typing) Σ Γ ctx us -> template_assumption_sorts ctx = us.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in us |- *; destruct us as [|u us]; cbn; try contradiction.
 - reflexivity.
 - intros [tail typed]. now apply ih.
 - intros [tail typed]. apply ih in tail. exact tail.
 - intros [tail [typed ->]]. f_equal. now apply ih.
Qed.

Lemma template_sprop_projection_field {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ params args us k d
 (sorted : sorts_local_ctx (lift_typing typing) Σ Γ args us)
 (proofs : forallb Sort.is_sprop us = true)
 (bound : k < context_assumptions args)
 (selected : nth_error (smash_context [] (args ++ params)) k = Some d) :
 Sort.is_sprop d.(decl_sort) = true.
Proof.
 pose proof (named := template_sorts_local_ctx_assumptions Σ Γ args us sorted).
 pose proof (mapped := f_equal (option_map decl_sort) selected).
 rw -nth_error_map template_smash_context_sorts /= template_assumption_sorts_app in mapped.
 rw nth_error_app1 in mapped; [now rw template_assumption_sorts_length|].
 rw named in mapped. cbn in mapped.
 apply forallb_All in proofs. exact (nth_error_all mapped proofs).
Qed.

Section ProjectionRelevance.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_sprop_record_projection_sort {p md id cd pd}
 (declared : declared_projection Σ p md id cd pd)
 (irrelevant : id.(ind_sort) = sSProp) : Sort.is_sprop pd.(proj_sort) = true.
Proof.
 destruct (on_declared_projection (wfΣ := wfΣ) declared)
   as [[block ctors] [[[cargs projections] bound] field]].
 pose (body := (on_declared_inductive (wfΣ := wfΣ) (proj1 (proj1 declared))).2).
 pose proof (constructors := body.(onConstructors)).
 pose proof (size := All2_length constructors).
 rw ctors in size constructors.
 destruct body.(ind_cunivs) as [|cs [|cs' css]] eqn:universes; cbn in size; try lia.
 depelim constructors.
 pose proof (args_sorted := on_cargs o).
 assert (proof_relevance : id.(ind_relevance) = Irrelevant).
 { pose proof (compat := body.(ind_relevance_compat)). rw irrelevant in compat. now symmetry. }
 assert (allowed : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
 { intro s. rw (on_projs_elim _ _ _ _ _ _ projections). reflexivity. }
 assert (noindices : id.(ind_indices) = []).
 { apply length_zero_iff_nil. exact (on_projs_noidx _ _ _ _ _ _ projections). }
 pose proof (proof_fields := irrelevant_constructor_fields_no_indices (wfΣ := wfΣ)
   (proj1 (proj1 declared)) proof_relevance allowed (proj2 (proj1 declared)) noindices).
 pose proof (proofs := assumptions_prop_sorts args_sorted proof_fields).
 unfold on_projection in field.
 destruct (nth_error (smash_context [] (cd.(cstr_args) ++ md.(ind_params)))
   (context_assumptions cd.(cstr_args) - S p.(proj_arg))) as [d|] eqn:selected; [|contradiction].
 rw (on_proj_sort _ _ _ _ _ _ _ field).
 eapply template_sprop_projection_field; [exact args_sorted|exact proofs| |exact selected].
 lia.
Qed.

Lemma template_relevant_projection_scrutinee (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : Property1 Σ) {Γ p u pars s c T source_sort md id cd pd}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_projection Σ p md id cd pd) :
 Sort.is_sprop id.(ind_sort)@[u] = false.
Proof.
 destruct id.(ind_sort) eqn:ind_sort; try reflexivity.
 exfalso.
 pose proof (field := template_sprop_record_projection_sort declared ind_sort).
 destruct (inversion_tProj typed)
   as [md' [id' [cd' [pd' [declared' [cu [scrutinee [count [walk [canonical sorts]]]]]]]]]].
 destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared') as [-> [-> [-> ->]]].
 assert (proof_field : Sort.is_sprop pd'.(proj_sort)@[u] = true).
 { destruct pd'.(proj_sort); try discriminate field; reflexivity. }
 change (Sort.is_sprop (subst_instance_sort u pd'.(proj_sort)) = true) in proof_field.
 pose proof (same := PCUICNormalComplete.compare_sort_is_prop Conv _ _ sorts).
 assert (proof_sort : Sort.is_sprop s = true) by congruence.
 pose proof (principal := template_source_head_typing wfΣ typed
   (head_Proj Σ Γ p u pars s c md' id' cd' pd' declared')).
 eapply (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed principal).
 - exists source_sort. split; [exact sorted|].
   destruct source_sort; try discriminate nonproof; reflexivity.
 - exists s. split; [exact canonical|].
   destruct s; try discriminate proof_sort; reflexivity.
Qed.
End ProjectionRelevance.
End TemplateConversionProjectionRelevance.

(** * [TemplateConversionWhnfProjection] *)
Module TemplateConversionWhnfProjection.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certificates for Template projection evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.

Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.

Import PCUICSafeConversionView PCUICCertifiedHeadComputation PCUICCertifiedTypeComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
Module C := TypingCertificates.

Section ProjectionShape.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Lemma template_projection_scrutinee_shape {Γ p u pars s c T source_sort}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (normal_c : D.whnf Σ Γ c) :
 ∥ D.whne Σ Γ c ∥ \/
 (∥ ∑ inst args, c = tConstruct p.(proj_ind) 0 inst args ∥ \/
  ∥ ∑ ds idx args, c = mkApps (tCoFix ds idx) args ∥).
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
 pose proof (certified_c := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_c _ scrutinee).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   left. sq. exact (certified_whne_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ normal scrutinee).
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   + right. right. sq. do 3 eexists. reflexivity.
   + right. left. sq. do 2 eexists. reflexivity.
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_c reduction1).
Qed.
End ProjectionShape.

Import TemplateConversionProjectionRelevance TemplateConversionWhnfSimulation.
End TemplateConversionWhnfProjection.

(** * [TemplateConversionLocalModel] *)
From MetaRocq.SafeChecker Require TemplateConversionPartial PartialFixpointGraph.
From Partial Require Util Partial PFix.
Module TemplateConversionLocalModel.
Arguments existT {A P}.
(** Local evaluator semantics. These rules describe finite executions and
    partial results; they make no assumption of termination. *)
Import TemplateConversion TemplateConversionPartial PartialFixpointGraph.

Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".

(** Comparison and neutral comparison can use split contexts. Inductive
    type reading can additionally consult staged signatures. These three
    operations are supplied by the model; other local steps are shared. *)
Definition template_local_request (q : template_request) : bool :=
 match q with
 | request_compare _ _ _ _ _ | request_neutral _ _ _
 | request_infer _ (Ast.tInd _ _) => false
 | _ => true
 end.

Class template_local_model (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) := {
 template_local_call : forall q, template_response q -> Prop;
 template_local_exec : forall {X}, orec template_request template_response X -> X -> Prop;
 template_local_functional : forall q x y,
   template_local_call q x -> template_local_call q y -> x = y;
 template_local_ret : forall X (x : X), template_local_exec (o_ret x) x;
 template_local_ret_inv : forall X (x y : X), template_local_exec (o_ret x) y -> x = y;
 template_local_rec : forall X q (k : template_response q -> orec template_request template_response X) x y,
   template_local_call q x -> template_local_exec (k x) y -> template_local_exec (o_rec q k) y;
 template_local_rec_inv : forall X q (k : template_response q -> orec template_request template_response X) y,
   template_local_exec (o_rec q k) y ->
   exists x, template_local_call q x /\ template_local_exec (k x) y;
 template_local_bind : forall X Y (tree : orec template_request template_response X)
   (k : X -> orec template_request template_response Y) x y,
   template_local_exec tree x -> template_local_exec (k x) y ->
   template_local_exec (orec_bind tree k) y;
 template_local_bind_inv : forall X Y (tree : orec template_request template_response X)
   (k : X -> orec template_request template_response Y) y,
   template_local_exec (orec_bind tree k) y ->
   exists x, template_local_exec tree x /\ template_local_exec (k x) y;
 template_local_step : forall q result, template_local_request q = true ->
   (template_local_call q result <-> template_local_exec (TemplatePartial.step declarations universes q) result);
 template_local_run : forall q, partial (template_response q);
 template_local_run_graph : forall q (h : defined (template_local_run q)),
   template_local_call q (value (template_local_run q) h);
 template_local_graph_value : forall q result,
   template_local_call q result -> template_local_run q ↦ result
}.

Arguments template_local_call {declarations universes template_local_model} q _.
Arguments template_local_exec {declarations universes template_local_model X} _ _.
Arguments template_local_functional {declarations universes template_local_model} q x y _ _.
Arguments template_local_ret {declarations universes template_local_model X} x.
Arguments template_local_ret_inv {declarations universes template_local_model X} x y _.
Arguments template_local_rec {declarations universes template_local_model X} q k x y _ _.
Arguments template_local_rec_inv {declarations universes template_local_model X} q k y _.
Arguments template_local_bind {declarations universes template_local_model X Y} tree k x y _ _.
Arguments template_local_bind_inv {declarations universes template_local_model X Y} tree k y _.
Arguments template_local_step {declarations universes template_local_model} q result _.
Arguments template_local_run {declarations universes template_local_model} q.
Arguments template_local_run_graph {declarations universes template_local_model} q h.
Arguments template_local_graph_value {declarations universes template_local_model} q result _.

Section Steps.
Context {declarations universes} `{model : template_local_model declarations universes}.
Lemma template_local_returns_graph q (local : template_local_request q = true) result :
 template_local_exec (TemplatePartial.step declarations universes q) result -> template_local_call q result.
Proof. apply (proj2 (template_local_step q result local)). Qed.
Lemma template_local_graph_returns q (local : template_local_request q = true) result :
 template_local_call q result -> template_local_exec (TemplatePartial.step declarations universes q) result.
Proof. apply (proj1 (template_local_step q result local)). Qed.
End Steps.

(** Constructors for intermediate executions after selecting a local model. *)
Ltac template_local_constructor := first [apply template_local_ret | constructor].

Ltac template_local_execution :=
 lazymatch goal with
 | |- @template_local_call ?declarations ?universes ?model ?q ?result =>
   apply (@template_local_returns_graph declarations universes model q eq_refl result)
 end.
Ltac template_local_unfold execution :=
 lazymatch type of execution with
 | @template_local_call ?declarations ?universes ?model ?q ?result =>
   apply (@template_local_graph_returns declarations universes model q eq_refl result) in execution
 end.
End TemplateConversionLocalModel.

(** * [TemplateConversionErasureCoherence] *)
Module TemplateConversionErasureCoherence.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Structural coherence of erasure for already well-typed annotations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionSimulations.TemplateConversionReduction TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionSyntactic TemplateSyntaxEquality TemplateElaborationCompleteness PCUICConversionCongruence.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_flat_decomposition raw (flat : template_flat_application raw) :
 Ast.isApp (AstUtils.decompose_app raw).1 = false /\
 raw = Ast.mkApps (AstUtils.decompose_app raw).1 (AstUtils.decompose_app raw).2.
Proof.
 destruct raw; cbn [AstUtils.decompose_app template_flat_application fst snd] in *;
   try (split; reflexivity).
 destruct flat as [head nonempty]. split; [exact head|].
 destruct args; [contradiction|]. destruct raw; try reflexivity; discriminate head.
Qed.

Lemma template_flat_application_injective f g a b
 (left : template_flat_application f) (right : template_flat_application g)
 (same : Ast.mkApps f [a] = Ast.mkApps g [b]) : f = g /\ a = b.
Proof.
 destruct (template_flat_decomposition f left) as [headL shapeL].
 destruct (template_flat_decomposition g right) as [headR shapeR].
 destruct (AstUtils.decompose_app f) as [h xs] eqn:df.
 destruct (AstUtils.decompose_app g) as [k ys] eqn:dg.
 cbn [fst snd] in headL, headR, shapeL, shapeR.
 pose proof (f_equal AstUtils.decompose_app same) as decomposed.
 rw shapeL shapeR !AstUtils.mkApps_app in decomposed.
 rw (AstUtils.decompose_app_mkApps h (xs ++ [a]) ltac:(now rw headL))
   (AstUtils.decompose_app_mkApps k (ys ++ [b]) ltac:(now rw headR)) in decomposed.
 injection decomposed as heads args. apply app_inj_tail in args as [prefixes arguments].
 split; [now rw shapeL shapeR heads prefixes|exact arguments].
Qed.

Section Coherence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_let_heterogeneous_conversion Γ na na' s s' value value' A A' body body' B B'
 (annots : eq_binder_annot na na')
 (domains : template_heterogeneous_conversion Σ Γ A A')
 (values : template_heterogeneous_conversion Σ Γ value value')
 (bodies : template_heterogeneous_conversion Σ (Γ ,, vdef na s value A) body body') :
 template_heterogeneous_conversion Σ Γ
   (tLetIn na s value A body B) (tLetIn na' s' value' A' body' B').
Proof.
 intros T U left right.
 destruct (inversion_tLetIn left) as [sB [declL [codL bodyL]]].
 destruct (inversion_tLetIn right) as [sB' [declR [codR bodyR]]].
 pose proof (domainL := judge_type_sorting declL).
 pose proof (domainR := judge_type_sorting declR).
 destruct (domains _ _ domainL domainR) as [types].
 destruct (values _ _ (unlift_TermTyp declL) (unlift_TermTyp declR)) as [definitions].
 pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
   (cumul_typing wfΣ _ Conv _ _ _ types).2 domainR).
 pose proof (commonBody := alpha_vdef_typ (wfΣ := wfΣ) annots sorts
   declL declR types definitions bodyR).
 destruct (bodies _ _ bodyL commonBody) as [convertedBody].
 pose proof (codomains := ComputationalSoundness.typing_types_comparison wfΣ
   (cumul_typing wfΣ _ Conv _ _ _ convertedBody).2 commonBody codL).
 apply sq. eapply conversion_retype; [exact wfΣ| |exact left].
 eapply cumul_LetIn; try eassumption.
 exact (typing_wf_sort wfΣ domainR).
Qed.
Lemma template_erasure_nonapplication_head t (ordinary : isApp t = false) :
 (AstUtils.decompose_app (trans t)).1 = template_origin_head t.
Proof.
 rw (template_origin_trans t ordinary).
 rw (AstUtils.decompose_app_mkApps (template_origin_head t) (map trans (template_origin_prefix t)) ltac:(now rw (template_origin_head_not_app t ordinary))).
 reflexivity.
Qed.

Lemma template_erasure_list_coherence xs ys Γ
 (ih : All (fun t => forall u Γ, trans t = trans u ->
   template_heterogeneous_conversion Σ Γ t u) xs)
 (same : map trans xs = map trans ys) :
 All2 (template_heterogeneous_conversion Σ Γ) xs ys.
Proof.
 induction ih in ys, same |- *; destruct ys; try discriminate same; constructor.
 - cbn in same. injection same as head tail. exact (p _ _ head).
 - cbn in same. injection same as head tail. exact (IHih _ tail).
Qed.

(** Erased typing caches are determined up to conversion by the two source
    typings. Recursive blocks reuse their existing guards; no reconstruction
    compatibility condition is needed. *)
Theorem template_erasure_structural_coherence t :
 forall u Γ, trans t = trans u -> template_heterogeneous_conversion Σ Γ t u.
Proof.
 induction t using term_forall_list_ind;
 intros other Γ erased T U left right;
 pose proof (supportedL := template_source_supported left);
 pose proof (supportedR := template_source_supported right);
 pose proof (appsL := template_source_application_origin wfΣ hInj left);
 pose proof (appsR := template_source_application_origin wfΣ hInj right);
 rw erased in appsL;
 lazymatch type of left with typing _ _ ?source _ =>
 assert (apps : isApp source = isApp other) by congruence;
 try (assert (heads : template_origin_head source = template_origin_head other)
   by (rw -(template_erasure_nonapplication_head source eq_refl)
          -(template_erasure_nonapplication_head other ltac:(symmetry; exact apps)); congruence))
 end;
 destruct other; cbn [isApp] in apps; try discriminate apps; try contradiction;
 try (cbn [template_origin_head trans] in heads; try discriminate heads).
 all: try solve [injection heads; intros; subst; apply sq; now apply cumul_Refl].
 - injection heads as names domains codomains. subst na.
   eapply (template_product_heterogeneous_conversion wfΣ hInj hNorm eq_refl
     (IHt1 _ _ domains) (IHt2 _ _ codomains)); eassumption.
 - injection heads as names domains bodies. subst na.
   eapply (template_lambda_heterogeneous_conversion wfΣ hInj hNorm eq_refl
     (IHt1 _ _ domains) (IHt3 _ _ bodies)); eassumption.
 - injection heads as names values domains bodies. subst na.
   eapply (template_let_heterogeneous_conversion _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl
     (IHt2 _ _ domains) (IHt1 _ _ values) (IHt3 _ _ bodies)); eassumption.
 - cbn [trans] in erased.
   destruct (template_flat_application_injective _ _ _ _
      (template_flat_trans t3) (template_flat_trans other3) erased) as [functions arguments].
   eapply (template_application_heterogeneous_conversion wfΣ hInj
     (a := mk_app_annot n sA sB t1 t2 t4)
     (b := mk_app_annot na sA0 sB0 other1 other2 other4)
     (IHt3 _ _ functions) (IHt4 _ _ arguments)); eassumption.
 - injection heads as inds instances. subst ind ui.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   exact (template_inductive_heterogeneous_conversion wfΣ
     (template_erasure_list_coherence _ _ Γ X arguments) _ _ left right).
 - injection heads as inds indices instances. subst ind n0 ui.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   exact (template_constructor_heterogeneous_conversion wfΣ
     (template_erasure_list_coherence _ _ Γ X arguments) _ _ left right).
 - injection heads as cases instances parameters contexts returns indices scrutinees branches.
   subst indn. destruct X as [parsIH [indsIH [contextIH returnIH]]].
   eapply (template_case_heterogeneous_conversion wfΣ hInj hNorm
     (IHt _ _ scrutinees) (fun Δ => returnIH _ Δ returns)); [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X0 as [|br bs [branchContextIH bodyIH] tailIH ih] in brs, branches |- *;
     destruct brs; try discriminate branches; constructor.
   + cbn in branches. injection branches as names bodies tail.
     exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in branches. injection branches as names bodies tail. exact (ih _ tail).
 - injection heads as projections scrutinees. subst p.
   exact (template_projection_heterogeneous_conversion wfΣ hInj
     (IHt _ _ scrutinees) _ _ left right).
 - injection heads as definitions selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm false);
     [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X as [|d ds [typeIH bodyIH] tailIH ih] in mfix, definitions |- *;
     destruct mfix; try discriminate definitions; constructor.
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     unfold template_recursive_components. split; [exact recursive|].
     split; [now rw names|]. split.
     * exact (typeIH _ _ types).
     * exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     exact (ih _ tails).
 - injection heads as definitions selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm true);
     [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X as [|d ds [typeIH bodyIH] tailIH ih] in mfix, definitions |- *;
     destruct mfix; try discriminate definitions; constructor.
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     unfold template_recursive_components. split; [exact recursive|].
     split; [now rw names|]. split.
     * exact (typeIH _ _ types).
     * exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     exact (ih _ tails).

Qed.
End Coherence.
End TemplateConversionErasureCoherence.

Export TemplateConversionWorkerPositive TemplateConversionPositiveHeadAgreement TemplateConversionWorkerAgreement TemplateConversionOpaqueHeads TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionWhnfApplication TemplateConversionErasedHeadOrder TemplateConversionWhnfCaseGuard TemplateConversionSingletonPreparation TemplateConversionWhnfSingleton TemplateConversionProjectionRelevance TemplateConversionWhnfProjection TemplateConversionLocalModel TemplateConversionErasureCoherence.
