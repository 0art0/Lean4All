(* Distributed under the terms of the MIT license. *)
(** Declarative head agreement at positive types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.


From MetaRocq.SafeChecker Require Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionReadiness.


From MetaRocq.SafeChecker Require Import TemplateConversionGlobalPositive.
From MetaRocq.PCUIC Require Import PCUICSubstCongr.


From MetaRocq.SafeChecker Require Import TemplateConversionHeadAgreement PCUICSafeConversionView
 PCUICSafeConversionHeadComparison PCUICConstructorComparison.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification
 PCUICConstructorObserver.
Module C := TypingCertificates.
Section PositiveHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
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
