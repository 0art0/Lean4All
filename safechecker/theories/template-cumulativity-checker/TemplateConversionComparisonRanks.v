(* Distributed under the terms of the MIT license. *)
(** Ranked progress of readers, sorts, singletons, applications and comparisons.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionQueryResidual] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool Lia.
Module TemplateConversionQueryResidual.
End TemplateConversionQueryResidual.

(** * [TemplateConversionSortProgress] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming PCUICComputationalNormalSound PCUICNormalSound PCUICNormalSoundVariance PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateCheckCompleteness.
From Equations.Prop Require DepElim.
Module TemplateConversionSortProgress.
End TemplateConversionSortProgress.

(** * [TemplateConversionSingletonProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICConversionChain PCUICCases PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal.
From MetaRocq.SafeChecker Require TemplateConversionAgreements TemplateConversionVerdicts TemplateCheckCompleteness PCUICNormalizationCompleteness.
Module TemplateConversionSingletonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Reader dependencies and guard progress for singleton elimination. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICCases PCUICWfUniverses PCUICAnnotatedSpine PCUICClosedTyp.
Import PCUICContextConversionTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound PCUICNormalSoundVariance PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalRenaming PCUICComputationalNormalSound PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder TemplateCheckCompleteness TemplateConversionHeadRanks.TemplateConversionCongruenceProgress.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Import TemplateCheckCompleteness PCUICNormalizationCompleteness TemplateConversionFoundations.TemplateConversionCorrectness PCUICCertifiedHeadComputation.

Section GuardProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_type_forms_verdict Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 template_verdict Σ Γ (tSort s) A B (normal_form_eqb Σ n m).
Proof.
 split.
 - intro equal. sq.
   exact ((normal_derivation_comparison_sound wfΣ hNorm hInj _ left).1 Γ Γ A B m s r
     (normal_ctx_bridge_refl (typing_wf_local (C.deep_type_has_type Σ Γ A n s left)))
     left right equal).
 - intros [converted].
   exact (PCUICNormalComplete.type_comparison_complete_of_conversion wfΣ hNorm hInj
     (joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison) converted _ _ _ _ left right).
Qed.

End GuardProgress.

Import TemplateConversionSortProgress TemplateConversionQueryResidual.
Import Equations.

End TemplateConversionSingletonProgress.

(** * [TemplateConversionRankProgress] *)
From MetaRocq.PCUIC Require PCUICAstUtils PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder TemplateConversionSimulations.
Module TemplateConversionRankProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_red_typing_statement j : Type :=
  match j with
  | C.nj_red Γ t u => forall A, typing Σ Γ t A -> typing Σ Γ u A
  | _ => unit
  end.

Lemma template_retained_red_typing j (red : C.certified_derivation Σ j) :
  template_retained_red_typing_statement j.
Proof.
  induction red; cbn [template_retained_red_typing_statement] in *; try exact tt.
  - intros A typed. exact typed.
  - intros A typed. apply IHred2.
    exact (template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed red1).
Qed.

End Progress.
End TemplateConversionRankProgress.

(** * [TemplateConversionApplicationProgress] *)
From MetaRocq.PCUIC Require PCUICGlobalEnv.
Module TemplateConversionApplicationProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Application progress from the inferred product retained by the neutral
    certificate. Declaration heads have an exact reader and a retained trace
    from that declaration's type to the product used for its argument. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionPositive TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionFoundations.TemplateConversionInference PCUICCertifiedComparisonOrder TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RetainedInference.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Inductive template_declared_head_type (Γ : context) : term -> term -> Type :=
| declared_head_rel i d : nth_error Γ i = Some d ->
    template_declared_head_type Γ (tRel i) (lift0 (S i) d.(decl_type))
| declared_head_const kn inst cb : declared_constant Σ kn cb ->
    template_declared_head_type Γ (tConst kn inst) cb.(cst_type)@[inst].
Derive Signature for template_declared_head_type.

Definition template_compose_red_size_statement j (first : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun first => forall v (second : C.whred Σ Γ u v),
      ∑ combined : C.whred Σ Γ t v, csize combined + 1 <= csize first + csize second
  | _ => fun _ => unit
  end first.

Lemma template_compose_red_size j (first : C.certified_derivation Σ j) :
  template_compose_red_size_statement j first.
Proof.
  induction first; cbn [template_compose_red_size_statement] in *; try exact tt.
  - intros v second. exists second. change (csize second + 1 <= 1 + csize second). lia.
  - intros w second. destruct (IHfirst2 w second) as [tail smaller].
    exists (C.dn_red_step Σ Γ t u w first1 tail).
    change (S (csize first1 + csize tail) + 1 <= S (csize first1 + csize first2) + csize second). lia.
Qed.

Record template_application_certificates Γ f a : Type := {
  app_certificate_name : aname;
  app_certificate_domain_sort : sort;
  app_certificate_codomain_sort : sort;
  app_certificate_domain : term;
  app_certificate_codomain : term;
  app_certificate_head_sort : sort;
  app_certificate_head_form : normal_form;
  app_certificate_argument_form : normal_form;
  app_certificate_domain_form : normal_form;
  app_certificate_product_form : normal_form;
  app_certificate_head : C.deep_neutral Σ Γ f app_certificate_head_form
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_head_sort;
  app_certificate_argument : C.deep_normal Σ Γ a app_certificate_argument_form
    app_certificate_domain app_certificate_domain_form app_certificate_domain_sort;
  app_certificate_product : C.deep_type Σ Γ
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_product_form app_certificate_head_sort
}.
Arguments app_certificate_head {Γ f a} _.
Arguments app_certificate_argument {Γ f a} _.
Arguments app_certificate_product {Γ f a} _.

End RetainedInference.

Arguments app_certificate_head {cf gc Σ Γ f a} _.
Arguments app_certificate_argument {cf gc Σ Γ f a} _.
Arguments app_certificate_product {cf gc Σ Γ f a} _.

Section ExactReader.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_head_type_unique Γ f T U
  (left : template_declared_head_type (Σ := Σ) Γ f T)
  (right : template_declared_head_type (Σ := Σ) Γ f U) : T = U.
Proof.
  destruct left; depelim right.
  - rw e in e0. injection e0 as <-. reflexivity.
  - pose proof (same := declared_constant_inj _ _
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
    now subst cb0.
Qed.

End ExactReader.

End TemplateConversionApplicationProgress.

(** * [TemplateConversionCertificateRenameSize] *)
From MetaRocq.PCUIC Require PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificateRename.
Module TemplateConversionCertificateRenameSize.
End TemplateConversionCertificateRenameSize.

(** * [TemplateConversionNeutralProgress] *)
Module TemplateConversionNeutralProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Neutral comparisons that follow projections make only structural
    recursive calls. Their progress does not require a type reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSimulations.TemplateConversionSpine TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionCorrectness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Definition template_neutral_type_head (t : Ast.term) : Prop :=
  match (AstUtils.decompose_app t).1 with
  | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

Definition template_source_neutral_type_head (t : term) : Prop :=
  match head t with
  | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
  | _ => False
  end.

Lemma template_neutral_type_head_trans t :
  template_source_neutral_type_head t -> template_neutral_type_head (trans t).
Proof.
  unfold template_source_neutral_type_head, template_neutral_type_head, head.
  destruct (decompose_app t) as [h args] eqn:spine.
  rw (template_decompose_trans spine). cbn [fst].
  destruct h; cbn [template_origin_head] in *; tauto.
Qed.

Lemma template_certified_neutral_type_head_only {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t :
  C.whne Σ Γ t -> template_neutral_type_head (trans t).
Proof.
  intro neutral. apply template_neutral_type_head_trans.
  change (match C.nj_whne Γ t with
    | C.nj_whne _ t => template_source_neutral_type_head t | _ => True end).
  induction neutral; cbn; try exact I.
  - change (template_source_neutral_type_head (mkApps f [mk_app_annot na sA sB A B a])).
    unfold template_source_neutral_type_head in *. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
Qed.

Lemma template_neutral_type_head_not_former t : template_neutral_type_head t ->
  match t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end.
Proof. destruct t; cbn [template_neutral_type_head AstUtils.decompose_app]; intro shape; exact shape || exact I. Qed.

End TemplateConversionNeutralProgress.

(** * [TemplateConversionComparisonProgress] *)
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module TemplateConversionComparisonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparison branches of the joint progress induction. Recursive calls
    use certificates retained by the comparison's operands. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionSortProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionNeutralProgress TemplateConversionApplicationProgress TemplateConversionFoundations.TemplateConversionComparison TemplateConversionAgreements.TemplateConversionPositive TemplateConversionVerdicts.TemplateConversionWorkerPositive TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateSyntaxEquality PCUICCertifiedComparisonOrder TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RetainedComponents.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_projection_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall p u params field_sort c,
      t = tProj p u params field_sort c ->
      ∑ nc Tc sc, ∑ child : C.deep_neutral Σ Γ c nc Tc sc, csize child < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_projection j (cert : C.certified_derivation Σ j) :
  template_retained_projection_statement j cert.
Proof.
  induction cert; cbn [template_retained_projection_statement] in *; try exact tt.
  all: intros pr inst pars field_sort0 scrutinee same; try discriminate same.
  - noconf same. exists nc, _, src, cert4.
    change (csize cert4 < S (csize cert1 + csize cert2 + csize cert3 +
      csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. destruct (mkApps_shape (tFix mfix idx) args) as [head|app].
    + rw head in same. discriminate same.
    + rw same in app. discriminate app.
  - destruct (IHcert pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert)). lia.
  - destruct (IHcert1 pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert1 + csize cert2)). lia.
Qed.

End RetainedComponents.

Section RankedComparisons.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).

End RankedComparisons.
End TemplateConversionComparisonProgress.

Export TemplateConversionQueryResidual TemplateConversionSortProgress TemplateConversionSingletonProgress TemplateConversionRankProgress TemplateConversionApplicationProgress TemplateConversionCertificateRenameSize TemplateConversionNeutralProgress TemplateConversionComparisonProgress.
