(* Distributed under the terms of the MIT license. *)
(** Source preservation for opaque weak-head exposure.  Recursive calls retain
    both their real execution graph and their source conversion invariant. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICBranchInstantiation PCUICGlobalEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound
  PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalInjectivity
  PCUICComputationalNormalCertification PCUICDeepNormal.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionExecution TemplateConversionDeltaFree
  TemplateConversionDeltaFocus TemplateConversionDeltaFocusSoundness
  TemplateConversionSimulations TemplateConversionDeltaHeightSoundness.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Import ListNotations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateConversionHeadRanks TemplateConversionPartialProofs TemplateConversionDeltaFreeSoundness.
Import TemplateConversionFoundations.TemplateConversionTranslation.
Import TemplateConversionFoundations.TemplateConversionContexts.
Import TemplateDeltaFreeSource ComputationalSoundness.

From MetaRocq.PCUIC.Conversion Require Import PCUICQuotReductRetyping PCUICDeepNormalDeterminism PCUICNormalComplete PCUICErasureMismatch.

From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import TemplateConversionHeadRanks.
Module TemplateDeltaFreeQuotTyping.
Module C := TypingCertificates.
Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

Lemma quot_lift_argument_principal Γ lift u decl n1 n2 n3 n4 n5 n6 T
 (declared : declared_constant Σ lift decl) (kind : decl.(cst_quot)=Some QuotLift)
 (typed : typing Σ Γ (mkApps (tConst lift u) [n1;n2;n3;n4;n5;n6]) T) :
 ∑ quot declq instance arguments,
   declared_constant Σ quot declq × declq.(cst_quot)=Some QuotType ×
   typing Σ Γ n6.(aa_arg) (mkApps(tConst quot instance) arguments).
Proof.
 destruct (quot_declared_schema wfΣ declared kind)
   as [quot [mkr [eq [declq [dq hq hty hun hmk hrq hrm]]]]].
 cbn in typed.
 pose proof (annotated_app_head typed) as h5.
 pose proof (annotated_app_head h5) as h4.
 pose proof (annotated_app_head h4) as h3.
 pose proof (annotated_app_head h3) as h2.
 pose proof (annotated_app_head h2) as h1.
 pose proof (annotated_app_head h1) as h0.
 destruct (inversion_Const_parts h0) as [decl0 [d0 hu]].
 rewrite (PCUICDeepNormalDeterminism.declared_constant_unique wfΣ declared d0) in hu.
 pose proof (type_Const Σ Γ lift u decl (typing_wf_local h0) declared hu) as hc.
 rewrite hty in hc. unfold quot_type in hc. rewrite <- (subst_empty 0) in hc.
 destruct (spine_step_subst wfΣ hNorm hInj h1 hc) as [t1 h1'].
 destruct (spine_step_subst wfΣ hNorm hInj h2 h1') as [t2 h2'].
 destruct (spine_step_subst wfΣ hNorm hInj h3 h2') as [t3 h3'].
 destruct (spine_step_subst wfΣ hNorm hInj h4 h3') as [t4 h4'].
 destruct (spine_step_subst wfΣ hNorm hInj h5 h4') as [t5 h5'].
 destruct (spine_step_subst wfΣ hNorm hInj typed h5') as [t6 h6'].
 simpl in t6. rewrite !lift0_id in t6.
 lazymatch type of t6 with typing _ _ _ ?Q =>
  let parts := eval cbn [decompose_app decompose_app_rec] in (decompose_app Q) in
  lazymatch parts with (tConst ?name ?inst,?args) =>
    exists name,declq,inst,args
  end
 end.
 split;[exact dq|]. split;[exact hq|exact t6].
Qed.

Definition lift_payload_nonprop_property (j : C.normalization_judgment) : Prop :=
 match j with
 | C.nj_step Γ subject _ =>
   forall lift u decl n1 n2 n3 n4 n5 n6 mk instance cb m1 m2 m3,
   subject=mkApps(tConst lift u)[n1;n2;n3;n4;n5;n6] ->
   declared_constant Σ lift decl -> decl.(cst_quot)=Some QuotLift ->
   declared_constant Σ mk cb -> cb.(cst_quot)=Some QuotMk ->
   n6.(aa_arg)=mkApps(tConst mk instance)[m1;m2;m3] ->
   Sort.is_propositional m3.(aa_scod)=false
 | _ => True
 end.

Lemma lift_payload_nonprop_step j (step:C.certified_derivation Σ j) :
 lift_payload_nonprop_property j.
Proof.
 induction step; cbn [lift_payload_nonprop_property] in *; try exact I;
 intros liftx ux declx n1x n2x n3x n4x n5x n6x mkx instancex cbx m1x m2x m3x
   source dl kl dm km argument.
 all: try solve [apply (f_equal head) in source; rewrite ?head_mkApps in source; cbn in source; discriminate source].
 all: try (apply mkApps_notApp_inj in source as [he hl];[|reflexivity|reflexivity];noconf he;noconf hl).
 all: try discriminate source.
 - rewrite argument in e1. apply mkApps_notApp_inj in e1 as [he hl];[|reflexivity|reflexivity].
   noconf he. noconf hl. exact e2.
 - exfalso. eapply (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj);[|exact step].
   rewrite argument. apply C.dn_whnf_ne.
   eapply PCUICNormalComplete.quot_spine_whne;[exact wfΣ|exact dm|exact km|exact I].
 - cbn [mkApps mkApp] in source. noconf source.
   exfalso. eapply (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj);[|exact step].
   apply C.dn_whnf_ne.
   exact (PCUICNormalComplete.quot_spine_whne wfΣ Γ liftx ux declx QuotLift
     [n1x;n2x;n3x;n4x;n5x] dl kl ltac:(cbn;lia)).
Qed.


Lemma quot_lift_payload_nonprop Γ lift u decl n1 n2 n3 n4 n5 n6 mk instance cb m1 m2 m3 T
 (declared : declared_constant Σ lift decl) (kind : decl.(cst_quot)=Some QuotLift)
 (declaredmk : declared_constant Σ mk cb) (kindmk : cb.(cst_quot)=Some QuotMk)
 (matched : n6.(aa_arg)=mkApps(tConst mk instance)[m1;m2;m3])
 (typed : typing Σ Γ (mkApps(tConst lift u)[n1;n2;n3;n4;n5;n6]) T)
 (relevant : is_relevant typing Σ Γ T) :
 Sort.is_propositional m3.(aa_scod)=false.
Proof.
 destruct relevant as [s [sorted [relevant]]].
 have nonproof := PCUICNormalComparisonInduction.relevant_sort_not_sprop s relevant.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ
   (mkApps(tConst lift u)[n1;n2;n3;n4;n5;n6]) T s typed sorted) as [nT [normal cert]].
 destruct (TemplateConversionRank.template_retained_value_heads _ cert nonproof)
   as [_ [[endpoint red stop] _]].
 cbn [TemplateConversionRank.head_task_red TemplateConversionRank.head_task_stop] in red,stop.
 depelim red.
 - exfalso.
   have selected : nth_error [n1;n2;n3;n4;n5;n6] 5=Some n6 by reflexivity.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [checked domain].
   have relevantarg : is_relevant typing Σ Γ n6.(aa_dom).
   { exists n6.(aa_sdom). split;[exact domain|constructor].
     exact (PCUICErasureMismatch.quot_lift_argument_relevant wfΣ hNorm hInj declared kind typed). }
   eapply (PCUICNormalComplete.quot_lift_contraction_not_whnf wfΣ hNorm hInj);
     [exact declared|exact kind|exact declaredmk|exact kindmk|exact matched|exact checked|exact relevantarg|exact stop].
 - exact (lift_payload_nonprop_step _ red1 lift u decl n1 n2 n3 n4 n5 n6
      mk instance cb m1 m2 m3 eq_refl declared kind declaredmk kindmk matched).
Qed.

End Source.
End TemplateDeltaFreeQuotTyping.
