(* Distributed under the terms of the MIT license. *)
(** Worker and term agreement, weak-head simulation and the verdict theorems of partial conversion.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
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

End TemplateConversionWorkerPositive.

From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.

(** * [TemplateConversionPositiveHeadAgreement] *)
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICSafeConversionView PCUICSafeConversionHeadComparison PCUICConstructorComparison.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.
Module TemplateConversionPositiveHeadAgreement.
End TemplateConversionPositiveHeadAgreement.

(** * [TemplateConversionWorkerAgreement] *)
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
Module TemplateConversionWorkerAgreement.

End TemplateConversionWorkerAgreement.

(** * [TemplateConversionOpaqueHeads] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionOpaqueHeads.
End TemplateConversionOpaqueHeads.

(** * [TemplateConversionWhnfSimulation] *)
Module TemplateConversionWhnfSimulation.
End TemplateConversionWhnfSimulation.

(** * [TemplateConversionWhnfCaseShape] *)
From MetaRocq.SafeChecker Require PCUICCertifiedTypeComputation.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonEquivalence.
Module TemplateConversionWhnfCaseShape.
End TemplateConversionWhnfCaseShape.

(** * [TemplateConversionWhnfApplication] *)
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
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

(** The environment must be well formed: a bodyless quotient eliminator applied to its matched argument is
    neutral only because its declaration has no body, which is read off the well-formedness proof. *)
Lemma template_certified_spine_head_whnf {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ) Γ f args :
 C.whnf Σ Γ (mkApps f args) -> C.whnf Σ Γ f.
Proof.
 induction args as [|a args ih] in f |- *; intro normal; [exact normal|].
 specialize (ih (mkApp a f) normal). destruct a as [na sa sb A B value].
 exact (PCUICNormalComplete.application_whnf_function wfΣ _ _ _ _ _ _ _ _ ih).
Qed.

Import TemplateConversionSimulations.TemplateConversionApplication TemplateConversionWhnfSimulation PCUICFixArgumentRelevance.

End TemplateConversionWhnfApplication.

(** * [TemplateConversionErasedHeadOrder] *)
Module TemplateConversionErasedHeadOrder.
End TemplateConversionErasedHeadOrder.

(** * [TemplateConversionWhnfCaseGuard] *)
Module TemplateConversionWhnfCaseGuard.
End TemplateConversionWhnfCaseGuard.

(** * [TemplateConversionSingletonPreparation] *)
Module TemplateConversionSingletonPreparation.

End TemplateConversionSingletonPreparation.

(** * [TemplateConversionWhnfSingleton] *)
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalComparison.
Module TemplateConversionWhnfSingleton.

End TemplateConversionWhnfSingleton.

(** * [TemplateConversionProjectionRelevance] *)
From MetaRocq.PCUIC Require PCUICIrrelevantFields.
Module TemplateConversionProjectionRelevance.
End TemplateConversionProjectionRelevance.

(** * [TemplateConversionWhnfProjection] *)
Module TemplateConversionWhnfProjection.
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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).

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
 (* The two body types are only chain related (TO_REVIEW note 37), so the
    lets are compared through their zeta reducts: the right let is first
    moved onto the left definition, keeping its own body type. *)
 pose proof (codRL := alpha_vdef_typ (wfΣ := wfΣ) annots sorts declL declR types definitions codR).
 pose proof (wfΓ := typing_wf_local domainL).
 pose proof (wfL := typing_wf_local bodyL).
 pose proof (sub := PCUICSubslet.subslet_def_tip (na := na) (sT := s) (unlift_TermTyp declL)).
 pose proof (c1 := cumul_zeta typing Σ Γ Conv na A body value B s sB declL bodyL codL).
 pose proof (c2 := PCUICSubstCongr.conv_subslet_subst_conv (wfΣ := wfΣ) (Ξ := [vdef na s value A]) wfΓ wfL sub convertedBody).
 pose proof (c3 := cumul_zeta typing Σ Γ Conv na A body' value B' s sB' declL commonBody codRL).
 assert (c4 : cumulSpec0 typing Σ Γ Conv (tLetIn na' s' value' A' body' B') (tLetIn na s value A body' B')
   (B' {0 := value'})).
 { eapply cumul_LetIn.
   - now symmetry.
   - now apply compare_sort_sym'.
   - exact (typing_wf_sort wfΣ domainL).
   - exact declR.
   - eapply conversion_retype; [exact wfΣ|eapply cumul_Sym; exact definitions|].
     exact (unlift_TermTyp declR).
   - eapply conversion_retype; [exact wfΣ|eapply cumul_Sym; exact types|exact domainR].
   - exact (cumul_Refl typing Σ _ Conv _ _ codR).
   - exact (cumul_Refl typing Σ _ Conv _ _ bodyR). }
 pose proof (hcl := PCUICClosedTyp.typing_closed_context (wfΣ := wfΣ) domainL).
 apply sq.
 pose proof (e1 := conversion_retype wfΣ c1 left).
 pose proof (e2 := conversion_retype wfΣ c2 (cumul_typing wfΣ _ Conv _ _ _ e1).2).
 pose proof (e3 := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ c3) (cumul_typing wfΣ _ Conv _ _ _ e2).2).
 pose proof (e4 := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ c4) (cumul_typing wfΣ _ Conv _ _ _ e3).2).
 eapply cumul_Trans; [exact hcl|exact e1|].
 eapply cumul_Trans; [exact hcl|exact e2|].
 eapply cumul_Trans; [exact hcl|exact e3|exact e4].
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
(** Only a literal, under a tower of lifts, erases to a literal. *)
Lemma trans_literal_inv t p : trans t = trans (tPrim p) -> ∑ q, strip_up t = tPrim q.
Proof.
 induction t; intro e; try (cbn [strip_up trans] in e |- *; exact (IHt e)).
 all: destruct p as [tag m]; destruct m; cbn [trans trans_prim strip_up] in e |- *; try discriminate e;
 try solve [eexists; reflexivity].
 all: try (destruct (trans t3); cbn in e; discriminate e).
 all: try (destruct args; cbn in e; discriminate e).
Qed.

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
 all: try (match goal with e : trans ?x = trans (tPrim _) |- _ =>
   lazymatch x with tPrim _ => fail | _ => exfalso; destruct (trans_literal_inv _ _ e) as [? ?]; discriminate end end).
 all: try (match goal with e : trans (tPrim _) = trans ?x |- _ =>
   lazymatch x with tPrim _ => fail | _ => exfalso; destruct (trans_literal_inv _ _ (eq_sym e)) as [? ?]; discriminate end end).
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

 - match goal with ih : tPrimProp _ _ |- _ => rename ih into ihs end.
   match goal with |- ∥ cumulSpec0 _ _ _ _ (tPrim ?q) (tPrim ?q') _ ∥ => destruct q as [tag m]; destruct q' as [tag' m'] end.
   destruct m as [i|fl|st|a]; destruct m' as [i'|fl'|st'|a'];
     cbn [trans trans_prim] in erased; try discriminate erased.
   1-3: injection erased as <-; apply sq; now apply cumul_Refl.
   injection erased as eU eV eD eT. cbn in ihs. destruct ihs as (ihT & ihD & ihV).
   refine (template_prim_array_heterogeneous_conversion wfΣ _ _ _ eU (ihT _ _ eT) (ihD _ _ eD) _ _ _ left right).
   clear -ihV eV. revert eV. generalize a'.(array_value) as ys.
   induction ihV as [|x xs ihx _ IH]; intros [|y ys] eV; cbn in eV; try discriminate eV.
   + constructor.
   + injection eV as ex eys. constructor; [exact (ihx _ _ ex)|exact (IH _ eys)].
Qed.
End Coherence.
End TemplateConversionErasureCoherence.

Export TemplateConversionWorkerPositive TemplateConversionPositiveHeadAgreement TemplateConversionWorkerAgreement TemplateConversionOpaqueHeads TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionWhnfApplication TemplateConversionErasedHeadOrder TemplateConversionWhnfCaseGuard TemplateConversionSingletonPreparation TemplateConversionWhnfSingleton TemplateConversionProjectionRelevance TemplateConversionWhnfProjection TemplateConversionLocalModel TemplateConversionErasureCoherence.
