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
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateCheckCompleteness.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.

(** * [TemplateConversionWorkerPositive] *)
From MetaRocq.SafeChecker Require TemplateCheckCompleteness PCUICConversionCongruence TemplateConversionAgreements.
Module TemplateConversionWorkerPositive.

End TemplateConversionWorkerPositive.

From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness TemplateBidirectional PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require PCUICConversionChain.

(** * [TemplateConversionPositiveHeadAgreement] *)
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICSubstCongr.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.SafeChecker Require PCUICSafeConversionView PCUICSafeConversionHeadComparison PCUICConstructorComparison.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.
Module TemplateConversionPositiveHeadAgreement.
End TemplateConversionPositiveHeadAgreement.

(** * [TemplateConversionWorkerAgreement] *)
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
Module TemplateConversionWorkerAgreement.

End TemplateConversionWorkerAgreement.

(** * [TemplateConversionOpaqueHeads] *)
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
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
From MetaRocq.PCUIC.Conversion Require PCUICErasureSimulation PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
Module TemplateConversionWhnfApplication.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certificates for Template application evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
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
From MetaRocq.SafeChecker Require TemplateConversionPartial.
From MetaRocq.Utils Require PartialFixpoint.
From Partial Require Util Partial PFix.
Module TemplateConversionLocalModel.
Arguments existT {A P}.
(** Local evaluator semantics. These rules describe finite executions and
    partial results; they make no assumption of termination. *)
Import TemplateConversion TemplateConversionPartial PartialFixpoint.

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

(** An execution of a step tree whose recursive calls all satisfy a
    predicate. It is the premise of the induction principle on calls: a
    call of a local request is justified by an execution of its step, so a
    property of calls is proved from the property of the calls below. *)
Inductive template_exec_with (call : forall q, template_response q -> Prop)
  (P : forall q, template_response q -> Prop) {X : Type} :
  orec template_request template_response X -> X -> Prop :=
| template_exec_with_ret x : template_exec_with call P (o_ret x) x
| template_exec_with_grd (G : hProp) (k : G -> orec template_request template_response X) h y :
    template_exec_with call P (k h) y -> template_exec_with call P (o_grd G k) y
| template_exec_with_rec q (k : template_response q -> orec template_request template_response X) x y :
    call q x -> P q x -> template_exec_with call P (k x) y ->
    template_exec_with call P (o_rec q k) y.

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
 template_local_grd : forall X (G : hProp) (k : G -> orec template_request template_response X) h y,
   template_local_exec (k h) y -> template_local_exec (o_grd G k) y;
 template_local_grd_inv : forall X (G : hProp) (k : G -> orec template_request template_response X) y,
   template_local_exec (o_grd G k) y -> exists h, template_local_exec (k h) y;
 template_local_call_ind : forall (P : forall q, template_response q -> Prop),
   (forall q result, template_local_request q = true -> template_local_call q result ->
     template_exec_with template_local_call P (TemplatePartial.step declarations universes q) result ->
     P q result) ->
   (forall q result, template_local_request q = false -> template_local_call q result -> P q result) ->
   forall q result, template_local_call q result -> P q result;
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
Arguments template_local_grd {declarations universes template_local_model X} G k h y _.
Arguments template_local_grd_inv {declarations universes template_local_model X} G k y _.
Arguments template_local_call_ind {declarations universes template_local_model} P _ _ q result _.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionSimulations.TemplateConversionReduction TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionSyntactic TemplateSyntaxEquality TemplateCheckCompleteness PCUICConversionCongruence.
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
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).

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
   (conv_typing wfΣ _  _ _ _ types).2 domainR).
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
 pose proof (c1 := conv_zeta typing Σ Γ  na A body value B s sB declL bodyL codL).
 pose proof (c2 := PCUICSubstCongr.conv_subslet_subst_conv (wfΣ := wfΣ) (Ξ := [vdef na s value A]) wfΓ wfL sub convertedBody).
 pose proof (c3 := conv_zeta typing Σ Γ  na A body' value B' s sB' declL commonBody codRL).
 assert (c4 : convSpec0 typing Σ Γ  (tLetIn na' s' value' A' body' B') (tLetIn na s value A body' B')
   (B' {0 := value'})).
 { eapply conv_LetIn.
   - now symmetry.
   - now apply compare_sort_sym'.
   - exact (typing_wf_sort wfΣ domainL).
   - exact declR.
   - eapply conversion_retype; [exact wfΣ|eapply conv_Sym; exact definitions|].
     exact (unlift_TermTyp declR).
   - eapply conversion_retype; [exact wfΣ|eapply conv_Sym; exact types|exact domainR].
   - exact (conv_Refl typing Σ _  _ _ codR).
   - exact (conv_Refl typing Σ _  _ _ bodyR). }
 pose proof (hcl := PCUICClosedTyp.typing_closed_context (wfΣ := wfΣ) domainL).
 apply sq.
 pose proof (e1 := conversion_retype wfΣ c1 left).
 pose proof (e2 := conversion_retype wfΣ c2 (conv_typing wfΣ _  _ _ _ e1).2).
 pose proof (e3 := conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ c3) (conv_typing wfΣ _  _ _ _ e2).2).
 pose proof (e4 := conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ c4) (conv_typing wfΣ _  _ _ _ e3).2).
 eapply conv_Trans; [exact hcl|exact e1|].
 eapply conv_Trans; [exact hcl|exact e2|].
 eapply conv_Trans; [exact hcl|exact e3|exact e4].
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
Lemma trans_literal_inv t p : trans t = trans (tPrim p) -> ∑ q, source_surface_core t = tPrim q.
Proof.
 induction t; intro e; try (cbn [source_surface_core trans] in e |- *; exact (IHt e));
   try (cbn [source_surface_core trans] in e |- *; exact (IHt2 e)).
 all: destruct p as [tag m]; destruct m; cbn [trans trans_prim source_surface_core] in e |- *; try discriminate e;
 try solve [eexists; reflexivity].
 all: try (destruct (trans t3); cbn in e; discriminate e).
 all: try (destruct args; cbn in e; discriminate e).
Qed.

Import PCUICErasureSimulation PCUICEquality PCUICCases PCUICGlobalEnv.

Lemma ea_strip_up u : ea (strip_up u) = ea u.
Proof. induction u; cbn [strip_up]; try reflexivity. cbn [erase_annotations]. exact IHu. Qed.

Lemma trans_strip_up u : trans (strip_up u) = trans u.
Proof. induction u; cbn [strip_up]; try reflexivity. cbn [trans]. exact IHu. Qed.

Lemma strip_up_typed {Γ u U} : Σ ⨾ Γ ⊢ u : U -> ∑ U', Σ ⨾ Γ ⊢ strip_up u : U'.
Proof.
 induction u in U |- *; intro h; try (exists U; exact h).
 cbn [strip_up]. exact (IHu _ (fst (PCUICConversionBoundary.inversion_tUp h))).
Qed.

Lemma strip_up_unlifted u : match strip_up u with tUp _ _ _ => False | _ => True end.
Proof. induction u; cbn [strip_up]; trivial. Qed.

(** The same below both kinds of lift. *)
Lemma ea_core u : ea (source_surface_core u) = ea u.
Proof.
 induction u; cbn [source_surface_core]; try reflexivity; cbn [erase_annotations];
   [exact IHu|exact IHu2].
Qed.

Lemma core_typed {Γ u U} : Σ ⨾ Γ ⊢ u : U -> ∑ U', Σ ⨾ Γ ⊢ source_surface_core u : U'.
Proof.
 induction u in U |- *; intro h; try (exists U; exact h).
 - cbn [source_surface_core]. exact (IHu _ (fst (PCUICConversionBoundary.inversion_tUp h))).
 - cbn [source_surface_core].
   destruct (ComputationalSoundness.inversion_tUpA_parts h)
     as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
   exact (IHu2 _ hf).
Qed.

Lemma upto_names_names_eq Γ Γ' Δ : eq_context_upto_names Γ Δ -> eq_context_upto_names Γ' Δ ->
 map decl_name Γ = map decl_name Γ' -> Γ = Γ'.
Proof.
 intro h; induction h in Γ' |- *; intros h' e; destruct Γ' as [|d' Γ'].
 1: reflexivity. 1: inversion h'. 1: inversion h'.
 inversion h' as [|? ? ? ? r' h'']; subst.
 cbn in e; injection e as e1 e2. f_equal; [|exact (IHh _ h'' e2)].
 destruct r; inversion r'; subst; cbn in e1; subst; reflexivity.
Qed.

Lemma All2i_cons_r_inv {A B} {R : nat -> A -> B -> Type} {n l y ys} :
 All2i R n l (y :: ys) -> ∑ x l', (l = x :: l') × R n x y × All2i R (S n) l' ys.
Proof. intro h. depelim h. eexists _, _. split; [reflexivity|split; assumption]. Qed.

Definition agreement_ih (t : term) : Type :=
 forall u Γ Γ' T U, trans t = trans u -> Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Γ' ⊢ u : U -> ea t = ea u.

Lemma ea_list_agree xs : forall ys Γ Γ', All agreement_ih xs ->
 All (fun a => ∑ A, Σ ⨾ Γ ⊢ a : A) xs -> All (fun a => ∑ A, Σ ⨾ Γ' ⊢ a : A) ys ->
 map trans xs = map trans ys -> map ea xs = map ea ys.
Proof.
 induction xs as [|x xs IH]; intros [|y ys] Γ Γ' ih tx ty e; try discriminate e; [reflexivity|].
 inversion ih as [|? ? ihx ih']; subst. inversion tx as [|? ? [A a] tx']; subst.
 inversion ty as [|? ? [B b] ty']; subst. cbn in e |- *. injection e as ex exs.
 f_equal; [exact (ihx _ _ _ _ _ ex a b)|exact (IH _ _ _ ih' tx' ty' exs)].
Qed.

Lemma ea_branches_agree ci md : forall brs n ctors brs',
 All (fun b => agreement_ih b.(bbody)) brs ->
 All2i (fun i cd br => eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) × ∑ Δ T, Σ ⨾ Δ ⊢ br.(bbody) : T) n ctors brs ->
 All2i (fun i cd br => eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) × ∑ Δ T, Σ ⨾ Δ ⊢ br.(bbody) : T) n ctors brs' ->
 All2 (fun b b' => map decl_name b.(bcontext) = map decl_name b'.(bcontext) /\ trans b.(bbody) = trans b'.(bbody)) brs brs' ->
 map (fun b => {| bcontext := erase_context_with erase_annotations b.(bcontext); bbody := ea b.(bbody) |}) brs =
 map (fun b => {| bcontext := erase_context_with erase_annotations b.(bcontext); bbody := ea b.(bbody) |}) brs'.
Proof.
 induction brs as [|b brs IH]; intros n ctors [|b' brs'] ih hl hr e; inversion e; subst; [reflexivity|].
 match goal with h : _ /\ _ |- _ => destruct h as [en eb] end.
 inversion ih as [|? ? ihb ih']; subst.
 destruct (All2i_cons_r_inv hl) as [cd [cds [-> [[cl [Δ [T tb]]] hl']]]].
 destruct (All2i_cons_r_inv hr) as [cd' [cds' [ec [[cr [Δ' [T' tb']]] hr']]]].
 injection ec as <- <-. cbn.
 f_equal; [f_equal; [rw (upto_names_names_eq _ _ _ cl cr en); reflexivity|exact (ihb _ _ _ _ _ eb tb tb')]|].
 eapply IH; eassumption.
Qed.

Lemma ea_defs_agree : forall m m',
 All (fun d => agreement_ih d.(dtype) × agreement_ih d.(dbody)) m ->
 All (fun d => (∑ Γ T, Σ ⨾ Γ ⊢ d.(dtype) : T) × (∑ Γ T, Σ ⨾ Γ ⊢ d.(dbody) : T)) m ->
 All (fun d => (∑ Γ T, Σ ⨾ Γ ⊢ d.(dtype) : T) × (∑ Γ T, Σ ⨾ Γ ⊢ d.(dbody) : T)) m' ->
 All2 (fun d d' => d.(dname) = d'.(dname) /\ trans d.(dtype) = trans d'.(dtype) /\ trans d.(dbody) = trans d'.(dbody) /\ d.(rarg) = d'.(rarg)) m m' ->
 map (map_def_su (S := sort) (fun _ => er_sort) erase_annotations erase_annotations) m =
 map (map_def_su (S := sort) (fun _ => er_sort) erase_annotations erase_annotations) m'.
Proof.
 induction m as [|d m IH]; intros [|d' m'] ih hl hr e; inversion e; subst; [reflexivity|].
 match goal with h : _ /\ _ |- _ => destruct h as [en [ety [ebd er]]] end.
 inversion ih as [|? ? [iht ihb] ih']; subst.
 inversion hl as [|? ? [[Γ1 [T1 t1]] [Γ2 [T2 t2]]] hl']; subst.
 inversion hr as [|? ? [[Γ3 [T3 t3]] [Γ4 [T4 t4]]] hr']; subst.
 cbn. f_equal; [|eapply IH; eassumption].
 destruct d, d'; cbn in *; unfold map_def_su; cbn. subst.
 rw (iht _ _ _ _ _ ety t1 t3) (ihb _ _ _ _ _ ebd t2 t4). reflexivity.
Qed.

Lemma template_erasure_agreement t :
 forall u Γ Γ' T U, trans t = trans u ->
 Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Γ' ⊢ u : U -> ea t = ea u.
Proof.
 induction t using term_forall_list_ind;
 intros other Γ Γ' T U erased left right.
 all: try (lazymatch type of left with typing _ _ (tUp _ _ _) _ =>
   cbn [trans] in erased; cbn [erase_annotations];
   exact (IHt _ _ _ _ _ erased (fst (PCUICConversionBoundary.inversion_tUp left)) right) end).
 all: try (lazymatch type of left with typing _ _ (tUpA _ _ _) _ =>
   cbn [trans] in erased; cbn [erase_annotations];
   destruct (ComputationalSoundness.inversion_tUpA_parts left)
     as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _);
   match goal with IH : forall u Γ Γ' T U, trans ?f = _ -> _ |- ea ?f = _ =>
     exact (IH _ _ _ _ _ erased hf right) end end).
 all: rw -(ea_core other); rw -(source_surface_core_trans other) in erased;
   destruct (core_typed right) as [U' right']; clear right;
   pose proof (unliftedR := TemplateConversionSimulations.TemplateConversionSimulation.source_surface_core_not_lift other);
   remember (source_surface_core other) as o eqn:eo; clear eo other.
 all: pose proof (supportedL := template_source_supported left);
 pose proof (supportedR := template_source_supported right');
 pose proof (appsL := template_source_application_origin_unlifted wfΣ hInj hNorm left I);
 pose proof (appsR := template_source_application_origin_unlifted wfΣ hInj hNorm right' unliftedR);
 rw erased in appsL;
 lazymatch type of left with typing _ _ ?source _ =>
 assert (apps : isApp source = isApp o) by congruence;
 try (assert (heads : template_origin_head source = template_origin_head o)
   by (rw -(template_erasure_nonapplication_head source eq_refl)
          -(template_erasure_nonapplication_head o ltac:(symmetry; exact apps)); congruence))
 end;
 destruct o; cbn [isApp] in apps; try discriminate apps; try contradiction;
 try (cbn [template_origin_head trans] in heads; try discriminate heads).
 all: try (match goal with e : trans ?x = trans (tPrim _) |- _ =>
   lazymatch x with tPrim _ => fail | _ => exfalso; destruct (trans_literal_inv _ _ e) as [? ?]; discriminate end end).
 all: try (match goal with e : trans (tPrim _) = trans ?x |- _ =>
   lazymatch x with tPrim _ => fail | _ => exfalso; destruct (trans_literal_inv _ _ (eq_sym e)) as [? ?]; discriminate end end).
 all: try solve [injection heads; intros; subst; reflexivity].
 - injection heads as names doms cods. subst.
   destruct (inversion_tProd left) as [dl cl]. destruct (inversion_tProd right') as [dr cr].
   cbn [erase_annotations]. f_equal;
     [exact (IHt1 _ _ _ _ _ doms (unlift_TypUniv dl) (unlift_TypUniv dr))|exact (IHt2 _ _ _ _ _ cods cl cr)].
 - injection heads as names doms bods. subst.
   destruct (inversion_tLambda (wfΣ := wfΣ) left) as [dl [_ bl]]. destruct (inversion_tLambda (wfΣ := wfΣ) right') as [dr [_ br]].
   cbn [erase_annotations]. f_equal;
     [exact (IHt1 _ _ _ _ _ doms (unlift_TypUniv dl) (unlift_TypUniv dr))|exact (IHt3 _ _ _ _ _ bods bl br)].
 - injection heads as names vals doms bods. subst.
   destruct (inversion_tLetIn left) as [? [dl [_ bl]]]. destruct (inversion_tLetIn right') as [? [dr [_ br]]].
   cbn [erase_annotations]. f_equal;
     [exact (IHt1 _ _ _ _ _ vals (unlift_TermTyp dl) (unlift_TermTyp dr))
     |exact (IHt2 _ _ _ _ _ doms (unlift_TypUniv dl) (unlift_TypUniv dr))
     |exact (IHt3 _ _ _ _ _ bods bl br)].
 - cbn [trans] in erased.
   destruct (template_flat_application_injective _ _ _ _
      (template_flat_trans t3) (template_flat_trans o3) erased) as [functions arguments].
   destruct (inversion_tApp (wfΣ := wfΣ) left) as [_ [_ [fl al]]]. destruct (inversion_tApp (wfΣ := wfΣ) right') as [_ [_ [fr ar]]].
   cbn [erase_annotations]. f_equal; [exact (IHt3 _ _ _ _ _ functions fl fr)|exact (IHt4 _ _ _ _ _ arguments al ar)].
 - injection heads as inds instances. subst.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   destruct (inversion_tInd left) as [? [? [_ [_ [_ wl]]]]].
   destruct (inversion_tInd right') as [? [? [_ [_ [_ wr]]]]].
   cbn [erase_annotations]. f_equal.
   exact (ea_list_agree _ _ _ _ X (template_context_arguments_typed wl) (template_context_arguments_typed wr) arguments).
 - injection heads as inds indices instances. subst.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   destruct (inversion_tConstruct (wfΣ := wfΣ) left) as [? [? [? [_ [_ [_ wl]]]]]].
   destruct (inversion_tConstruct (wfΣ := wfΣ) right') as [? [? [? [_ [_ [_ wr]]]]]].
   cbn [erase_annotations]. f_equal.
   exact (ea_list_agree _ _ _ _ X (template_context_arguments_typed wl) (template_context_arguments_typed wr) arguments).
 - injection heads as cases instances parameters contexts returns indices scrutinees branches.
   subst indn. destruct X as [parsIH [indsIH [contextIH returnIH]]].
   destruct (ComputationalSoundness.annotated_case_parts left) as [ps [md [id [hd [hret [hc [hside hbr]]]]]]].
   destruct (ComputationalSoundness.annotated_case_parts right') as [ps' [md' [id' [hd' [hret' [hc' [hside' hbr']]]]]]].
   assert (emd : md = md' × id = id').
   { pose proof (declared_inductive_to_gen (wfΣ := wfΣ) hd) as g. pose proof (declared_inductive_to_gen (wfΣ := wfΣ) hd') as g'.
     destruct (declared_inductive_inj g' g). split; assumption. }
   destruct emd as [<- <-].
   destruct hside as [_ _ _ _ convL _ _ instL _ _ idxL _].
   destruct hside' as [_ _ _ _ convR _ _ instR _ _ idxR _].
   pose proof (All_app (template_context_arguments_typed instL)) as [parL inL].
   pose proof (All_app (template_context_arguments_typed instR)) as [parR inR].
   clear idxL idxR.
   destruct hbr as [_ bL]. destruct hbr' as [_ bR].
   assert (ebr : All2 (fun b b' => map decl_name b.(bcontext) = map decl_name b'.(bcontext) /\ trans b.(bbody) = trans b'.(bbody)) l brs).
   { clear -branches. induction l in brs, branches |- *; destruct brs; try discriminate branches; constructor;
       cbn in branches; injection branches as en eb etl; [split; assumption|exact (IHl _ etl)]. }
   destruct p, p0. cbn in *.
   pose proof (upto_names_names_eq _ _ _ convL convR contexts) as ->.
   cbn [erase_annotations]. f_equal; [f_equal| |].
   all: try solve [reflexivity | congruence
     | exact (ea_list_agree _ _ _ _ parsIH parL parR parameters)
     | exact (ea_list_agree _ _ _ _ indsIH inL inR indices)
     | exact (returnIH _ _ _ _ _ returns hret hret')
     | exact (IHt _ _ _ _ _ scrutinees hc hc')].
   eapply ea_branches_agree; [exact (All_impl X0 (fun b h => snd h))| | |exact ebr].
     * eapply All2i_impl; [exact bL|]. cbn. intros i cd br [h rest]. cbv zeta in rest. destruct rest as [_ [hb _]].
       exact (h, (_; (_; hb))).
     * eapply All2i_impl; [exact bR|]. cbn. intros i cd br [h rest]. cbv zeta in rest. destruct rest as [_ [hb _]].
       exact (h, (_; (_; hb))).
 - injection heads as projections scrutinees. subst.
   destruct (inversion_tProj (wfΣ := wfΣ) left) as [? [? [? [? [_ [_ [cl _]]]]]]].
   destruct (inversion_tProj (wfΣ := wfΣ) right') as [? [? [? [? [_ [_ [cr _]]]]]]].
   cbn [erase_annotations]. f_equal. exact (IHt _ _ _ _ _ scrutinees cl cr).
 - injection heads as definitions selected. subst idx.
   cbn [erase_annotations]. f_equal.
   assert (edefs : All2 (fun d d' => d.(dname) = d'.(dname) /\ trans d.(dtype) = trans d'.(dtype) /\ trans d.(dbody) = trans d'.(dbody) /\ d.(rarg) = d'.(rarg)) m mfix).
   { clear -definitions. induction m in mfix, definitions |- *; destruct mfix; try discriminate definitions; constructor;
       cbn in definitions; injection definitions as en et eb er etl; [repeat split; assumption|exact (IHm _ etl)]. }
   destruct (PCUICErasureNormalDeterminism.fix_typing_parts left) as [_ [_ [tl [bl _]]]].
   destruct (PCUICErasureNormalDeterminism.fix_typing_parts right') as [_ [_ [tr [br _]]]].
   eapply ea_defs_agree; [exact X| | |exact edefs].
   + eapply All_impl; [exact (All_mix (on_def_type_typing Σ tl) (PCUICErasureNormalDeterminism.def_body_typing bl))|].
     intros d [a b]. exact ((_; (_; a)), (_; (_; b))).
   + eapply All_impl; [exact (All_mix (on_def_type_typing Σ tr) (PCUICErasureNormalDeterminism.def_body_typing br))|].
     intros d [a b]. exact ((_; (_; a)), (_; (_; b))).
 - injection heads as definitions selected. subst idx.
   cbn [erase_annotations]. f_equal.
   assert (edefs : All2 (fun d d' => d.(dname) = d'.(dname) /\ trans d.(dtype) = trans d'.(dtype) /\ trans d.(dbody) = trans d'.(dbody) /\ d.(rarg) = d'.(rarg)) m mfix).
   { clear -definitions. induction m in mfix, definitions |- *; destruct mfix; try discriminate definitions; constructor;
       cbn in definitions; injection definitions as en et eb er etl; [repeat split; assumption|exact (IHm _ etl)]. }
   destruct (PCUICErasureNormalDeterminism.cofix_typing_parts left) as [_ [_ [tl [bl _]]]].
   destruct (PCUICErasureNormalDeterminism.cofix_typing_parts right') as [_ [_ [tr [br _]]]].
   eapply ea_defs_agree; [exact X| | |exact edefs].
   + eapply All_impl; [exact (All_mix (on_def_type_typing Σ tl) (PCUICErasureNormalDeterminism.def_body_typing bl))|].
     intros d [a b]. exact ((_; (_; a)), (_; (_; b))).
   + eapply All_impl; [exact (All_mix (on_def_type_typing Σ tr) (PCUICErasureNormalDeterminism.def_body_typing br))|].
     intros d [a b]. exact ((_; (_; a)), (_; (_; b))).
 - match goal with ih : tPrimProp _ _ |- _ => rename ih into ihs end.
   destruct p as [tag m]; destruct prim as [tag' m'].
   destruct m as [i|fl|st|a]; destruct m' as [i'|fl'|st'|a'];
     cbn [trans trans_prim] in erased; try discriminate erased.
   1-3: injection erased as <-; reflexivity.
   injection erased as eU eV eD eT. cbn in ihs. destruct ihs as (ihT & ihD & ihV).
   destruct (inversion_tPrim (wfΣ := wfΣ) left) as [? [? [_ [_ [_ [_ hl]]]]]].
   destruct (inversion_tPrim (wfΣ := wfΣ) right') as [? [? [_ [_ [_ [_ hr]]]]]].
   depelim hl. depelim hr.
   destruct a, a'; cbn in *. subst.
   cbn [erase_annotations map_prim]. unfold map_array_model. cbn.
   repeat match goal with h : All (fun x => Σ ;;; ?G |- x : ?T) ?l |- _ =>
     pose proof (All_impl h (fun x hx => (T; hx) : ∑ A, Σ ;;; G |- x : A)); clear h end.
   do 3 f_equal. f_equal.
   all: try solve [eapply ihT; [exact eT|eassumption|eassumption]
     | eapply ihD; [exact eD|eassumption|eassumption]
     | eapply ea_list_agree; [exact ihV|eassumption|eassumption|exact eV]].
 - (* string literal: the expansions agree *)
   cbn [template_origin_head trans] in heads. injection heads as <- <- exps.
   destruct (PCUICAlphaAdmissible.inversion_tStr left) as [el _].
   destruct (PCUICAlphaAdmissible.inversion_tStr right') as [er _].
   cbn [erase_annotations]. f_equal. exact (IHt _ _ _ _ _ exps el er).
Qed.

Theorem template_erasure_structural_coherence {Γ t u A B} :
 trans t = trans u -> Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : B -> PCUICConversionChain.Chain Σ Γ A B ->
 ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥.
Proof.
 intros erased left right ch. sq.
 eapply PCUICCertifiedNormalComputation.erasure_coherence; try eassumption.
 all: try exact (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison).
 - exact (normal_ctx_move_refl (typing_wf_local left), eq_refl).
 - exact (template_erasure_agreement t u Γ Γ A B erased left right).
Qed.
(** An erased join closes to a conversion once the types are chain related:
    the witnesses are converted to each other by erasure coherence and each
    is converted back to its own term. *)
Theorem template_erased_join_conversion {Γ t u A B} :
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u ->
 Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : B -> PCUICConversionChain.Chain Σ Γ A B ->
 ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥.
Proof.
 intros join left right ch.
 destruct (join _ _ left right) as [[t' [u' [ct [cu e]]]]].
 pose proof (t'A := (conv_typing wfΣ _  _ _ _ ct).2).
 pose proof (u'B := (conv_typing wfΣ _  _ _ _ cu).2).
 pose proof (uA := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) right).
 pose proof (cuA := conversion_retype wfΣ cu uA).
 assert (cw : convSpec0 typing Σ Γ  t' u' A).
 { eapply PCUICCertifiedNormalComputation.erasure_coherence; try eassumption.
   all: try exact (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison).
   exact (normal_ctx_move_refl (typing_wf_local left), eq_refl). }
 sq. pose proof (closed := PCUICClosedTyp.typing_closed_context (wfΣ := wfΣ) left).
 eapply conv_Trans; [exact closed|exact ct|].
 eapply conv_Trans; [exact closed|exact cw|].
 exact (conv_Sym _ _ _  _ _ _ cuA).
Qed.
End Coherence.
End TemplateConversionErasureCoherence.

Export TemplateConversionWorkerPositive TemplateConversionPositiveHeadAgreement TemplateConversionWorkerAgreement TemplateConversionOpaqueHeads TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionWhnfApplication TemplateConversionErasedHeadOrder TemplateConversionWhnfCaseGuard TemplateConversionSingletonPreparation TemplateConversionWhnfSingleton TemplateConversionProjectionRelevance TemplateConversionWhnfProjection TemplateConversionLocalModel TemplateConversionErasureCoherence.
