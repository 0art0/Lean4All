(* Distributed under the terms of the MIT license. *)
(** End-to-end totality of the inference-mode comparison: the join of the
    two inferred types, and the comparison at the join. Split from
    [TemplateConversionSplitTotality]. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionBackend.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionOrigins TemplateConversionComparisonRanks TemplateConversionTwoContexts TemplateConversionSplitValues TemplateConversionSplitTypes TemplateConversionSplitNeutrals TemplateConversionVerdicts.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTotality.
From Equations Require Equations.
From Stdlib Require ssreflect Logic.Eqdep_dec.
(** * [TemplateConversionTwoContextsInferredTotal] *)
From MetaRocq.PCUIC.Conversion Require PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalStructuralComplete PCUICChainCollapse PCUICArityRaise.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionCumulSound PCUICRaiseConversion PCUICSafeConversionElChains.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
Module TemplateConversionTwoContextsInferredTotal.
Arguments existT {A P}.
(** End-to-end correctness of direct comparison with inferred types and sorts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionTwoContextsJoint TemplateConversionTwoContextsTotal TemplateConversionTwoContextsReaderTotal PCUICSafeConversionView PCUICSafeConversionComplete.
Import TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionSplitTotality.TemplateConversionTwoContextsReaderTotal TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.
Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Totality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (environment : template_environment_view Σ declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Context (head_rule : forall Γ t (parent : template_head_task (Σ := Σ) Γ t),
  (forall child, template_task_lt child (task_head Γ t parent) ->
    template_partial_head_call_progress
      (model := template_split_local_model declarations universes) child) ->
  template_partial_head_call_progress
    (model := template_split_local_model declarations universes) (task_head Γ t parent)).
Let body := @template_split_body declarations universes backend.
Local Abbreviation run := (PartialFixpoint.computational_pfix body).
Context (leaves : forall Γ t T, typing Σ Γ t T -> template_split_leaf t ->
  {X : term & typing Σ Γ t X *
    graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}).
(** The value comparison on two terms of one type is total. *)
Context (value_total : forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
  ∥ typing Σ Γ A (tSort s) ∥ -> exists answer,
  run (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
  (answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥)).

Lemma template_backend_graph_value q result : graph body q result -> run q ↦ result.
Proof. exact (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _)). Qed.

Lemma template_backend_infer_entry Γ t u A B J sJ result
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (joined : template_join_with run Γ A B ↦ Some (Some J))
 (sorted : graph body (split_local (request_sort Γ J)) (Some sJ))
 (continued : run (split_compare Γ J sJ Γ J sJ t u) ↦ result) :
 infer_template_conversion_with run Γ t u ↦ result.
Proof.
 unfold infer_template_conversion_with.
 eapply hasdef_bind with (w := Some A); [apply template_backend_graph_value; exact left|].
 eapply hasdef_bind with (w := Some B); [apply template_backend_graph_value; exact right|].
 eapply hasdef_bind with (w := Some (Some J)); [exact joined|].
 eapply hasdef_bind with (w := Some sJ); [apply template_backend_graph_value; exact sorted|].
 exact continued.
Qed.

Lemma template_backend_types_total (parent : template_type_origin (Σ := Σ)) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_left) parent.(types_left_kind)) as [[left representedL]].
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_right) parent.(types_right_kind)) as [[right representedR]].
 apply (template_split_joint_induction wfΣ hInj hHeads hNorm hComparison environment head_rule
   (principal_core (partial_comparison (simulation_types parent)))).
 apply sq. exists ([left;right],0). split; [|reflexivity].
 exists left, right. split; [reflexivity|]. exact (conj representedL representedR).
Qed.

(** ** Completeness of the join of inferred types *)
Section JoinComplete.
Import PCUICConversionBoundary PCUICConversionChain PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalStructuralComplete PartialFixpoint.

Lemma o_lift_returns {A' : Type} {B' : A' -> Type} {X'} (f : forall a, orec A' B' (B' a))
  (u : partial X') x : u ↦ x -> orec_returns f (o_lift u) x.
Proof.
 intros computed. pose proof computed as [d e]. unfold o_lift.
 apply returns_guard with (h := d). replace (value u d) with x; [constructor|].
 symmetry. apply e.
Qed.

Lemma trans_lift_core H : trans (lift_core H) = trans H.
Proof. destruct H; reflexivity. Qed.

(** The weak head normal form the algorithm computes, without its lifts. *)
Lemma template_join_head Γ X s (typed : typing Σ Γ X (tSort s)) :
 ∑ H sH, (run (split_local (request_whnf (trans_local Γ) (trans X))) ↦ Some (trans H)) ×
   typing Σ Γ H (tSort sH) × C.whnf Σ Γ H × not_up H × Chain Σ Γ X H.
Proof.
 destruct (template_backend_type_head_total wfΣ hInj hHeads hNorm hComparison environment head_rule Γ X s typed)
   as [H0 [[conv0 wh0] graph0]].
 pose proof (chain_cons (s; conv0) (chain_nil Σ Γ H0)) as ch0.
 destruct (chain_target_sorted_any wfΣ ch0 s typed) as [s0 h0].
 destruct (lift_core_typing h0) as [s1 h1].
 destruct (whnf_lift_core wh0) as [wh1 nu1].
 assert (nu : not_up (lift_core H0)).
 { unfold not_up. revert h1 nu1.
   destruct (lift_core H0); intros h1 nu1; try exact I; [exact nu1|].
   exact (PCUICErasureNormalDeterminism.upA_not_type wfΣ hNorm hInj h1). }
 exists (lift_core H0), s1. split; [|split; [exact h1|split; [exact wh1|split; [exact nu|]]]].
 - rewrite trans_lift_core. now apply template_backend_graph_value.
 - exact (chain_trans ch0 (lift_core_chain h0)).
Qed.

(** Two chained types convert at the algorithm's type comparison. *)
Lemma template_join_types_conv Γ D E sD sE (hD : typing Σ Γ D (tSort sD))
  (hE : typing Σ Γ E (tSort sE)) : Chain Σ Γ D E ->
 template_types_conv run (trans_local Γ) (trans D) (trans E) ↦ Some true.
Proof.
 intros ch.
 pose (request := {| types_left := template_type_self wfΣ Γ D sD (sq hD);
   types_right := template_type_self wfΣ Γ E sE (sq hE);
   types_left_sort := sD; types_right_sort := sE; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := sq (EC.ctx_moves_refl (typing_wf_local hD)) |}).
 destruct (template_backend_types_total request) as [answer [graphed agrees]].
 assert (answer = true) as -> by (apply agrees; exact (sq ch)).
 exact (template_backend_graph_value _ _ graphed).
Qed.

Lemma head_class_view H :
 (∑ s, H = tSort s) + (∑ na sD sB D B, H = tProd na sD sB D B) + (head_class H = 2).
Proof.
 destruct H; cbn; try (right; reflexivity); left; [left|right]; repeat eexists.
Qed.

Lemma template_join_heads_other HX HY : head_class HX = 2 -> not_up HX ->
 template_join_heads (trans HX) (trans HY) = join_heads_other.
Proof.
 intros k nu. rewrite <- (strip_up_not_up nu) in k.
 destruct (trans HX) eqn:e; try reflexivity.
 - rewrite (TemplateConversionCumulSound.trans_strip_up_sort _ _
     (TemplateConversionCumulSound.not_up_arity_unlifted _ nu) e) in k. discriminate.
 - destruct (TemplateConversionCumulSound.trans_strip_up_prod _ _ _ _
     (TemplateConversionCumulSound.not_up_arity_unlifted _ nu) e) as (? & ? & ? & ? & [e' _]).
   rewrite e' in k. discriminate.
Qed.

Ltac join_start runX runY :=
 unfold graph; apply orec_returns_graph; cbn [template_join_step];
 eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runX)|];
 eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runY)|];
 cbv beta iota.

Definition join_goal (n : normal_form) : Prop :=
 forall Γ Δ X Y A sX sY sA,
  normal_ctx_move Σ Δ Γ ->
  typing Σ Γ X (tSort sX) -> typing Σ Γ Y (tSort sY) -> typing Σ Γ A (tSort sA) ->
  C.deep_type Σ Δ A n sA ->
  Raise Σ Γ X A -> Raise Σ Γ Y A ->
  exists P, graph (template_join_step run) (join_types (trans_local Γ) (trans X) (trans Y))
     (Some (Some (trans P))) /\
   ∥ ∑ sP, typing Σ Γ P (tSort sP) × Raise Σ Γ X P × Raise Σ Γ Y P × Raise Σ Γ P A ∥.

Lemma template_join_step_complete n :
 (forall r sa sb nA nB, n = nfProd r sa sb nA nB -> join_goal nB) -> join_goal n.
Proof.
 intros IH Γ Δ X Y A sX sY sA mv hX hY hA cert rX rY.
 pose proof (typing_wf_local hX) as wΓ.
 destruct (template_join_head Γ X sX hX) as [HX [sHX [runX [hHX [wX [nX cX]]]]]].
 destruct (template_join_head Γ Y sY hY) as [HY [sHY [runY [hHY [wY [nY cY]]]]]].
 pose proof (raise_chain_left Σ (chain_sym cX) rX) as rHX.
 pose proof (raise_chain_left Σ (chain_sym cY) rY) as rHY.
 pose proof (raise_heads_class wfΣ hNorm hInj hHX wX nX hHY wY nY hA rHX rHY) as cls.
 destruct (head_class_view HX) as [[[a ->]|(na & sD & sXc & D & X' & ->)]|kX];
 destruct (head_class_view HY) as [[[b ->]|(nb & sE & sYc & E & Y' & ->)]|kY];
 cbn [head_class] in cls; try (exfalso; rewrite ?kX ?kY in cls; cbn in cls; discriminate).
 - (* two sorts *)
   destruct (raise_join_sorts wfΣ hNorm hInj wΓ (conv_boundary_Sort_wf hHX)
     (conv_boundary_Sort_wf hHY) rHX rHY) as [j [ej [wj [rXj [rYj rjA]]]]].
   exists (tSort j). split.
   + join_start runX runY. cbn [trans template_join_heads].
     change (template_sort_join a b) with (sort_join a b). rewrite ej. cbn. constructor.
   + constructor. exists (Sort.super j). split; [exact (type_Sort Σ Γ j wΓ wj)|split; [|split]].
     * exact (raise_chain_left Σ cX rXj).
     * exact (raise_chain_left Σ cY rYj).
     * exact rjA.
 - (* two products *)
   destruct (deep_type_reduction_certificate _ _ _ _ _ cert) as [A0 [red whA0]].
   destruct (deep_red_type_conv red) as [cvΔ whΔ].
   pose proof (normal_ctx_move_sym wΓ mv) as mv'.
   pose proof (normal_ctx_move_typing wfΣ mv hA) as hAΔ.
   pose proof (chain_cons (sA; cvΔ) (chain_nil Σ Δ A0)) as chΔ.
   destruct (chain_target_sorted_any wfΣ chΔ sA hAΔ) as [s0 hA0Δ].
   pose proof (raise_chain_right Σ (raise_transport (fst mv) [] rHX) chΔ) as rΔ.
   pose proof (normal_ctx_move_typing wfΣ mv hHX) as hHXΔ.
   destruct (raise_prod_source wfΣ hNorm hInj hHXΔ hA0Δ whΔ rΔ) as (nA & sa & sb & DA & BA & ->).
   destruct (deep_type_whnf_product_parts whA0) as [nA0 [nB [en [certD certB]]]].
   specialize (IH _ _ _ _ _ en).
   pose proof (normal_ctx_move_typing wfΣ mv' hA0Δ) as hA0.
   pose proof (chain_transport (fst mv') [] chΔ) as chΓ.
   pose proof (raise_chain_right Σ rHX chΓ) as rHX0.
   pose proof (raise_chain_right Σ rHY chΓ) as rHY0.
   destruct (raise_join_prods wfΣ hNorm hInj hHX hHY hA0 rHX0 rHY0) as [cDE [erel [cAD [rX' rY']]]].
   destruct (inversion_tProd hHX) as [ltD hX'].
   destruct (inversion_tProd hHY) as [ltE hY'E].
   destruct (inversion_tProd hA0) as [ltDA hBA].
   destruct (inversion_tProd hA0Δ) as [_ hBAΔ].
   pose proof (conv_boundary_vass_typ ltD) as hD.
   pose proof (conv_boundary_vass_typ ltE) as hE.
   pose proof (typing_wf_local hX') as wD.
   pose proof (normal_ctx_transport_vass_chain (na' := nb) (s' := sE) wfΣ wD cDE) as trE.
   pose proof (fst (snd trE) [] _ _ hY'E) as hY'.
   pose proof (normal_ctx_transport_vass_chain (na' := nA) (s' := sa) wfΣ wD (chain_sym cAD)) as trA.
   pose proof (fst (snd trA) [] _ _ hBA) as hBA'.
   pose proof (normal_ctx_move_vass_chain wfΣ mv (typing_wf_local hBAΔ) wD
     (chain_transport (fst mv) [] cAD)) as mvB.
   destruct (IH _ _ X' Y' BA sXc sYc sb mvB hX' hY' hBA' certB rX' rY')
     as [P' [gP' [[sP [hP' [rXP [rYP rPA]]]]]]].
   exists (tProd na sD sP D P'). split.
   + join_start runX runY. cbn [trans template_join_heads]. rewrite erel ReflectEq.eqb_refl.
     eapply orec_returns_bind;
       [exact (o_lift_returns _ _ _ (template_join_types_conv Γ D E sD sE hD hE cDE))|].
     cbv beta iota. eapply returns_call; [exact gP'|]. constructor.
   + constructor.
     destruct (raise_join_prod_build wfΣ hHX hA0 cX cY (chain_sym chΓ) cDE cAD hP' rXP rYP rPA)
       as [hP [rXf [rYf rAf]]].
     exists (Sort.sort_of_product sD sP). split; [exact hP|split; [exact rXf|split; [exact rYf|exact rAf]]].
 - (* two other heads *)
   pose proof (raise_core_chain wfΣ hNorm hInj hHX wX nX kX rHX) as cXA.
   pose proof (raise_core_chain wfΣ hNorm hInj hHY wY nY kY rHY) as cYA.
   pose proof (chain_trans cXA (chain_sym cYA)) as cXY.
   exists HX. split.
   + join_start runX runY.
     rewrite (template_join_heads_other HX HY kX nX).
     eapply orec_returns_bind;
       [exact (o_lift_returns _ _ _ (template_join_types_conv Γ HX HY sHX sHY hHX hHY cXY))|].
     constructor.
   + constructor. exists sHX. split; [exact hHX|split; [|split]].
     * exact (raise_chain Σ Γ _ _ cX).
     * exact (raise_chain Σ Γ _ _ (chain_trans cY (chain_sym cXY))).
     * exact (raise_chain Σ Γ _ _ cXA).
Qed.

Theorem template_join_complete n : join_goal n.
Proof.
 induction n; apply template_join_step_complete; intros * e; try discriminate e.
 injection e as <- <- <- <- <-. assumption.
Qed.

End JoinComplete.

(** ** Completeness of the Cumul comparison

    If the inferred type raises to the expected one, the comparison accepts
    with some plan.  The recursion of the comparison descends into the
    codomains of the weak head normal forms of the expected type, so the
    induction runs on the normal form of a type [T] chained to the expected
    one, certified in a moved context, as for the join. *)
Section CertifiedCumul.
(** The cumulative walker needs only typed head exposure and a decision of
    conversion on type codes. Its recursive calls need not share the
    reference split comparison graph. *)
Context (cumul_probe : bool).
Context (cumul_run : forall q, partial (template_split_response q)).
Context (cumul_head : forall Γ X s, typing Σ Γ X (tSort s) ->
 ∥∑ H sH, (cumul_run (split_local (request_whnf (trans_local Γ) (trans X))) ↦ Some (trans H)) ×
   typing Σ Γ H (tSort sH) × C.whnf Σ Γ H × PCUICErasureNormalDeterminism.not_up H × PCUICConversionChain.Chain Σ Γ X H∥).
Context (cumul_compare_total : forall Γ D E sD sE,
 typing Σ Γ D (tSort sD) -> typing Σ Γ E (tSort sE) ->
 exists answer, template_types_conv cumul_run (trans_local Γ) (trans D) (trans E) ↦ Some answer /\
   (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ D E ∥)).

Section CumulComplete.
Import PCUICConversionBoundary PCUICConversionChain PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalStructuralComplete PartialFixpoint TemplateConversionCumul.

Lemma cumul_types_conv Γ D E sD sE (hD : typing Σ Γ D (tSort sD))
  (hE : typing Σ Γ E (tSort sE)) : Chain Σ Γ D E ->
 template_types_conv cumul_run (trans_local Γ) (trans D) (trans E) ↦ Some true.
Proof.
 intros ch. destruct (cumul_compare_total Γ D E sD sE hD hE) as [answer [computed agrees]].
 assert (answer = true) as -> by (apply agrees; exact (sq ch)). exact computed.
Qed.

Lemma template_cumul_heads_other HX HY : head_class HX = 2 -> not_up HX ->
 template_cumul_heads (trans HX) (trans HY) = cumul_heads_other.
Proof.
 intros k nu. rewrite <- (strip_up_not_up nu) in k.
 destruct (trans HX) eqn:e; try reflexivity.
 - rewrite (TemplateConversionCumulSound.trans_strip_up_sort _ _
     (TemplateConversionCumulSound.not_up_arity_unlifted _ nu) e) in k. discriminate.
 - destruct (TemplateConversionCumulSound.trans_strip_up_prod _ _ _ _
     (TemplateConversionCumulSound.not_up_arity_unlifted _ nu) e) as (? & ? & ? & ? & [e' _]).
   rewrite e' in k. discriminate.
Qed.

Lemma template_sort_leq_complete b a : leq_sort (global_ext_constraints Σ) b a ->
 universes.(template_sort_leq) b a = Some true.
Proof.
 intros l. cbn. destruct template_prepared_leq_sort_dec as [l0|n]; [reflexivity|].
 exfalso. exact (n l).
Qed.

Lemma template_sort_compare_complete b a : eq_sort (global_ext_constraints Σ) b a ->
 universes.(template_sort_compare) b a = Some true.
Proof.
 intros l. cbn. destruct (UniversesDec.eq_sort__dec _ b a) as [l0|n]; cbn; [reflexivity|]. exfalso. apply n. exact l.
Qed.

Ltac conv_start runX runA :=
 unfold graph; apply orec_returns_graph;
 match goal with
 | rejected : cumul_probe && ?answer = false |- _ =>
   match goal with
   | computed : _ ↦ Some answer |- _ =>
     eapply template_cumul_policy_fallback; [exact computed|exact rejected|]
   end
 end;
 cbn [template_cumul_step];
 eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runX)|];
 eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runA)|];
 cbv beta iota.

Definition conv_goal (n : normal_form) : Prop :=
 forall Γ Δ X A T sX sA sT,
  normal_ctx_move Σ Δ Γ ->
  typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) -> typing Σ Γ T (tSort sT) ->
  C.deep_type Σ Δ T n sT -> Chain Σ Γ A T -> Raise Σ Γ X A ->
  exists plan, graph (template_cumul_policy_step universes cumul_run cumul_probe)
    (cumul_types (trans_local Γ) (trans X) (trans A)) (Some (Some plan)) /\
    (Chain Σ Γ X A -> plan = cumul_conv).

Lemma template_cumul_step_complete n :
 (forall r sa sb nA nB, n = nfProd r sa sb nA nB -> conv_goal nB) -> conv_goal n.
Proof.
 intros IH Γ Δ X A T sX sA sT mv hX hA hT cert cAT rX.
 destruct (cumul_compare_total Γ X A sX sA hX hA) as [probe_answer [probe_computed probe_correct]].
 destruct (cumul_probe && probe_answer) eqn:probe_fallback.
 { exists cumul_conv. split; [|reflexivity].
   unfold graph. apply orec_returns_graph.
   eapply template_cumul_policy_accept; [exact probe_computed|exact probe_fallback]. }

 pose proof (typing_wf_local hX) as wΓ.
 destruct (cumul_head Γ X sX hX) as [[HX [sHX [runX [hHX [wX [nX cX]]]]]]].
 destruct (cumul_head Γ A sA hA) as [[HA [sHA [runA [hHA [wA [nA cA]]]]]]].
 pose proof (raise_chain_right Σ (raise_chain_left Σ (chain_sym cX) rX) cA) as rH.
 pose proof (raise_heads_class wfΣ hNorm hInj hHX wX nX hHA wA nA hHA rH (raise_refl Σ Γ HA)) as cls.
 destruct (head_class_view HX) as [[[b ->]|(na & sD & sXc & D & X' & ->)]|kX];
 destruct (head_class_view HA) as [[[a ->]|(na' & sD' & sAc & D' & A' & ->)]|kA];
 cbn [head_class] in cls; try (exfalso; rewrite ?kX ?kA in cls; cbn in cls; discriminate).
 - (* two sorts *)
   destruct (raise_from_sort wfΣ hNorm hInj wΓ (conv_boundary_Sort_wf hHX) rH) as [c [cc [wc l]]].
   pose proof (chain_sorts wfΣ hNorm hInj wΓ wc cc) as e.
   assert (leq : leq_sort (global_ext_constraints Σ) b a).
   { etransitivity; [exact l|]. now apply eq_leq_sort. }
   assert (ecmp : exists x, universes.(template_sort_compare) b a = Some x)
     by (cbn; eexists; reflexivity).
   destruct ecmp as [[|] ecmp].
   + exists cumul_conv. split; [|reflexivity]. conv_start runX runA. cbn [trans template_cumul_heads].
     rewrite ecmp. constructor.
   + exists (cumul_sort b a). split.
     * conv_start runX runA. cbn [trans template_cumul_heads].
       rewrite ecmp (template_sort_leq_complete _ _ leq). constructor.
     * intros cXA. exfalso.
       pose proof (chain_trans (chain_trans (chain_sym cX) cXA) cA) as cba.
       pose proof (chain_sorts wfΣ hNorm hInj wΓ (conv_boundary_Sort_wf hHX) cba) as eba.
       rewrite (template_sort_compare_complete _ _ eba) in ecmp. discriminate.
 - (* two products *)
   destruct (raise_join_prods wfΣ hNorm hInj hHX hHX hHA rH rH) as [_ [_ [cAD [rX' _]]]].
   pose proof (prod_chain_relevance wfΣ hNorm hInj hHA hHX cAD) as erel.
   destruct (inversion_tProd hHX) as [ltD hX'].
   destruct (inversion_tProd hHA) as [ltD' hA'].
   pose proof (conv_boundary_vass_typ ltD) as hD.
   pose proof (conv_boundary_vass_typ ltD') as hD'.
   pose proof (typing_wf_local hA') as wA'.
   pose proof (raise_move_vass wfΣ wA' cAD rX') as rX''.
   pose proof (fst (snd (normal_ctx_transport_vass_chain (na' := na) (s' := sD) wfΣ wA' cAD)) [] _ _ hX')
     as hX''.
   (* the certified type is a product too *)
   destruct (deep_type_reduction_certificate _ _ _ _ _ cert) as [T0 [red whT0]].
   destruct (deep_red_type_conv red) as [cvΔ whΔ].
   pose proof (normal_ctx_move_sym wΓ mv) as mv'.
   pose proof (normal_ctx_move_typing wfΣ mv hT) as hTΔ.
   pose proof (typing_wf_local hTΔ) as wΔ.
   pose proof (chain_cons (sT; cvΔ) (chain_nil Σ Δ T0)) as chΔ.
   destruct (chain_target_sorted_any wfΣ chΔ sT hTΔ) as [s0 hT0Δ].
   pose proof (normal_ctx_move_typing wfΣ mv' hT0Δ) as hT0.
   pose proof (chain_transport (fst mv') [] chΔ) as chΓ.
   pose proof (chain_trans (chain_trans (chain_sym cA) cAT) chΓ) as cHT.
   destruct (chain_product_right wfΣ hNorm hInj (normal_ctx_bridge_refl wΔ) wΔ
     (normal_ctx_move_typing wfΣ mv hHA) whΔ (chain_transport (fst mv) [] cHT))
     as (nT & sTa & sTb & DT & BT & ->).
   destruct (deep_type_whnf_product_parts whT0) as [nTA [nB [en [certD certB]]]].
   pose proof (PCUICSafeConversionElChains.chain_products_codomains wfΣ hNorm hInj hHA cHT) as cod.
   destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj hHA hT0 cHT) as [_ [_ cDT]].
   destruct (inversion_tProd hT0) as [_ hBT].
   pose proof (fst (snd (normal_ctx_transport_vass_chain (na' := nT) (s' := sTa) wfΣ wA' cDT)) [] _ _ hBT)
     as hBT'.
   pose proof (normal_ctx_move_vass_chain wfΣ mv
     (typing_wf_local (C.deep_type_has_type _ _ _ _ _ certB)) wA'
     (chain_transport (fst mv) [] (chain_sym cDT))) as mvB.
   destruct (IH _ _ _ _ _ en _ _ X' A' BT sXc sAc sTb mvB hX'' hA' hBT' certB cod rX'')
     as [plan [gplan convplan]].
   exists (cumul_prod_plan na' (trans D') plan). split; cycle 1.
   { intros cXA. rewrite convplan; [|reflexivity].
     pose proof (chain_trans (chain_trans (chain_sym cX) cXA) cA) as cHH.
     pose proof (PCUICSafeConversionElChains.chain_products_codomains wfΣ hNorm hInj hHX cHH) as cod'.
     exact (chain_transport (normal_ctx_transport_vass_chain wfΣ wA' cAD) [] cod'). }
   conv_start runX runA. cbn [trans template_cumul_heads]. rewrite erel ReflectEq.eqb_refl.
   eapply orec_returns_bind;
     [exact (o_lift_returns _ _ _ (cumul_types_conv Γ D D' sD sD' hD hD' (chain_sym cAD)))|].
   cbv beta iota. eapply returns_call; [exact gplan|]. cbv beta iota. constructor.
 - (* two other heads *)
   pose proof (raise_core_chain wfΣ hNorm hInj hHX wX nX kX rH) as cXA.
   exists cumul_conv. split; [|reflexivity]. conv_start runX runA.
   rewrite (template_cumul_heads_other HX HA kX nX).
   eapply orec_returns_bind;
     [exact (o_lift_returns _ _ _ (cumul_types_conv Γ X A sX sA hX hA (chain_trans cX (chain_trans cXA (chain_sym cA)))))|].
   constructor.
Qed.

Theorem template_cumul_complete n : conv_goal n.
Proof.
 induction n; apply template_cumul_step_complete; intros * e; try discriminate e.
 injection e as <- <- <- <- <-. assumption.
Qed.

Lemma cumul_types_total Γ D E sD sE (hD : typing Σ Γ D (tSort sD))
  (hE : typing Σ Γ E (tSort sE)) :
 exists answer, template_types_conv cumul_run (trans_local Γ) (trans D) (trans E) ↦ Some answer /\
   (answer = true -> ∥ Chain Σ Γ D E ∥).
Proof.
 destruct (cumul_compare_total Γ D E sD sE hD hE) as [answer [computed agrees]].
 exists answer. split; [exact computed|exact (proj1 agrees)].
Qed.

Lemma template_cumul_heads_other_r HX HY : head_class HY = 2 -> not_up HY ->
 template_cumul_heads (trans HX) (trans HY) = cumul_heads_other.
Proof.
 intros k nu. rewrite <- (strip_up_not_up nu) in k.
 destruct (trans HY) eqn:e; try (destruct (trans HX); reflexivity).
 - rewrite (TemplateConversionCumulSound.trans_strip_up_sort _ _
     (TemplateConversionCumulSound.not_up_arity_unlifted _ nu) e) in k. discriminate.
 - destruct (TemplateConversionCumulSound.trans_strip_up_prod _ _ _ _
     (TemplateConversionCumulSound.not_up_arity_unlifted _ nu) e) as (? & ? & ? & ? & [e' _]).
   rewrite e' in k. discriminate.
Qed.

(** Totality of the Cumul comparison on two sorted types: it answers,
    accepting or rejecting, without a raise between them. *)
Definition conv_total_goal (n : normal_form) : Prop :=
 forall Γ Δ X A T sX sA sT,
  normal_ctx_move Σ Δ Γ ->
  typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) -> typing Σ Γ T (tSort sT) ->
  C.deep_type Σ Δ T n sT -> Chain Σ Γ A T ->
  exists r, graph (template_cumul_policy_step universes cumul_run cumul_probe)
    (cumul_types (trans_local Γ) (trans X) (trans A)) (Some r).

Lemma template_cumul_step_total n :
 (forall r sa sb nA nB, n = nfProd r sa sb nA nB -> conv_total_goal nB) -> conv_total_goal n.
Proof.
 intros IH Γ Δ X A T sX sA sT mv hX hA hT cert cAT.
 destruct (cumul_compare_total Γ X A sX sA hX hA) as [probe_answer [probe_computed probe_correct]].
 destruct (cumul_probe && probe_answer) eqn:probe_fallback.
 { exists (Some cumul_conv).
   unfold graph. apply orec_returns_graph.
   eapply template_cumul_policy_accept; [exact probe_computed|exact probe_fallback]. }

 pose proof (typing_wf_local hX) as wΓ.
 destruct (cumul_head Γ X sX hX) as [[HX [sHX [runX [hHX [wX [nX cX]]]]]]].
 destruct (cumul_head Γ A sA hA) as [[HA [sHA [runA [hHA [wA [nA cA]]]]]]].
 assert (other : template_cumul_heads (trans HX) (trans HA) = cumul_heads_other ->
   exists r, graph (template_cumul_policy_step universes cumul_run cumul_probe)
    (cumul_types (trans_local Γ) (trans X) (trans A)) (Some r)).
 { intros eh. destruct (cumul_types_total Γ X A sX sA hX hA) as [answer [conv _]].
   destruct answer; eexists; conv_start runX runA; rewrite eh;
   (eapply orec_returns_bind; [exact (o_lift_returns _ _ _ conv)|]);
   cbv beta iota; unfold cumul_accept; constructor. }
 destruct (head_class_view HX) as [[[b ->]|(na & sD & sXc & D & X' & ->)]|kX];
 [| |exact (other (template_cumul_heads_other HX HA kX nX))];
 (destruct (head_class_view HA) as [[[a ->]|(na' & sD' & sAc & D' & A' & ->)]|kA];
  [| |exact (other (template_cumul_heads_other_r _ HA kA nA))]);
 try (apply other; reflexivity).
 - (* two sorts *)
   assert (ecmp : exists x, universes.(template_sort_compare) b a = Some x)
     by (cbn; eexists; reflexivity).
   assert (eleq : exists x, universes.(template_sort_leq) b a = Some x)
     by (cbn; eexists; reflexivity).
   destruct ecmp as [[|] ecmp]; destruct eleq as [[|] eleq];
   eexists; conv_start runX runA; cbn [trans template_cumul_heads]; rewrite ecmp ?eleq; constructor.
 - (* two products *)
   destruct (inversion_tProd hHX) as [ltD hX'].
   destruct (inversion_tProd hHA) as [ltD' hA'].
   pose proof (conv_boundary_vass_typ ltD) as hD.
   pose proof (conv_boundary_vass_typ ltD') as hD'.
   pose proof (typing_wf_local hA') as wA'.
   destruct (eqb na.(binder_relevance) na'.(binder_relevance)) eqn:erel.
   2:{ eexists. conv_start runX runA. cbn [trans template_cumul_heads]. rewrite erel. constructor. }
   destruct (cumul_types_total Γ D D' sD sD' hD hD') as [[|] [conv agrees]].
   2:{ eexists. conv_start runX runA. cbn [trans template_cumul_heads]. rewrite erel.
       eapply orec_returns_bind; [exact (o_lift_returns _ _ _ conv)|]. cbv beta iota. constructor. }
   destruct (agrees eq_refl) as [cDD]. pose proof (chain_sym cDD) as cAD.
   pose proof (fst (snd (normal_ctx_transport_vass_chain (na' := na) (s' := sD) wfΣ wA' cAD)) [] _ _ hX')
     as hX''.
   destruct (deep_type_reduction_certificate _ _ _ _ _ cert) as [T0 [red whT0]].
   destruct (deep_red_type_conv red) as [cvΔ whΔ].
   pose proof (normal_ctx_move_sym wΓ mv) as mv'.
   pose proof (normal_ctx_move_typing wfΣ mv hT) as hTΔ.
   pose proof (typing_wf_local hTΔ) as wΔ.
   pose proof (chain_cons (sT; cvΔ) (chain_nil Σ Δ T0)) as chΔ.
   destruct (chain_target_sorted_any wfΣ chΔ sT hTΔ) as [s0 hT0Δ].
   pose proof (normal_ctx_move_typing wfΣ mv' hT0Δ) as hT0.
   pose proof (chain_transport (fst mv') [] chΔ) as chΓ.
   pose proof (chain_trans (chain_trans (chain_sym cA) cAT) chΓ) as cHT.
   destruct (chain_product_right wfΣ hNorm hInj (normal_ctx_bridge_refl wΔ) wΔ
     (normal_ctx_move_typing wfΣ mv hHA) whΔ (chain_transport (fst mv) [] cHT))
     as (nT & sTa & sTb & DT & BT & ->).
   destruct (deep_type_whnf_product_parts whT0) as [nTA [nB [en [certD certB]]]].
   pose proof (PCUICSafeConversionElChains.chain_products_codomains wfΣ hNorm hInj hHA cHT) as cod.
   destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj hHA hT0 cHT) as [_ [_ cDT]].
   destruct (inversion_tProd hT0) as [_ hBT].
   pose proof (fst (snd (normal_ctx_transport_vass_chain (na' := nT) (s' := sTa) wfΣ wA' cDT)) [] _ _ hBT)
     as hBT'.
   pose proof (normal_ctx_move_vass_chain wfΣ mv
     (typing_wf_local (C.deep_type_has_type _ _ _ _ _ certB)) wA'
     (chain_transport (fst mv) [] (chain_sym cDT))) as mvB.
   destruct (IH _ _ _ _ _ en _ _ X' A' BT sXc sAc sTb mvB hX'' hA' hBT' certB cod) as [r gr].
   destruct r as [plan|]; eexists;
   conv_start runX runA; cbn [trans template_cumul_heads]; rewrite erel;
   (eapply orec_returns_bind; [exact (o_lift_returns _ _ _ conv)|]);
   cbv beta iota; (eapply returns_call; [exact gr|]); cbv beta iota; constructor.
Qed.

Theorem template_cumul_total n : conv_total_goal n.
Proof.
 induction n; apply template_cumul_step_total; intros * e; try discriminate e.
 injection e as <- <- <- <- <-. assumption.
Qed.

End CumulComplete.

(** The Cumul comparison accepts every raise. *)
Theorem template_cumul_certified_complete Γ X A sX sA :
  typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) -> PCUICArityRaise.Raise Σ Γ X A ->
  exists plan, TemplateConversionCumul.template_cumul_policy_with universes cumul_run cumul_probe (trans_local Γ) (trans X) (trans A)
    ↦ Some (Some plan).
Proof.
 intros hX hA r.
 destruct (comparison_type_normalization wfΣ hNorm hA) as [n cert].
 destruct (template_cumul_complete n Γ Γ X A A sX sA sA
   (normal_ctx_move_refl (typing_wf_local hX)) hX hA hA cert (PCUICConversionChain.chain_nil Σ Γ A) r)
   as [plan [g _]].
 exists plan. unfold TemplateConversionCumul.template_cumul_with.
 exact (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) g).
Qed.

Theorem template_cumul_certified_total Γ X A sX sA :
  typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) ->
  exists r, TemplateConversionCumul.template_cumul_policy_with universes cumul_run cumul_probe (trans_local Γ) (trans X) (trans A)
    ↦ Some r.
Proof.
 intros hX hA.
 destruct (comparison_type_normalization wfΣ hNorm hA) as [n cert].
 destruct (template_cumul_total n Γ Γ X A A sX sA sA
   (normal_ctx_move_refl (typing_wf_local hX)) hX hA hA cert (PCUICConversionChain.chain_nil Σ Γ A))
   as [r g].
 exists r. unfold TemplateConversionCumul.template_cumul_with.
 exact (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) g).
Qed.

End CertifiedCumul.

(** The retained reference instance of the certified cumulative walker. *)
Lemma template_reference_types_total Γ D E sD sE
 (hD : typing Σ Γ D (tSort sD)) (hE : typing Σ Γ E (tSort sE)) :
 exists answer, template_types_conv run (trans_local Γ) (trans D) (trans E) ↦ Some answer /\
   (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ D E ∥).
Proof.
 pose (request := {| types_left := template_type_self wfΣ Γ D sD (sq hD);
   types_right := template_type_self wfΣ Γ E sE (sq hE);
   types_left_sort := sD; types_right_sort := sE; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := sq (EC.ctx_moves_refl (typing_wf_local hD)) |}).
 destruct (template_backend_types_total request) as [answer [graphed agrees]].
 exists answer. split; [exact (template_backend_graph_value _ _ graphed)|exact agrees].
Qed.

Theorem template_backend_conv_complete Γ X A sX sA :
  typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) -> PCUICArityRaise.Raise Σ Γ X A ->
  exists plan, TemplateConversionCumul.template_cumul_with universes run (trans_local Γ) (trans X) (trans A)
    ↦ Some (Some plan).
Proof.
 exact (template_cumul_certified_complete false run (fun Γ X s typed => sq (template_join_head Γ X s typed)) template_reference_types_total Γ X A sX sA).
Qed.

Theorem template_backend_conv_total Γ X A sX sA :
  typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) ->
  exists r, TemplateConversionCumul.template_cumul_with universes run (trans_local Γ) (trans X) (trans A)
    ↦ Some r.
Proof.
 exact (template_cumul_certified_total false run (fun Γ X s typed => sq (template_join_head Γ X s typed)) template_reference_types_total Γ X A sX sA).
Qed.

(** Homogeneous totality (note 45c (1)): two terms of one sorted type [A].
    The readers elaborate both sides at their inferred types, the join of
    those types is complete, the sort reader gives the joined type's sort,
    both sides are interpolated at the join (plan step 2 (iii)), the
    comparison there is total, and [raise_conversion] carries its verdict
    back to [A]. *)
Section Homogeneous.
Import PCUICConversionChain PCUICArityRaise PCUICChainCollapse.

Theorem infer_template_conversion_backend_total {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_with run (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves t Γ A left)
   as [t' [X [[[[et tX] rXA] readL] interpL]]].
 destruct (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves u Γ A right)
   as [u' [Y [[[[eu tY] rYA] readR] interpR]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tX) as [sX sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tY) as [sY sortedY].
 destruct (comparison_type_normalization wfΣ hNorm sorted) as [n cert].
 destruct (template_join_complete n Γ Γ X Y A sX sY s
   (normal_ctx_move_refl (typing_wf_local left)) sortedX sortedY sorted cert rXA rYA)
   as [P [joinGraph [[sP [hP [rXP [rYP rPA]]]]]]].
 destruct (template_backend_sort_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves hP)
   as [P' [k [[[eP hP'] _] sortG]]].
 pose proof (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm P P' Γ Γ _ _ (eq_sym eP) hP hP') as eaP.
 pose proof (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_type_chain
   wfΣ hInj hHeads hNorm hComparison eaP hP hP') as chP.
 destruct (interpL P sP hP rXP rPA) as [t'' [et'' ht'']].
 destruct (interpR P sP hP rYP rPA) as [u'' [eu'' hu'']].
 pose proof (chain_retype wfΣ chP ht'') as htP.
 pose proof (chain_retype wfΣ chP hu'') as huP.
 pose proof (rP'A := raise_chain_left Σ (chain_sym chP) rPA).
 destruct (value_total _ _ _ _ _
   (sq htP) (sq huP) (sq hP')) as [answer [run agrees]].
 rewrite eP et'' eu'' in run.
 pose proof (eat := TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm t'' t Γ Γ _ _ et'' htP left).
 pose proof (eau := TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm u'' u Γ Γ _ _ eu'' huP right).
 pose proof (back := PCUICRaiseConversion.raise_conversion wfΣ hNorm hInj hHeads hComparison rP'A
   t'' u'' t u htP huP left right eat eau).
 exists answer. split.
 - eapply template_backend_infer_entry.
   + exact readL.
   + exact readR.
   + exact (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) joinGraph).
   + exact sortG.
   + exact run.
 - split.
   + intro accepted. destruct (proj1 agrees accepted) as [converted]. exact (sq (fst back converted)).
   + intros [converted]. apply agrees, sq. exact (snd back converted).
Qed.

End Homogeneous.

(** Two types of possibly different sorts. When the sorts have a join, both
    types are lifted to it and compared there; otherwise the inferred sorts
    belong to different families, the join of the inferred types fails, and the
    comparison answers false. Only soundness is claimed: this is the interim
    comparison of an inferred type with an expected one, before the Cumul
    check of note 46. *)
Section Types.
Import PCUICConversionChain PCUICArityRaise PCUICRaiseJoin PCUICChainCollapse PCUICConversionBoundary PartialFixpoint.

Definition sort_family_of (s : sort) : nat :=
 match s with sType _ => 0 | sProp => 1 | sSProp => 2 end.

Lemma sort_join_family a b : sort_join a b = None -> sort_family_of a <> sort_family_of b.
Proof. destruct a, b; cbn; congruence. Qed.

Lemma sort_family_join a b : sort_family_of a <> sort_family_of b -> sort_join a b = None.
Proof. destruct a, b; cbn; congruence. Qed.

Lemma leq_sort_family φ a b : leq_sort φ a b -> sort_family_of a = sort_family_of b.
Proof. destruct a, b; cbn; intros; first [reflexivity|contradiction]. Qed.

Lemma eq_sort_family φ a b : compare_sort φ Conv a b -> sort_family_of a = sort_family_of b.
Proof. destruct a, b; cbn; intros; first [reflexivity|contradiction]. Qed.

Lemma sort_join_upper φ a b j : sort_join a b = Some j -> leq_sort φ a j × leq_sort φ b j.
Proof.
 destruct a, b; cbn; intros e; try discriminate; injection e as <-; cbn; split; try exact I.
 - apply leq_universe_sup_l.
 - apply leq_universe_sup_r.
Qed.

(** The inferred sort of a type has the family of its assigned sort. *)
Lemma template_type_sort_head {Γ X a} (hX : typing Σ Γ X (tSort a)) :
 ∑ SX h, graph body (split_local (request_infer (trans_local Γ) (trans X))) (Some (trans SX)) ×
   (run (split_local (request_whnf (trans_local Γ) (trans SX))) ↦ Some (T.tSort h)) ×
   sort_family_of h = sort_family_of a.
Proof.
 pose proof (wΓ := typing_wf_local hX).
 destruct (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves X Γ (tSort a) hX)
   as [X' [SX [[[[eX tX] rX] readX] _]]].
 destruct (raise_to_sort wfΣ hNorm hInj wΓ (PCUICWfUniverses.typing_wf_sort wfΣ hX) rX) as [a1 [cXa la1]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tX) as [sX sortedX].
 destruct (template_join_head Γ SX sX sortedX) as [H [sH [runH [hH [wH [nH cH]]]]]].
 pose proof (cS := chain_trans (chain_sym cH) cXa).
 pose proof (cls := chain_to_sort_head wfΣ hNorm hInj hH wH nH cS).
 destruct H; try discriminate cls.
 pose proof (e := eq_sort_family _ _ _ (chain_sorts wfΣ hNorm hInj wΓ (conv_boundary_Sort_wf hH) cS)).
 exists SX, u. split; [exact readX|split; [exact runH|]].
 rewrite e. exact (leq_sort_family _ _ _ la1).
Qed.

Theorem infer_template_conversion_backend_types {Γ X Y a b}
 (hX : typing Σ Γ X (tSort a)) (hY : typing Σ Γ Y (tSort b)) :
 exists answer,
 infer_template_conversion_with run (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
 (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
 pose proof (wΓ := typing_wf_local hX).
 pose proof (upper := fun chain => PCUICSafeConversionElChains.chain_upper_conversion wfΣ hNorm hInj hComparison chain hX hY).
 destruct (sort_join a b) as [j|] eqn:ej.
 - destruct (sort_join_upper (global_ext_constraints Σ) _ _ _ ej) as [la lb].
   pose proof (wj := sort_join_wf (PCUICWfUniverses.typing_wf_sort wfΣ hX) (PCUICWfUniverses.typing_wf_sort wfΣ hY) ej).
   pose proof (hx := type_Up Σ Γ X a j hX wj la).
   pose proof (hy := type_Up Σ Γ Y b j hY wj lb).
   destruct (infer_template_conversion_backend_total (sq hx) (sq hy) (sq (type_Sort Σ Γ j wΓ wj)))
     as [answer [computed agrees]].
   exists answer. split; [exact computed|]. split.
   + intros e. destruct (proj1 agrees e) as [converted]. apply sq.
     exact (chain_raise hX wj la (chain_cons (j; converted)
       (chain_lower hY wj lb (chain_nil Σ Γ Y)))).
   + intros [chain]. apply (proj2 agrees). apply sq.
     exact ((upper chain).2 j wj la lb).
 - destruct (template_type_sort_head hX) as [SX [h [readX [runX fX]]]].
   destruct (template_type_sort_head hY) as [SY [k [readY [runY fY]]]].
   exists false. split; cycle 1.
   { split; [discriminate|]. intros [chain].
     destruct (upper chain) as [[c [lca lcb]] _].
     exfalso. apply (sort_join_family _ _ ej).
     now rewrite -(leq_sort_family _ _ _ lca) -(leq_sort_family _ _ _ lcb). }
   unfold infer_template_conversion_with.
   eapply hasdef_bind with (w := Some (trans SX)); [apply template_backend_graph_value; exact readX|].
   eapply hasdef_bind with (w := Some (trans SY)); [apply template_backend_graph_value; exact readY|].
   eapply hasdef_bind with (w := Some None); [|apply hasdef_ret].
   unfold template_join_with. refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _).
   unfold graph; apply orec_returns_graph; cbn [template_join_step].
   eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runX)|].
   eapply orec_returns_bind; [exact (o_lift_returns _ _ _ runY)|].
   cbv beta iota. cbn.
   change (template_sort_join h k) with (sort_join h k).
   rewrite (sort_family_join h k ltac:(rewrite fX fY; exact (sort_join_family _ _ ej))).
   constructor.
Qed.
End Types.

(** ** The two backend facts of the Cumul comparison

    [TemplateConversionCumulSound] is stated over a backend that heads types
    and decides their conversion; both are proved here for the split backend. *)
Lemma partial_value_unique {X} (u : partial X) x y : u ↦ x -> u ↦ y -> x = y.
Proof. intros [d ex] [_ ey]. now rewrite -(ex d) -(ey d). Qed.

Lemma template_backend_conv_head Γ A s (typed : typing Σ Γ A (tSort s)) :
  exists H, run (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
    ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ  A H (tSort s) ∥.
Proof.
 destruct (template_backend_type_head_total wfΣ hInj hHeads hNorm hComparison environment head_rule Γ A s typed)
   as [H [[conv _] graphed]].
 exists H. split; [exact (template_backend_graph_value _ _ graphed)|].
 apply sq. split; [exact (conv_typing wfΣ _  _ _ _ conv).2|exact conv].
Qed.

Lemma template_backend_conv_conv Γ B A sB sA (hB : typing Σ Γ B (tSort sB))
  (hA : typing Σ Γ A (tSort sA)) :
  TemplateConversionCumul.template_cumul_conv run (trans_local Γ) (trans B) (trans A) ↦ Some true ->
  ∥ PCUICConversionChain.Chain Σ Γ B A ∥.
Proof.
 intros accepted.
 pose (request := {| types_left := template_type_self wfΣ Γ B sB (sq hB);
   types_right := template_type_self wfΣ Γ A sA (sq hA);
   types_left_sort := sB; types_right_sort := sA; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := sq (EC.ctx_moves_refl (typing_wf_local hB)) |}).
 destruct (template_backend_types_total request) as [answer [graphed agrees]].
 apply agrees.
 pose proof (partial_value_unique _ _ _ (template_backend_graph_value _ _ graphed) accepted) as same.
 now injection same.
Qed.

Theorem template_backend_conv_sound {Γ B A sB sA plan} :
  typing Σ Γ B (tSort sB) -> typing Σ Γ A (tSort sA) ->
  TemplateConversionCumul.template_cumul_with universes run (trans_local Γ) (trans B) (trans A)
    ↦ Some (Some plan) ->
  TemplateConversionCumulSound.cumul_sound (Σ := Σ) Γ B A plan.
Proof.
 exact (TemplateConversionCumulSound.template_cumul_sound wfΣ hNorm hInj hComparison run
   template_backend_conv_head template_backend_conv_conv).
Qed.
End Totality.

Section Completed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance completed_backend : template_split_backend declarations universes :=
  template_completed_backend declarations universes.
Local Instance completed_source_reader : template_split_source_reader Σ declarations universes
    (template_completed_backend declarations universes) :=
  template_completed_source_reader wfΣ declarations translated universes.
Let completed_view := template_completed_environment_view wfΣ declarations translated.
Let completed_head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body wfΣ hInj hHeads hNorm hComparison translated
  (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model declarations universes) (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).

Theorem infer_template_conversion_split_total {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥).
Proof.
 exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule
   (template_split_completed_leaves wfΣ translated)
   (fun Γ t u A s left right sorted => isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated left right sorted)
   left right sorted).
Qed.

Corollary infer_template_conversion_split_defined {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u)).
Proof.
 destruct (infer_template_conversion_split_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.
Theorem infer_template_conversion_split_types {Γ X Y a b}
 (hX : typing Σ Γ X (tSort a)) (hY : typing Σ Γ Y (tSort b)) :
 exists answer,
 infer_template_conversion_split declarations universes (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
 (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥).
Proof.
 exact (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule
   (template_split_completed_leaves wfΣ translated)
   (fun Γ t u A s left right sorted => isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated left right sorted)
   hX hY).
Qed.

Theorem template_split_conv_complete {Γ X A sX sA}
 (hX : typing Σ Γ X (tSort sX)) (hA : typing Σ Γ A (tSort sA)) (r : PCUICArityRaise.Raise Σ Γ X A) :
 exists plan, TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans X) (trans A) ↦ Some (Some plan).
Proof.
 exact (template_backend_conv_complete wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule
   Γ X A sX sA hX hA r).
Qed.

Theorem template_split_conv_total {Γ X A sX sA}
 (hX : typing Σ Γ X (tSort sX)) (hA : typing Σ Γ A (tSort sA)) :
 exists r, TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans X) (trans A) ↦ Some r.
Proof.
 exact (template_backend_conv_total wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule
   Γ X A sX sA hX hA).
Qed.

Theorem template_split_conv_sound {Γ B A sB sA plan}
 (hB : typing Σ Γ B (tSort sB)) (hA : typing Σ Γ A (tSort sA))
 (run : TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans B) (trans A) ↦ Some (Some plan)) :
 TemplateConversionCumulSound.cumul_sound (Σ := Σ) Γ B A plan.
Proof.
 exact (template_backend_conv_sound wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule hB hA run).
Qed.
End Completed.
End TemplateConversionTwoContextsInferredTotal.

Export TemplateConversionTwoContextsInferredTotal.
