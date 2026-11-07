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
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionOrigins TemplateConversionComparisonRanks TemplateConversionTwoContexts TemplateConversionSplitValues TemplateConversionSplitTypes TemplateConversionSplitNeutrals TemplateConversionVerdicts TemplateSyntaxEquality PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTotality.
From Equations Require Equations.
From Stdlib Require ssreflect Logic.Eqdep_dec.
(** * [TemplateConversionTwoContextsInferredTotal] *)
From MetaRocq.PCUIC.Conversion Require PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalStructuralComplete PCUICChainCollapse PCUICArityRaise.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.SafeChecker Require PartialFixpointGraph TemplateConversionCumulSound.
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
Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Totality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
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
Let body := TemplateSplit.step declarations universes.

Lemma template_split_types_total (parent : template_type_origin (Σ := Σ)) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_left) parent.(types_left_kind)) as [[left representedL]].
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_right) parent.(types_right_kind)) as [[right representedR]].
 apply (template_split_joint_induction wfΣ hInj hHeads hNorm hComparison completed_view completed_head_rule
   (principal_core (partial_comparison (simulation_types parent)))).
 apply sq. exists ([left;right],0). split; [|reflexivity].
 exists left, right. split; [reflexivity|]. exact (conj representedL representedR).
Qed.

(** ** Completeness of the join of inferred types *)
Section JoinComplete.
Import PCUICConversionBoundary PCUICConversionChain PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalStructuralComplete PartialFixpointGraph.
Local Abbreviation run := (template_split_run declarations universes).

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
 destruct (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated Γ X s typed)
   as [H0 [[conv0 wh0] graph0]].
 pose proof (chain_cons (s; conv0) (chain_nil Σ Γ H0)) as ch0.
 destruct (chain_target_sorted_any wfΣ ch0 s typed) as [s0 h0].
 destruct (lift_core_typing h0) as [s1 h1].
 destruct (whnf_lift_core wh0) as [wh1 nu1].
 exists (lift_core H0), s1. split; [|split; [exact h1|split; [exact wh1|split; [exact nu1|]]]].
 - rewrite trans_lift_core. now apply template_split_graph_value.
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
 destruct (template_split_types_total request) as [answer [graphed agrees]].
 assert (answer = true) as -> by (apply agrees; exact (sq ch)).
 exact (template_split_graph_value _ _ _ _ graphed).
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
 - rewrite (TemplateConversionCumulSound.trans_strip_up_sort _ _ e) in k. discriminate.
 - destruct (TemplateConversionCumulSound.trans_strip_up_prod _ _ _ _ e) as (? & ? & ? & ? & [e' _]).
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
   destruct (deep_red_type_cumul red) as [cvΔ whΔ].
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

(** The inferred type may retain lets or use different annotations. Its
    conversion to its original assigned type follows from typing uniqueness. *)
Theorem infer_template_conversion_split_independent_total {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated t Γ A left)
   as [X [typedL readL]].
 destruct (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated u Γ B right)
   as [Y [typedR readR]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedL) as [sx sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [sy sortedY].
 destruct (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated sortedX) as [rX [ownX sortL]].
 destruct (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated sortedY) as [rY [ownY sortR]].
 pose proof (typesL := ComputationalSoundness.typing_types_comparison wfΣ left typedL sorted).
 assert (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Γ ∥).
 { exact (sq (EC.ctx_moves_refl (typing_wf_local left))). }
 pose (typeRequest := {| types_left := template_type_self wfΣ Γ X rX (sq ownX);
   types_right := template_type_self wfΣ Γ Y rY (sq ownY);
   types_left_sort := rX; types_right_sort := rY; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := contexts |}).
 pose proof (typeGraph := template_split_types_total typeRequest).
 unfold template_split_type_agreement in typeGraph.
 destruct (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison typeRequest) as [yes|error no].
 - cbn [conversion_answer] in typeGraph. destruct yes as [typeConversion].
   change (cumulSpec0 typing Σ Γ Conv X Y (tSort rX)) in typeConversion.
   assert (typedCommon : typing Σ Γ u X).
   { eapply type_Conv; [exact typedR|exact ownX|now apply cumul_Sym]. }
   pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
     problem_type := X; problem_sort := rX; problem_kind := CompareValue;
     problem_left_typed := sq typedL; problem_right_typed := sq typedCommon; problem_type_sorted := sq ownX |}).
   pose (ownOrigin := @Build_view_problem_origin cf gc Σ problem Γ Y rY (sq typedR) (sq ownY) contexts
     (template_split_origin_sorts wfΣ hInj hNorm contexts (sq typedCommon) typedR ownX ownY)).
   pose (origin := {| origin_request := problem; request_origin := ownOrigin |}).
   destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated origin eq_refl)
     as [answer [valueGraph agrees]].
   exists answer. split.
   + eapply template_split_infer_entry with (agreement := true).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply template_split_graph_value. exact valueGraph.
   + split.
     * intro accepted. destruct (proj1 agrees accepted) as [converted]. apply sq.
       exact (conv_retarget (wfΣ := wfΣ) converted left).
     * intros [converted]. apply agrees, sq.
       exact (conv_retarget (wfΣ := wfΣ) converted typedL).
 - cbn [conversion_answer] in typeGraph. exists false. split.
   + eapply template_split_infer_entry with (agreement := false).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply hasdef_ret.
   + split; [discriminate|]. intros [converted]. exfalso. apply no, sq.
     pose proof (typedAtA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
     pose proof (typesR := ComputationalSoundness.typing_types_comparison wfΣ typedAtA typedR sorted).
     apply (conv_retarget (wfΣ := wfΣ) (A := tSort s) (B := tSort rX)); [|exact ownX].
     eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |exact typesR].
     exact (cumul_Sym typing Σ Γ Conv _ _ _ typesL).
Qed.

Corollary infer_template_conversion_split_defined {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u)).
Proof.
 destruct (infer_template_conversion_split_independent_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.
End Totality.
End TemplateConversionTwoContextsInferredTotal.

Export TemplateConversionTwoContextsInferredTotal.
