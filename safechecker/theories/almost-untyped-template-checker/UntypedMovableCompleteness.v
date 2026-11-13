(* Distributed under the terms of the MIT license. *)
(** Certificate descent for the movable arguments of the untyped checker.
    Arity arguments descend to their eta bodies at their own codomain sorts;
    their full product types need not be related by a chain. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICConversionChain PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComparisonSteps PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalReductionComplete PCUICTowerNormal.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICCertifiedComparisonOrder
  PCUICCertifiedNormalComputation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCoreSize.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Ltac refute_prim_type_node :=
  exfalso;
  match goal with
  | H : _ = prim_type _ _ |- _ =>
    first [rw prim_type_equation_1 in H | rw prim_type_equation_2 in H
          | rw prim_type_equation_3 in H | rw prim_type_equation_4 in H | idtac];
    cbn zeta in H; discriminate H
  | H : prim_type _ _ = _ |- _ =>
    first [rw prim_type_equation_1 in H | rw prim_type_equation_2 in H
          | rw prim_type_equation_3 in H | rw prim_type_equation_4 in H | idtac];
    cbn zeta in H; discriminate H
  end.

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

(** Unlike value comparison, comparison of types does not require their
    assigned sorts to be related.  This supplies size invariance for the
    eta bodies before and after an arity raise. *)
Lemma movable_erased_type_core_size Γ X Y nX nY sX sY
 (left : C.deep_type Σ Γ X nX sX) (right : C.deep_type Σ Γ Y nY sY)
 (erased : PCUICEraseAnnotations.erase_annotations X =
           PCUICEraseAnnotations.erase_annotations Y) :
 nf_core_size nX = nf_core_size nY.
Proof.
 pose proof (tX := C.deep_type_has_type Σ _ _ _ _ left).
 pose proof (tY := C.deep_type_has_type Σ _ _ _ _ right).
 pose proof (cX := PCUICCertifiedNormalComputation.certified_deep_derivation_computation
   wfΣ hNorm hInj hHeads hComparison (C.nj_type Γ X nX sX) left).
 pose proof (cY := PCUICCertifiedNormalComputation.certified_deep_derivation_computation
   wfΣ hNorm hInj hHeads hComparison (C.nj_type Γ Y nY sY) right).
 cbn in cX, cY.
 pose proof (mv := (PCUICNormalSound.normal_ctx_move_refl (typing_wf_local tX), eq_refl)
   : PCUICErasureNormalDeterminism.erasure_move (Σ := Σ) Γ Γ).
 pose proof (el := PCUICErasureNormalDeterminism.erasure_normal_determinism
   wfΣ hNorm hInj hComparison _ cX Γ Y nY sY sX sY mv erased tX tY (inl cY)).
 exact (PCUICNormalCoreSize.el_gen_core (normal_form_eqb Σ) Σ (nf_size nX) nX
   ltac:(lia) (fun z w small e =>
     PCUICNormalCoreSize.normal_form_eqb_core Σ (nf_size nX) z w small e)
   sX sY nY el).
Qed.

Lemma movable_sort_type_core_size Γ k n s
 (normal : C.deep_type Σ Γ (tSort k) n s) : nf_core_size n = 1.
Proof.
 unfold C.deep_type in normal. depelim normal. depelim normal1.
 pose proof (red_from_sort normal1_1) as same. subst A'.
 depelim normal2; [reflexivity|].
 exfalso. exact (deep_whne_not_sort Σ _ _ normal2_1).
Qed.

(** Normalizing an arity function at a raised concluding sort changes only
    lifts and sort annotations.  The three children of its function normal
    form retain their core sizes. *)
Lemma movable_function_whnf_same_core Γ f g na sA k k' A n n' nT nT' s s'
 (left : C.deep_normal_whnf Σ Γ f n
   (tProd na sA (Sort.super k) A (tSort k)) nT s)
 (right : C.deep_normal_whnf Σ Γ g n'
   (tProd na sA (Sort.super k') A (tSort k')) nT' s')
 (erased : PCUICEraseAnnotations.erase_annotations f =
           PCUICEraseAnnotations.erase_annotations g) :
 nf_core_size n = nf_core_size n'.
Proof.
 unfold C.deep_normal_whnf in left, right.
 depelim left; try refute_prim_type_node; [|contradiction].
 depelim right; try refute_prim_type_node; [|contradiction].
 assert (dom : nf_core_size nA = nf_core_size nA0).
 { exact (PCUICNormalCoreSize.nested_chain_core_size wfΣ hInj hNorm hComparison
     Γ A A nA nA0 sA sA left1 right1 (chain_nil _ _ _)). }
 pose proof (codL := movable_sort_type_core_size _ _ _ _ left2).
 pose proof (codR := movable_sort_type_core_size _ _ _ _ right2).
 pose proof (bodyL := PCUICNormalComplete.deep_normal_sort_type wfΣ left3).
 pose proof (bodyR := PCUICNormalComplete.deep_normal_sort_type wfΣ right3).
 assert (body : nf_core_size nf = nf_core_size nf0).
 { eapply movable_erased_type_core_size; [exact bodyL|exact bodyR|].
   cbn [PCUICEraseAnnotations.erase_annotations].
   now rw !PCUICEraseAnnotations.erase_lift erased. }
 cbn [nf_core_size]. lia.
Qed.

Lemma movable_function_whnf_body_core Γ t na sA sB A B s n nA
  (normal : C.deep_normal_whnf Σ Γ t n (tProd na sA sB A B) nA s) :
  exists nf nB (body : C.deep_normal Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    nf B nB sB), nf_core_size nf < nf_core_size n.
Proof.
  unfold C.deep_normal_whnf in normal. depelim normal.
  all: try refute_prim_type_node.
  - exists nf, nB, normal3. cbn [nf_core_size]. lia.
  - contradiction.
Qed.

Lemma movable_function_body_core Γ t t' na sA sB A B s n nA
  (normal : C.deep_normal Σ Γ t n (tProd na sA sB A B) nA s)
  (nonproof : Sort.is_sprop s = false)
  (reduction : C.whred Σ Γ t t') (head : C.whnf Σ Γ t') :
  exists nf nB (body : C.deep_normal Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t') (tRel 0))
    nf B nB sB), nf_core_size nf < nf_core_size n.
Proof.
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal1.
  pose proof (red_from_value_former Γ
    (tProd na sA sB A B) A' eq_refl normal1_1) as same_type.
  subst A'. depelim normal2.
  pose proof (same_head := PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
    normal2_1 normal2_2 reduction head).
  subst t'0. exact (movable_function_whnf_body_core _ _ _ _ _ _ _ _ _ _ normal3).
Qed.

Lemma movable_retyped_core_size Γ f T U n m nT nU s s'
 (left : C.deep_normal Σ Γ f n T nT s)
 (right : C.deep_normal Σ Γ f m U nU s') : nf_core_size n = nf_core_size m.
Proof.
 destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size n)))
   as [_ [terms _]].
 apply (PCUICNormalCoreSize.nested_nf_eqb_core_size Σ).
 exact (terms _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _
   (normal_ctx_bridge_refl (typing_wf_local (C.deep_normal_soundness Σ _ _ _ _ _ _ left)))
   left right (conv_Refl typing Σ Γ f T (C.deep_normal_soundness Σ _ _ _ _ _ _ left))).
Qed.

Lemma movable_final_raise_typing Γ f na sA k A K
 (typed : typing Σ Γ f (tProd na sA (Sort.super k) A (tSort k)))
 (upper : wf_sort Σ K) (below : leq_sort (global_ext_constraints Σ) k K) :
 typing Σ Γ (tUpA (tProd na sA (Sort.super k) A (tSort k)) K f)
   (tProd na sA (Sort.super K) A (tSort K)).
Proof.
 destruct (annotated_typing_boundary typed) as [sP sorted].
 destruct (PCUICAlphaAdmissible.inversion_tProd sorted) as [domain codomain].
 pose proof (local := typing_wf_local codomain).
 pose proof (raised_sort := type_Sort Σ _ K local upper).
 pose proof (raised_product := type_Prod Σ Γ na _ _ _ _ domain raised_sort).
 change (typing Σ Γ (tUpA (tProd na sA (Sort.super k) A (tSort k)) K f)
   (arity_up (tProd na sA (Sort.super k) A (tSort k)) K)).
 eapply type_UpA; [exact typed|exact sorted|reflexivity| |exact upper|exact below|exact raised_product].
 cbn [arity_relevant]. destruct k; reflexivity.
Qed.

(** The preceding invariance applies to full certificates as well: weak
    head reduction preserves equality of the two erased subjects. *)
Lemma movable_function_same_core Γ f g na sA k k' A n n' nT nT' s s'
 (left : C.deep_normal Σ Γ f n
   (tProd na sA (Sort.super k) A (tSort k)) nT s)
 (right : C.deep_normal Σ Γ g n'
   (tProd na sA (Sort.super k') A (tSort k')) nT' s')
 (nonproofL : Sort.is_sprop s = false) (nonproofR : Sort.is_sprop s' = false)
 (erased : PCUICEraseAnnotations.erase_annotations f =
           PCUICEraseAnnotations.erase_annotations g) :
 nf_core_size n = nf_core_size n'.
Proof.
 pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ left).
 pose proof (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ right).
 unfold C.deep_normal in left, right.
 depelim left; [|discriminate nonproofL].
 depelim right; [|discriminate nonproofR].
 depelim left1. depelim right1.
 pose proof (red_from_value_former Γ (tProd na sA (Sort.super k) A (tSort k)) A' eq_refl left1_1) as sameL.
 pose proof (red_from_value_former Γ (tProd na sA (Sort.super k') A (tSort k')) A'0 eq_refl right1_1) as sameR.
 subst A' A'0.
 pose proof (compL := PCUICCertifiedNormalComputation.certified_deep_derivation_computation
   wfΣ hNorm hInj hHeads hComparison _ left2).
 pose proof (compR := PCUICCertifiedNormalComputation.certified_deep_derivation_computation
   wfΣ hNorm hInj hHeads hComparison _ right2).
 cbn in compL, compR.
 assert (relevantL : is_relevant typing Σ Γ
   (tProd na sA (Sort.super k) A (tSort k))).
 { exists s. split; [exact t|]. constructor.
   destruct s; first [reflexivity|discriminate nonproofL]. }
 assert (relevantR : is_relevant typing Σ Γ
   (tProd na sA (Sort.super k') A (tSort k'))).
 { exists s'. split; [exact t0|]. constructor.
   destruct s'; first [reflexivity|discriminate nonproofR]. }
 pose proof (mv := (PCUICNormalSound.normal_ctx_move_refl (typing_wf_local typedL), eq_refl)
   : PCUICErasureNormalDeterminism.erasure_move (Σ := Σ) Γ Γ).
 pose proof (head_eq := PCUICErasureNormalDeterminism.erasure_normal_determinism
   wfΣ hNorm hInj hComparison _ compL Γ g _ _ _ _ _ mv erased
   typedL relevantL typedR relevantR compR).
 exact (movable_function_whnf_same_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ left3 right3 head_eq).
Qed.

Lemma movable_final_raise_certificate Γ f na sA k A K n nT s
 (normal : C.deep_normal Σ Γ f n (tProd na sA (Sort.super k) A (tSort k)) nT s)
 (nonproof : Sort.is_sprop s = false)
 (upper : wf_sort Σ K) (below : leq_sort (global_ext_constraints Σ) k K) :
 exists m nP sP
   (raised : C.deep_normal Σ Γ
     (tUpA (tProd na sA (Sort.super k) A (tSort k)) K f) m
     (tProd na sA (Sort.super K) A (tSort K)) nP sP),
   nf_core_size m = nf_core_size n.
Proof.
 pose proof (typed := C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 pose proof (raised_typed := movable_final_raise_typing _ _ _ _ _ _ _ typed upper below).
 destruct (annotated_typing_boundary raised_typed) as [sP sortedP].
 pose proof (raised_nonproof := PCUICTowerNormal.tower_arity_not_sprop wfΣ hNorm hInj
   _ _ _ _ _ _ _ _ _ sortedP eq_refl eq_refl).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ _ _ sP raised_typed sortedP)
   as [nP [m raised]].
 exists m, nP, sP, raised.
 symmetry. exact (movable_function_same_core _ _ _ _ _ _ _ _ _ _ _ _ _ _
   normal raised nonproof raised_nonproof eq_refl).
Qed.

End Certificates.

From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedConversionSoundness UntypedCompleteness.
From MetaRocq.PCUIC.Conversion Require Import PCUICProductChains PCUICChainCollapse PCUICErasedMovable.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains PCUICSafeConversionNodeWalk.
From MetaRocq.PCUIC Require Import PCUICLiftTower PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSimulations.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.

Section Execution.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}.
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

Lemma movable_sort_boundary {Γ k T} :
 typing Σ Γ (tSort k) T -> wf_local Σ Γ × wf_sort Σ k.
Proof. intro h. clear -h. depind h; first [split; assumption|eauto]. Qed.

(** Universe substitution preserves the family of a declared sort, so
    movable arity entries always admit a common concluding sort. *)
Lemma movable_instance_sort_upper l u u'
 (left : wf_sort Σ (subst_instance_sort u l))
 (right : wf_sort Σ (subst_instance_sort u' l)) :
 exists K, wf_sort Σ K ×
   leq_sort (global_ext_constraints Σ) (subst_instance_sort u l) K ×
   leq_sort (global_ext_constraints Σ) (subst_instance_sort u' l) K.
Proof.
 destruct l as [| |l]; cbn in *.
 - exists sSProp. repeat split; assumption || reflexivity.
 - exists sProp. repeat split; assumption || reflexivity.
 - exists (sType (Universe.sup (subst_instance_universe u l) (subst_instance_universe u' l))).
   split; [exact (wf_sort_sup (u := sType (subst_instance_universe u l))
      (u' := sType (subst_instance_universe u' l)) left right)|]. split.
   + apply leq_universe_sup_l.
   + apply leq_universe_sup_r.
Qed.

Lemma movable_arity_concrete Γ f T U na a b D C k
 (typed : typing Σ Γ f T) (sorted : typing Σ Γ T (tSort U))
 (product : up_core T = tProd na a b D C) (codomain : up_core C = tSort k) :
 typing Σ Γ f (tProd na a (Sort.super k) D (tSort k)).
Proof.
 destruct (up_core_typed sorted) as [sP product_sort]. rw product in product_sort.
 destruct (PCUICAlphaAdmissible.inversion_tProd product_sort) as [domain cod].
 pose proof (chT := chain_to_core sorted). rw product in chT.
 pose proof (chC := chain_to_core cod). rw codomain in chC.
 destruct (up_core_typed cod) as [sC sortK]. rw codomain in sortK.
 pose proof (wk := (movable_sort_boundary sortK).2).
 pose proof (sortK' := type_Sort Σ _ k (typing_wf_local cod) wk).
 pose proof (chP := PCUICProductChains.prod_cod_chain_of wfΣ hNorm hInj domain chC
   b (Sort.super k) cod sortK').
 exact (PCUICChainCollapse.chain_retype wfΣ (chain_trans chT chP) typed).
Qed.

Lemma movable_arity_eta_annotations Γ f T U na a b D C k
 (typed : typing Σ Γ f T) (sorted : typing Σ Γ T (tSort U))
 (product : up_core T = tProd na a b D C) (codomain : up_core C = tSort k) :
 convSpec0 typing Σ (Γ ,, vass na a D)
   (tApp na a b (lift0 1 D) (lift 1 1 C) (lift0 1 f) (tRel 0))
   (tApp na a (Sort.super k) (lift0 1 D) (tSort k) (lift0 1 f) (tRel 0)) (tSort k).
Proof.
 destruct (up_core_typed sorted) as [sP product_sort]. rw product in product_sort.
 destruct (PCUICAlphaAdmissible.inversion_tProd product_sort) as [domain cod].
 pose proof (core_typed := tower_lower sorted typed). rw product in core_typed.
 pose proof (old := normal_eta_body_typing wfΣ _ _ _ _ _ _ _ cod core_typed).
 pose proof (old_sort := tower_lower cod old). rw codomain in old_sort.
 pose proof (concrete := movable_arity_concrete _ _ _ _ _ _ _ _ _ _ typed sorted product codomain).
 destruct (annotated_typing_boundary concrete) as [sQ concrete_sort].
 destruct (PCUICAlphaAdmissible.inversion_tProd concrete_sort) as [_ codK].
 pose proof (new := normal_eta_body_typing wfΣ _ _ _ _ _ _ _ codK concrete).
 cbn in new.
 eapply PCUICErasedMovable.app_annotations_conv; [exact wfΣ|exact hNorm|exact hInj|exact old_sort|exact new].
Qed.

Lemma movable_arity_body_concrete Γ f g T T' U U' na a b D C k a' b' D' C' k'
 (typedL : typing Σ Γ f T) (sortedL : typing Σ Γ T (tSort U))
 (typedR : typing Σ Γ g T') (sortedR : typing Σ Γ T' (tSort U'))
 (productL : up_core T = tProd na a b D C) (codomainL : up_core C = tSort k)
 (productR : up_core T' = tProd na a' b' D' C') (codomainR : up_core C' = tSort k')
 (domains : Chain Σ Γ D D') :
 PCUICSafeConversionElChains.arity_body (Σ := Σ) Γ na a b D C na a' b' D' C' f g ->
 PCUICSafeConversionElChains.arity_body (Σ := Σ) Γ na a (Sort.super k) D (tSort k)
   na a' (Sort.super k') D' (tSort k') f g.
Proof.
 intro bodies.
 pose proof (left := movable_arity_eta_annotations _ _ _ _ _ _ _ _ _ _ typedL sortedL productL codomainL).
 pose proof (right := movable_arity_eta_annotations _ _ _ _ _ _ _ _ _ _ typedR sortedR productR codomainR).
 pose proof (wfΓ := typing_wf_local typedL).
 pose proof (moves := normal_ctx_move_vass_chain wfΣ (normal_ctx_move_refl wfΓ)
   (typing_wf_local (conv_typing wfΣ _ _ _ _ left).1)
   (typing_wf_local (conv_typing wfΣ _ _ _ _ right).1) domains).
 pose proof (right' := normal_ctx_move_conv wfΣ moves right).
 unfold PCUICSafeConversionElChains.arity_body in *.
 eapply chain_trans; [apply chain_sym; exact (chain_cons (existT k left) (chain_nil _ _ _))|].
 eapply chain_trans; [exact bodies|exact (chain_cons (existT k' right') (chain_nil _ _ _))].
Qed.

Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).

(** An arity entry is compared by the existing value induction after raising
    its two concluding sorts.  Raising erases, while the preceding lemmas
    ensure that it does not increase the left induction measure. *)
Lemma movable_final_raised_compare bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ f g na a a' k k' D D' K n nT s
 (normal : C.deep_normal Σ Γ f n (tProd na a (Sort.super k) D (tSort k)) nT s)
 (nonproof : Sort.is_sprop s = false)
 (typedR : typing Σ Γ g (tProd na a' (Sort.super k') D' (tSort k')))
 (domains : Chain Σ Γ D D')
 (upper : wf_sort Σ K)
 (belowL : leq_sort (global_ext_constraints Σ) k K)
 (belowR : leq_sort (global_ext_constraints Σ) k' K)
 (lower : nf_core_size n < bound) :
 exists answer,
 orec_returns body (Untyped.conv (trans_local Γ) (trans f) (trans g)) (Some answer) /\
 (TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ
   (tUpA (tProd na a (Sort.super k) D (tSort k)) K f)
   (tUpA (tProd na a' (Sort.super k') D' (tSort k')) K g) -> answer = true).
Proof.
 pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 destruct (movable_final_raise_certificate wfΣ hInj hHeads hNorm hComparison
   _ _ _ _ _ _ _ _ _ _ normal nonproof upper belowL)
   as [m [nP [sP [raised same_size]]]].
 pose proof (upL := movable_final_raise_typing wfΣ _ _ _ _ _ _ _ typedL upper belowL).
 pose proof (upR := movable_final_raise_typing wfΣ _ _ _ _ _ _ _ typedR upper belowR).
 pose proof (sortL := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ raised)).
 destruct (annotated_typing_boundary upR) as [sP' sortR].
 destruct (PCUICAlphaAdmissible.inversion_tProd sortL) as [domL _].
 destruct (PCUICAlphaAdmissible.inversion_tProd sortR) as [domR _].
 pose proof (types := PCUICProductChains.prod_dom_chain_of wfΣ hNorm hInj upper domains
   a a' domL (PCUICProductChains.vass_s_sorted domR)).
 destruct (ih (utask_values Γ _ _ _ _ sP sP' m nP raised) ltac:(cbn [task_size]; lia)
   upL upR sortL sortR (inl types)) as [answer [run [_ complete]]].
 exists answer. split.
 - cbn [trans] in run. econstructor; [exact run|constructor].
 - intro joined. exact (complete (inl joined)).
Qed.

(** The telescope recursion is independent of the entry dispatcher.  The
    latter is supplied below by the sort/arity/ordinary classification. *)
Lemma movable_graph_bind {X Y} (tree : orec untyped_request untyped_response (option X))
 (next : X -> Untyped.action Y) x y :
 orec_returns body tree (Some x) -> orec_returns body (next x) y ->
 orec_returns body (Untyped.bind tree next) y.
Proof.
 revert y. induction tree as [[x0|]|P k iter|q k iter]; intros y first rest; cbn [Untyped.bind].
 - depelim first. exact rest.
 - depelim first.
 - depelim first. econstructor. eapply iter; eassumption.
 - depelim first. econstructor; [eassumption|]. eapply iter; eassumption.
Qed.

Lemma movable_empty_arguments_absurd Γ σ u d tel n :
 decl_body d = None -> C.deep_args Σ Γ [] (subst_telescope σ 0 (d :: tel)@[u]) n -> False.
Proof.
 destruct d as [na [b|] ty so]; [discriminate|]. intros _ normal.
 destruct (PCUICSafeConversionNodeWalk.deep_args_transport _ _ _ _ _
   (PCUICContextSubst.subst_telescope_cons σ 0 _ tel@[u]) normal) as [normal' _].
 cbn in normal'. depelim normal'.
Qed.

Lemma movable_arguments_walk bound Γ u u'
 (entry : forall pre s s' d tel a a' n nA n' nA'
   (left : C.deep_normal Σ Γ a n (subst0 s d.(decl_type)@[u]) nA (subst_instance_sort u d.(decl_sort)))
   (right : C.deep_normal Σ Γ a' n' (subst0 s' d.(decl_type)@[u']) nA' (subst_instance_sort u' d.(decl_sort))),
   entry_movable pre d.(decl_type) = true -> movable_tel pre (d :: tel) = true ->
   PCUICSafeConversionNodeWalk.walk_inv (Σ := Σ) Γ pre s s' -> nf_core_size n < bound ->
   exists answer,
     orec_returns body (Untyped.conv (trans_local Γ) (trans a) (trans a')) (Some answer) /\
     (answer = true -> PCUICSafeConversionNodeWalk.walk_inv (Σ := Σ) Γ
       (PCUICEraseAnnotations.erase_annotations d.(decl_type) :: pre) (a :: s) (a' :: s')) /\
     (∥ PCUICSafeConversionElChains.entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥ -> answer = true)) :
 forall tel pre s s' args args' n n',
 movable_tel pre tel = true -> PCUICSafeConversionNodeWalk.walk_inv (Σ := Σ) Γ pre s s' ->
 C.deep_args Σ Γ args (subst_telescope s 0 tel@[u]) n ->
 C.deep_args Σ Γ args' (subst_telescope s' 0 tel@[u']) n' ->
 All (fun x => ∑ A nA so m, C.deep_normal Σ Γ x m A nA so × nf_core_size m < bound) args ->
 exists answer,
   orec_returns body (Untyped.all_conv (trans_local Γ) (map trans args) (map trans args')) (Some answer) /\
   (∥ PCUICSafeConversionElChains.args_goal (Σ := Σ) Γ u u' s s' tel args args' ∥ -> answer = true).
Proof.
 induction tel as [|d tel iter]; intros pre s s' args args' n n' mov inv left right bounds.
 - destruct args as [|a args]; [|cbn in left; depelim left].
   destruct args' as [|a' args']; [|cbn in right; depelim right].
   exists true. split; [constructor|reflexivity].
 - destruct (PCUICSafeConversionNodeWalk.movable_cons_inv mov) as [[nolet hm] mov'].
   destruct args as [|a args]; [exfalso; exact (movable_empty_arguments_absurd _ _ _ _ _ _ nolet left)|].
   destruct args' as [|a' args']; [exfalso; exact (movable_empty_arguments_absurd _ _ _ _ _ _ nolet right)|].
   destruct (PCUICSafeConversionNodeWalk.deep_args_cons_sized _ _ _ _ _ _ _ _ nolet left)
     as [nh [nr [nA [ty [head [tail small]]]]]].
   destruct (PCUICSafeConversionNodeWalk.deep_args_cons_sized _ _ _ _ _ _ _ _ nolet right)
     as [nh' [nr' [nA' [ty' [head' [tail' small']]]]]].
   inversion bounds as [|? ? headBound tailBound]; subst.
   destruct headBound as [A [nB [so [m [normal lower]]]]].
   assert (lower' : nf_core_size nh < bound).
   { pose proof (same := movable_retyped_core_size wfΣ hInj hNorm hComparison
       _ _ _ _ _ _ _ _ _ _ normal head). lia. }
   destruct (entry pre s s' d tel a a' _ _ _ _ head head' hm mov inv lower')
     as [answer [run [advance complete]]].
   destruct answer.
   + destruct (iter _ _ _ _ _ _ _ mov' (advance eq_refl) tail tail' tailBound)
       as [last [rest yes]].
     exists last. split.
     * cbn [map Untyped.all_conv Untyped.and_then].
       eapply movable_graph_bind; [exact run|exact rest].
     * intros [goal]. apply yes. exact (sq (PCUICSafeConversionElChains.args_goal_cons_inv goal).2).
   + exists false. split.
     * cbn [map Untyped.all_conv Untyped.and_then]. eapply movable_graph_bind; [exact run|constructor].
     * intros [goal]. exact (complete (sq (PCUICSafeConversionElChains.args_goal_cons_inv goal).1)).
Qed.

End Execution.
