(* Distributed under the terms of the MIT license. *)
(** * Completeness of direct Template inference *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst
  PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICWfUniverses PCUICAlphaAdmissible PCUICCases PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICInstTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete
  PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations
  TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements
  TemplateDirectCheck TemplateDirectCheckArguments TemplateDirectCheckHeads
  TemplateDirectCheckSpines TemplateDirectCheckAcceptance TemplateDirectCheckCasts
  TemplateDirectCheckRecursive TemplateDirectCheckProjection TemplateDirectCheckCase
  TemplateAnnotationSearch TemplateRecursiveTyping TemplateRecoverySkeleton TemplateTypingCompleteness TemplateElaborationCompleteness TemplateGlobalApplicationCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateStagedEnvironment.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains.
From MetaRocq.PCUIC Require PCUICSubstitution PCUICSubslet PCUICAnnotatedProjection.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalStructuralComplete PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICProjectionRetyping.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma direct_spine_app declarations universes
    `{backend : template_split_backend declarations universes} Γ first last inferred :
  direct_spine declarations universes Γ (first ++ last) inferred =
  direct_spine declarations universes Γ last
    (direct_spine declarations universes Γ first inferred).
Proof. induction first as [|[a infer] rest ih] in inferred |- *; cbn; auto. Qed.

Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_product_accepts Γ na A B sa sb domain codomain
    (typedA : typing Σ Γ A (tSort sa))
    (typedB : typing Σ (Γ ,, vass na sa A) B (tSort sb))
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A domain)
    (acceptedB : direct_inference_accepts Σ (Γ ,, vass na sa A) B (codomain tt)) :
  direct_inference_accepts Σ Γ (tProd na sa sb A B)
    (direct_product declarations universes (trans_local Γ) na (trans A) domain codomain).
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedB acceptedB)
    as [sb' [readB [lb wb]]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  pose proof (wΓ := typing_wf_local typedA).
  exists (tSort (Sort.sort_of_product sa sb)), (tSort (Sort.sort_of_product sa' sb')),
    (Sort.super (Sort.sort_of_product sa' sb')).
  split.
  - apply sq. split; [split|].
    + apply type_Prod; [|exact typedB].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    + exact (type_Sort _ _ _ wΓ (wf_sort_product wa wb)).
    + eapply PCUICArityRaise.raise_sort; [apply chain_nil|apply chain_nil| |].
      * exact (wf_sort_product (typing_wf_sort wfΣ typedA) (typing_wf_sort wfΣ typedB)).
      * exact (leq_sort_product_mon _ _ _ _ _ la lb).
  - unfold direct_product. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact readB|apply hasdef_ret].
Qed.

Lemma direct_lambda_accepts Γ na A b B sa sb domain body
    (typedA : typing Σ Γ A (tSort sa))
    (sortedB : typing Σ (Γ ,, vass na sa A) B (tSort sb))
    (typedb : typing Σ (Γ ,, vass na sa A) b B)
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A domain)
    (acceptedb : direct_inference_accepts Σ (Γ ,, vass na sa A) b (body tt)) :
  direct_inference_accepts Σ Γ (tLambda na sa sb A B b)
    (direct_lambda declarations universes (trans_local Γ) na (trans A) domain body).
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  destruct acceptedb as [Ab [Bb [sBb [[[[typedAb sortedBb] raised]] readb]]]].
  pose proof (raisedB := PCUICArityRaise.raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ typedAb typedb)).
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  assert (lt : lift_typing typing Σ Γ (j_vass_s na A sa)).
  { split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel]. }
  exists (tProd na sa sb A B), (tProd na sa sBb A Bb),
    (Sort.sort_of_product sa sBb).
  split.
  - apply sq. split; [split|].
    + apply type_Lambda; [exact lt|exact sortedB|exact typedb].
    + apply type_Prod; [exact lt|exact sortedBb].
    + exact (PCUICArityRaise.raise_prod Σ Γ _ _ na sa sBb A Bb na sa sb A B
        (chain_nil _ _ _) (chain_nil _ _ _) (chain_nil _ _ _) raisedB).
  - unfold direct_lambda. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact readb|apply hasdef_ret].
Qed.

Lemma direct_let_accepts Γ na b A t B sa sB declared_type bound body
    (typedA : typing Σ Γ A (tSort sa)) (typedb : typing Σ Γ b A)
    (sortedB : typing Σ (Γ ,, vdef na sa b A) B (tSort sB))
    (typedt : typing Σ (Γ ,, vdef na sa b A) t B)
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A declared_type)
    (acceptedb : direct_check_accepted Σ Γ b bound)
    (acceptedt : direct_inference_accepts Σ (Γ ,, vdef na sa b A) t (body tt)) :
  direct_inference_accepts Σ Γ (tLetIn na sa b A t B)
    (direct_let declarations universes (trans_local Γ) na (trans b) (trans A)
      declared_type bound body).
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  destruct acceptedt as [At [Bt [sBt [[[[typedAt sortedBt] raised]] readt]]]].
  pose proof (raisedB := PCUICArityRaise.raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ typedAt typedt)).
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  exists (B {0 := b}), (Bt {0 := b}), sBt.
  split.
  - apply sq. split; [split|].
    + eapply type_LetIn; [|exact sortedB|exact typedt].
      split; [exact typedb|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    + exact (PCUICSubstitution.substitution_let sortedBt).
    + exact (PCUICArityRaise.raise_substitution wfΣ (Γ' := [vdef na sa b A]) (Δ := [])
        (PCUICSubslet.subslet_def_tip typedb) raisedB).
  - unfold direct_let. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact (acceptedb _ _ typedb typedA)|].
    eapply direct_bind_some; [exact readt|]. cbn [trans]. rw trans_subst. apply hasdef_ret.
Qed.

Lemma direct_check_all_accepts Γ A s (sorted : typing Σ Γ A (tSort s)) :
  forall xs values,
    All2 (fun x v => typing Σ Γ x A × direct_check_accepted Σ Γ x v) xs values ->
    direct_check_all values (trans A) ↦ Some tt.
Proof using All.
  intros xs values walk.
  induction walk as [|x v xs values [typed accepted] _ IH]; cbn [direct_check_all].
  - apply hasdef_ret.
  - eapply direct_bind_some; [exact (accepted _ _ typed sorted)|exact IH].
Qed.

Lemma direct_array_literal_accepts (valid_sort : sort -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ a c cd typeof default values
    (hc : primitive_constant Σ primArray = Some c) (hd : declared_constant Σ c cd)
    (hyps : primitive_typing_hyps typing Σ Γ (primArray; primArrayModel a))
    (acceptedA : direct_check_accepted Σ Γ a.(array_type) typeof)
    (acceptedd : direct_check_accepted Σ Γ a.(array_default) default)
    (acceptedxs : All2 (fun x v => direct_check_accepted Σ Γ x v) a.(array_value) values) :
  direct_array_literal declarations universes valid_sort a.(array_universe) (trans a.(array_type)) typeof default values
    ↦ Some (trans (prim_type (primArray; primArrayModel a) c)).
Proof using All.
  depelim hyps.
  unfold direct_array_literal.
  try rw template_universes_retroknowledge.
  unfold primitive_constant in hc. cbn in hc. rw hc.
  rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd).
  rw (proj2 (valid_sort_spec (sType a.(array_universe))) wfl).
  eapply direct_bind_some.
  { exact (acceptedA _ _ hty (type_Sort _ _ (sType a.(array_universe)) (typing_wf_local hty) wfl)). }
  eapply direct_bind_some.
  { exact (acceptedd _ _ hdef hty). }
  eapply direct_bind_some.
  { exact (direct_check_all_accepts _ _ _ hty _ _ (All2_All_mix_left hvalue acceptedxs)). }
  rw prim_type_equation_4. cbn zeta. cbn [trans]. apply hasdef_ret.
Qed.

(** The product view of a type raising to a product exposes a product
    raising to it. *)
Lemma direct_product_view_accepts Γ X sX na sa sb A B sP
    (sortedX : typing Σ Γ X (tSort sX))
    (sortedP : typing Σ Γ (tProd na sa sb A B) (tSort sP))
    (raised : PCUICArityRaise.Raise Σ Γ X (tProd na sa sb A B)) :
  exists na' sa' sb' A' B' sH,
    (direct_product_view declarations universes (trans_local Γ) (trans X)
      ↦ Some (Ast.tProd na' (trans A') (trans B'))) /\
    ∥ typing Σ Γ (tProd na' sa' sb' A' B') (tSort sH) *
      PCUICArityRaise.Raise Σ Γ (tProd na' sa' sb' A' B') (tProd na sa sb A B) ∥.
Proof using All.
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sX sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (wΓ := typing_wf_local sortedX).
  destruct (trans X) eqn:shape.
  all: try (pose proof (raisedH := PCUICArityRaise.raise_chain_left Σ
      (chain_sym (chain_cons (sX; converted) (chain_nil Σ Γ H))) raised);
    destruct (PCUICArityRaise.raise_prod_target wfΣ hNorm hInj typedH normal raisedH)
      as (na' & sa' & sb' & A' & B' & ->);
    exists na', sa', sb', A', B', sX; split; [exact exposed|apply sq; split; [exact typedH|exact raisedH]]).
  destruct (template_trans_product_inv _ _ _ _ shape) as [sa' [sb' [A' [B' [[core eA] eB]]]]].
  destruct (source_surface_core_typing_sort sortedX) as [sc hcore]. rewrite core in hcore.
  pose proof (chc := direct_chain_surface_core Γ X sX sortedX).
  rewrite core in chc.
  exists na0, sa', sb', A', B', sc. split; [cbn; now rewrite eA eB|]. apply sq. split; [exact hcore|].
  exact (PCUICArityRaise.raise_chain_left Σ (chain_sym chc) raised).
Qed.

Lemma direct_apply_accepts Γ na sa sb A B f a inferred argument
    (typedf : typing Σ Γ f (tProd na sa sb A B)) (typeda : typing Σ Γ a A)
    (acceptedf : direct_inference_accepts Σ Γ f inferred)
    (accepteda : direct_check_accepted Σ Γ a argument) :
  direct_inference_accepts Σ Γ (tApp na sa sb A B f a)
    (direct_apply declarations universes (trans_local Γ) (trans a) inferred argument).
Proof using All.
  destruct acceptedf as [Af [Bf [sBf [[[[typedAf sortedBf] raised]] readf]]]].
  pose proof (raisedP := PCUICArityRaise.raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ typedAf typedf)).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedf) as [sp sortedP].
  destruct (direct_product_view_accepts Γ Bf sBf na sa sb A B sp sortedBf sortedP raisedP)
    as (na' & sa' & sb' & A' & B' & sH & runH & [[sortedH raisedH]]).
  destruct (PCUICArityRaise.raise_prod_inv wfΣ hNorm hInj sortedH sortedP raisedH) as [cAA' codomains].
  pose proof (typeda' := PCUICChainCollapse.chain_retype wfΣ cAA' typeda).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typeda') as [sA' typedA'].
  destruct (inversion_tProd (wfΣ := wfΣ) sortedP) as [domain sortedB].
  destruct (inversion_tProd (wfΣ := wfΣ) sortedH) as [domain' sortedB'].
  exists (B {0 := a}), (B' {0 := a}), sb'. split.
  - apply sq. split; [split|].
    + eapply type_App; [exact domain|exact sortedB|exact typedf|exact typeda].
    + exact (PCUICSubstitution.substitution0 sortedB' typeda').
    + exact (codomains a typeda).
  - unfold direct_apply, direct_application.
    eapply direct_bind_some; [|cbn; rw trans_subst; apply hasdef_ret].
    eapply direct_bind_some; [exact readf|].
    eapply direct_bind_some; [exact runH|]. cbv beta iota.
    eapply direct_bind_some; [exact (accepteda _ _ typeda' typedA')|apply hasdef_ret].
Qed.

Lemma direct_projection_accepts Γ p u args s c md id cd pd inferred
    (declared : declared_projection Σ p md id cd pd)
    (typedc : typing Σ Γ c (tInd p.(proj_ind) u args))
    (typed : typing Σ Γ (tProj p u args s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]))
    (sorted : typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s))
    (accepted : direct_inference_accepts Σ Γ c inferred) :
  direct_inference_accepts Σ Γ (tProj p u args s c)
    (direct_projection declarations universes (trans_local Γ) p (trans c) inferred).
Proof using All.
  destruct accepted as [Ac [X [sx [[[[typedAc sortedX] raisedc]] readc]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedc) as [si sortedI].
  pose proof (raisedI := PCUICArityRaise.raise_chain_right Σ raisedc (typing_unique wfΣ _ _ _ _ typedAc typedc)).
  pose proof (cXI := PCUICArityRaise.raise_ind_chain wfΣ hNorm hInj sortedI raisedI).
  pose proof (inferredc := PCUICChainCollapse.chain_retype wfΣ (chain_sym cXI) typedc).
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sx sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (cIH := chain_trans (typing_unique wfΣ _ _ _ _ typedc inferredc)
    (chain_cons (sx; converted) (chain_nil Σ Γ H))).
  pose proof (chain_trans cIH (PCUICRaiseJoin.lift_core_chain typedH)) as cIC.
  destruct (PCUICRaiseJoin.lift_core_typing typedH) as [sc typedC].
  destruct (PCUICErasureNormalDeterminism.whnf_lift_core normal) as [whC nuC].
  pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortedI
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC cIC).
  depelim la.
  lazymatch goal with h : context [PCUICChainCollapse.lift_core (PCUICChainCollapse.lift_core H)] |- _ =>
    rename h into convIC end.
  rewrite (PCUICErasureNormalDeterminism.not_up_core nuC) in convIC.
  cbn [PCUICChainCollapse.lift_core] in convIC.
  destruct (property1_ind_left hInj Γ Conv p.(proj_ind) u args _ si sc _
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC sortedI typedC convIC)
    as [v [bs [md' [id' [shape [declared' [cons [cons' [instances arguments]]]]]]]]].
  pose proof (exposedc := PCUICChainCollapse.chain_retype wfΣ cIC typedc).
  rewrite shape in exposedc.
  destruct (PCUICProjectionRetyping.projection_retyping_sorted wfΣ hNorm hInj typed sorted declared exposedc)
    as [retyped sortedB].
  assert (eH : trans H = trans (tInd p.(proj_ind) v bs)).
  { rewrite <- shape. destruct H; reflexivity. }
  rewrite eH in exposed. clear eH shape.
  assert (count : #|args| = md.(ind_npars)).
  { destruct (inversion_tProj typed) as [md0 [id0 [cd0 [pd0 [declared0 [_ [_ [count0 _]]]]]]]].
    destruct (PCUICAnnotatedProjection.annotated_projection_unique (wfΣ := wfΣ) declared declared0) as [-> _]. exact count0. }
  assert (count' : #|bs| = md.(ind_npars)).
  { assert (sizes : #|args| = #|bs|) by (clear -arguments; induction arguments; cbn; congruence). lia. }
  exists (subst0 (c :: List.rev args) pd.(proj_type)@[u]), (subst0 (c :: List.rev bs) pd.(proj_type)@[v]), s.
  split.
  - apply sq. split; [split|]; [exact typed|exact sortedB|].
    exact (PCUICArityRaise.raise_chain_left Σ (typing_unique wfΣ _ _ _ _ retyped typed)
      (PCUICArityRaise.raise_refl Σ Γ _)).
  - unfold direct_projection. eapply direct_bind_some; [exact readc|].
    eapply direct_bind_some; [exact exposed|].
    rw (direct_projection_result_complete translated _ _ _ _ _ _ _ _ declared count').
    apply hasdef_ret.
Qed.

(** The projection's inferred type is a type of the projection. *)
Lemma direct_projection_exact Γ p u args s c md id cd pd inferred
    (declared : declared_projection Σ p md id cd pd)
    (typedc : typing Σ Γ c (tInd p.(proj_ind) u args))
    (typed : typing Σ Γ (tProj p u args s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]))
    (sorted : typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s))
    (accepted : direct_inference_accepts Σ Γ c inferred) :
  exists B, ∥ typing Σ Γ (tProj p u args s c) B ∥ /\
    direct_projection declarations universes (trans_local Γ) p (trans c) inferred ↦ Some (trans B).
Proof using All.
  destruct accepted as [Ac [X [sx [[[[typedAc sortedX] raisedc]] readc]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedc) as [si sortedI].
  pose proof (raisedI := PCUICArityRaise.raise_chain_right Σ raisedc (typing_unique wfΣ _ _ _ _ typedAc typedc)).
  pose proof (cXI := PCUICArityRaise.raise_ind_chain wfΣ hNorm hInj sortedI raisedI).
  pose proof (inferredc := PCUICChainCollapse.chain_retype wfΣ (chain_sym cXI) typedc).
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sx sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (cIH := chain_trans (typing_unique wfΣ _ _ _ _ typedc inferredc)
    (chain_cons (sx; converted) (chain_nil Σ Γ H))).
  pose proof (chain_trans cIH (PCUICRaiseJoin.lift_core_chain typedH)) as cIC.
  destruct (PCUICRaiseJoin.lift_core_typing typedH) as [sc typedC].
  destruct (PCUICErasureNormalDeterminism.whnf_lift_core normal) as [whC nuC].
  pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortedI
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC cIC).
  depelim la.
  lazymatch goal with h : context [PCUICChainCollapse.lift_core (PCUICChainCollapse.lift_core H)] |- _ =>
    rename h into convIC end.
  rewrite (PCUICErasureNormalDeterminism.not_up_core nuC) in convIC.
  cbn [PCUICChainCollapse.lift_core] in convIC.
  destruct (property1_ind_left hInj Γ Conv p.(proj_ind) u args _ si sc _
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC sortedI typedC convIC)
    as [v [bs [md' [id' [shape [declared' [cons [cons' [instances arguments]]]]]]]]].
  pose proof (exposedc := PCUICChainCollapse.chain_retype wfΣ cIC typedc).
  rewrite shape in exposedc.
  destruct (PCUICProjectionRetyping.projection_retyping_sorted wfΣ hNorm hInj typed sorted declared exposedc)
    as [retyped sortedB].
  assert (eH : trans H = trans (tInd p.(proj_ind) v bs)).
  { rewrite <- shape. destruct H; reflexivity. }
  rewrite eH in exposed. clear eH shape.
  assert (count : #|args| = md.(ind_npars)).
  { destruct (inversion_tProj typed) as [md0 [id0 [cd0 [pd0 [declared0 [_ [_ [count0 _]]]]]]]].
    destruct (PCUICAnnotatedProjection.annotated_projection_unique (wfΣ := wfΣ) declared declared0) as [-> _]. exact count0. }
  assert (count' : #|bs| = md.(ind_npars)).
  { assert (sizes : #|args| = #|bs|) by (clear -arguments; induction arguments; cbn; congruence). lia. }
  exists (subst0 (c :: List.rev bs) pd.(proj_type)@[v]).
  split.
  - apply sq. exact retyped.
  - unfold direct_projection. eapply direct_bind_some; [exact readc|].
    eapply direct_bind_some; [exact exposed|].
    rw (direct_projection_result_complete translated _ _ _ _ _ _ _ _ declared count').
    apply hasdef_ret.
Qed.
End Acceptance.

(** Soundness permits rejecting recursive blocks. Completeness additionally
    requires accepting the typed blocks admitted by the kernel guard. *)
Definition direct_recursive_guard_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) : Prop :=
  forall is_cofix Γ ds,
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
    (if is_cofix then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
     else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds) ->
    guard is_cofix (trans_local Γ) (map template_erased_definition ds) = true.

Section RecursiveAcceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_recursive_types_accepts Γ inputs ds
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (accepted : All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) inputs ds) :
  direct_recursive_types declarations universes (trans_local Γ) inputs ↦ Some tt.
Proof using All.
  induction inputs as [|[raw [infer body]] inputs ih] in ds, same, types, accepted |- *.
  - apply hasdef_ret.
  - depelim same. depelim types. depelim accepted.
    destruct d as [names [erased argument]].
    destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _
      (recursive_declaration_type o) d0) as [s [read [sorted sorts]]].
    cbn [direct_recursive_types]. eapply direct_bind_some; [exact read|].
    rw names (leq_relevance_eq sorted) (recursive_declaration_relevance o) eqb_refl.
    exact (ih _ same types accepted).
Qed.

Lemma direct_recursive_bodies_accepts Γ Ξ inputs ds
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds)
    (accepted : All2 (fun i d => direct_check_accepted Σ (Γ ,,, Ξ) d.(dbody)
      (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs ds) :
  direct_recursive_bodies declarations universes (trans_local Γ) (trans_local Ξ) inputs ↦ Some tt.
Proof using All.
  induction inputs as [|[raw [infer body]] inputs ih] in ds, same, types, bodies, accepted |- *.
  - apply hasdef_ret.
  - depelim same. depelim types. depelim bodies. depelim accepted.
    destruct d as [names [erased argument]].
    pose proof (checked := d0 _ _ (unlift_TermTyp o0) (recursive_lifted_type wfΣ wfΞ o)).
    cbn [direct_recursive_bodies]. rw trans_local_length erased.
    rw trans_lift /trans_local /app_context map_app in checked.
    eapply direct_bind_some; [exact checked|exact (ih _ same types bodies accepted)].
Qed.

Lemma direct_recursive_accepts guard
    (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard)
    Γ is_cofix inputs ds n d
    (wfΓ : wf_local Σ Γ)
    (erased : direct_recursive_definitions inputs = map template_erased_definition ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
    (guarded : if is_cofix then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
      else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds)
    (selected : nth_error ds n = Some d)
    (types_ready : All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) inputs ds)
    (bodies_ready : All2 (fun i d => direct_check_accepted Σ (Γ ,,, fix_context ds) d.(dbody)
      (i.2.2 (trans_local (Γ ,,, fix_context ds)))) inputs ds) :
  direct_recursive declarations universes guard (trans_local Γ) is_cofix inputs n ↦ Some (trans d.(dtype)).
Proof using All.
  assert (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds).
  { rw erased. apply All2_map_left, All2_refl. intro x. repeat split; reflexivity. }
  unfold direct_recursive. eapply direct_bind_some.
  - exact (direct_recursive_types_accepts _ _ _ same types types_ready).
  - rw (direct_recursive_context _ _ same). eapply direct_bind_some.
    + exact (direct_recursive_bodies_accepts _ _ _ _
        (recursive_context_certificate wfΣ Γ ds types wfΓ) same types bodies bodies_ready).
    + rw erased (complete_guard is_cofix Γ ds wfΓ types bodies guarded).
      rw nth_error_map selected. apply hasdef_ret.
Qed.
End RecursiveAcceptance.

Section Saturation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  (translated : direct_environment_contract Σ declarations signature_backend).

Lemma direct_inductive_saturated Γ ind inst md id args
    (declared : declared_inductive Σ ind md id)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst))) :
  direct_saturated declarations (Ast.tInd ind inst) #|map trans args| = true.
Proof using All.
  pose proof (lookup := @direct_signature_forward cf Σ declarations signature_backend translated
    ind md id declared).
  cbn [direct_saturated]. rw lookup.
  rw direct_signature_telescope_trans
    direct_telescope_trans template_context_arguments_trans !length_map
    to_extended_list_k_length (ctx_inst_length typed) context_assumptions_rev Nat.eqb_refl.
  reflexivity.
Qed.

Lemma direct_constructor_saturated Γ ind k inst md id cd args
    (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst))) :
  direct_saturated declarations (Ast.tConstruct ind k inst) #|map trans args| = true.
Proof using All.
  destruct (direct_declared_constructor translated _ _ _ _ _ declared) as [rmd [block lookup]].
  cbn [direct_saturated]. rw lookup.
  rw (template_constructor_telescope_trans ind md cd rmd inst block consistent)
    direct_telescope_trans template_context_arguments_trans !length_map
    to_extended_list_k_length (ctx_inst_length typed) context_assumptions_rev Nat.eqb_refl.
  reflexivity.
Qed.
End Saturation.

Lemma direct_ordinary_unsaturated declarations
    `{signature_backend : direct_signature_backend declarations} raw n
    (ordinary : ordinary_template_head raw) : direct_saturated declarations raw n = false.
Proof using All. destruct raw; try reflexivity; discriminate ordinary. Qed.

Lemma direct_view_application declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance raw a
    (shape : application_shape raw)
    (ordinary : ordinary_template_head (application_head raw)) :
  direct_cast_view declarations valid_instance (Ast.mkApps raw [a]) =
  Ast.mkApps (direct_cast_view declarations valid_instance raw)
    [direct_cast_view declarations valid_instance a].
Proof using All.
  destruct raw; cbn [application_shape application_head ordinary_template_head] in shape, ordinary;
    try discriminate ordinary;
    try reflexivity.
  destruct shape as [canonical nonempty]. destruct args as [|first args]; [cbn in nonempty; lia|].
  rw (application_head_nonapp _ canonical) in ordinary.
  cbn [Ast.mkApps direct_cast_view]. rw canonical.
  rw (direct_ordinary_unsaturated _ _ _ ordinary) (direct_ordinary_unsaturated _ _ _ ordinary).
  change (Ast.mkApps (direct_cast_view declarations valid_instance raw) (map (direct_cast_view declarations valid_instance) ((first :: args) ++ [a])) =
    Ast.mkApps (Ast.mkApps (direct_cast_view declarations valid_instance raw) (map (direct_cast_view declarations valid_instance) (first :: args))) [direct_cast_view declarations valid_instance a]).
  rw map_app AstUtils.mkApps_app. reflexivity.
Qed.

Lemma direct_infer_application declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_sort valid_instance guard raw a Γ
    (shape : application_shape raw)
    (ordinary : ordinary_template_head (application_head raw)) :
  template_direct_infer_terms declarations universes valid_sort valid_instance guard (Ast.mkApps raw [a]) Γ =
  direct_apply declarations universes Γ (direct_cast_view declarations valid_instance a)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ)
    (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ).
Proof using All.
  destruct raw; cbn [application_shape application_head ordinary_template_head] in shape, ordinary;
    try discriminate ordinary;
    try reflexivity.
  destruct shape as [canonical nonempty]. destruct args as [|first args]; [cbn in nonempty; lia|].
  rw (application_head_nonapp _ canonical) in ordinary.
  cbn [Ast.mkApps template_direct_infer_terms]. rw canonical.
  rw (direct_ordinary_unsaturated _ _ _ ordinary) (direct_ordinary_unsaturated _ _ _ ordinary).
  rw map_app.
  cbn [List.app map direct_spine].
  rw direct_spine_app. reflexivity.
Qed.
