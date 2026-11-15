From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Soundness of the conversion step (TO_REVIEW.md, section 5.3): the
    syntactic shortcut, proof irrelevance, weak head reduction of both sides
    and the comparison of sorts. The other head shapes are obligations. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionFoundations.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedRecordSoundness UntypedNeutralSoundness UntypedCaseSoundness
  UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICProductChains.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICQuotReductRetyping PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICLiftTower.
Import TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSyntactic.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Section Step.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Local Abbreviation under := (returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations))).

Lemma sprop_irrelevant (s : sort) : Sort.is_sprop s = true -> isSortRel s Irrelevant.
Proof. destruct s; cbn; [reflexivity|discriminate|discriminate]. Qed.




Local Abbreviation join := (TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ).

(** Lifts are erased: a join of the terms below the lifts joins the lifted
    terms. *)
Lemma join_strip_up_left {Γ Γ' u} t : join Γ Γ' (strip_up t) u -> join Γ Γ' t u.
Proof.
 induction t; try exact id. intro j.
 exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_up_left wfΣ (IHt j)).
Qed.

Lemma join_strip_up {Γ t u} : join Γ Γ (strip_up t) (strip_up u) -> join Γ Γ t u.
Proof.
 intro j. apply join_strip_up_left.
 exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_strip_up_right wfΣ u j).
Qed.

(** The same below both kinds of lift, the sort lift and the arity lift. *)
Lemma join_core_left {Γ Γ' u} t : join Γ Γ' (source_surface_core t) u -> join Γ Γ' t u.
Proof.
 induction t; try exact id; intro j.
 - exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_up_left wfΣ (IHt j)).
 - exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_upA_left wfΣ (IHt2 j)).
Qed.

Lemma join_core_right {Γ Γ' t} u : join Γ Γ' t (source_surface_core u) -> join Γ Γ' t u.
Proof.
 induction u; try exact id; intro j.
 - exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_up_right wfΣ (IHu j)).
 - exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_upA_right wfΣ (IHu2 j)).
Qed.

Lemma join_core {Γ t u} : join Γ Γ (source_surface_core t) (source_surface_core u) -> join Γ Γ t u.
Proof. intro j. apply join_core_left. exact (join_core_right u j). Qed.

(** A join is closed under conversion of either side. *)
Lemma join_conversions {Γ t t0 u u0 A B} :
 convSpec0 typing Σ Γ  t t0 A -> convSpec0 typing Σ Γ  u u0 B ->
 join Γ Γ t0 u0 -> join Γ Γ t u.
Proof.
 intros ct cu j A' B' left right.
 pose proof (ct' := conversion_retype wfΣ ct left).
 pose proof (cu' := conversion_retype wfΣ cu right).
 destruct (j _ _ (conv_typing wfΣ _  _ _ _ ct').2 (conv_typing wfΣ _  _ _ _ cu').2)
   as [(t1 & u1 & c1 & d1 & e)].
 assert (closed : is_closed_context Γ) by exact (wf_local_closed_context (typing_wf_local left)).
 apply sq. exists t1, u1. split; [|split].
 - eapply conv_Trans; [exact closed|exact ct'|exact c1].
 - eapply conv_Trans; [exact closed|exact cu'|exact d1].
 - exact e.
Qed.

(** A join in one binder context is a join across two binder contexts whose
    domains are chain related. *)
Lemma join_vass_chain {Γ na na' s s' C C' t u} :
 wf_local Σ (Γ ,, vass na s C) -> wf_local Σ (Γ ,, vass na' s' C') -> PCUICConversionChain.Chain Σ Γ C C' ->
 join (Γ ,, vass na s C) (Γ ,, vass na s C) t u -> join (Γ ,, vass na s C) (Γ ,, vass na' s' C') t u.
Proof.
 intros hw hw' ch j A B left right.
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := na') (s' := s') hw ch) as [_ [toL _]].
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := na) (s' := s) hw' (PCUICConversionChain.chain_sym ch))
   as [_ [_ toR]].
 destruct (j _ _ left (toL [] _ _ right)) as [(t1 & u1 & c1 & d1 & e)].
 apply sq. exists t1, u1. split; [|split]; [exact c1|exact (toR [] _ _ _ d1)|exact e].
Qed.

(** An untyped comparison under a binder moves along a chain between the
    binder's domains, for two terms sharing a type in the target context. *)
Lemma untyped_convertible_vass_chain {Γ na na' s s' C C' t u T} :
 wf_local Σ (Γ ,, vass na s C) -> wf_local Σ (Γ ,, vass na' s' C') -> PCUICConversionChain.Chain Σ Γ C C' ->
 typing Σ (Γ ,, vass na' s' C') t T -> typing Σ (Γ ,, vass na' s' C') u T ->
 untyped_convertible (Σ := Σ) (Γ ,, vass na s C) t u ->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ (Γ ,, vass na' s' C') (Γ ,, vass na' s' C') t u.
Proof.
 intros hw hw' ch ht hu h A B left right.
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := na') (s' := s') hw ch) as [_ [toC _]].
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := na) (s' := s) hw' (PCUICConversionChain.chain_sym ch))
   as [_ [_ toC']].
 destruct (h T T (toC [] _ _ ht) (toC [] _ _ hu) (inl (inl (PCUICConversionChain.chain_nil _ _ _))) _ _
   (toC [] _ _ left) (toC [] _ _ right)) as [(t1 & u1 & c1 & d1 & e)].
 apply sq. exists t1, u1. split; [|split]; [exact (toC' [] _ _ _ c1)|exact (toC' [] _ _ _ d1)|exact e].
Qed.

Lemma sort_head_sound Γ' a b r :
 under (Untyped.head_step declarations universes Γ' (Ast.tSort a) (Ast.tSort b)) r ->
 comparison_sound (Σ := Σ) Γ' (Ast.tSort a) (Ast.tSort b) r.
Proof.
 intro execution. intros -> Γ t u -> et eu.
 apply (convertible_of_joins wfΣ hInj hHeads hNorm hComparison).
 cbn in execution. apply under_ret_inv in execution. injection execution as equal.
 apply normal_sort_eqb_spec in equal.
 symmetry in et, eu. apply template_trans_sort_inv in et, eu.
 apply join_core. rewrite et, eu. intros X Y hl hr.
 eapply (conversion_join wfΣ); [|exact hl|exact hr].
 apply conv_Sort; [exact (typing_wf_local hl)| | |exact equal].
 - exact (typing_sort_wf wfΣ hl).
 - exact (typing_sort_wf wfΣ hr).
Qed.

(** A typed term whose core is a product is a tower of sort lifts over that
    product: it is typed at a sort and chain related to the product. *)
Lemma surface_product_sorted {Γ t X na sa sb C D} : typing Σ Γ t X ->
 source_surface_core t = tProd na sa sb C D ->
 ∑ s, typing Σ Γ t (tSort s) × PCUICConversionChain.Chain Σ Γ (tProd na sa sb C D) t.
Proof.
 induction t in X |- *; intros typed e; cbn [source_surface_core] in e; try discriminate e.
 all: first
  [ rewrite e in typed |- *; destruct (inversion_tProd typed) as [hj hB]; eexists; split;
    [exact (type_Prod Σ Γ _ _ _ _ _ hj hB)|exact (PCUICConversionChain.chain_nil _ _ _)]
  | destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [w l]];
    match goal with IH : forall X, typing _ _ ?A X -> _ -> _ |- _ =>
      destruct (IH _ inner e) as [s0 [h ch]] end;
    eexists; split; [exact (type_Up _ _ _ _ _ inner w l)|
      exact (PCUICConversionChain.chain_trans ch
        (PCUICConversionChain.chain_raise inner w l (PCUICConversionChain.chain_nil _ _ _)))]
  | exfalso; destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na0 & sA & sB & A & B & s1 & sT & sU & -> & hf & hT & _);
    match goal with IH : forall X, typing _ _ ?f X -> source_surface_core ?f = _ -> _ |- _ =>
      destruct (IH _ hf e) as [s0 [h _]] end;
    exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ hNorm hInj hT
      (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hf h)) ].
Qed.

(** A chain between the domains of two products over the same codomain gives
    a chain between the products, whatever the codomain (compare
    [prod_dom_chain_of], whose codomain is a sort): conversion steps by
    [conv_Prod], lifts by [conv_up_dom], the codomain retyped along the way. *)
Lemma prod_dom_chain_any {Γ na nb A A' B sB} : eq_binder_annot na nb ->
 PCUICConversionChain.Chain Σ Γ A A' -> forall sA sA',
 lift_typing typing Σ Γ (j_vass_s na A sA) -> typing Σ Γ A' (tSort sA') ->
 typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
 PCUICConversionChain.Chain Σ Γ (tProd na sA sB A B) (tProd nb sA' sB A' B).
Proof.
 intros en ch. induction ch as [A|A X A' [r st] ch IH|A s0 s1 A' h w l ch IH|A s0 s1 A' h w l ch IH];
   intros sA sA' hA hA' hB.
 all: pose proof (hwΓ := typing_wf_local hA').
 all: pose proof (wB := typing_wf_sort wfΣ hB).
 all: pose proof (hAs := PCUICProductChains.vass_s_sorted hA).
 - refine (PCUICConversionChain.chain_cons (_; conv_Prod typing Σ Γ na nb A A B B sA sA' sB sB en
     (PCUICChainCollapse.sort_of_type_compare wfΣ hNorm hInj hAs hA') (typing_wf_sort wfΣ hA')
     (eq_sort_refl sB) wB hA (conv_Refl typing Σ Γ _ _ hAs) (conv_Refl typing Σ _ _ _ hB))
     (PCUICConversionChain.chain_nil _ _ _)).
 - pose proof (st' := conversion_retype wfΣ st hAs).
   destruct (conv_typing wfΣ _ _ _ _ st') as [_ hX].
   assert (hjX : lift_typing typing Σ Γ (j_vass_s na X sA))
     by exact (PCUICProductChains.vass_s_intro hX (PCUICProductChains.vass_s_rel hA)).
   assert (hwX : wf_local Σ (Γ ,, vass na sA X)) by (apply All_local_env_snoc; [exact hwΓ|exact hjX]).
   pose proof (hBX := normal_swap_typing wfΣ (Θ := []) hwX (PCUICConversionChain.chain_sym
     (PCUICConversionChain.chain_cons (r; st) (PCUICConversionChain.chain_nil _ _ _))) hB).
   refine (PCUICConversionChain.chain_cons (_; conv_Prod typing Σ Γ na na A X B B sA sA sB sB _
     (eq_sort_refl sA) (typing_wf_sort wfΣ hX) (eq_sort_refl sB) wB hA st' (conv_Refl typing Σ _ _ _ hB))
     (IH _ _ hjX hA' hBX)).
   reflexivity.
 - pose proof (hj0 := PCUICProductChains.vass_s_resort wfΣ hNorm hInj hA h).
   pose proof (hj1 := lift_typing_vass_up hj0 w l).
   assert (hw0 : wf_local Σ (Γ ,, vass na s0 A)) by (apply All_local_env_snoc; [exact hwΓ|exact hj0]).
   assert (hw1 : wf_local Σ (Γ ,, vass na s1 (tUp s0 s1 A))) by (apply All_local_env_snoc; [exact hwΓ|exact hj1]).
   pose proof (hB0 := normal_swap_typing wfΣ (Θ := []) hw0 (PCUICConversionChain.chain_nil _ _ _) hB).
   pose proof (hB1 := normal_swap_typing wfΣ (Θ := []) hw1 (PCUICConversionChain.chain_sym
     (PCUICConversionChain.chain_raise h w l (PCUICConversionChain.chain_nil _ _ _))) hB).
   pose proof (hP0 := type_Prod Σ Γ na _ _ _ _ hj0 hB0).
   pose proof (wP1 := typing_wf_sort wfΣ (type_Prod Σ Γ na _ _ _ _ hj1 hB1)).
   refine (PCUICConversionChain.chain_cons (_; conv_Prod typing Σ Γ na na A A B B sA s0 sB sB _
     (PCUICChainCollapse.sort_of_type_compare wfΣ hNorm hInj hAs h) (typing_wf_sort wfΣ h)
     (eq_sort_refl sB) wB hA (conv_Refl typing Σ Γ _ _ hAs) (conv_Refl typing Σ _ _ _ hB)) _); [reflexivity|].
   refine (PCUICConversionChain.chain_raise hP0 wP1 (sort_of_product_mono_dom _ _ _ _ l) _).
   refine (PCUICConversionChain.chain_cons (_; conv_Sym _ _ _ _ _ _
     (conv_up_dom typing Σ Γ na A B s0 s1 sB hj0 hB0 hB1 w wP1 l)) _).
   exact (IH _ _ hj1 hA' hB1).
 - pose proof (hU := type_Up _ _ _ _ _ h w l).
   pose proof (hj1 := PCUICProductChains.vass_s_resort wfΣ hNorm hInj hA hU).
   assert (hj0 : lift_typing typing Σ Γ (j_vass_s na A s0)).
   { apply (PCUICProductChains.vass_s_intro h). rewrite <- (PCUICProductChains.vass_s_rel hj1).
     exact (leq_relevance_eq l). }
   assert (hw0 : wf_local Σ (Γ ,, vass na s0 A)) by (apply All_local_env_snoc; [exact hwΓ|exact hj0]).
   assert (hw1 : wf_local Σ (Γ ,, vass na s1 (tUp s0 s1 A))) by (apply All_local_env_snoc; [exact hwΓ|exact hj1]).
   pose proof (hB1 := normal_swap_typing wfΣ (Θ := []) hw1 (PCUICConversionChain.chain_nil _ _ _) hB).
   pose proof (hB0 := normal_swap_typing wfΣ (Θ := []) hw0
     (PCUICConversionChain.chain_raise h w l (PCUICConversionChain.chain_nil _ _ _)) hB).
   pose proof (hP0 := type_Prod Σ Γ na _ _ _ _ hj0 hB0).
   pose proof (wP1 := typing_wf_sort wfΣ (type_Prod Σ Γ na _ _ _ _ hj1 hB1)).
   refine (PCUICConversionChain.chain_cons (_; conv_Prod typing Σ Γ na na _ _ B B sA s1 sB sB _
     (PCUICChainCollapse.sort_of_type_compare wfΣ hNorm hInj hAs hU) (typing_wf_sort wfΣ hU)
     (eq_sort_refl sB) wB hA (conv_Refl typing Σ Γ _ _ hAs) (conv_Refl typing Σ _ _ _ hB)) _); [reflexivity|].
   refine (PCUICConversionChain.chain_cons (_; conv_up_dom typing Σ Γ na A B s0 s1 sB hj0 hB0 hB1 w wP1 l) _).
   exact (PCUICConversionChain.chain_lower hP0 wP1 (sort_of_product_mono_dom _ _ _ _ l) (IH _ _ hj0 hA' hB0)).
Qed.

(** Two products: the domains are compared as sorts, which gives a chain
    between them; the codomains are compared in the left binder context, into
    which the right codomain is moved along that chain. *)
Lemma product_head_sound Γ' na A B nb A' B' r :
 under (Untyped.head_step declarations universes Γ' (Ast.tProd na A B) (Ast.tProd nb A' B')) r ->
 comparison_sound (Σ := Σ) Γ' (Ast.tProd na A B) (Ast.tProd nb A' B') r.
Proof.
 unfold Untyped.head_step. intros execution same Γ t u -> et eu X Y left right. subst r.
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names;
   [apply eqb_eq in names|apply under_ret_inv in execution; discriminate execution].
 apply under_and_then_true in execution as [domains codomains].
 apply under_conv_true in domains, codomains.
 cbn [sound_request] in domains, codomains. unfold comparison_sound in domains, codomains.
 symmetry in et, eu.
 destruct (template_trans_product_inv _ _ _ _ et) as (sa & sb & C & D & [[eT eC] eD]).
 destruct (template_trans_product_inv _ _ _ _ eu) as (sa' & sb' & C' & D' & [[eU eC'] eD']).
 subst A B A' B'.
 destruct (surface_product_sorted left eT) as [s [sortedT chT]].
 destruct (surface_product_sorted right eU) as [s' [sortedU chU]].
 destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.core_typed left) as [P typedP]. rewrite eT in typedP.
 destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.core_typed right) as [P' typedP']. rewrite eU in typedP'.
 destruct (inversion_tProd typedP) as [domain codomain].
 destruct (inversion_tProd typedP') as [domain' codomain'].
 pose proof (typedC := conv_boundary_vass_typ domain).
 pose proof (typedC' := conv_boundary_vass_typ domain').
 destruct (domains eq_refl Γ C C' eq_refl eq_refl eq_refl (tSort sa) (tSort sa') typedC typedC'
   (inl (inr (sa; sa'; (eq_refl, eq_refl))))) as [ch].
 pose proof (hw := typing_wf_local codomain).
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := nb) (s' := sa') hw ch) as [_ [toL _]].
 pose proof (codomain'C := toL [] _ _ codomain').
 destruct (codomains eq_refl (Γ ,, vass na sa C) D D' eq_refl eq_refl eq_refl (tSort sb) (tSort sb')
   codomain codomain'C (inl (inr (sb; sb'; (eq_refl, eq_refl))))) as [chD].
 pose proof (c2 := PCUICProductChains.prod_cod_chain_of wfΣ hNorm hInj domain chD _ _ codomain codomain'C).
 pose proof (c1 := prod_dom_chain_any (nb := nb) names ch _ _ domain typedC' codomain'C).
 exact (type_chain_convertible wfΣ hInj hNorm hComparison
   (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym chT)
     (PCUICConversionChain.chain_trans c2 (PCUICConversionChain.chain_trans c1 chU)))
   sortedT sortedU X Y left right).
Qed.


(** ** Functions

    A lambda on either side is compared by eta: the checker compares the body
    of the lambda with the other side applied to the bound variable, in the
    lambda's own binder context, and a lambda on the other side is replaced by
    its body (beta). The specification's [conv_η_fun] then concludes at the
    lambda's product type, which the other side is typed at by uniqueness of
    types. *)

Lemma ast_lambda_inv t : Ast.isLambda t = true -> ∑ na A b, t = Ast.tLambda na A b.
Proof. destruct t; try discriminate; intros _. do 3 eexists. reflexivity. Qed.

(** A typed term has no sort lift around a lambda, since a sort lift applies
    to a type: outside of a lambda and of an arity lift, which is erased
    around a function, a translation is not a lambda. *)
Lemma not_lambda_trans Γ X x : typing Σ Γ x X ->
 match x with tLambda _ _ _ _ _ _ | tUpA _ _ _ => False | _ => True end ->
 Ast.isLambda (trans x) = false.
Proof.
 intro typed. destruct x; cbn [trans Ast.isLambda]; try reflexivity; try contradiction; intros _.
 all: try (destruct args; reflexivity).
 all: try (match goal with prim : P.prim_val |- _ => destruct prim as [tag value]; destruct value; reflexivity end).
 all: try (match goal with |- Ast.isLambda (Ast.mkApps (trans ?f) _) = _ => destruct (trans f); reflexivity end).
 rewrite TemplateConversionSimulations.TemplateConversionReduction.template_trans_isLambda.
 destruct (isLambda (source_surface_core x)) eqn:e; [exfalso|reflexivity].
 destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner _].
 exact (TemplateConversionSimulations.TemplateConversionReduction.surface_core_lambda_not_sorted wfΣ hInj hNorm inner e).
Qed.

(** A typed term whose translation is a lambda is a lambda below arity
    lifts. It has a product type, and the domain of that product is chained
    to a source domain whose translation is the lambda's domain: the domain
    of the lambda itself. *)
Lemma lambda_source Γ X t nb A' b' : typing Σ Γ t X -> trans t = Ast.tLambda nb A' b' ->
 ∑ sa C na1 s1 s2 C1 B1, (trans C = A') × wf_local Σ (Γ ,, vass nb sa C) ×
   PCUICConversionChain.Chain Σ Γ C C1 × typing Σ Γ t (tProd na1 s1 s2 C1 B1).
Proof.
 revert X. induction t; intros X typed.
 all: try (intro e; exfalso; pose proof (none := not_lambda_trans _ _ _ typed I); rewrite e in none; discriminate none).
 - cbn [trans]. intros [= -> <- <-].
   destruct (inversion_tLambda (wfΣ := wfΣ) typed) as [domain [codomain body]].
   pose proof (atProduct := type_Lambda Σ Γ _ _ _ _ _ _ domain codomain body).
   do 7 eexists. split; [reflexivity|split; [exact (typing_wf_local codomain)|split;
     [exact (PCUICConversionChain.chain_nil _ _ _)|exact atProduct]]].
 - cbn [trans]. intro e.
   destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0 & sA0 & sB0 & A0 & B0 & s & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
   destruct (IHt2 _ hg e) as (sa & C & na1 & s1 & s2 & C1 & B1 & eC & hw & ch & hf).
   match type of eP with ?T = _ => subst T end.
   pose proof (hup := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hP hc (PCUICTyping.typing_tUpA_relevant typed) ws' ls hU). cbn [arity_up] in hup.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [sp hprod].
   destruct (PCUICChainCollapse.chain_product_collapse wfΣ hNorm hInj hprod
     (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hf hg)) as [chd _].
   do 7 eexists. split; [exact eC|split; [exact hw|split;
     [exact (PCUICConversionChain.chain_trans ch chd)|exact hup]]].
Qed.

(** The term the checker compares under the binder for the side [x]: the
    body of a lambda, the lifted body of a lambda below arity lifts, whose
    lifts the application to the bound variable pushes to its root, and the
    application to the bound variable otherwise. *)
Fixpoint eta_body na sa sb C B (x : term) : term :=
 match x with
 | tLambda _ _ _ _ _ body => body
 | tUpA (tProd na' sa' sb' C' B') s' f => up_at B' s' (eta_body na' sa' sb' C' B' f)
 | _ => tApp na sa sb (lift0 1 C) (lift 1 1 B) (lift0 1 x) (tRel 0)
 end.

Lemma eta_default_trans na sa sb C B x : Ast.isLambda (trans x) = false ->
 trans (tApp na sa sb (lift0 1 C) (lift 1 1 B) (lift0 1 x) (tRel 0)) =
 match trans x with
 | Ast.tLambda _ _ body => body
 | _ => Ast.mkApps (Ast.lift 1 0 (trans x)) [Ast.tRel 0]
 end.
Proof.
 intro none. cbn [trans]. rewrite TemplateConversionTranslation.trans_lift.
 destruct (trans x); try reflexivity. discriminate none.
Qed.

Lemma eta_body_trans Γ X na sa sb C B x : typing Σ Γ x X ->
 trans (eta_body na sa sb C B x) =
 match trans x with
 | Ast.tLambda _ _ body => body
 | _ => Ast.mkApps (Ast.lift 1 0 (trans x)) [Ast.tRel 0]
 end.
Proof.
 revert X na sa sb C B. induction x; intros X na0 sa0 sb0 C0 B0 typed.
 all: try (cbn [eta_body]; apply eta_default_trans; exact (not_lambda_trans _ _ _ typed I)).
 - reflexivity.
 - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eP & hg & _).
   match type of eP with ?T = _ => subst T end.
   cbn [eta_body trans]. rewrite TemplateConversionSimulations.TemplateConversionReduction.trans_up_at.
   exact (IHx2 _ _ _ _ _ _ hg).
Qed.

(** The side applied to a variable converts to its body: by beta for a
    lambda, and by the push of the arity lift for a lifted function. *)
Lemma eta_body_conversion_app x : forall Γ na sa sb C B T,
 typing Σ Γ (tApp na sa sb (lift0 1 C) (lift 1 1 B) (lift0 1 x) (tRel 0)) T ->
 convSpec0 typing Σ Γ 
   (tApp na sa sb (lift0 1 C) (lift 1 1 B) (lift0 1 x) (tRel 0)) (eta_body na sa sb C B x) T.
Proof.
 induction x; intros Γ na0 sa0 sb0 C0 B0 T0 ht; cbn [eta_body].
 all: try exact (conv_Refl typing Σ _ _ _ ht).
 - cbn [lift] in ht |- *.
   pose proof (beta := ComputationalSoundness.beta_step_comparison_injective wfΣ hNorm hInj ht).
   rewrite ComputationalComparison.comp_subst_rel0_lift_id in beta. exact beta.
 - clear IHx1. destruct (inversion_tApp ht) as (_ & _ & hf & _). cbn [lift] in hf.
   destruct (ComputationalSoundness.inversion_tUpA_parts hf)
     as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eP & hg & hP & hc & _).
   destruct x1; try discriminate eP.
   cbn [lift] in eP. injection eP as <- <- <- <- <-.
   cbn [lift] in ht |- *.
   pose proof (push := ComputationalSoundness.upA_beta_step_comparison_sound wfΣ hNorm hInj hc ht).
   rewrite ComputationalComparison.comp_subst_rel0_lift_id in push.
   pose proof (hr := (conv_typing wfΣ _ _ _ _ push).2).
   eapply conv_Trans; [exact (typing_closed_context ht)|exact push|].
   apply (up_at_comparison_sound wfΣ hr). intros U' hU'. exact (IHx2 _ _ _ _ _ _ _ hU').
Qed.

(** Under the binder, the side applied to the variable converts to its body. *)
Lemma eta_body_conversion Γ na sa sb C B s x
 (product : typing Σ Γ (tProd na sa sb C B) (tSort s))
 (typed : typing Σ Γ x (tProd na sa sb C B)) :
 convSpec0 typing Σ (Γ ,, vass na sa C)
   (tApp na sa sb (lift0 1 C) (lift 1 1 B) (lift0 1 x) (tRel 0)) (eta_body na sa sb C B x) B.
Proof.
 exact (eta_body_conversion_app x _ _ _ _ _ _ _ (ComputationalComparison.comp_eta_expansion_typing wfΣ product typed)).
Qed.

(** Both sides typed at the product of the binder: the checker's comparison
    of the two bodies gives the conversion at that product. *)
Lemma eta_sound Γ na sa sb C B s t u
 (product : typing Σ Γ (tProd na sa sb C B) (tSort s))
 (left : typing Σ Γ t (tProd na sa sb C B)) (right : typing Σ Γ u (tProd na sa sb C B))
 (bodies : TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ (Γ ,, vass na sa C) (Γ ,, vass na sa C)
   (eta_body na sa sb C B t) (eta_body na sa sb C B u)) :
 ∥ convSpec0 typing Σ Γ  t u (tProd na sa sb C B) ∥.
Proof.
 pose proof (etaT := eta_body_conversion Γ na sa sb C B s t product left).
 pose proof (etaU := eta_body_conversion Γ na sa sb C B s u product right).
 destruct (conv_typing wfΣ _  _ _ _ etaT) as [_ bodyT].
 destruct (conv_typing wfΣ _  _ _ _ etaU) as [_ bodyU].
 pose proof (codomain := inversion_Prod_codom product).
 destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
   wfΣ hInj hHeads hNorm hComparison bodies bodyT bodyU (PCUICConversionChain.chain_nil _ _ _)) as [converted].
 assert (closed : is_closed_context (Γ ,, vass na sa C))
   by exact (wf_local_closed_context (typing_wf_local bodyT)).
 apply (eta_fun_conversion (sq wfΣ) (sq product) (sq left) (sq right)). apply sq.
 eapply conv_Trans; [exact closed|exact etaT|].
 eapply conv_Trans; [exact closed|exact converted|].
 exact (conv_Sym typing Σ _  _ _ _ etaU).
Qed.

(** A chain moves along a transport of contexts. *)
Lemma chain_moved {Δ Γ0} (tr : normal_ctx_transport Σ Δ Γ0) {X Y} :
 PCUICConversionChain.Chain Σ Γ0 X Y -> PCUICConversionChain.Chain Σ Δ X Y.
Proof.
 destruct tr as [_ [ht hc]].
 induction 1 as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
 - apply PCUICConversionChain.chain_nil.
 - exact (PCUICConversionChain.chain_cons (s; hc [] _ _ _ st) IH).
 - exact (PCUICConversionChain.chain_raise (ht [] _ _ h) w l IH).
 - exact (PCUICConversionChain.chain_lower (ht [] _ _ h) w l IH).
Qed.

(** Eta expansion at a product [P] typing one side, the checker comparing the
    two bodies under its own binder [C] (chain related to the domain of [P]):
    the guarantee of the comparable case of the two types. At chain related
    types both sides are typed at [P] and convert there; two sorts cannot
    type a side typed at a product; at two arities (TO_REVIEW note 163.5) the
    bodies are types, compared at their sorts, which gives the chain of the
    applied sides [arity_body]. *)
Lemma eta_comparable_sound Γ t u X Y na sa C np sp sbp Dp Bp s
 (left : typing Σ Γ t X) (right : typing Σ Γ u Y) (comparable : comparable_types (Σ := Σ) Γ X Y)
 (hw : wf_local Σ (Γ ,, vass na sa C)) (chC : PCUICConversionChain.Chain Σ Γ C Dp)
 (product : typing Σ Γ (tProd np sp sbp Dp Bp) (tSort s))
 (side : typing Σ Γ t (tProd np sp sbp Dp Bp) + typing Σ Γ u (tProd np sp sbp Dp Bp))
 (bodies : forall n1 s1 b1 D1 B1 n2 s2 b2 D2 B2, untyped_convertible (Σ := Σ) (Γ ,, vass na sa C)
   (eta_body n1 s1 b1 D1 B1 t) (eta_body n2 s2 b2 D2 B2 u)) :
 comparable_join (Σ := Σ) Γ t u X Y comparable.
Proof.
 destruct comparable as [[ch|(s0 & s0' & eX & eY)]
   |(na1 & sA & sB & D & Cd & na2 & sA' & sB' & D2 & Cd' & l & l' & [[[[eX eCd] eY] eCd'] dom])];
   cbn [comparable_join].
 - assert (tP : typing Σ Γ t (tProd np sp sbp Dp Bp) × typing Σ Γ u (tProd np sp sbp Dp Bp)).
   { destruct side as [h|h]; split; try exact h.
     - exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans
         (PCUICConversionChain.chain_sym ch) (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left h)) right).
     - exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans
         ch (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ right h)) left). }
   destruct tP as [tP uP].
   pose proof (etaT := eta_body_conversion Γ np sp sbp Dp Bp s t product tP).
   pose proof (etaU := eta_body_conversion Γ np sp sbp Dp Bp s u product uP).
   destruct (conv_typing wfΣ _  _ _ _ etaT) as [_ bodyT].
   destruct (conv_typing wfΣ _  _ _ _ etaU) as [_ bodyU].
   pose proof (hw' := typing_wf_local bodyT).
   pose proof (joined := untyped_convertible_vass_chain hw hw' chC bodyT bodyU
     (bodies np sp sbp Dp Bp np sp sbp Dp Bp)).
   destruct (eta_sound Γ np sp sbp Dp Bp s _ _ product tP uP joined) as [done].
   exact (conversion_join wfΣ done).
 - exfalso. subst X Y.
   destruct side as [h|h].
   + exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ hNorm hInj product
       (PCUICConversionChain.chain_sym (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left h))).
   + exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ hNorm hInj product
       (PCUICConversionChain.chain_sym (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ right h))).
 - destruct (typed_sort wfΣ left) as [sX hX]. destruct (typed_sort wfΣ right) as [sY hY].
   pose proof (cX := chain_up_core hX). rewrite eX in cX.
   pose proof (cY := chain_up_core hY). rewrite eY in cY.
   pose proof (tX := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cX) left).
   pose proof (tY := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cY) right).
   destruct (annotated_typing_boundary (wfΣ := wfΣ) tX) as [sPX hPX].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) tY) as [sPY hPY].
   assert (chCD : PCUICConversionChain.Chain Σ Γ C D).
   { destruct side as [h|h].
     - destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj hPX product
         (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ tX h)) as [_ [_ d]].
       exact (PCUICConversionChain.chain_trans chC (PCUICConversionChain.chain_sym d)).
     - destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj hPY product
         (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ tY h)) as [_ [_ d]].
       exact (PCUICConversionChain.chain_trans chC (PCUICConversionChain.chain_trans
         (PCUICConversionChain.chain_sym d) (PCUICConversionChain.chain_sym dom))). }
   pose proof (etaT := eta_body_conversion Γ na1 sA sB D Cd sPX t hPX tX).
   pose proof (etaU := eta_body_conversion Γ na2 sA' sB' D2 Cd' sPY u hPY tY).
   destruct (conv_typing wfΣ _  _ _ _ etaT) as [lT bT].
   destruct (conv_typing wfΣ _  _ _ _ etaU) as [lU bU].
   pose proof (cT := chain_up_core (inversion_Prod_codom hPX)). rewrite eCd in cT.
   pose proof (cU := chain_up_core (inversion_Prod_codom hPY)). rewrite eCd' in cU.
   pose proof (lT' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cT) lT).
   pose proof (bT' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cT) bT).
   pose proof (lU' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cU) lU).
   pose proof (bU' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cU) bU).
   pose proof (etaT' := conversion_retype wfΣ etaT lT').
   pose proof (etaU' := conversion_retype wfΣ etaU lU').
   pose proof (hw1 := typing_wf_local lT).
   destruct (normal_ctx_transport_vass_chain wfΣ (na' := na2) (s' := sA') hw1 dom) as [_ [toL1 convL1]].
   pose proof (etaU1 := convL1 [] _ _ _ etaU').
   pose proof (bU1 := toL1 [] _ _ bU').
   destruct (normal_ctx_transport_vass_chain wfΣ (na' := na1) (s' := sA) hw chCD) as [_ [toC _]].
   pose proof (bTC := toC [] _ _ bT').
   pose proof (bUC := toC [] _ _ bU1).
   pose proof (jB := bodies na1 sA sB D Cd na2 sA' sB' D2 Cd' _ _ bTC bUC (inl (inr (l; l'; (eq_refl, eq_refl))))).
   cbn [comparable_join] in jB. destruct jB as [chB].
   pose proof (chB1 := chain_moved (normal_ctx_transport_vass_chain wfΣ (na' := na) (s' := sa) hw1
     (PCUICConversionChain.chain_sym chCD)) chB).
   apply sq. unfold PCUICSafeConversionElChains.arity_body.
   exact (PCUICConversionChain.chain_cons (l; etaT') (PCUICConversionChain.chain_trans chB1
     (PCUICConversionChain.chain_cons (l'; conv_Sym typing Σ _ _ _ _ etaU1) (PCUICConversionChain.chain_nil _ _ _)))).
Qed.

Lemma lambda_head_sound Γ' t' u' r :
 Ast.isLambda t' || Ast.isLambda u' = true ->
 under (Untyped.head_step declarations universes Γ' t' u') r -> comparison_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intros lambda execution same Γ t u -> et eu X Y left right comparable. subst r.
 destruct (Ast.isLambda t') eqn:leftLambda.
 - (* the binder is the left lambda's *)
   destruct (ast_lambda_inv t' leftLambda) as (nb & A' & b' & ->).
   symmetry in et.
   destruct (lambda_source _ _ _ _ _ _ left et) as (sa & C & na1 & s1 & s2 & C1 & B1 & eC & hw & ch & atProduct).
   subst A'. clear leftLambda lambda.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atProduct) as [s product].
   refine (eta_comparable_sound Γ t u X Y nb sa C na1 s1 s2 C1 B1 s left right comparable hw ch product
     (inl atProduct) _).
   intros n1 r1 b1 D1 E1 n2 r2 b2 D2 E2.
   unfold Untyped.head_step in execution.
   destruct u' eqn:shape; apply under_conv_true in execution;
     cbn [sound_request] in execution; unfold comparison_sound in execution;
     specialize (execution eq_refl);
     (refine (execution (Γ ,, vass nb sa C) _ _ eq_refl _ _);
      [rewrite (eta_body_trans _ _ _ _ _ _ _ _ left), et; reflexivity
      |rewrite (eta_body_trans _ _ _ _ _ _ _ _ right), <- eu; reflexivity]).
 - (* the binder is the right lambda's *)
   cbn [orb] in lambda. destruct (ast_lambda_inv u' lambda) as (nb & A' & b' & ->).
   symmetry in eu.
   destruct (lambda_source _ _ _ _ _ _ right eu) as (sa & C & na1 & s1 & s2 & C1 & B1 & eC & hw & ch & atProduct).
   subst A'. clear lambda.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atProduct) as [s product].
   refine (eta_comparable_sound Γ t u X Y nb sa C na1 s1 s2 C1 B1 s left right comparable hw ch product
     (inr atProduct) _).
   intros n1 r1 b1 D1 E1 n2 r2 b2 D2 E2.
   unfold Untyped.head_step in execution.
   destruct t' eqn:shape; try discriminate leftLambda; apply under_conv_true in execution;
     cbn [sound_request] in execution; unfold comparison_sound in execution;
     specialize (execution eq_refl);
     (refine (execution (Γ ,, vass nb sa C) _ _ eq_refl _ _);
      [rewrite (eta_body_trans _ _ _ _ _ _ _ _ left), <- et; reflexivity
      |rewrite (eta_body_trans _ _ _ _ _ _ _ _ right), eu; reflexivity]).
Qed.

(** Two non-lambdas at a product type: both are eta expanded and compared
    under the binder. *)
Lemma product_default_sound Γ' t' u' : product_default_hook (Σ := Σ) (declarations := declarations) Γ' t' u'.
Proof.
 intros Γ t u X Y s na sa C na' sa' sb' D' B -> -> -> lambda left right hw chCD atProduct product execution comparable.
 apply orb_false_iff in lambda as [lambdaT lambdaU].
 refine (eta_comparable_sound Γ t u X Y na sa C na' sa' sb' D' B s left right comparable hw chCD product
   (inl atProduct) _).
 (* the checker compares the bodies under its own domain [C] *)
 intros n1 r1 b1 D1 E1 n2 r2 b2 D2 E2.
 apply under_conv_true in execution. cbn [sound_request] in execution. unfold comparison_sound in execution.
 specialize (execution eq_refl).
 refine (execution (Γ ,, vass na sa C) _ _ eq_refl _ _).
 - rewrite (eta_body_trans _ _ _ _ _ _ _ _ left). destruct (trans t); try reflexivity.
   discriminate lambdaT.
 - rewrite (eta_body_trans _ _ _ _ _ _ _ _ right). destruct (trans u); try reflexivity.
   discriminate lambdaU.
Qed.

Lemma head_step_sound Γ' t' u' r :
 under (Untyped.head_step declarations universes Γ' t' u') r -> comparison_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. pose proof (original := execution).
 destruct (Ast.isLambda t' || Ast.isLambda u') eqn:lambda.
 { exact (lambda_head_sound _ _ _ _ lambda original). }
 unfold Untyped.head_step in execution.
 destruct t'; destruct u'; try discriminate lambda; cbn beta iota match in execution;
   try (intros same; subst r; apply under_ret_inv in execution; discriminate execution);
   try exact (default_head_sound wfΣ hInj hHeads hNorm hComparison translated _ _ _ _ (product_default_sound _ _ _) lambda execution).
 - exact (sort_head_sound _ _ _ _ original).
 - exact (product_head_sound _ _ _ _ _ _ _ _ original).
Qed.

(** A term typed at a sort has no proposition for a type: by uniqueness of
    types the sort's own type [super s] would be that proposition's sort. *)
Lemma irrelevant_sort_absurd Γ t s X sX :
 typing Σ Γ t (tSort s) -> typing Σ Γ t X -> typing Σ Γ X (tSort sX) -> Sort.is_sprop sX = true -> False.
Proof.
 intros left typedX sorted sprop.
 pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typedX left).
 pose proof (canonical := type_Sort Σ Γ s (typing_wf_local left) (typing_wf_sort wfΣ left)).
 pose proof (rel := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj ch sorted canonical).
 rewrite relevance_super in rel.
 destruct sX; [|discriminate sprop|discriminate sprop]. discriminate rel.
Qed.

(** The sort of a type whose core is an arity (a product into a tower of
    lifts over a sort) is not [SProp]. *)
Lemma arity_sort_relevant {Γ T sT na sA sB D C l} : typing Σ Γ T (tSort sT) ->
 PCUICEraseAnnotations.up_core T = tProd na sA sB D C -> PCUICEraseAnnotations.up_core C = tSort l ->
 Sort.is_sprop sT = false.
Proof.
 intros hT eT eC.
 pose proof (cT := chain_up_core hT). rewrite eT in cT.
 destruct (PCUICLiftTower.up_core_typed hT) as [s0 h0]. rewrite eT in h0.
 destruct (inversion_tProd h0) as [hj hC].
 pose proof (pP := type_Prod Σ Γ na D C sA sB hj hC).
 pose proof (rel1 := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj cT pP hT).
 destruct (PCUICLiftTower.up_core_typed hC) as [s1 h1]. rewrite eC in h1.
 pose proof (cC := chain_up_core hC). rewrite eC in cC.
 assert (wl : wf_sort Σ l) by (eapply PCUICErasureNormalDeterminism.inversion_Sort_wf; eassumption).
 pose proof (canonical := type_Sort Σ _ l (typing_wf_local hC) wl).
 pose proof (rel2 := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj cC canonical hC).
 rewrite relevance_super in rel2.
 destruct sT; try reflexivity. exfalso.
 assert (ep : forall a b, relevance_of_sort (Sort.sort_of_product a b) = relevance_of_sort b)
   by (intros [] []; reflexivity).
 rewrite ep in rel1. rewrite <- rel2 in rel1. discriminate rel1.
Qed.

Lemma irrelevance_sound Γ t u A B X s
 (left : typing Σ Γ t A) (right : typing Σ Γ u B) (comparable : comparable_types (Σ := Σ) Γ A B)
 (typedX : typing Σ Γ t X) (sorted : typing Σ Γ X (tSort s)) (sprop : Sort.is_sprop s = true)
 :
 comparable_join (Σ := Σ) Γ t u A B comparable.
Proof.
 destruct comparable as [[ch|(sa & sb & eA & eB)]
   |(na1 & sA & sB & D & Cd & na2 & sA' & sB' & D2 & Cd' & l & l' & [[[[eA eCd] eB] eCd'] dom])];
   cbn [comparable_join].
 - pose proof (right' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) right).
   pose proof (rightX := PCUICChainCollapse.chain_retype wfΣ
     (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left typedX) right').
   apply (conversion_join wfΣ (A := A)). eapply (conversion_retype wfΣ); [|exact left].
   apply conv_PI; [exact typedX|exact rightX|].
   exists s. split; [exact sorted|exact (box (sprop_irrelevant s sprop))].
 - subst A. destruct (irrelevant_sort_absurd Γ t sa X s left typedX sorted sprop).
 - exfalso. destruct (typed_sort wfΣ left) as [sA0 hA].
   pose proof (nonSProp := arity_sort_relevant hA eA eCd).
   pose proof (rel := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj
     (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left typedX) hA sorted).
   destruct s; try discriminate sprop. destruct sA0; first [discriminate rel | discriminate nonSProp].
Qed.

(** A conversion of a side typed at an arity moves its application to the
    bound variable, at the codomain's sort. *)
Lemma eta_app_step {Γ X sX na sA sB D Cd l t t0} : typing Σ Γ X (tSort sX) ->
 PCUICEraseAnnotations.up_core X = tProd na sA sB D Cd -> PCUICEraseAnnotations.up_core Cd = tSort l ->
 typing Σ Γ t X -> convSpec0 typing Σ Γ t t0 X ->
 convSpec0 typing Σ (Γ ,, vass na sA D)
   (tApp na sA sB (lift0 1 D) (lift 1 1 Cd) (lift0 1 t) (tRel 0))
   (tApp na sA sB (lift0 1 D) (lift 1 1 Cd) (lift0 1 t0) (tRel 0)) (tSort l).
Proof.
 intros hX eX eC ht c.
 pose proof (cX := chain_up_core hX). rewrite eX in cX.
 pose proof (tP := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cX) ht).
 pose proof (cP := conversion_retype wfΣ c tP).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tP) as [sP hP].
 pose proof (etaT := eta_body_conversion Γ na sA sB D Cd sP t hP tP).
 destruct (conv_typing wfΣ _  _ _ _ etaT) as [lT _].
 pose proof (cT := chain_up_core (inversion_Prod_codom hP)). rewrite eC in cT.
 pose proof (lT' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym cT) lT).
 pose proof (hw := typing_wf_local lT).
 pose proof (cl := wf_local_closed_context (typing_wf_local ht)).
 pose proof (cw := PCUICWeakeningTyp.weakening_convSpec0_0 (wfΣ := wfΣ) (Γ' := [vass na sA D]) hw cl cP).
 change (convSpec0 typing Σ (Γ ,, vass na sA D) (lift0 1 t) (lift0 1 t0)
   (tProd na sA sB (lift0 1 D) (lift 1 1 Cd))) in cw.
 destruct (inversion_tApp lT) as (_ & _ & _ & hr).
 pose proof (ca := conv_Refl typing Σ _ _ _ hr).
 pose proof (hf' := (conv_typing wfΣ _ _ _ _ cw).2).
 assert (step : convSpec0 typing Σ (Γ ,, vass na sA D)
   (tApp na sA sB (lift0 1 D) (lift 1 1 Cd) (lift0 1 t) (tRel 0))
   (tApp na sA sB (lift0 1 D) (lift 1 1 Cd) (lift0 1 t0) (tRel 0)) ((lift 1 1 Cd) {0 := tRel 0})).
 { eapply PCUICQuotReductRetyping.conv_app_step;
     first [exact lT | exact hf' | exact cw | exact ca | apply PCUICConversionChain.chain_nil | eassumption]. }
 exact (conversion_retype wfΣ step lT').
Qed.

(** The guarantee of a comparison is stable under conversion of either side
    at its own type, in each case of the two types. *)
Lemma comparable_join_conversions {Γ t t0 u u0 A B} (comparable : comparable_types (Σ := Σ) Γ A B) :
 typing Σ Γ t A -> typing Σ Γ u B ->
 convSpec0 typing Σ Γ t t0 A -> convSpec0 typing Σ Γ u u0 B ->
 comparable_join (Σ := Σ) Γ t0 u0 A B comparable -> comparable_join (Σ := Σ) Γ t u A B comparable.
Proof.
 intros left right ct cu.
 destruct comparable as [[ch|(sa & sb & eA & eB)]
   |(na1 & sA & sB & D & Cd & na2 & sA' & sB' & D2 & Cd' & l & l' & [[[[eA eCd] eB] eCd'] dom])];
   cbn [comparable_join].
 - exact (join_conversions ct cu).
 - subst A B. intros [ch]. apply sq.
   exact (PCUICConversionChain.chain_cons (sa; ct) (PCUICConversionChain.chain_trans ch
     (PCUICConversionChain.chain_cons (sb; conv_Sym typing Σ _ _ _ _ cu) (PCUICConversionChain.chain_nil _ _ _)))).
 - intros [ch]. apply sq. unfold PCUICSafeConversionElChains.arity_body in ch |- *.
   destruct (typed_sort wfΣ left) as [sX hX]. destruct (typed_sort wfΣ right) as [sY hY].
   pose proof (stepT := eta_app_step hX eA eCd left ct).
   pose proof (stepU := eta_app_step hY eB eCd' right cu).
   pose proof (hw1 := typing_wf_local (conv_typing wfΣ _ _ _ _ stepT).1).
   destruct (normal_ctx_transport_vass_chain wfΣ (na' := na2) (s' := sA') hw1 dom) as [_ [_ convL1]].
   pose proof (stepU1 := convL1 [] _ _ _ stepU).
   exact (PCUICConversionChain.chain_cons (l; stepT) (PCUICConversionChain.chain_trans ch
     (PCUICConversionChain.chain_cons (l'; conv_Sym typing Σ _ _ _ _ stepU1) (PCUICConversionChain.chain_nil _ _ _)))).
Qed.

Theorem conv_step_sound Γ' t' u' r :
 under (Untyped.conv_step declarations universes Γ' t' u') r -> comparison_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. intros -> Γ t u -> -> ->.
 unfold Untyped.conv_step in execution.
 destruct (template_partial_shortcut (trans t) (trans u)) eqn:shortcut.
 { exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ shortcut eq_refl Γ t u eq_refl eq_refl eq_refl). }
 apply under_bind_inv in execution as [[_ bad]|[proof [proof_execution execution]]]; [discriminate bad|].
 intros A B left right comparable.
 destruct proof.
 - (* proof irrelevance *)
   destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sortedA].
   rewrite (is_proof_typed_view wfΣ hInj hNorm (source_environment _ _ _ translated) Γ t A s left sortedA) in proof_execution.
   apply under_ret_inv in proof_execution. injection proof_execution as sprop.
   exact (irrelevance_sound Γ t u A B A s left right comparable left sortedA sprop).
 - (* weak head normal forms *)
   destruct (template_native_disjoint (trans t) (trans u)) eqn:binary.
   { apply under_ret_inv in execution. discriminate execution. }
   apply under_bind_inv in execution as [[_ bad]|[w [headT execution]]]; [discriminate bad|].
   apply under_bind_inv in execution as [[_ bad]|[w' [headU execution]]]; [discriminate bad|].
   apply under_whnf in headT. apply under_whnf in headU.
   destruct headT as [_ headT]. destruct headU as [_ headU].
   (* the proof check failed: the sort of [t]'s type is not [SProp], hence
      neither is that of [u]'s, which is comparable *)
   destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sortedA].
   rewrite (is_proof_typed_view wfΣ hInj hNorm (source_environment _ _ _ translated) Γ t A s left sortedA) in proof_execution.
   apply under_ret_inv in proof_execution. injection proof_execution as sprop.
   (* [u]'s type has a relevant sort too: one of the same relevance when the types
      are chain related, its own [super sb] when both operands are sorts *)
   assert (sortedB : ∑ sB, typing Σ Γ B (tSort sB) × Sort.is_sprop sB = false).
   { destruct comparable as [[ch|(sa & sb & -> & ->)]
       |(na1 & sA1 & sB1 & D & Cd & na2 & sA' & sB' & D2 & Cd' & l & l' & [[[[eA eCd] eB] eCd'] dom])].
     - destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sB sortedB].
       exists sB. split; [exact sortedB|].
       pose proof (rel := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj ch sortedA sortedB).
       destruct s, sB; cbn in rel, sprop |- *; try reflexivity; discriminate.
     - exists (Sort.super sb). split; [exact (type_Sort Σ Γ sb (typing_wf_local left) (typing_wf_sort wfΣ right))|destruct sb; reflexivity].
     - destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sB sortedB].
       exists sB. exact (sortedB, arity_sort_relevant sortedB eB eCd'). }
   destruct sortedB as [sB [sortedB spropB]].
   destruct (headT Γ t A s eq_refl eq_refl left sortedA sprop w eq_refl) as [[t0 [ew redT]]].
   destruct (headU Γ u B sB eq_refl eq_refl right sortedB spropB w' eq_refl) as [[u0 [ew' redU]]].
   destruct (conv_typing wfΣ _  _ _ _ redT) as [_ leftW].
   destruct (conv_typing wfΣ _  _ _ _ redU) as [_ rightW].
   assert (closed : is_closed_context Γ) by exact (wf_local_closed_context (typing_wf_local left)).
   assert (heads : comparable_join (Σ := Σ) Γ t0 u0 A B comparable).
   { destruct (template_partial_shortcut w w') eqn:shortcut'.
     - rewrite <- ew, <- ew' in shortcut'.
       exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ shortcut' eq_refl Γ t0 u0 eq_refl eq_refl eq_refl
         A B leftW rightW comparable).
     - subst w w'.
       exact (head_step_sound _ _ _ _ execution eq_refl Γ t0 u0 eq_refl eq_refl eq_refl
         A B leftW rightW comparable). }
   exact (comparable_join_conversions comparable left right redT redU heads).
Qed.
(** ** Assembly

    What is still assumed: the local requests (weak head normalisation, type
    and sort inference, shared with the split checker) and the neutral heads
    that need telescopes (global applications, matches, fixpoints). *)
Record untyped_local_obligations := {
 local_whnf : forall Γ t r,
   graph (@template_split_body declarations universes backend) (split_local (request_whnf Γ t)) r -> whnf_sound (Σ := Σ) Γ t r;
 local_infer : forall Γ t r,
   graph (@template_split_body declarations universes backend) (split_local (request_infer Γ t)) r -> infer_sound (Σ := Σ) Γ t r;
 local_sort : forall Γ A r,
   graph (@template_split_body declarations universes backend) (split_local (request_sort Γ A)) r -> sort_sound (Σ := Σ) Γ A r }.

Definition untyped_obligations (lo : untyped_local_obligations)
 (cases : untyped_case_soundness (Σ := Σ) (declarations := declarations)) :
 untyped_soundness_obligations (Σ := Σ) (declarations := declarations) :=
 {| obligation_whnf := lo.(local_whnf); obligation_infer := lo.(local_infer); obligation_sort := lo.(local_sort);
    obligation_conv := conv_step_sound; obligation_neutral := neutral_step_sound wfΣ hInj hHeads hNorm hComparison cases |}.

Theorem untyped_sound_from_steps (lo : untyped_local_obligations)
 (cases : untyped_case_soundness (Σ := Σ) (declarations := declarations)) Γ t u :
 untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible (Σ := Σ) Γ t u.
Proof. exact (untyped_sound (untyped_obligations lo cases) Γ t u). Qed.
End Step.
