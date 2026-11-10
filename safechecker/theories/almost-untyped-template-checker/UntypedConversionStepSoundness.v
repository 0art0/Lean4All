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
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionFoundations.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedRecordSoundness UntypedNeutralSoundness UntypedCaseSoundness
  UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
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
 untyped_convertible (Σ := Σ) (Γ ,, vass na s C) t u -> untyped_convertible (Σ := Σ) (Γ ,, vass na' s' C') t u.
Proof.
 intros hw hw' ch ht hu h A0 B0 _ _ _ A B left right.
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := na') (s' := s') hw ch) as [_ [toC _]].
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := na) (s' := s) hw' (PCUICConversionChain.chain_sym ch))
   as [_ [_ toC']].
 destruct (h T T (toC [] _ _ ht) (toC [] _ _ hu) (inl (PCUICConversionChain.chain_nil _ _ _)) _ _
   (toC [] _ _ left) (toC [] _ _ right)) as [(t1 & u1 & c1 & d1 & e)].
 apply sq. exists t1, u1. split; [|split]; [exact (toC' [] _ _ _ c1)|exact (toC' [] _ _ _ d1)|exact e].
Qed.

Lemma sort_head_sound Γ' a b r :
 under (Untyped.head_step declarations universes Γ' (Ast.tSort a) (Ast.tSort b)) r ->
 comparison_sound (Σ := Σ) Γ' (Ast.tSort a) (Ast.tSort b) r.
Proof.
 intro execution. intros -> Γ t u -> et eu A B left right _.
 cbn in execution. apply under_ret_inv in execution. injection execution as equal.
 apply normal_sort_eqb_spec in equal.
 symmetry in et, eu. apply template_trans_sort_inv in et, eu.
 apply join_core. rewrite et, eu. intros X Y hl hr.
 eapply (conversion_join wfΣ); [|exact hl|exact hr].
 apply conv_Sort; [exact (typing_wf_local hl)| | |exact equal].
 - exact (typing_sort_wf wfΣ hl).
 - exact (typing_sort_wf wfΣ hr).
Qed.

(** Two products: the domains are compared as sorts, which gives a chain
    between them; the codomains are compared in the left binder context, into
    which the right codomain is moved along that chain. *)
Lemma product_head_sound Γ' na A B nb A' B' r :
 under (Untyped.head_step declarations universes Γ' (Ast.tProd na A B) (Ast.tProd nb A' B')) r ->
 comparison_sound (Σ := Σ) Γ' (Ast.tProd na A B) (Ast.tProd nb A' B') r.
Proof.
 unfold Untyped.head_step. intros execution same Γ t u -> et eu X Y left right comparable. subst r.
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names;
   [apply eqb_eq in names|apply under_ret_inv in execution; discriminate execution].
 apply under_and_then_true in execution as [domains codomains].
 apply under_conv_true in domains, codomains.
 cbn [sound_request] in domains, codomains. unfold comparison_sound in domains, codomains.
 symmetry in et, eu.
 destruct (template_trans_product_inv _ _ _ _ et) as (sa & sb & C & D & [[eT eC] eD]).
 destruct (template_trans_product_inv _ _ _ _ eu) as (sa' & sb' & C' & D' & [[eU eC'] eD']).
 subst A B A' B'.
 destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.core_typed left) as [P typedP]. rewrite eT in typedP.
 destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.core_typed right) as [P' typedP']. rewrite eU in typedP'.
 apply join_core. rewrite eT, eU.
 destruct (inversion_tProd typedP) as [domain codomain].
 destruct (inversion_tProd typedP') as [domain' codomain'].
 pose proof (typedC := conv_boundary_vass_typ domain).
 pose proof (typedC' := conv_boundary_vass_typ domain').
 pose proof (joinC := domains eq_refl Γ C C' eq_refl eq_refl eq_refl (tSort sa) (tSort sa') typedC typedC'
   (inr (sa; sa'; (eq_refl, eq_refl)))).
 destruct (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_join_type_chain
   wfΣ hInj hHeads hNorm hComparison joinC typedC typedC') as [ch].
 pose proof (hw := typing_wf_local codomain).
 pose proof (hw' := typing_wf_local codomain').
 destruct (normal_ctx_transport_vass_chain wfΣ (na' := nb) (s' := sa') hw ch) as [_ [toL _]].
 pose proof (codomain'C := toL [] _ _ codomain').
 pose proof (joinD := codomains eq_refl (Γ ,, vass na sa C) D D' eq_refl eq_refl eq_refl (tSort sb) (tSort sb')
   codomain codomain'C (inr (sb; sb'; (eq_refl, eq_refl)))).
 exact (TemplateConversionSimulations.TemplateConversionJoin.join_product wfΣ names joinC
   (join_vass_chain hw hw' ch joinD)).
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
 cumulSpec0 typing Σ Γ Conv
   (tApp na sa sb (lift0 1 C) (lift 1 1 B) (lift0 1 x) (tRel 0)) (eta_body na sa sb C B x) T.
Proof.
 induction x; intros Γ na0 sa0 sb0 C0 B0 T0 ht; cbn [eta_body].
 all: try exact (cumul_Refl typing Σ _ Conv _ _ ht).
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
   pose proof (hr := (cumul_typing wfΣ _ _ _ _ _ push).2).
   eapply cumul_Trans; [exact (typing_closed_context ht)|exact push|].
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
 (bodies : untyped_convertible (Σ := Σ) (Γ ,, vass na sa C) (eta_body na sa sb C B t) (eta_body na sa sb C B u)) :
 ∥ convSpec0 typing Σ Γ  t u (tProd na sa sb C B) ∥.
Proof.
 pose proof (etaT := eta_body_conversion Γ na sa sb C B s t product left).
 pose proof (etaU := eta_body_conversion Γ na sa sb C B s u product right).
 destruct (conv_typing wfΣ _  _ _ _ etaT) as [_ bodyT].
 destruct (conv_typing wfΣ _  _ _ _ etaU) as [_ bodyU].
 pose proof (codomain := inversion_Prod_codom product).
 destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison bodies bodyT bodyU
   (PCUICConversionChain.chain_nil _ _ _)) as [converted].
 assert (closed : is_closed_context (Γ ,, vass na sa C))
   by exact (wf_local_closed_context (typing_wf_local bodyT)).
 apply (eta_fun_conversion (sq wfΣ) (sq product) (sq left) (sq right)). apply sq.
 eapply conv_Trans; [exact closed|exact etaT|].
 eapply conv_Trans; [exact closed|exact converted|].
 exact (conv_Sym typing Σ _  _ _ _ etaU).
Qed.

(** A term typed at a type comparable with a product's is typed at the product. *)
Lemma comparable_product Γ na sa sb C B X Y s x y
 (product : typing Σ Γ (tProd na sa sb C B) (tSort s))
 (atProduct : typing Σ Γ x (tProd na sa sb C B)) (left : typing Σ Γ x X)
 (right : typing Σ Γ y Y) (comparable : comparable_types (Σ := Σ) Γ X Y) :
 typing Σ Γ y (tProd na sa sb C B).
Proof.
 destruct comparable as [ch|(s0 & s0' & [-> ->])].
 - pose proof (toP := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left atProduct).
   exact (PCUICChainCollapse.chain_retype wfΣ
     (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch) toP) right).
 - exfalso.
   pose proof (toP := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left atProduct).
   destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [ss sortS].
   pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortS
     ltac:(apply C.dn_whnf_sort) ltac:(apply C.dn_whnf_prod) toP).
   inversion la; cbn in *; discriminate.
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
   pose proof (rightProduct := comparable_product Γ na1 s1 s2 C1 B1 X Y s _ _ product atProduct left right comparable).
   pose proof (etaT := eta_body_conversion Γ na1 s1 s2 C1 B1 s t product atProduct).
   pose proof (etaU := eta_body_conversion Γ na1 s1 s2 C1 B1 s u product rightProduct).
   destruct (cumul_typing wfΣ _ _ _ _ _ etaT) as [_ bodyT].
   destruct (cumul_typing wfΣ _ _ _ _ _ etaU) as [_ bodyU].
   assert (bodiesC : untyped_convertible (Σ := Σ) (Γ ,, vass nb sa C) (eta_body na1 s1 s2 C1 B1 t)
     (eta_body na1 s1 s2 C1 B1 u)).
   { unfold Untyped.head_step in execution.
     destruct u' eqn:shape; apply under_conv_true in execution;
       cbn [sound_request] in execution; unfold comparison_sound in execution;
       specialize (execution eq_refl);
       (refine (execution (Γ ,, vass nb sa C) _ _ eq_refl _ _);
        [rewrite (eta_body_trans _ _ _ _ _ _ _ _ left), et; reflexivity
        |rewrite (eta_body_trans _ _ _ _ _ _ _ _ right), <- eu; reflexivity]). }
   pose proof (hw' := typing_wf_local bodyT).
   pose proof (bodies := untyped_convertible_vass_chain hw hw' ch bodyT bodyU bodiesC).
   destruct (eta_sound Γ na1 s1 s2 C1 B1 s _ _ product atProduct rightProduct bodies) as [done].
   exact (conversion_join wfΣ done).
 - (* the binder is the right lambda's *)
   cbn [orb] in lambda. destruct (ast_lambda_inv u' lambda) as (nb & A' & b' & ->).
   symmetry in eu.
   destruct (lambda_source _ _ _ _ _ _ right eu) as (sa & C & na1 & s1 & s2 & C1 & B1 & eC & hw & ch & atProduct).
   subst A'. clear lambda.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atProduct) as [s product].
   assert (comparable' : comparable_types (Σ := Σ) Γ Y X).
   { destruct comparable as [ch'|(s0 & s0' & [-> ->])].
     - left. exact (PCUICConversionChain.chain_sym ch').
     - right. exists s0', s0. split; reflexivity. }
   pose proof (leftProduct := comparable_product Γ na1 s1 s2 C1 B1 Y X s _ _ product atProduct right left comparable').
   pose proof (etaT := eta_body_conversion Γ na1 s1 s2 C1 B1 s t product leftProduct).
   pose proof (etaU := eta_body_conversion Γ na1 s1 s2 C1 B1 s u product atProduct).
   destruct (cumul_typing wfΣ _ _ _ _ _ etaT) as [_ bodyT].
   destruct (cumul_typing wfΣ _ _ _ _ _ etaU) as [_ bodyU].
   assert (bodiesC : untyped_convertible (Σ := Σ) (Γ ,, vass nb sa C) (eta_body na1 s1 s2 C1 B1 t)
     (eta_body na1 s1 s2 C1 B1 u)).
   { unfold Untyped.head_step in execution.
     destruct t' eqn:shape; try discriminate leftLambda; apply under_conv_true in execution;
       cbn [sound_request] in execution; unfold comparison_sound in execution;
       specialize (execution eq_refl);
       (refine (execution (Γ ,, vass nb sa C) _ _ eq_refl _ _);
        [rewrite (eta_body_trans _ _ _ _ _ _ _ _ left), <- et; reflexivity
        |rewrite (eta_body_trans _ _ _ _ _ _ _ _ right), eu; reflexivity]). }
   pose proof (hw' := typing_wf_local bodyT).
   pose proof (bodies := untyped_convertible_vass_chain hw hw' ch bodyT bodyU bodiesC).
   destruct (eta_sound Γ na1 s1 s2 C1 B1 s _ _ product leftProduct atProduct bodies) as [done].
   exact (conversion_join wfΣ done).
Qed.

(** Two non-lambdas at a product type: both are eta expanded and compared
    under the binder. *)
Lemma product_default_sound Γ' t' u' : product_default_hook (Σ := Σ) (declarations := declarations) Γ' t' u'.
Proof.
 intros Γ t u X Y s na sa C na' sa' sb' D' B -> -> -> lambda left right comparable hw chCD atProduct product execution.
 pose proof (rightProduct := comparable_product Γ na' sa' sb' D' B X Y s _ _ product atProduct left right comparable).
 apply orb_false_iff in lambda as [lambdaT lambdaU].
 (* the checker compares the bodies under its own domain [C] *)
 assert (bodiesC : untyped_convertible (Σ := Σ) (Γ ,, vass na sa C)
   (eta_body na' sa' sb' D' B t) (eta_body na' sa' sb' D' B u)).
 { apply under_conv_true in execution. cbn [sound_request] in execution. unfold comparison_sound in execution.
   specialize (execution eq_refl).
   refine (execution (Γ ,, vass na sa C) _ _ eq_refl _ _).
   - rewrite (eta_body_trans _ _ _ _ _ _ _ _ left). destruct (trans t); try reflexivity.
     discriminate lambdaT.
   - rewrite (eta_body_trans _ _ _ _ _ _ _ _ right). destruct (trans u); try reflexivity.
     discriminate lambdaU. }
 (* moved to the product's domain [D'] *)
 pose proof (etaT := eta_body_conversion Γ na' sa' sb' D' B s t product atProduct).
 pose proof (etaU := eta_body_conversion Γ na' sa' sb' D' B s u product rightProduct).
 destruct (conv_typing wfΣ _  _ _ _ etaT) as [_ bodyT].
 destruct (conv_typing wfΣ _  _ _ _ etaU) as [_ bodyU].
 pose proof (hw' := typing_wf_local bodyT).
 pose proof (bodies := untyped_convertible_vass_chain hw hw' chCD bodyT bodyU bodiesC).
 destruct (eta_sound Γ na' sa' sb' D' B s _ _ product atProduct rightProduct bodies) as [done].
 exact (sq (conversion_retype wfΣ done left)).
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

Lemma irrelevance_sound Γ t u A B X s
 (left : typing Σ Γ t A) (right : typing Σ Γ u B) (comparable : comparable_types (Σ := Σ) Γ A B)
 (typedX : typing Σ Γ t X) (sorted : typing Σ Γ X (tSort s)) (sprop : Sort.is_sprop s = true)
 :
 ∥ convSpec0 typing Σ Γ  t u A ∥.
Proof.
 destruct comparable as [ch|(sa & sb & -> & ->)].
 - pose proof (right' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) right).
   pose proof (rightX := PCUICChainCollapse.chain_retype wfΣ
     (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left typedX) right').
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   apply conv_PI; [exact typedX|exact rightX|].
   exists s. split; [exact sorted|exact (box (sprop_irrelevant s sprop))].
 - destruct (irrelevant_sort_absurd Γ t sa X s left typedX sorted sprop).
Qed.

Theorem conv_step_sound Γ' t' u' r :
 under (Untyped.conv_step declarations universes Γ' t' u') r -> comparison_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. intros -> Γ t u -> -> ->.
 unfold Untyped.conv_step in execution.
 destruct (template_partial_shortcut (trans t) (trans u)) eqn:shortcut.
 { exact (shortcut_sound wfΣ hInj hNorm _ _ _ shortcut eq_refl Γ t u eq_refl eq_refl eq_refl). }
 apply under_bind_inv in execution as [[_ bad]|[proof [proof_execution execution]]]; [discriminate bad|].
 intros A B left right comparable.
 destruct proof.
 - (* proof irrelevance *)
   destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sortedA].
   rewrite (is_proof_typed_view wfΣ hInj hNorm (source_environment _ _ _ translated) Γ t A s left sortedA) in proof_execution.
   apply under_ret_inv in proof_execution. injection proof_execution as sprop.
   destruct (irrelevance_sound Γ t u A B A s left right comparable left sortedA sprop) as [c].
   exact (conversion_join wfΣ c).
 - (* weak head normal forms *)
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
   { destruct comparable as [ch|(sa & sb & -> & ->)].
     - destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sB sortedB].
       exists sB. split; [exact sortedB|].
       pose proof (rel := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj ch sortedA sortedB).
       destruct s, sB; cbn in rel, sprop |- *; try reflexivity; discriminate.
     - exists (Sort.super sb). split; [exact (type_Sort Σ Γ sb (typing_wf_local left) (typing_wf_sort wfΣ right))|destruct sb; reflexivity]. }
   destruct sortedB as [sB [sortedB spropB]].
   destruct (headT Γ t A s eq_refl eq_refl left sortedA sprop w eq_refl) as [[t0 [ew redT]]].
   destruct (headU Γ u B sB eq_refl eq_refl right sortedB spropB w' eq_refl) as [[u0 [ew' redU]]].
   destruct (conv_typing wfΣ _  _ _ _ redT) as [_ leftW].
   destruct (conv_typing wfΣ _  _ _ _ redU) as [_ rightW].
   assert (closed : is_closed_context Γ) by exact (wf_local_closed_context (typing_wf_local left)).
   assert (heads : join Γ Γ t0 u0).
   { destruct (template_partial_shortcut w w') eqn:shortcut'.
     - rewrite <- ew, <- ew' in shortcut'.
       exact (shortcut_sound wfΣ hInj hNorm _ _ _ shortcut' eq_refl Γ t0 u0 eq_refl eq_refl eq_refl
         A B leftW rightW comparable).
     - subst w w'.
       exact (head_step_sound _ _ _ _ execution eq_refl Γ t0 u0 eq_refl eq_refl eq_refl
         A B leftW rightW comparable). }
   exact (join_conversions redT redU heads).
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
