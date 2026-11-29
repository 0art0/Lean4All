From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** The default head case of the one-context checker: two stuck terms whose
    type is a record are compared projection by projection, anything else goes
    to the neutral comparison. The projections are compared without types; the
    telescope walk the specification's [conv_η_record] needs is rebuilt from
    the pointwise conversions, one field at a time ([untyped_telescope_walk]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICWfUniverses
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedSpineNormal.
From MetaRocq.Template Require Ast AstUtils.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICConversionChain PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICArityRaise.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionAgreements.TemplateConversionRecordTelescope.
Set Default Goal Selector "!".
Module C := TypingCertificates.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Section Record.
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

Lemma untyped_convertible_refl Γ a : untyped_convertible (Σ := Σ) Γ a a.
Proof.
 apply (convertible_of_joins wfΣ hInj hHeads hNorm hComparison).
 intros A' B' left right. apply sq. exists a, a.
 split; [|split]; [exact (conv_Refl typing Σ _  _ _ left)|exact (conv_Refl typing Σ _  _ _ right)|reflexivity].
Qed.

Lemma all2_untyped_refl Γ args : All2 (untyped_convertible (Σ := Σ) Γ) args args.
Proof. induction args; constructor; [apply untyped_convertible_refl|assumption]. Qed.

(** ** Telescope walk

    Two instances of one telescope whose entries are pairwise convertible, each
    at the type the other's prefix gives, instantiate the telescope together.
    The prefixes consumed so far are kept as a pair of substitutions. *)
Lemma telescope_cons_subst x σ Ξ :
 subst_telescope [x] 0 (subst_telescope σ 1 Ξ) = subst_telescope (x :: σ) 0 Ξ.
Proof. symmetry. exact (subst_app_telescope [x] σ 0 Ξ). Qed.

Lemma untyped_telescope_walk Γ Ξ : forall Δ σ σ' args args',
 wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
 conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ ->
 ctx_inst (typing Σ) Γ args (subst_telescope σ 0 Ξ) ->
 ctx_inst (typing Σ) Γ args' (subst_telescope σ' 0 Ξ) ->
 All2 (untyped_convertible (Σ := Σ) Γ) args args' ->
 ∥ conv_ctx_inst (typed_conv (Σ := Σ)) Γ args args' (subst_telescope σ 0 Ξ) ∥.
Proof.
 induction Ξ as [|[na [b|] T sd] Ξ ih]; intros Δ σ σ' args args' hw hsub typed typed' pairs.
 - cbn in typed, typed' |- *. depelim typed. depelim typed'. apply sq. constructor.
 - rewrite subst_telescope_cons in typed, typed' |- *. cbn [map_decl decl_body decl_type] in typed, typed' |- *.
   depelim typed. depelim typed'.
   cbn [List.rev] in hw. unfold app_context in hw. rewrite <- app_assoc in hw.
   pose proof (hwhead := (All_local_env_app_inv hw).1).
   pose proof (hwΔ := (All_local_env_tip hwhead).1).
   pose proof (hb := unlift_TermTyp (All_local_env_tip hwhead).2).
   pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
   pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
   pose proof (bodies := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hb).
   pose proof (types := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hT).
   cbn [subst0 subst] in types.
   destruct (conv_typing wfΣ _  _ _ _ bodies) as [leftBody rightBody].
   destruct (conv_typing wfΣ _  _ _ _ types) as [_ rightType].
   assert (extended : conv_subslet2 (Σ := Σ) Γ (subst0 σ b :: σ) (subst0 σ' b :: σ')
     (Δ ,, vdef na sd b T) (Δ ,, vdef na sd b T)).
   { econstructor; [exact hsub|exact leftBody|exact (type_Conv _ _ _ _ _ _ rightBody rightType types)|exact bodies]. }
   rewrite telescope_cons_subst in typed, typed'.
   destruct (ih (Δ ,, vdef na sd b T) _ _ _ _ hw extended typed typed' pairs) as [tail].
   apply sq. cbn [map_decl decl_body decl_type decl_name decl_sort].
   apply conv_ctx_inst_def. rewrite telescope_cons_subst. exact tail.
 - rewrite subst_telescope_cons in typed, typed' |- *. cbn [map_decl decl_body decl_type] in typed, typed' |- *.
   depelim typed. depelim typed'. depelim pairs.
   cbn [List.rev] in hw. unfold app_context in hw. rewrite <- app_assoc in hw.
   pose proof (hwhead := (All_local_env_app_inv hw).1).
   pose proof (hwΔ := (All_local_env_tip hwhead).1).
   pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
   pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
   pose proof (types := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hT).
   cbn [subst0 subst] in types.
   destruct (conv_typing wfΣ _  _ _ _ types) as [leftType rightType].
   destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison u t0 t1
     (PCUICConversionChain.chain_cons (sd; types) (PCUICConversionChain.chain_nil _ _ _))) as [converted].
   pose proof (retyped := type_Conv _ _ _ _ _ _ t1 leftType (conv_Sym typing Σ _  _ _ _ types)).
   assert (extended : conv_subslet2 (Σ := Σ) Γ (i :: σ) (i0 :: σ') (Δ ,, vass na sd T) (Δ ,, vass na sd T))
     by (econstructor; [exact hsub|exact t0|exact t1|exact converted]).
   rewrite telescope_cons_subst in typed, typed'.
   destruct (ih (Δ ,, vass na sd T) _ _ _ _ hw extended typed typed' pairs) as [tail].
   apply sq. cbn [map_decl decl_body decl_type decl_name decl_sort].
   apply conv_ctx_inst_ass; [exact (converted, (t0, retyped))|]. rewrite telescope_cons_subst. exact tail.
Qed.

(** ** The default head

    Both sides are stuck. When the left side's type is a record with eta, the
    checker compares the projections, which this lemma turns into the
    specification's [conv_η_record] through the telescope walk; otherwise it
    compares the two neutrals. *)
Lemma trans_prod_inv {Γ s} t na A B : Σ ⨾ Γ ⊢ t : tSort s -> trans t = Ast.tProd na A B ->
 ∑ sa sb C D, (strip_up t = tProd na sa sb C D) × (trans C = A) × (trans D = B).
Proof.
 induction t in s |- *; intros ht; cbn; try discriminate.
 - exact (IHt _ (fst (PCUICConversionBoundary.inversion_tUp ht))).
 - intros [= -> <- <-]. do 4 eexists. exact (eq_refl, (eq_refl, eq_refl)).
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
 - exfalso. exact (PCUICErasureNormalDeterminism.upA_not_type wfΣ hNorm hInj ht).
Qed.

(** The product case of the default head is proved later, once the eta
    expansion lemmas are available; here it is a hypothesis. *)
Definition product_default_hook Γ' t' u' : Prop :=
 forall Γ t u X Y s na sa C na' sa' sb' D' B,
   Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
   Ast.isLambda t' || Ast.isLambda u' = false ->
   Σ ⨾ Γ ⊢ t : X -> Σ ⨾ Γ ⊢ u : Y ->
   wf_local Σ (Γ ,, vass na sa C) -> PCUICConversionChain.Chain Σ Γ C D' ->
   Σ ⨾ Γ ⊢ t : tProd na' sa' sb' D' B -> Σ ⨾ Γ ⊢ tProd na' sa' sb' D' B : tSort s ->
   under (Untyped.conv (Ast.Env.vass na (trans C) :: trans_local Γ)
     (Ast.mkApps (TemplateSyntaxSharing.shared_lift 1 0 (trans t)) [Ast.tRel 0]) (Ast.mkApps (TemplateSyntaxSharing.shared_lift 1 0 (trans u)) [Ast.tRel 0])) (Some true) ->
   forall comparable : comparable_types (Σ := Σ) Γ X Y, comparable_join (Σ := Σ) Γ t u X Y comparable.

(** The inferred type of an elaboration is raised into the assigned type.
    Raised from a product, the assigned type is chain related to a product
    whose domain is chain related to the inferred one. *)
Lemma raise_prod_split {Γ na sa sb C D sP A} :
 Σ ⨾ Γ ⊢ tProd na sa sb C D : tSort sP -> PCUICArityRaise.Raise Σ Γ (tProd na sa sb C D) A ->
 ∑ na' sa' sb' D' B, PCUICConversionChain.Chain Σ Γ A (tProd na' sa' sb' D' B) × PCUICConversionChain.Chain Σ Γ C D'.
Proof.
 intros h r. remember (tProd na sa sb C D) as Q eqn:eQ.
 destruct r as [P Q c|P Q a b c c' w l|P Q nb sE sY E Y nb' sE' sB E' B' c cd c' r]; subst P.
 - exists na, sa, sb, C, D. exact (PCUICConversionChain.chain_sym c, PCUICConversionChain.chain_nil _ _ _).
 - exfalso. pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj h
     ltac:(apply C.dn_whnf_prod) ltac:(apply C.dn_whnf_sort) c).
   inversion la; cbn in *; discriminate.
 - pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj h
     ltac:(apply C.dn_whnf_prod) ltac:(apply C.dn_whnf_prod) c).
   depelim la; [|cbn in *; discriminate|cbn in *; discriminate].
   match goal with hd : PCUICConversionChain.Chain Σ Γ C E |- _ =>
     exists nb', sE', sB, E', B';
     exact (PCUICConversionChain.chain_sym c', PCUICConversionChain.chain_trans hd (PCUICConversionChain.chain_sym cd)) end.
Qed.

(** Raised from an inductive type, the assigned type is chain related to it. *)
Lemma raise_from_ind {Γ i ui l s A} :
 Σ ⨾ Γ ⊢ tInd i ui l : tSort s -> PCUICArityRaise.Raise Σ Γ (tInd i ui l) A ->
 PCUICConversionChain.Chain Σ Γ (tInd i ui l) A.
Proof.
 intros h r. remember (tInd i ui l) as Q eqn:eQ.
 destruct r as [P Q c|P Q a b c c' w l'|P Q nb sE sY E Y nb' sE' sB E' B' c cd c' r]; subst P.
 - exact c.
 - exfalso.
   destruct (PCUICChainCollapse.chain_core_collapse wfΣ hNorm hInj h
     ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) eq_refl eq_refl eq_refl c) as [k|nodes].
   2: { destruct nodes as (? & ? & ? & ? & ? & ? & ? & ? & _ & eY & _). discriminate eY. }
   destruct (type_ctor_inj_ind_left hInj Γ  i ui l (tSort a) s s s
     ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) h
     (conv_typing wfΣ _  _ _ _ k).2 k) as [(? & ? & ? & ? & [absurd _])|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & [absurd|(? & ? & absurd)])].
   all: discriminate absurd.
 - exfalso. exact (PCUICChainCollapse.chain_ind_prod_absurd wfΣ hNorm hInj h c).
Qed.

Lemma template_product_cases (A' : Ast.term) :
 (∑ na A0 B, A' = Ast.tProd na A0 B) + (forall na A0 B, A' <> Ast.tProd na A0 B).
Proof. destruct A'; try (right; discriminate). left. eexists _, _, _. reflexivity. Qed.

Lemma match_not_product {R : Type} (A' : Ast.term) (P : aname -> Ast.term -> Ast.term -> R) (Q : R) :
 (forall na A0 B, A' <> Ast.tProd na A0 B) ->
 (match A' with Ast.tProd na A0 B => P na A0 B | _ => Q end) = Q.
Proof. intro h. destruct A'; try reflexivity. exfalso. eapply h. reflexivity. Qed.

(** The core below both lifts is the core below the sort lifts, for a source
    with a plain spine and for a type: neither has an arity lift at its root. *)
Lemma surface_core_strip_up t : spine_plain t -> source_surface_core t = strip_up t.
Proof.
 unfold spine_plain. induction t; cbn; intro pl; try reflexivity; [exact (IHt pl)|contradiction].
Qed.

Lemma surface_core_strip_up_sorted {Γ s} t : Σ ⨾ Γ ⊢ t : tSort s -> source_surface_core t = strip_up t.
Proof.
 induction t in s |- *; cbn; intro ht; try reflexivity.
 - exact (IHt _ (fst (PCUICConversionBoundary.inversion_tUp ht))).
 - exfalso. exact (PCUICErasureNormalDeterminism.upA_not_type wfΣ hNorm hInj ht).
Qed.

(** A type and the type it lifts, read through its lifts, are chain related. *)
Lemma chain_strip_up Γ A s0 : Σ ⨾ Γ ⊢ A : tSort s0 ->
 ∑ s, Σ ⨾ Γ ⊢ strip_up A : tSort s × PCUICConversionChain.Chain Σ Γ A (strip_up A).
Proof.
 induction A in s0 |- *; intros h; cbn [strip_up];
   try (exists s0; exact (h, PCUICConversionChain.chain_nil _ _ _)).
 destruct (PCUICConversionBoundary.inversion_tUp h) as [hA [w l]].
 destruct (IHA _ hA) as [s1 [h1 ch]].
 exists s1. exact (h1, PCUICConversionChain.chain_lower hA w l ch).
Qed.

Lemma default_head_sound Γ' t' u' r (productSound : product_default_hook Γ' t' u')
 (lambda : Ast.isLambda t' || Ast.isLambda u' = false) :
 under (Untyped.head_default declarations Γ' t' u') r -> comparison_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intros execution same Γ t u eΓ et eu X Y left right comparable. subst r.
 specialize (productSound Γ t u X Y). subst Γ' t' u'.
 assert (viaNeutral : under (Untyped.neutral (trans_local Γ) (trans t) (trans u)) (Some true) ->
   comparable_join (Σ := Σ) Γ t u X Y comparable).
 { intro ex. apply under_neutral_true in ex. cbn [sound_request] in ex.
   exact (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison ex eq_refl Γ t u eq_refl eq_refl eq_refl
     X Y left right comparable). }
 assert (ofJoin : TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u ->
   comparable_join (Σ := Σ) Γ t u X Y comparable)
   by (intro j; exact (convertible_of_joins wfΣ hInj hHeads hNorm hComparison j X Y left right comparable)).
 unfold Untyped.head_default in execution.
 apply under_bind_inv in execution as [[_ absurd]|[A [inferred rest]]]; [discriminate absurd|].
 apply under_infer in inferred. cbn [sound_request] in inferred. destruct inferred as [_ inferred].
 destruct (inferred Γ t X eq_refl eq_refl left A eq_refl) as [[t0 [X0 [et0 [typed0 [eX0 raised]]]]]].
 apply under_bind_inv in rest as [[_ absurd]|[A' [reduced continued']]]; [discriminate absurd|].
 apply under_whnf in reduced. cbn [sound_request] in reduced. destruct reduced as [_ reduced].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed0) as [s sortedX0].
 pose proof (sortTyped := type_Sort Σ Γ s (typing_wf_local left) (typing_wf_sort wfΣ sortedX0)).
 destruct (reduced Γ X0 (tSort s) (Sort.super s) eq_refl (eq_sym eX0) sortedX0 sortTyped
   ltac:(destruct s; reflexivity) A' eq_refl) as [[A0 [eA0 convX0]]].
 subst A'.
 destruct (template_product_cases (trans A0)) as [(na & A0' & B' & eProd)|notProd].
 { (* a product: both sides are eta expanded *)
   rewrite eProd in continued'. cbv beta iota in continued'.
   destruct (conv_typing wfΣ _  _ _ _ convX0) as [_ sortedA0].
   destruct (trans_prod_inv _ _ _ _ sortedA0 eProd) as (sa & sb & C & D & eS & <- & _).
   destruct (chain_strip_up _ _ _ sortedA0) as [sP [sortedP chP]]. rewrite eS in sortedP, chP.
   pose proof (chXP := PCUICConversionChain.chain_cons (s; convX0) chP).
   pose proof (raisedP := PCUICArityRaise.raise_chain_left Σ (PCUICConversionChain.chain_sym chXP) raised).
   destruct (raise_prod_split sortedP raisedP) as (na' & sa' & sb' & D' & B & chX & chCD).
   pose proof (atP := PCUICChainCollapse.chain_retype wfΣ chX left).
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atP) as [sQ sortedQ].
   pose proof (hw := typing_wf_local (PCUICTelescopeWf.inversion_Prod_codom sortedP)).
   exact (productSound sQ na sa C na' sa' sb' D' B eq_refl eq_refl eq_refl lambda left right
     hw chCD atP sortedQ continued' comparable). }
 rewrite (match_not_product (trans A0) _ _ notProd) in continued'.
 unfold Untyped.record_projections_of in continued'.
 destruct (AstUtils.decompose_app (trans A0)) as [head rawargs] eqn:dec.
 destruct head; try exact (viaNeutral continued').
 match goal with inst : Instance.t |- _ => rename inst into ui end.
 destruct (template_inductive declarations ind) as [[rmd rid]|] eqn:found; [|exact (viaNeutral continued')].
 destruct (template_eta_record rid) eqn:record; [|exact (viaNeutral continued')].
 rename continued' into continued.
 (* the left side's type is the inductive [ind] *)
 destruct (conv_typing wfΣ _  _ _ _ convX0) as [_ sortedA0].
 destruct (template_trans_inductive_inv wfΣ hInj hNorm sortedA0 dec) as [args [ecore eargs]].
 rewrite (surface_core_strip_up_sorted _ sortedA0) in ecore.
 destruct (chain_strip_up _ _ _ sortedA0) as [sI [sortedI chI]]. rewrite ecore in sortedI, chI.
 pose proof (chX0 := PCUICConversionChain.chain_cons (s; convX0) chI).
 pose proof (raisedI := PCUICArityRaise.raise_chain_left Σ (PCUICConversionChain.chain_sym chX0) raised).
 pose proof (chIX := raise_from_ind sortedI raisedI).
 pose proof (ht := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym chIX) left).
 assert (closed : is_closed_context Γ) by exact (wf_local_closed_context (typing_wf_local left)).
 assert (hu : typing Σ Γ u (tInd ind ui args)).
 { pose proof (comp := comparable).
   destruct comp as [[ch|(s0 & s0' & -> & ->)]|arity].
   3: { exfalso. destruct arity as (na1 & sA1 & sB1 & D1 & C1 & na1' & sA1' & sB1' & D1' & C1' & l1 & l1' & arity).
        destruct arity as [[[[eX _] _] _] _]. destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) left) as [sX sortedX].
        exact (ind_chain_arity_absurd wfΣ hInj hNorm sortedI sortedX eX chIX). }
   - pose proof (uX := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) right).
     exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym chIX) uX).
   - exfalso.
     pose proof (ch := chIX).
     destruct (PCUICChainCollapse.chain_core_collapse wfΣ hNorm hInj sortedI
       ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) eq_refl eq_refl eq_refl ch) as [c|nodes].
     2: { destruct nodes as (? & ? & ? & ? & ? & ? & ? & ? & _ & eY & _). discriminate eY. }
     destruct (type_ctor_inj_ind_left hInj Γ  ind ui args (tSort s0) sI sI sI
       ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) sortedI
       (conv_typing wfΣ _  _ _ _ c).2 c) as [(? & ? & ? & ? & [absurd _])|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & [absurd|(? & ? & absurd)])].
     all: discriminate absurd. }
 (* the declaration behind the Template data *)
 destruct (inversion_tInd sortedI) as [mdecl [idecl [_ [declared _]]]].
 pose proof (lookup := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
 assert (heta : eta_record idecl = true).
 { destruct (eta_record idecl) eqn:heta; [reflexivity|].
   pose proof (template_view_nonrecord _ _ (source_environment _ _ _ translated) _ _ _ declared heta) as no.
   rewrite found in no. cbn in no. congruence. }
 destruct (eta_record_inv heta) as [cd [ctors _]].
 assert (hd : declared_constructor Σ (ind, 0) mdecl idecl cd).
 { split; [exact declared|cbn; rewrite ctors; reflexivity]. }
 destruct (template_view_constructor _ _ (source_environment _ _ _ translated) ind 0 mdecl idecl cd hd)
   as [rmd' [rid' [[block one] found']]].
 rewrite found' in found. injection found as e1 e2. subst rmd' rid'.
 (* the projections, compared pairwise *)
 rewrite <- (template_record_projections_trans ind mdecl idecl rmd rid ui args t _ _ _ _ block one),
   <- (template_record_projections_trans ind mdecl idecl rmd rid ui args u _ _ _ _ block one) in continued.
 apply under_all_conv_true in continued. apply Forall2_map_inv in continued.
 assert (pairs : All2 (untyped_convertible (Σ := Σ) Γ)
   (PCUICCumulativitySpec.record_projections ind mdecl idecl ui args t)
   (PCUICCumulativitySpec.record_projections ind mdecl idecl ui args u)).
 { eapply Forall2_All2; [|exact (fun _ _ shape => shape)]. eapply Forall2_impl; [exact continued|].
   intros p q h. cbn [sound_request] in h. exact (h eq_refl Γ p q eq_refl eq_refl eq_refl). }
 destruct (record_eta_walk (sq wfΣ) hd heta (sq ht)) as [walkT].
 destruct (record_eta_walk (sq wfΣ) hd heta (sq hu)) as [walkU].
 destruct (record_eta_telescope_wf (sq wfΣ) hd (sq ht)) as [local].
 destruct (untyped_telescope_walk Γ (List.rev (cstr_telescope ind mdecl cd ui)) [] [] [] _ _ local
   (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact walkT)
   ltac:(rewrite subst_telescope_empty; exact walkU) (All2_app _ _ _ _ _ _ _ (all2_untyped_refl Γ args) pairs)) as [walk].
 rewrite subst_telescope_empty in walk.
 destruct (record_eta_conversion_walk (sq wfΣ) hd heta (sq ht) (sq hu) (sq walk)) as [done].
 exact (ofJoin (conversion_join wfΣ (conversion_retype wfΣ done left))).
Qed.
End Record.
