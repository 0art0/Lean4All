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
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement.

(** * Soundness of a weak head answer under an oracle: the atom cases

    docs/nat-whnf-rule.md, section 9.3. A source of a Template node is read
    below its lifts ([reaches_lifts]); the head contractions of a variable,
    a constant, a let and a literal are weak head steps of PCUIC, and the
    oracle answers the reduct. *)
Section Atoms.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

(** A source at which the oracle's answers are sound. *)
Definition typed_relevant Γ t : Type :=
 ∑ A s, (Σ ⨾ Γ ⊢ t : A) × (Σ ⨾ Γ ⊢ A : tSort s) × (Sort.is_sprop s = false).

Lemma typed_relevant_step Γ t u : typed_relevant Γ t -> PCUICDeepNormal.whred1 Σ Γ t u -> typed_relevant Γ u.
Proof.
 intros (A & s & typed & sorted & relevant) step. exists A, s. repeat split; [|exact sorted|exact relevant].
 exact (fst (PCUICComputationalNormalCertification.ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads step typed)).
Qed.

Lemma typed_relevant_up Γ s s' x X : Σ ⨾ Γ ⊢ tUp s s' x : X -> typed_relevant Γ x.
Proof.
 intro typed. destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner _].
 exists (tSort s), (Sort.super s). repeat split; [exact inner| |destruct s; reflexivity].
 exact (type_Sort Σ Γ s (typing_wf_local inner) (typing_wf_sort wfΣ inner)).
Qed.

Lemma typed_relevant_upA Γ T s' f X : Σ ⨾ Γ ⊢ tUpA T s' f : X -> typed_relevant Γ f.
Proof.
 intro typed.
 destruct (ComputationalSoundness.inversion_tUpA_parts typed)
   as (na0 & sA0 & sB0 & A0 & B0 & s & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
 pose proof (relevant := PCUICTyping.typing_tUpA_relevant typed). subst T.
 exists (tProd na0 sA0 sB0 A0 B0), sT. repeat split; [exact hg|exact hP|].
 destruct (PCUICAlphaAdmissible.inversion_tProd hP) as [hj hB].
 pose proof (pP := type_Prod Σ Γ na0 A0 B0 sA0 sB0 hj hB).
 pose proof (rel := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj (PCUICConversionChain.chain_nil _ _ _) pP hP).
 rewrite PCUICErasureNormalDeterminism.relevance_sort_of_product in rel.
 cbn in relevant. apply andb_prop in relevant. destruct relevant as [relevant _].
 destruct sT; try reflexivity. destruct sB0; cbn in relevant, rel; discriminate.
Qed.

(** The oracle's answer at a typed relevant source. *)
Lemma oracle_reaches Γ t r w : typed_relevant Γ t ->
 oracle_run (Σ := Σ) (TemplatePartial.call_whnf (trans_local Γ) (trans t)) r -> r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros (A & s & typed & sorted & relevant) execution e.
 destruct (oracle_run_whnf_inv _ _ _ execution) as [sound _].
 exact (whnf_sound_reaches wfΣ _ _ _ _ _ _ sound typed sorted relevant e).
Qed.

Lemma oracle_reaches_step Γ t u r w : typed_relevant Γ t -> PCUICDeepNormal.whred1 Σ Γ t u ->
 oracle_run (Σ := Σ) (TemplatePartial.call_whnf (trans_local Γ) (trans u)) r -> r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros relevant step execution e.
 pose proof (reached := oracle_reaches Γ u r w (typed_relevant_step _ _ _ relevant step) execution e).
 destruct relevant as (A & s & typed & _).
 exact (reaches_step wfΣ hInj hHeads hNorm _ _ _ _ _ typed step reached).
Qed.

(** A property of the sources of a Template node is proved below the lifts. *)
Definition unlifted (t : term) : Prop := match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.

Lemma reaches_lifts Γ (shape : Ast.term) w :
 (forall t, unlifted t -> typed_relevant Γ t -> trans t = shape -> reaches (Σ := Σ) Γ t w) ->
 forall t, typed_relevant Γ t -> trans t = shape -> reaches (Σ := Σ) Γ t w.
Proof.
 intros base t.
 induction t; intros relevant e; try (apply base; [exact I|exact relevant|exact e]).
 - destruct relevant as (? & ? & typed & _).
   exact (reaches_up wfΣ _ _ _ _ _ _ typed (IHt (typed_relevant_up _ _ _ _ _ typed) e)).
 - destruct relevant as (? & ? & typed & _).
   exact (reaches_upA wfΣ _ _ _ _ _ _ typed (IHt2 (typed_relevant_upA _ _ _ _ _ typed) e)).
Qed.

Ltac trans_shape e :=
 cbn in e; try discriminate e;
 try (match type of e with context [trans ?f] => destruct (trans f) end; discriminate e);
 try (match type of e with context [map trans ?args] => destruct args end; discriminate e);
 try (match goal with prim : prim_val |- _ => destruct prim as [? []]; discriminate e end).

Lemma step_rel Γ k r w t : typed_relevant Γ t -> trans t = Ast.tRel k ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tRel k)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros relevant e execution ->. revert t relevant e. apply reaches_lifts.
 intros t unl relevant e. destruct t; try contradiction unl; trans_shape e. injection e as ->.
 cbn [TemplatePartial.whnf_step] in execution. unfold trans_local in execution.
 rewrite nth_error_map in execution. destruct (nth_error Γ k) as [d|] eqn:selected; cbn in execution.
 - destruct (decl_body d) as [body|] eqn:defined; cbn in execution.
   + rewrite TemplateSyntaxSharing.shared_lift_exact, <- trans_lift in execution.
     refine (oracle_reaches_step Γ (tRel k) (lift0 (S k) body) _ w relevant _ execution eq_refl).
     apply PCUICDeepNormal.dn_rel. rewrite selected. cbn. now rewrite defined.
   + apply oracle_run_ret_inv in execution. injection execution as <-. exact (reaches_refl Γ (tRel k)).
 - apply oracle_run_ret_inv in execution. discriminate execution.
Qed.

Lemma step_const Γ kn inst r w t : typed_relevant Γ t -> trans t = Ast.tConst kn inst ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tConst kn inst)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros relevant e execution ->. revert t relevant e. apply reaches_lifts.
 intros t unl relevant e. destruct t; try contradiction unl; trans_shape e. injection e as -> ->.
 destruct relevant as (A & s & typed & sorted & nonprop).
 destruct (PCUICAlphaAdmissible.inversion_tConst typed) as (cb & _ & declared & _).
 cbn [TemplatePartial.whnf_step] in execution.
 rewrite (template_declared_constant wfΣ translated kn cb declared) in execution. cbn in execution.
 destruct (cst_body cb) as [body|] eqn:defined; cbn in execution.
 - rewrite <- trans_subst_instance in execution.
   refine (oracle_reaches_step Γ (tConst kn inst) (body@[inst]) _ w _ _ execution eq_refl).
   + exists A, s. repeat split; assumption.
   + exact (PCUICDeepNormal.dn_delta _ _ _ _ _ _ declared defined).
 - apply oracle_run_ret_inv in execution. injection execution as <-. exact (reaches_refl Γ (tConst kn inst)).
Qed.

Lemma step_let Γ na b B body r w t : typed_relevant Γ t -> trans t = Ast.tLetIn na b B body ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tLetIn na b B body)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros relevant e execution ->. revert t relevant e. apply reaches_lifts.
 intros t unl relevant e. destruct t; try contradiction unl; trans_shape e. injection e as -> <- <- <-.
 cbn [TemplatePartial.whnf_step] in execution.
 change (TemplateSyntaxSharing.shared_subst0 [trans t1] (trans t3)) with (Ast.subst [trans t1] 0 (trans t3)) in execution.
 change [trans t1] with (map trans [t1]) in execution. rewrite <- trans_subst in execution.
 refine (oracle_reaches_step Γ _ _ _ w relevant _ execution eq_refl).
 apply PCUICDeepNormal.dn_zeta.
Qed.

Lemma trans_nat_literal_view ind value : trans (nat_literal_view ind value) = Ast.native_nat_constructor ind value.
Proof. unfold nat_literal_view, Ast.native_nat_constructor. destruct (NatLit.pred_view value); reflexivity. Qed.

Lemma step_nat Γ ind value r w t : typed_relevant Γ t -> trans t = Ast.tNat ind value ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tNat ind value)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros relevant e execution ->. revert t relevant e. apply reaches_lifts.
 intros t unl relevant e. destruct t; try contradiction unl; trans_shape e. injection e as -> ->.
 cbn [TemplatePartial.whnf_step] in execution. rewrite <- trans_nat_literal_view in execution.
 refine (oracle_reaches_step Γ _ _ _ w relevant _ execution eq_refl).
 apply PCUICDeepNormal.dn_nat_literal.
Qed.

(** A string literal steps to its expansion. *)
Lemma step_str Γ n p x r w t : typed_relevant Γ t -> trans t = Ast.tStr n p x ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tStr n p x)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros relevant e execution ->. revert t relevant e. apply reaches_lifts.
 intros t unl relevant e. destruct t; try contradiction unl; trans_shape e. injection e as -> -> <-.
 cbn [TemplatePartial.whnf_step] in execution.
 refine (oracle_reaches_step Γ _ _ _ w relevant _ execution eq_refl).
 apply PCUICDeepNormal.dn_str_literal.
Qed.

(** An answer that is the request is reached from every source. *)
Lemma step_same Γ t' r w t : trans t = t' -> oracle_run (Σ := Σ) (o_ret (Some t')) r -> r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros e execution ->. apply oracle_run_ret_inv in execution. injection execution as <-. subst t'. exact (reaches_refl Γ t).
Qed.

End Atoms.
