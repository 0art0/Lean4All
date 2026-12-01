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
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts TemplateBetaSpine.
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

(** * Soundness of a weak head answer under an oracle: applications

    docs/nat-whnf-rule.md, section 9.3. The head atom of a Template spine is
    replaced by the oracle's answer through the application nodes and the
    lifts of its source ([spine_head]); a lambda at the head of the answer
    contracts with the first argument ([beta_spine]). *)
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism.
From MetaRocq.UntypedSafeChecker Require UntypedConversionStepSoundness.

Ltac trans_shape e :=
 cbn in e; try discriminate e;
 try (match type of e with context [trans ?f] => destruct (trans f) end; discriminate e);
 try (match type of e with context [map trans ?args] => destruct args end; discriminate e);
 try (match goal with prim : prim_val |- _ => destruct prim as [? []]; discriminate e end).

Section App.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

(** A source at which the oracle's answers are sound. *)
(** ** Template spines *)

Lemma atom_mkApps H L : Ast.isApp H = false -> L <> [] -> Ast.mkApps H L = Ast.tApp H L.
Proof. intros atom nonempty. destruct L; [contradiction|]. destruct H; try reflexivity. discriminate atom. Qed.

Lemma trans_not_empty_app t h : trans t <> Ast.tApp h [].
Proof.
 induction t; cbn; try discriminate; try assumption.
 all: try (destruct args; cbn; discriminate).
 all: try (destruct prim as [? []]; cbn; discriminate).
 match goal with |- context [match trans ?f with _ => _ end] => destruct (trans f) end; cbn; try discriminate.
 intro e. injection e as _ e. destruct args; discriminate e.
Qed.

Lemma mkApps_last_inv g x f l : (forall h, g <> Ast.tApp h []) -> Ast.isApp f = false ->
 Ast.mkApps g [x] = Ast.mkApps f l -> exists l', l = l' ++ [x] /\ g = Ast.mkApps f l'.
Proof.
 intros wf atom. destruct l as [|y l _] using rev_ind.
 - cbn. intro e. subst f. destruct g; discriminate atom.
 - rewrite <- AstUtils.mkApps_app. destruct l as [|z l0].
   + change (Ast.mkApps f []) with f. rewrite (atom_mkApps f [y] atom ltac:(discriminate)).
     destruct g; cbn; intro e; try (injection e as <- <-; exists []; split; reflexivity).
     injection e as -> e. destruct args as [|? [|? ?]]; try discriminate e. exfalso. exact (wf _ eq_refl).
   + rewrite (atom_mkApps f (z :: l0) atom ltac:(discriminate)). cbn [Ast.mkApps].
     destruct g; cbn; intro e; try (injection e as _ _ e; destruct l0; discriminate e).
     injection e as -> e. apply (app_inj_tail args (z :: l0)) in e. destruct e as [-> ->].
     exists (z :: l0). split; [reflexivity|symmetry; apply atom_mkApps; [exact atom|discriminate]].
Qed.

(** ** Composition and application congruence *)

Lemma reaches_trans Γ t w1 w : typed_relevant (Σ := Σ) Γ t -> reaches (Σ := Σ) Γ t w1 ->
 (forall t0, typed_relevant (Σ := Σ) Γ t0 -> trans t0 = w1 -> reaches (Σ := Σ) Γ t0 w) -> reaches (Σ := Σ) Γ t w.
Proof.
 intros (A & s & typed & sorted & relevant) first next B typedB.
 destruct (first A typed) as [[t0 [e conversion]]].
 destruct (conv_typing wfΣ _ _ _ _ conversion) as [_ right].
 refine (reaches_conv wfΣ _ _ _ _ _ conversion (next t0 _ e) B typedB).
 exists A, s. repeat split; assumption.
Qed.

Lemma reaches_app Γ na sA sB A B f a w : reaches (Σ := Σ) Γ f w ->
 reaches (Σ := Σ) Γ (tApp na sA sB A B f a) (Ast.mkApps w [trans a]).
Proof.
 intros reached T typed.
 destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]].
 destruct (reached _ hf) as [[f0 [e conversion]]]. constructor.
 exists (tApp na sA sB A B f0 a). split; [cbn [trans]; rewrite e; reflexivity|].
 exact (ComputationalSoundness.app_head_comparison_sound wfΣ typed conversion).
Qed.

Lemma typed_relevant_app_fun Γ na sA sB A B f a : typed_relevant (Σ := Σ) Γ (tApp na sA sB A B f a) ->
 typed_relevant (Σ := Σ) Γ f.
Proof.
 intros (T & s & typed & sorted & relevant).
 destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]].
 assert (rel : is_relevant typing Σ Γ T).
 { exists s. split; [exact sorted|constructor]. destruct s; try reflexivity; discriminate relevant. }
 destruct (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj typed rel) as [sP [hP [rP]]].
 exists (tProd na sA sB A B), sP. repeat split; [exact hf|exact hP|].
 destruct sP; try reflexivity; discriminate rP.
Qed.

(** ** The head of a spine replaced by its answer *)

Definition head_answer Γ (f f' : Ast.term) : Prop :=
 (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = f -> reaches (Σ := Σ) Γ t f') /\
 match f with Ast.tInd _ _ | Ast.tConstruct _ _ _ => f' = f | _ => True end.

Lemma spine_head Γ f f' : Ast.isApp f = false -> head_answer Γ f f' ->
 forall t l, typed_relevant (Σ := Σ) Γ t -> trans t = Ast.mkApps f l -> reaches (Σ := Σ) Γ t (Ast.mkApps f' l).
Proof.
 intros atom [answer stable].
 induction t; intros spine relevant e;
 lazymatch type of relevant with
 | typed_relevant _ (tUp _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   eapply reaches_up; try eassumption;
   apply IHt; [eapply typed_relevant_up; eassumption|exact e]
 | typed_relevant _ (tUpA _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   eapply reaches_upA; try eassumption;
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- reaches _ ?g _ =>
     apply IH; [eapply typed_relevant_upA; eassumption|exact e] end
 | typed_relevant _ (tApp _ _ _ _ _ _ _) =>
   cbn [trans] in e;
   destruct (mkApps_last_inv _ _ _ _ (trans_not_empty_app _) atom e) as [l' [-> e']];
   rewrite <- AstUtils.mkApps_app;
   eapply reaches_app; try eassumption;
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- reaches _ ?g _ =>
     apply IH; [eapply typed_relevant_app_fun; eassumption|exact e'] end
 | _ =>
   destruct spine as [|x0 spine]; [exact (answer _ relevant e)|];
   rewrite (atom_mkApps f (x0 :: spine) atom ltac:(discriminate)) in e; trans_shape e
 end.
 all: destruct args as [|a0 args]; [discriminate e|]; cbn in e; injection e as ef e1 e2; subst f x0 spine; cbn in stable; subst f'.
 all: intros T typed; constructor; eexists; split; [|apply conv_Refl; exact typed]; reflexivity.
Qed.

Lemma trans_app_atom t : forall f l, trans t = Ast.tApp f l -> Ast.isApp f = false.
Proof.
 induction t; intros f0 l0 e; cbn in e; try discriminate e; eauto.
 - match type of e with context [match trans ?g with _ => _ end] => destruct (trans g) eqn:E end;
     injection e as <- _; try reflexivity.
   match goal with IH : forall f l, _ = Ast.tApp f l -> _ |- _ => eapply IH; reflexivity end.
 - destruct args; cbn in e; [discriminate e|]. injection e as <- _. reflexivity.
 - destruct args; cbn in e; [discriminate e|]. injection e as <- _. reflexivity.
 - destruct prim as [? []]; discriminate e.
Qed.

Lemma trans_decompose t h prefix : AstUtils.decompose_app (trans t) = (h, prefix) ->
 Ast.isApp h = false /\ trans t = Ast.mkApps h prefix.
Proof.
 destruct (trans t) eqn:E; cbn; intros [= <- <-]; try (split; reflexivity).
 pose proof (atom := trans_app_atom t _ _ E). split; [exact atom|].
 symmetry. apply atom_mkApps; [exact atom|]. intros ->. exact (trans_not_empty_app t _ E).
Qed.

(** The head atom of a spine has a source, unless it is the atom of a fully
    applied inductive type or constructor. *)
Lemma spine_source Γ f : Ast.isApp f = false ->
 forall t l, typed_relevant (Σ := Σ) Γ t -> trans t = Ast.mkApps f l ->
 match f with Ast.tInd _ _ | Ast.tConstruct _ _ _ => True | _ => False end \/
 ∥ ∑ h0, typed_relevant (Σ := Σ) Γ h0 × (trans h0 = f) ∥.
Proof.
 intro atom.
 induction t; intros spine relevant e;
 lazymatch type of relevant with
 | typed_relevant _ (tUp _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   eapply IHt; [eapply typed_relevant_up; eassumption|exact e]
 | typed_relevant _ (tUpA _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- _ =>
     eapply IH; [eapply typed_relevant_upA; eassumption|exact e] end
 | typed_relevant _ (tApp _ _ _ _ _ _ _) =>
   cbn [trans] in e;
   destruct (mkApps_last_inv _ _ _ _ (trans_not_empty_app _) atom e) as [l' [-> e']];
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- _ =>
     eapply IH; [eapply typed_relevant_app_fun; eassumption|exact e'] end
 | _ =>
   destruct spine as [|x0 spine]; [right; constructor; eexists; split; [exact relevant|exact e]|];
   rewrite (atom_mkApps f (x0 :: spine) atom ltac:(discriminate)) in e; trans_shape e
 end.
 all: destruct args as [|a0 args]; [discriminate e|]; cbn in e; injection e as ef e1 e2; subst f; left; exact I.
Qed.

(** ** Beta at the head of a spine *)

Lemma beta_head Γ n A' body : forall f0 na sA sB A B a, trans f0 = Ast.tLambda n A' body ->
 reaches (Σ := Σ) Γ (tApp na sA sB A B f0 a) (Ast.subst [trans a] 0 body).
Proof.
 induction f0; intros na0 sA0 sB0 A0 B0 a e T typed;
 lazymatch goal with
 | typed : _ ⨾ _ ⊢ tApp _ _ _ _ _ (tLambda _ _ _ _ _ _) _ : _ |- _ =>
   cbn in e; injection e as -> <- <-; constructor; eexists; split;
   [|exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hNorm hInj typed)];
   unfold subst1; rewrite trans_subst; reflexivity
 | typed : _ ⨾ _ ⊢ tApp _ _ _ _ _ (tUpA _ _ _) _ : _ |- _ => idtac
 | _ =>
   exfalso; destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]];
   pose proof (none := UntypedConversionStepSoundness.not_lambda_trans wfΣ hInj hNorm _ _ _ hf I);
   rewrite e in none; discriminate none
 end.
 cbn [trans] in e.
 destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]].
 destruct (ComputationalSoundness.inversion_tUpA_parts hf)
   as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
 subst f0_1.
 pose proof (conversion := ComputationalSoundness.upA_beta_step_comparison_sound wfΣ hNorm hInj hc typed).
 refine (reaches_conv wfΣ _ _ _ _ _ conversion _ T typed).
 destruct (conv_typing wfΣ _ _ _ _ conversion) as [_ right].
 pose proof (inner := IHf0_2 na1 sA1 sB1 A1 B1 a e).
 unfold up_at in *. destruct (B1 {0 := a}).
 all: first [eapply reaches_up; eassumption | eapply reaches_upA; eassumption].
Qed.

Lemma beta_spine Γ n A' body a : forall t rest, typed_relevant (Σ := Σ) Γ t ->
 trans t = Ast.mkApps (Ast.tLambda n A' body) (a :: rest) ->
 reaches (Σ := Σ) Γ t (Ast.mkApps (Ast.subst [a] 0 body) rest).
Proof.
 induction t; intros rest relevant e;
 lazymatch type of relevant with
 | typed_relevant _ (tUp _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   eapply reaches_up; try eassumption;
   apply IHt; [eapply typed_relevant_up; eassumption|exact e]
 | typed_relevant _ (tUpA _ _ _) =>
   pose proof (typed := relevant.π2.π2.1);
   eapply reaches_upA; try eassumption;
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- reaches _ ?g _ =>
     apply IH; [eapply typed_relevant_upA; eassumption|exact e] end
 | typed_relevant _ (tApp _ _ _ _ _ _ _) => idtac
 | _ => exfalso; rewrite (atom_mkApps (Ast.tLambda n A' body) (a :: rest) eq_refl ltac:(discriminate)) in e; trans_shape e
 end.
 cbn [trans] in e.
 destruct (mkApps_last_inv _ _ _ _ (trans_not_empty_app _) (eq_refl : Ast.isApp (Ast.tLambda n A' body) = false) e) as [l' [el e']].
 destruct l' as [|a1 l'].
 - cbn in el. injection el as -> ->. cbn [Ast.mkApps] in e' |- *. exact (beta_head Γ _ _ _ _ _ _ _ _ _ _ e').
 - cbn in el. injection el as <- ->. rewrite <- AstUtils.mkApps_app.
   eapply reaches_app; try eassumption.
   match goal with IH : forall l, typed_relevant _ ?g -> _ |- reaches _ ?g _ =>
     apply IH; [eapply typed_relevant_app_fun; eassumption|exact e'] end.
Qed.

(** The multi-argument beta step of the application step is reached from
    single beta by further beta steps. *)
Lemma reaches_beta_spine Γ args : forall a older body t,
 List.map (Ast.subst [] 0) older = older -> typed_relevant (Σ := Σ) Γ t ->
 trans t = Ast.mkApps (Ast.subst (a :: older) 0 body) args ->
 reaches (Σ := Σ) Γ t (TemplateBetaSpine.beta_spine a older body args).
Proof.
 induction args as [|c args IH]; intros a older body t normal relevant e.
 - cbn [TemplateBetaSpine.beta_spine]. rewrite TemplateSyntaxSharing.shared_subst_exact.
   cbn [Ast.mkApps] in e. rewrite <- e. apply reaches_refl.
 - assert (lambda_or_other : (exists na B u, body = Ast.tLambda na B u) \/ (forall na B u, body <> Ast.tLambda na B u)).
   { destruct body as [ | | | | | | na B u | | | | | | | | | | | | | | | ];
     first [left; now do 3 eexists|right; intros; discriminate]. }
   destruct lambda_or_other as [[na [B [u ->]]]|other].
   + change (TemplateBetaSpine.beta_spine a older (Ast.tLambda na B u) (c :: args)) with
       (TemplateBetaSpine.beta_spine c (Ast.subst [] 0 a :: older) u args).
     cbn [Ast.subst] in e.
     refine (reaches_trans Γ t _ _ relevant (beta_spine Γ _ _ _ _ t args relevant e) _).
     intros t0 relevant0 e0. apply IH; [|exact relevant0|].
     { cbn [List.map]. rewrite TemplateBetaSpine.beta_norm_idem, normal. reflexivity. }
     rewrite e0, (TemplateBetaSpine.beta_subst_subst [c] (a :: older) 0 1 u eq_refl).
     cbn [app List.map]. rewrite normal. reflexivity.
   + rewrite (TemplateBetaSpine.beta_spine_cons_other a older body c args other).
     destruct (Ast.subst (a :: older) 0 body) as [ | | | | | | na B u | | | | | | | | | | | | | | | ];
       try (rewrite <- e; apply reaches_refl).
     refine (reaches_trans Γ t _ _ relevant (beta_spine Γ _ _ _ _ t args relevant e) _).
     intros t0 relevant0 e0. exact (IH c [] u t0 eq_refl relevant0 e0).
Qed.

(** ** The application step *)

(** The step at a head [h] and a spine answers a term the source reaches.
    The unfolding of a fixpoint and the two quotient rules are premises of
    [application_step] and of [step_app]: they are not proved here. *)
Definition application_head_sound (h : Ast.term) : Prop :=
 forall Γ args r w t, typed_relevant (Σ := Σ) Γ t -> trans t = Ast.mkApps h args ->
 oracle_run (Σ := Σ) (TemplatePartial.p_application_step declarations universes (trans_local Γ) h args) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.

Definition fix_heads_sound : Prop := forall ds idx, application_head_sound (Ast.tFix ds idx).

Definition quot_heads_sound : Prop :=
 forall kn inst, template_quot_registered universes kn = true -> application_head_sound (Ast.tConst kn inst).

Lemma application_step h : Ast.isApp h = false -> fix_heads_sound -> quot_heads_sound -> application_head_sound h.
Proof.
 intros atom fixes quots Γ args r w t relevant e execution ->.
 destruct h; try discriminate atom.
 all: try (exact (fixes _ _ Γ args _ w t relevant e execution eq_refl)).
 all: lazymatch type of execution with
   | context [Ast.tConst ?kn ?inst] =>
     destruct (template_quot_registered universes kn) eqn:reg;
     [exact (quots _ _ reg Γ args _ w t relevant e execution eq_refl)|]
   | _ => idtac end.
 all: cbn [TemplatePartial.p_application_step] in execution.
 all: try rewrite reg in execution.
 all: try (destruct args as [|a rest]).
 all: try (unfold TemplatePartial.lift_option in execution; apply oracle_run_ret_inv in execution;
   injection execution as <-; intros T typed; constructor; exists t; split; [exact e|apply conv_Refl; exact typed]).
 refine (reaches_trans Γ t _ w relevant (beta_spine Γ _ _ _ _ t rest relevant e) _).
 clear relevant e. intros t0 relevant e.
 refine (reaches_trans Γ t0 _ w relevant (reaches_beta_spine Γ rest a [] _ t0 eq_refl relevant e) _).
 clear relevant e. intros t1 relevant e. rewrite <- e in execution.
 eapply oracle_reaches; try eassumption. reflexivity.
Qed.

Lemma step_app Γ f args r w t : fix_heads_sound -> quot_heads_sound ->
 typed_relevant (Σ := Σ) Γ t -> trans t = Ast.tApp f args ->
 oracle_run (Σ := Σ) (TemplatePartial.whnf_step declarations universes (trans_local Γ) (Ast.tApp f args)) r ->
 r = Some w -> reaches (Σ := Σ) Γ t w.
Proof.
 intros fixes quots relevant e execution ->.
 pose proof (atom := trans_app_atom t _ _ e).
 assert (nonempty : args <> []) by (intros ->; exact (trans_not_empty_app t _ e)).
 rewrite <- (atom_mkApps f args atom nonempty) in e.
 cbn [TemplatePartial.whnf_step] in execution.
 destruct (oracle_run_action_inv _ _ _ _ _ execution) as [[_ none]|[f' [head tail]]]; [discriminate none|].
 destruct (oracle_run_whnf_inv _ _ _ head) as [sound stable].
 assert (answer : head_answer Γ f f').
 { split.
   - intros t0 (A & s & typed & sorted & rel) e0. subst f.
     exact (whnf_sound_reaches wfΣ _ _ _ _ _ _ sound typed sorted rel eq_refl).
   - destruct f; try exact I; exact (stable _ eq_refl). }
 refine (reaches_trans Γ t _ w relevant (spine_head Γ f f' atom answer t args relevant e) _).
 intros t0 rel0 e0.
 destruct (spine_source Γ f atom t args relevant e) as [isatom|[(h0 & relh & eh)]].
 - destruct f; try contradiction; cbn in stable; pose proof (same := stable _ eq_refl); subst f'; cbn [AstUtils.decompose_app app] in tail.
   all: exact (application_step _ atom fixes quots Γ _ _ w t0 rel0 e0 tail eq_refl).
 - destruct relh as (A & s & typed & sorted & rel). subst f.
   destruct (sound Γ h0 A s eq_refl eq_refl typed sorted rel f' eq_refl) as [[t1 [e1 _]]]. subst f'.
   destruct (AstUtils.decompose_app (trans t1)) as [h prefix] eqn:dec.
   destruct (trans_decompose _ _ _ dec) as [atomh eqh].
   rewrite eqh, AstUtils.mkApps_app in e0.
   exact (application_step h atomh fixes quots Γ _ _ w t0 rel0 e0 tail eq_refl).
Qed.

(** ** Projection congruence, for the projection step *)

Lemma reaches_proj Γ p u pars s c w : reaches (Σ := Σ) Γ c w ->
 reaches (Σ := Σ) Γ (tProj p u pars s c) (Ast.tProj p w).
Proof.
 intros reached T typed.
 destruct (PCUICAnnotatedProjection.annotated_projection_inversion typed)
   as [md [id [cd [pd [hd [cu [hct _]]]]]]].
 destruct (reached _ hct) as [[c0 [e conversion]]]. constructor.
 exists (tProj p u pars s c0). split; [cbn [trans]; rewrite e; reflexivity|].
 apply (ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ typed).
 intros A hA. exact (conv_at wfΣ _ _ _ _ _ conversion hA).
Qed.

End App.
