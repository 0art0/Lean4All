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

(** * Soundness of a weak head answer under an oracle: statement and frame

    docs/nat-whnf-rule.md, section 9. An oracle answers the nested requests
    of the reference weak head step. Its weak head answers are sound
    ([whnf_sound]) and leave the atoms of fully applied nodes alone
    ([whnf_stable]); it accepts no comparison. The statement
    [whnf_step_oracle_sound_statement] says that one execution of
    [TemplatePartial.whnf_step] against such an oracle returns a sound and
    stable answer.

    This file states it and proves the frame every case uses: an answer is
    read through [reaches], conversion to a typed PCUIC term whose
    translation is the answer, at every type of the source; [reaches] is
    closed under conversion of the source and under the two lifts. *)
Section Oracle.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).

(** The head of a fully applied inductive or constructor node has no typed
    preimage: the oracle answers it by itself. *)
Definition whnf_stable (t' : Ast.term) (r : option Ast.term) : Prop :=
 match t' with
 | Ast.tInd _ _ | Ast.tConstruct _ _ _ => forall w, r = Some w -> w = t'
 | _ => True
 end.

Definition oracle_answer (q : template_request) : template_response q -> Prop :=
 match q return template_response q -> Prop with
 | request_whnf Γ t => fun r => whnf_sound (Σ := Σ) Γ t r /\ whnf_stable t r
 | request_compare _ _ _ _ _ => fun r => r <> Some true
 | _ => fun _ => True
 end.

(** An execution of a request tree whose nested answers are the oracle's. *)
Definition oracle_run {X} (tree : orec template_request template_response X) (x : X) : Prop :=
 TemplateConversionVerdicts.TemplateConversionLocalModel.template_exec_with (fun _ _ => True) oracle_answer tree x.

Definition whnf_step_oracle_sound_statement : Prop :=
 forall Γ t r, oracle_run (TemplatePartial.whnf_step declarations universes Γ t) r ->
  whnf_sound (Σ := Σ) Γ t r /\ whnf_stable t r.

(** ** Inversion of executions *)

Lemma oracle_run_inv X (tree : orec template_request template_response X) y :
 oracle_run tree y ->
 match tree with
 | o_ret x => x = y
 | o_grd G k => exists h, oracle_run (k h) y
 | o_rec q k => exists x, oracle_answer q x /\ oracle_run (k x) y
 end.
Proof. intro execution. destruct execution; eauto. Qed.

Lemma oracle_run_bind_inv X Y (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) y :
 oracle_run (orec_bind tree k) y -> exists x, oracle_run tree x /\ oracle_run (k x) y.
Proof.
 induction tree as [x | G next ih | q next ih]; cbn; intro execution.
 - exists x. split; [constructor|exact execution].
 - destruct (oracle_run_inv _ _ _ execution) as [h rest].
   destruct (ih h rest) as [x [first last]]. exists x. split; [|exact last].
   econstructor. exact first.
 - destruct (oracle_run_inv _ _ _ execution) as [v [holds rest]].
   destruct (ih v rest) as [x [first last]]. exists x. split; [|exact last].
   econstructor; [exact I|exact holds|exact first].
Qed.

Lemma oracle_run_action_inv X Y (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) y :
 oracle_run (TemplatePartial.action_bind tree k) y ->
 (oracle_run tree None /\ y = None) \/
 exists x, oracle_run tree (Some x) /\ oracle_run (k x) y.
Proof.
 intro execution.
 destruct (oracle_run_bind_inv _ _ tree _ y execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|]. symmetry. exact (oracle_run_inv _ _ _ last).
Qed.

Lemma oracle_run_whnf_inv Γ t y :
 oracle_run (TemplatePartial.call_whnf Γ t) y -> whnf_sound (Σ := Σ) Γ t y /\ whnf_stable t y.
Proof.
 intro execution.
 destruct (oracle_run_inv _ _ _ execution) as [v [holds rest]].
 pose proof (same := oracle_run_inv _ _ _ rest). cbn in same. subst y. exact holds.
Qed.

Lemma oracle_run_ret_inv X (x y : X) : oracle_run (o_ret x) y -> x = y.
Proof. exact (oracle_run_inv _ _ _). Qed.

(** ** Answers as reachable translations *)

(** [w] is the translation of a term convertible to [t], at every type of
    [t]. *)
Definition reaches Γ (t : term) (w : Ast.term) : Prop :=
 forall A, Σ ⨾ Γ ⊢ t : A -> ∥ ∑ t0, (trans t0 = w) × Σ ⨾ Γ ⊢ t ≡ t0 : A ∥.

Lemma reaches_refl Γ t : reaches Γ t (trans t).
Proof. intros A typed. constructor. exists t. split; [reflexivity|exact (conv_Refl _ _ _ _ _ typed)]. Qed.

(** A conversion at one type of its left side holds at every type of it. *)
Lemma conv_at Γ t u A B : Σ ⨾ Γ ⊢ t ≡ u : A -> Σ ⨾ Γ ⊢ t : B -> Σ ⨾ Γ ⊢ t ≡ u : B.
Proof.
 intros conversion typed.
 destruct (conv_typing wfΣ _ _ _ _ conversion) as [left _].
 exact (PCUICTowerNormal.chain_conv wfΣ (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left typed) conversion).
Qed.

Lemma reaches_conv Γ t u A w : Σ ⨾ Γ ⊢ t ≡ u : A -> reaches Γ u w -> reaches Γ t w.
Proof.
 intros conversion reached B typed.
 destruct (conv_typing wfΣ _ _ _ _ conversion) as [left right].
 destruct (reached A right) as [[t0 [e tail]]]. constructor. exists t0. split; [exact e|].
 refine (conv_at _ _ _ _ _ _ typed).
 exact (conv_Trans _ _ _ _ _ _ _ (wf_local_closed_context (typing_wf_local left)) conversion tail).
Qed.

(** A weak head step of PCUIC is a conversion. *)
Lemma reaches_step Γ t u A w : Σ ⨾ Γ ⊢ t : A -> PCUICDeepNormal.whred1 Σ Γ t u -> reaches Γ u w -> reaches Γ t w.
Proof.
 intros typed step.
 exact (reaches_conv _ _ _ _ _ (snd (PCUICComputationalNormalCertification.ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads step typed))).
Qed.

(** A sound answer at a typed term of a relevant type is reached. *)
Lemma whnf_sound_reaches Γ t A s r w : whnf_sound (Σ := Σ) (trans_local Γ) (trans t) r ->
 Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ A : tSort s -> Sort.is_sprop s = false -> r = Some w -> reaches Γ t w.
Proof.
 intros sound typed sorted relevant -> B typedB.
 destruct (sound Γ t A s eq_refl eq_refl typed sorted relevant w eq_refl) as [[t0 [e conversion]]].
 constructor. exists t0. split; [exact e|exact (conv_at _ _ _ _ _ conversion typedB)].
Qed.

(** Lifts are erased by the translation and are congruences. *)
Lemma reaches_up Γ s s' x w X : Σ ⨾ Γ ⊢ tUp s s' x : X -> reaches Γ x w -> reaches Γ (tUp s s' x) w.
Proof.
 intros typed reached.
 destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [wf' leq]].
 destruct (reached _ inner) as [[x0 [e conversion]]].
 assert (wfs : wf_sort Σ s) by exact (typing_wf_sort wfΣ inner).
 refine (reaches_conv _ _ (tUp s s' x0) _ _ _ _).
 - apply conv_Up; try assumption; reflexivity.
 - rewrite <- e. exact (reaches_refl Γ (tUp s s' x0)).
Qed.

Lemma reaches_upA Γ T s' f w X : Σ ⨾ Γ ⊢ tUpA T s' f : X -> reaches Γ f w -> reaches Γ (tUpA T s' f) w.
Proof.
 intros typed reached.
 destruct (ComputationalSoundness.inversion_tUpA_parts typed)
   as (na0 & sA0 & sB0 & A0 & B0 & s & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
 destruct (reached _ hg) as [[f0 [e conversion]]].
 destruct (conv_typing wfΣ _ _ _ _ conversion) as [_ right].
 pose proof (relevant := PCUICTyping.typing_tUpA_relevant typed).
 subst T.
 assert (up : Σ ⨾ Γ ⊢ tUpA (tProd na0 sA0 sB0 A0 B0) s' f : arity_up (tProd na0 sA0 sB0 A0 B0) s')
   by (eapply type_UpA; eassumption).
 assert (up0 : Σ ⨾ Γ ⊢ tUpA (tProd na0 sA0 sB0 A0 B0) s' f0 : arity_up (tProd na0 sA0 sB0 A0 B0) s')
   by (eapply type_UpA; eassumption).
 refine (reaches_conv _ _ (tUpA (tProd na0 sA0 sB0 A0 B0) s' f0) _ _ _ _).
 - eapply conv_UpA; [exact up|exact up0|apply conv_Refl; exact hP|reflexivity|exact conversion].
 - rewrite <- e. exact (reaches_refl Γ (tUpA _ s' f0)).
Qed.

(** The goal of every case: the answer is reached from each typed source of
    a relevant type. *)
Lemma whnf_sound_of_reaches Γ' t' r :
 (forall Γ t A s w, Γ' = trans_local Γ -> t' = trans t -> Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ A : tSort s ->
   Sort.is_sprop s = false -> r = Some w -> reaches Γ t w) -> whnf_sound (Σ := Σ) Γ' t' r.
Proof. intros reached Γ t A s eΓ et typed sorted relevant w e. exact (reached Γ t A s w eΓ et typed sorted relevant e A typed). Qed.

End Oracle.
