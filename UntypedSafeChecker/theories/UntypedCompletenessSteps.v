(* Distributed under the terms of the MIT license. *)
(** The value step of the one-context checker is complete (TO_REVIEW.md,
    5.3): on two operands with deep normalisation certificates, [conv_step]
    answers, and answers [true] when the operands are convertible. The
    shortcut, the proof check and weak head reduction are handled here; the
    comparison of the weak head normal forms is [untyped_head_obligations].
    The [true] answers are correct by soundness, so only the existence of an
    answer and the completeness direction are proved by induction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardCondition
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
  TemplateConversionHeadRanks PartialFixpoint PartialFixpointGraph PCUICCertifiedComparisonOrder.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedLocalSoundness UntypedCompleteness.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Section Steps.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation body := (Untyped.step declarations universes).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

(** ** Graphs of the checker's combinators *)

Lemma graph_bind {X Y} (tree : orec untyped_request untyped_response (option X))
 (k : X -> Untyped.action Y) x y :
 exec tree (Some x) -> exec (k x) y -> exec (Untyped.bind tree k) y.
Proof.
 revert y. induction tree as [[x0|]|P next ih|q next ih]; intros y first rest; cbn [Untyped.bind].
 - depelim first. exact rest.
 - depelim first.
 - depelim first. econstructor. eapply ih; eassumption.
 - depelim first. econstructor; [eassumption|]. eapply ih; eassumption.
Qed.

Lemma graph_infer Γ t X :
 graph body (untyped_local (request_infer Γ t)) (Some X) ->
 exec (Untyped.infer Γ t) (Some X).
Proof. intro g. econstructor; [exact g|constructor]. Qed.

Lemma graph_sort Γ A s :
 graph body (untyped_local (request_sort Γ A)) (Some s) ->
 exec (Untyped.sort_of Γ A) (Some s).
Proof. intro g. econstructor; [exact g|constructor]. Qed.

Lemma graph_whnf Γ t t' :
 graph body (untyped_local (request_whnf Γ t)) (Some t') ->
 exec (Untyped.whnf Γ t) (Some t').
Proof. intro g. econstructor; [exact g|constructor]. Qed.

(** ** Facts *)

(** Two sorts of one type are both propositional or neither. *)
Lemma sort_sprop_agree Γ A s s' :
 typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') -> Sort.is_sprop s = Sort.is_sprop s'.
Proof.
 intros left right.
 pose proof (sorts := ComputationalSoundness.typing_types_comparison wfΣ left right
   (type_Sort _ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left))).
 pose proof (same := property1_sort hInj Γ Conv s s' _ _ _ (C.dn_whnf_sort _ _ _) (C.dn_whnf_sort _ _ _)
   (type_Sort _ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left))
   (type_Sort _ _ _ (typing_wf_local right) (typing_wf_sort wfΣ right)) sorts).
 destruct s, s'; cbn in same |- *; try reflexivity; contradiction.
Qed.

(** An answer that is complete is correct, by soundness. *)
Lemma progress_of_answer Γ t u A s answer
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
 exec (Untyped.conv_step declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) ->
 (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> answer = true) ->
 @value_progress cf gc Σ declarations Γ t u A.
Proof.
 intros execution complete.
 pose proof (derivation := orec_returns_graph body (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ execution).
 exists answer. split; [exact derivation|]. split; [|exact complete].
 intros ->. apply (untyped_checker_sound wfΣ hInj hNorm hComparison translated Γ t u
   (untyped_graph_value declarations universes _ _ derivation) A A left right).
 left. exists s. exact (cumul_Refl _ _ _ _ _ _ sorted).
Qed.

(** ** The weak head normal forms *)

Record untyped_head_obligations := {
 obligation_head : forall Γ t u A A2 s s' n n' A' A'' nA nA' bound
   (certT : C.certified_derivation Σ (C.nj_normal_whnf Γ t n A' nA s))
   (certU : C.certified_derivation Σ (C.nj_normal_whnf Γ u n' A'' nA' s')),
   csize certT < bound ->
   (forall child, task_left child < bound -> @task_progress cf gc Σ declarations child) ->
   typing Σ Γ t A -> typing Σ Γ u A2 -> typing Σ Γ A (tSort s) -> typing Σ Γ A2 (tSort s') ->
   cumulSpec0 typing Σ Γ Conv A A2 (tSort s) -> Sort.is_sprop s = false ->
   exists answer,
     exec (Untyped.head_step declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) /\
     (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> answer = true) }.

(** ** The value step *)

Theorem values_complete (ho : untyped_head_obligations) Γ t u A A' s s' n n' nA nA'
 (certL : C.deep_normal Σ Γ t n A nA s) (certR : C.deep_normal Σ Γ u n' A' nA' s')
 (earlier : forall child, task_lt child (utask_values Γ t u A A' s s' n n' nA nA' certL certR) ->
   @task_progress cf gc Σ declarations child)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A') (sorted : typing Σ Γ A (tSort s))
 (sorted' : typing Σ Γ A' (tSort s')) (types : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) :
 @value_progress cf gc Σ declarations Γ t u A.
Proof.
 destruct (cumul_typing wfΣ _ _ _ _ _ types) as [_ sortedA'].
 pose proof (rightA := type_Cumul _ _ _ _ _ _ right sorted (cumul_Sym _ _ _ _ _ _ _ types)).
 assert (leftIH : forall child, task_left child < csize certL ->
   @task_progress cf gc Σ declarations child).
 { intros child lower. apply earlier. left. exact lower. }
 clear earlier.
 destruct (template_partial_shortcut (trans t) (trans u)) eqn:shortcut.
 { apply (progress_of_answer Γ t u A s true left rightA sorted); [|reflexivity].
   unfold Untyped.conv_step. rewrite shortcut. constructor. }
 destruct (infer_total wfΣ hInj hNorm hComparison translated Γ t A left) as [X [typedX inferG]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedX) as [sX sortedX].
 destruct (sort_total wfΣ hInj hNorm hComparison translated Γ X sX sortedX) as [sX' [sortedX' sortG]].
 assert (proofG : exec (Untyped.is_proof (trans_local Γ) (trans t))
   (Some (Sort.is_sprop sX'))).
 { eapply graph_bind; [exact (graph_infer _ _ _ inferG)|].
   eapply graph_bind; [exact (graph_sort _ _ _ sortG)|]. constructor. }
 destruct (Sort.is_sprop sX') eqn:proof.
 { apply (progress_of_answer Γ t u A s true left rightA sorted); [|reflexivity].
   unfold Untyped.conv_step. rewrite shortcut.
   eapply graph_bind; [exact proofG|]. constructor. }
 assert (sprop : Sort.is_sprop s = false).
 { pose proof (typesX := ComputationalSoundness.typing_types_comparison wfΣ left typedX sorted).
   destruct (cumul_typing wfΣ _ _ _ _ _ typesX) as [_ sortedXs].
   rewrite (sort_sprop_agree Γ X s sX' sortedXs sortedX'). exact proof. }
 assert (sprop' : Sort.is_sprop s' = false).
 { rewrite <- (sort_sprop_agree Γ A' s s' sortedA' sorted'). exact sprop. }
 depelim certL; [|discriminate sprop].
 depelim certR; [|discriminate sprop'].
 depelim certL2. depelim certR2.
 pose (ht := {| head_task_end := t'; head_task_red := certL2_1; head_task_stop := certL2_2 |}).
 pose (hu := {| head_task_end := t'0; head_task_red := certR2_1; head_task_stop := certR2_2 |}).
 pose proof (whnfT := whnf_total wfΣ hInj hNorm hComparison translated Γ t ht A left).
 pose proof (whnfU := whnf_total wfΣ hInj hNorm hComparison translated Γ u hu A' right).
 cbn [head_task_end ht hu] in whnfT, whnfU.
 pose proof (redT := conversion_retype wfΣ c left).
 pose proof (redU := conversion_retype wfΣ c0 rightA).
 pose proof (redU' := conversion_retype wfΣ c0 right).
 destruct (cumul_typing wfΣ _ _ _ _ _ redT) as [_ left'].
 destruct (cumul_typing wfΣ _ _ _ _ _ redU') as [_ right'].
 pose proof (closed := wf_local_closed_context (typing_wf_local left)).
 assert (heads : ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> ∥ cumulSpec0 typing Σ Γ Conv t' t'0 A ∥).
 { intros [conv]. constructor.
   exact (cumul_Trans _ _ _ _ _ _ _ _ closed (cumul_Sym _ _ _ _ _ _ _ redT)
     (cumul_Trans _ _ _ _ _ _ _ _ closed conv redU)). }
 destruct (template_partial_shortcut (trans t') (trans t'0)) eqn:shortcut'.
 { apply (progress_of_answer Γ t u A s true left rightA sorted); [|reflexivity].
   unfold Untyped.conv_step. rewrite shortcut.
   eapply graph_bind; [exact proofG|]. cbn [Untyped.pure].
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfT)|].
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfU)|]. rewrite shortcut'. constructor. }
 match type of leftIH with context [csize ?parent] =>
   assert (smaller : csize certL3 < csize parent) end.
 { change (csize certL3 < S (csize certL1 + S (csize certL2_1 + csize certL2_2) + csize certL3)). lia. }
 destruct (ho.(obligation_head) Γ t' t'0 A A' s s' _ _ _ _ _ _ _ certL3 certR3 smaller leftIH left' right' sorted sorted' types sprop)
   as [answer [headG complete]].
 apply (progress_of_answer Γ t u A s answer left rightA sorted).
 - unfold Untyped.conv_step. rewrite shortcut.
   eapply graph_bind; [exact proofG|]. cbn [Untyped.pure].
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfT)|].
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfU)|]. rewrite shortcut'. exact headG.
 - intro conv. exact (complete (heads conv)).
Qed.
End Steps.
