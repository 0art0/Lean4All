From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** The value step of the one-context checker is complete (TO_REVIEW.md,
    5.3): on two operands with deep normalisation certificates, [conv_step]
    answers, and answers [true] when the operands are convertible. The
    shortcut, the proof check and weak head reduction are handled here; the
    comparison of the weak head normal forms is [untyped_head_obligations].
    The [true] answers are correct by soundness, so only the existence of an
    answer and the completeness direction are proved by induction. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCumulativitySpec PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionHeadRanks.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedLocalSoundness UntypedConversionStepSoundness UntypedCaseAssembly UntypedCompleteness.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalReductionComplete PCUICNormalComplete.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts TemplateConversionSplitTypes.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
Import PCUICAnnotatedTypingUnique.
Set Default Goal Selector "!".
Module C := TypingCertificates.


Section ReferenceExecution.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
#[global] Instance reference_execution_correct :
 @untyped_execution_correct cf gc pc pst Σ declarations backend (reference_execution declarations universes).
Proof.
 constructor.
 - exact (untyped_graph_ind declarations universes sound_request
    (untyped_step_sound (untyped_obligations wfΣ hInj hHeads hNorm hComparison translated
      (untyped_local_sound translated)
      (untyped_case_sound wfΣ hInj hHeads hNorm hComparison translated)))).
 - intros Γ t u A A' answer left right related execution complete.
   exact (orec_returns_graph (Untyped.step declarations universes)
     (untyped_conv (trans_local Γ) (trans t) (trans u)) _ _ execution).
Defined.
End ReferenceExecution.

Section Steps.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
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
Proof. exact (PCUICNormalComplete.sort_is_prop_unique wfΣ hNorm hInj). Qed.

(** An answer that is complete is correct, by soundness. *)
Lemma progress_of_answer Γ t u A A' answer
 (left : typing Σ Γ t A) (right : typing Σ Γ u A') (comparable : lazy_delta_base_types Σ Γ A A') :
 exec (Untyped.conv_step declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) ->
 (@untyped_related cf gc pc pst Σ Γ t u -> answer = true) ->
 @value_progress cf gc pc pst Σ declarations backend engine Γ t u A.
Proof.
 intros execution complete.
 pose proof (derivation := execution_enter Γ t u A A' answer left right comparable execution complete).
 exists answer. split; [exact derivation|]. split; [|exact complete].
 intros ->. exact (execution_sound _ _ derivation eq_refl Γ t u eq_refl eq_refl eq_refl).
Qed.

(** ** Lifted heads *)

Local Abbreviation not_up := PCUICErasureNormalDeterminism.not_up.
Local Abbreviation lift_core := PCUICChainCollapse.lift_core.
Local Abbreviation is_prod := PCUICChainCollapse.is_prod.
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

Lemma not_up_dec x : not_up x + ~ not_up x.
Proof. destruct x; cbn; first [left; exact I|right; intro f; exact f]. Qed.

(** The root is no type lift.  An arity lift passes: it is a value at a
    product, compared through its erasure like the function it lifts. *)
Definition unlifted (t : term) : Prop := match t with tUp _ _ _ => False | _ => True end.

Lemma unlifted_dec x : unlifted x + ~ unlifted x.
Proof. destruct x; cbn; first [left; exact I|right; intro f; exact f]. Qed.

Lemma not_up_unlifted x : not_up x -> unlifted x.
Proof. destruct x; cbn; intro h; first [exact I|contradiction]. Qed.

Lemma lift_core_unlifted x : unlifted x -> lift_core x = x.
Proof. destruct x; cbn; intro h; first [reflexivity|contradiction]. Qed.

Lemma sorted_not_upA Γ t k : typing Σ Γ t (tSort k) -> match t with tUpA _ _ _ => False | _ => True end.
Proof. intro h. destruct t; try exact I. exact (PCUICErasureNormalDeterminism.upA_not_type wfΣ hNorm hInj h). Qed.

Lemma lift_core_not_up x : not_up x -> lift_core x = x.
Proof. destruct x; cbn; intro h; first [reflexivity|contradiction]. Qed.

Lemma trans_lift_core x : trans (lift_core x) = trans x.
Proof. destruct x; reflexivity. Qed.

Lemma mkApps_not_up f l : not_up f -> not_up (mkApps f l).
Proof. revert f; induction l as [|a l IH]; intros f h; [exact h|apply IH; exact I]. Qed.

Lemma whne_not_up j (cert : C.certified_derivation Σ j) :
 forall Γ s s' X, j = C.nj_whne Γ (tUp s s' X) -> False.
Proof.
 induction cert; intros Γ0 s0 s0' X0 shape; try discriminate shape;
 injection shape; intros eapp _; match type of eapp with mkApps ?f ?l = _ =>
   exact (eq_rect _ not_up (mkApps_not_up f l I) _ eapp) end.
Qed.

(** A weak head normal form under one lift is a sort, an inductive or a
    neutral, itself in weak head normal form and not lifted. *)
Lemma lift_core_whnf Γ T : C.whnf Σ Γ T -> match T with tUpA _ _ _ => False | _ => True end ->
 C.whnf Σ Γ (lift_core T) * not_up (lift_core T).
Proof.
 intros w root. destruct T; cbn [lift_core]; try solve [split; [exact w|exact I]]; try contradiction.
 unfold C.whnf in w. depelim w;
 try match goal with h : tUp _ _ _ = mkApps ?f ?l |- _ =>
   exfalso; exact (eq_rect _ not_up (mkApps_not_up f l I) _ (eq_sym h)) end;
 try match goal with h : C.certified_derivation _ (C.nj_whne _ (tUp _ _ _)) |- _ =>
   exfalso; exact (whne_not_up _ h _ _ _ _ eq_refl) end.
 all: match goal with
 | h : C.certified_derivation _ (C.nj_whne _ ?X) |- _ =>
   split; [apply C.dn_whnf_ne; exact h|];
   destruct X; cbn; try exact I;
   first [exact (whne_not_up _ h _ _ _ _ eq_refl)
         |eapply PCUICNormalComplete.certified_whne_not_upA; eassumption]
 | |- _ => split; [first [apply C.dn_whnf_ind|apply C.dn_whnf_sort]|exact I]
 end.
Qed.

(** A lifted term is a type. *)
Lemma up_sorted Γ t A : typing Σ Γ t A -> ~ unlifted t -> ∑ k, typing Σ Γ t (tSort k).
Proof.
 intros h nu. destruct t; try (exfalso; exact (nu I)).
 destruct (inversion_tUp h) as [inner [w l]]. eexists; exact (type_Up _ _ _ _ _ inner w l).
Qed.

(** When one operand of a comparable pair is a type, so is the other. *)
Lemma comparable_types_sorted Γ t u A A' :
 typing Σ Γ t A -> typing Σ Γ u A' -> lazy_delta_base_types Σ Γ A A' ->
 (∑ k, typing Σ Γ t (tSort k)) + (∑ k, typing Σ Γ u (tSort k)) ->
 ∑ k k', typing Σ Γ t (tSort k) × typing Σ Γ u (tSort k').
Proof.
 intros left right comparable [[k tk]|[k uk]].
 - exists k. destruct comparable as [ch|(s0 & s0' & [-> ->])].
   + pose proof (toK := typing_unique wfΣ _ _ _ _ left tk).
     exists k. split; [exact tk|].
     exact (PCUICChainCollapse.chain_retype wfΣ
       (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch) toK) right).
   + exists s0'. split; [exact tk|exact right].
 - destruct comparable as [ch|(s0 & s0' & [-> ->])].
   + pose proof (toK := typing_unique wfΣ _ _ _ _ right uk).
     exists k, k. split; [|exact uk].
     exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans ch toK) left).
   + exists s0, k. split; [exact left|exact uk].
Qed.

(** The sort of a type is itself typed at its successor. *)
Lemma sorted_sort Γ X r : typing Σ Γ X (tSort r) -> typing Σ Γ (tSort r) (tSort (Sort.super r)).
Proof.
 intro h. destruct (annotated_typing_boundary (wfΣ := wfΣ) h) as [ss sortS].
 exact (type_Sort _ _ _ (typing_wf_local h) (typing_sort_wf wfΣ sortS)).
Qed.

(** A weak head normal form of a sort has a certificate whose weak head
    reduct is itself. *)
Lemma fresh_whnf Γ X r : C.whnf Σ Γ X -> typing Σ Γ X (tSort r) ->
 {n & {nA & {A' & C.deep_normal Σ Γ X n (tSort r) nA (Sort.super r) *
   C.certified_derivation Σ (C.nj_normal_whnf Γ X n A' nA (Sort.super r))}}}.
Proof.
 intros w h.
 pose proof (sortR := sorted_sort _ _ _ h).
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ X (tSort r) (Sort.super r) h sortR) as [nA [n cert]].
 pose proof (cert0 := cert).
 unfold C.deep_normal in cert. depelim cert.
 2:{ exfalso. destruct r; discriminate. }
 depelim cert2.
 match goal with red : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
   pose proof (same := PCUICNormalReductionComplete.whnf_whred_identity wfΣ hNorm hInj w red) end.
 subst. exists n, nA, A'. split; [exact cert0|exact cert3].
Qed.

(** ** The weak head normal forms *)

(** Retain the actual node chain as well as its masked-head shape.  The
    chain supplies argument agreement after weakening under an arity binder;
    agreement only on arguments in the original context would be vacuous for
    an uninhabited domain. *)
Definition movable_head_related Γ t u : Type :=
  PCUICChainCollapse.var_nodes (Σ := Σ) Γ t u × ∥ PCUICConversionChain.Chain Σ Γ t u ∥.

Definition head_comparison Γ t u A : Type :=
  (∥ convSpec0 typing Σ Γ t u A ∥ +
    (is_prod t = true × is_prod u = true × ∥ PCUICConversionChain.Chain Σ Γ t u ∥)) +
  movable_head_related Γ t u.

Lemma movable_head_related_cores Γ t u i u0 u1 args args' md id v :
  PCUICChainCollapse.lift_core t = tInd i u0 args ->
  PCUICChainCollapse.lift_core u = tInd i u1 args' ->
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u0 u1 ->
  ind_args_chain Σ Γ md id u0 u1 args args' ->
  ∥ PCUICConversionChain.Chain Σ Γ (PCUICChainCollapse.lift_core t) (PCUICChainCollapse.lift_core u) ∥ ->
  movable_head_related Γ (PCUICChainCollapse.lift_core t) (PCUICChainCollapse.lift_core u).
Proof.
  intros eL eR declared variance instances arguments chain.
  split; [|exact chain].
  exists i, u0, u1, args, args', md, id, v. repeat first [assumption | split].
Qed.

Record untyped_head_obligations := {
 obligation_head : forall Γ t0 t u A A2 s s' n n' A' A'' nA nA'
   (cert0 : C.deep_normal Σ Γ t0 n A nA s)
   (certT : C.certified_derivation Σ (C.nj_normal_whnf Γ t n A' nA s))
   (certU : C.certified_derivation Σ (C.nj_normal_whnf Γ u n' A'' nA' s')),
   convSpec0 typing Σ Γ  t0 t A -> C.whnf Σ Γ t -> C.whnf Σ Γ u -> unlifted t -> unlifted u ->
   (forall child, task_size child < nf_core_size n -> @task_progress cf gc pc pst Σ declarations backend engine child) ->
   typing Σ Γ t A -> typing Σ Γ u A2 -> typing Σ Γ A (tSort s) -> typing Σ Γ A2 (tSort s') ->
   lazy_delta_base_types Σ Γ A A2 -> Sort.is_sprop s = false ->
   exists answer,
     exec (Untyped.head_step declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) /\
     (head_comparison Γ t u A -> answer = true) }.

(** ** The value step *)

(** Binary rejection rules out both ways operands can be related. Literal
    codes cannot live at sorts; at chained types an erased join gives an
    ordinary conversion, which contradicts typed literal injectivity. *)
Lemma native_disjoint_unrelated Γ t u A B
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (comparable : lazy_delta_base_types Σ Γ A B)
 (binary : template_native_disjoint (trans t) (trans u) = true) :
 @untyped_related cf gc pc pst Σ Γ t u -> False.
Proof.
 intros [join|(k & k' & atSort & rest)].
 - destruct comparable as [chain|(k & k' & [-> ->])].
   + destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
       wfΣ hInj hHeads hNorm hComparison join left right chain) as [converted].
     eapply (template_native_disjoint_not_convertible wfΣ hNorm hInj hHeads);
       [exact left|exact (conv_typing wfΣ _ _ _ _ converted).2|exact binary|exact converted].
   + assert (none : template_native_disjoint (trans t) (trans u) = false).
     { eapply (template_native_disjoint_code_false wfΣ hNorm hInj). exact left. }
     congruence.
 - assert (none : template_native_disjoint (trans t) (trans u) = false).
   { eapply (template_native_disjoint_code_false wfΣ hNorm hInj). exact atSort. }
   congruence.
Qed.

Theorem values_complete (ho : untyped_head_obligations) Γ t u A A' s s' n nA
 (certL : C.deep_normal Σ Γ t n A nA s)
 (earlier : forall child, task_lt child (utask_values Γ t u A A' s s' n nA certL) ->
   @task_progress cf gc pc pst Σ declarations backend engine child)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A') (sorted : typing Σ Γ A (tSort s))
 (sorted' : typing Σ Γ A' (tSort s')) (comparable : lazy_delta_base_types Σ Γ A A') :
 @value_progress cf gc pc pst Σ declarations backend engine Γ t u A.
Proof.
 assert (leftIH : forall child, task_size child < nf_core_size n ->
   @task_progress cf gc pc pst Σ declarations backend engine child).
 { intros child lower. apply earlier. exact lower. }
 clear earlier.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ u A' s' right sorted') as [nA' [n' certR]].
 destruct (template_partial_shortcut (trans t) (trans u)) eqn:shortcut.
 { apply (progress_of_answer Γ t u A A' true left right comparable); [|reflexivity].
   unfold Untyped.conv_step. rewrite shortcut. constructor. }
 assert (proofG : exec (Untyped.is_proof declarations (trans_local Γ) (trans t))
   (Some (Sort.is_sprop s))).
 { rewrite (is_proof_typed_view wfΣ hInj hNorm (source_environment _ _ _ translated) Γ t A s left sorted). constructor. }
 destruct (Sort.is_sprop s) eqn:sprop.
 { apply (progress_of_answer Γ t u A A' true left right comparable); [|reflexivity].
   unfold Untyped.conv_step. rewrite shortcut.
   eapply graph_bind; [exact proofG|]. constructor. }
 destruct (template_native_disjoint (trans t) (trans u)) eqn:binary.
 { apply (progress_of_answer Γ t u A A' false left right comparable).
   - unfold Untyped.conv_step. rewrite shortcut.
     eapply graph_bind; [exact proofG|]. rewrite binary. constructor.
   - intro related. exfalso.
     exact (native_disjoint_unrelated Γ t u A A' left right comparable binary related). }
 assert (sprop' : Sort.is_sprop s' = false).
 { destruct comparable as [ch|(s0 & s0' & [-> ->])].
   - destruct (Sort.is_sprop s') eqn:isS'; [|reflexivity].
     destruct s'; try discriminate isS'.
     destruct (PCUICChainCollapse.chain_sprop_conv wfΣ hNorm hInj (PCUICConversionChain.chain_sym ch) sorted')
       as [_ atSProp].
     rewrite <- sprop. exact (sort_sprop_agree Γ A sSProp s atSProp sorted).
   - rewrite (sort_sprop_agree Γ (tSort s0') s' (Sort.super s0') sorted'
       (type_Sort _ _ _ (typing_wf_local sorted') (typing_sort_wf wfΣ sorted'))).
     destruct s0'; reflexivity. }
 pose proof (cert0 := certL).
 depelim certL; [|discriminate sprop].
 depelim certR; [|discriminate sprop'].
 depelim certL2. depelim certR2.
 pose (ht := {| head_task_end := t'; head_task_red := certL2_1; head_task_stop := certL2_2 |}).
 pose (hu := {| head_task_end := t'0; head_task_red := certR2_1; head_task_stop := certR2_2 |}).
 pose proof (whnfT := whnf_total translated Γ t ht A left
   ltac:(exists s; split; [exact sorted|constructor; clear -sprop; destruct s; first [reflexivity|discriminate sprop]])).
 pose proof (whnfU := whnf_total translated Γ u hu A' right
   ltac:(exists s'; split; [exact sorted'|constructor; clear -sprop'; destruct s'; first [reflexivity|discriminate sprop']])).
 cbn [head_task_end ht hu] in whnfT, whnfU.
 pose proof (redT := conversion_retype wfΣ c left).
 pose proof (redU' := conversion_retype wfΣ c0 right).
 destruct (conv_typing wfΣ _  _ _ _ redT) as [_ left'].
 destruct (conv_typing wfΣ _  _ _ _ redU') as [_ right'].
 pose proof (closed := wf_local_closed_context (typing_wf_local left)).
 (* Related operands have related weak head normal forms. *)
 assert (related : @untyped_related cf gc pc pst Σ Γ t u ->
   ∥ convSpec0 typing Σ Γ  t' t'0 A +
   (∑ k k', typing Σ Γ t' (tSort k) × typing Σ Γ t'0 (tSort k') × PCUICConversionChain.Chain Σ Γ t' t'0) ∥).
 { intro rel.
   assert (cases : ∥ convSpec0 typing Σ Γ  t u A +
     (∑ k k', typing Σ Γ t (tSort k) × typing Σ Γ u (tSort k') × PCUICConversionChain.Chain Σ Γ t u) ∥).
   { destruct rel as [join|(k & k' & tk & uk & [ch])].
     2:{ constructor. right. exact (k; k'; (tk, (uk, ch))). }
     destruct comparable as [ch|(s0 & s0' & [-> ->])].
     - destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
         wfΣ hInj hHeads hNorm hComparison join left right ch) as [conv].
       constructor. left. exact conv.
     - destruct (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_join_type_chain
         wfΣ hInj hHeads hNorm hComparison join left right) as [ch].
       constructor. right. exact (s0; s0'; (left, (right, ch))). }
   destruct cases as [[conv|(k & k' & tk & uk & ch)]].
   - constructor. left.
     destruct (conv_typing wfΣ _  _ _ _ conv) as [_ rightA].
     exact (conv_Trans _ _ _  _ _ _ _ closed (conv_Sym _ _ _  _ _ _ redT)
       (conv_Trans _ _ _  _ _ _ _ closed conv (conversion_retype wfΣ c0 rightA))).
   - constructor. right. pose proof (tconv := conversion_retype wfΣ redT tk).
     pose proof (uconv := conversion_retype wfΣ redU' uk).
     destruct (conv_typing wfΣ _  _ _ _ tconv) as [_ tk'].
     destruct (conv_typing wfΣ _  _ _ _ uconv) as [_ uk'].
     exists k, k'. split; [exact tk'|split; [exact uk'|]].
     exact (PCUICConversionChain.chain_trans
       (PCUICConversionChain.chain_sym (PCUICConversionChain.chain_cons (k; tconv) (PCUICConversionChain.chain_nil _ _ _)))
       (PCUICConversionChain.chain_trans ch
         (PCUICConversionChain.chain_cons (k'; uconv) (PCUICConversionChain.chain_nil _ _ _)))). }
 destruct (template_partial_shortcut (trans t') (trans t'0)) eqn:shortcut'.
 { apply (progress_of_answer Γ t u A A' true left right comparable); [|reflexivity].
   unfold Untyped.conv_step. rewrite shortcut.
   eapply graph_bind; [exact proofG|]. rewrite binary. cbn [Untyped.pure].
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfT)|].
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfU)|]. rewrite shortcut'. constructor. }
 (* A lifted head is a type, and so is the other: both are compared
    through their cores, afresh at their sorts. *)
 assert (lifted_case : (~ unlifted t') + (~ unlifted t'0) -> @value_progress cf gc pc pst Σ declarations backend engine Γ t u A).
 { intro lifted.
   destruct (comparable_types_sorted Γ t' t'0 A A' left' right' comparable
     ltac:(destruct lifted as [up|up]; [left; exact (up_sorted _ _ _ left' up)|right; exact (up_sorted _ _ _ right' up)]))
     as (k & k' & tk & uk).
   destruct (lift_core_whnf Γ t' certL2_2 (sorted_not_upA _ _ _ tk)) as [wX nuX].
   destruct (lift_core_whnf Γ t'0 certR2_2 (sorted_not_upA _ _ _ uk)) as [wY nuY].
   destruct (PCUICRaiseJoin.lift_core_typing tk) as [kX hX].
   destruct (PCUICRaiseJoin.lift_core_typing uk) as [kY hY].
   destruct (fresh_whnf Γ _ kX wX hX) as (nX & nSX & AX & cX0 & cXT).
   destruct (fresh_whnf Γ _ kY wY hY) as (nY & nSY & AY & cYT0 & cYT).
   (* The fresh certificate has the size of the task's. *)
   pose proof (tT := PCUICChainCollapse.chain_retype wfΣ
     (typing_unique wfΣ _ _ _ _ left' tk) left).
   pose proof (toCore := PCUICConversionChain.chain_cons (k; conversion_retype wfΣ redT tT)
     (PCUICRaiseJoin.lift_core_chain tk)).
   destruct (PCUICNormalComplete.deep_normal_typed_at_sort wfΣ hNorm hInj cert0 tT) as [R1 dT].
   destruct (PCUICNormalComplete.deep_normal_typed_at_sort wfΣ hNorm hInj cX0 hX) as [R2 dX].
   pose proof (size := PCUICNormalCoreSize.nested_chain_core_size wfΣ hInj hNorm hComparison
     Γ _ _ _ _ _ _ dT dX toCore).
   assert (ihX : forall child, task_size child < nf_core_size nX -> @task_progress cf gc pc pst Σ declarations backend engine child).
   { intros child lower. apply leftIH. rewrite size. exact lower. }
   pose proof (sortX := sorted_sort _ _ _ hX).
   pose proof (sortY := sorted_sort _ _ _ hY).
   destruct (ho.(obligation_head) Γ _ _ _ (tSort kX) (tSort kY) (Sort.super kX) (Sort.super kY) _ _ _ _ _ _
     cX0 cXT cYT (conv_Refl _ _ _  _ _ hX) wX wY (not_up_unlifted _ nuX) (not_up_unlifted _ nuY) ihX hX hY sortX sortY
     (inr (kX; kY; (eq_refl, eq_refl))) ltac:(destruct kX; reflexivity)) as [answer [headG complete]].
   apply (progress_of_answer Γ t u A A' answer left right comparable).
   - unfold Untyped.conv_step. rewrite shortcut.
     eapply graph_bind; [exact proofG|]. rewrite binary. cbn [Untyped.pure].
     eapply graph_bind; [exact (graph_whnf _ _ _ whnfT)|].
     eapply graph_bind; [exact (graph_whnf _ _ _ whnfU)|]. rewrite shortcut'.
     rewrite <- (trans_lift_core t'), <- (trans_lift_core t'0). exact headG.
   - intro rel.
     assert (ch : ∥ PCUICConversionChain.Chain Σ Γ t' t'0 ∥).
     { destruct (related rel) as [[conv|(k1 & k1' & tk1 & uk1 & ch)]]; constructor; [|exact ch].
       exact (PCUICConversionChain.chain_cons (k; conversion_retype wfΣ conv tk)
         (PCUICConversionChain.chain_nil _ _ _)). }
     destruct ch as [ch].
     pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj tk certL2_2 certR2_2 ch).
     depelim la.
     + exfalso. destruct lifted as [up|up]; exact (up I).
     + apply complete. left. left. exact (sq (conversion_retype wfΣ c1 hX)).
     + apply complete. right. eapply movable_head_related_cores; try eassumption.
       constructor. exact (PCUICConversionChain.chain_trans
         (PCUICConversionChain.chain_sym (PCUICRaiseJoin.lift_core_chain tk))
         (PCUICConversionChain.chain_trans ch (PCUICRaiseJoin.lift_core_chain uk))). }
 destruct (unlifted_dec t') as [nuT|upT]; [destruct (unlifted_dec t'0) as [nuU|upU]|].
 - (* Neither head is lifted. *)
   destruct (ho.(obligation_head) Γ t t' t'0 A A' s s' _ _ _ _ _ _ cert0 certL3 certR3
     (conversion_retype wfΣ c left) certL2_2 certR2_2 nuT nuU leftIH left' right' sorted sorted' comparable sprop)
     as [answer [headG complete]].
   apply (progress_of_answer Γ t u A A' answer left right comparable).
   + unfold Untyped.conv_step. rewrite shortcut.
     eapply graph_bind; [exact proofG|]. rewrite binary. cbn [Untyped.pure].
     eapply graph_bind; [exact (graph_whnf _ _ _ whnfT)|].
     eapply graph_bind; [exact (graph_whnf _ _ _ whnfU)|]. rewrite shortcut'. exact headG.
   + intro rel.
     destruct (related rel) as [[conv|(k & k' & tk & uk & ch)]].
     { apply complete. left. left. exact (sq conv). }
     pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj tk certL2_2 certR2_2 ch).
     depelim la.
     * apply complete. left. right. split; [reflexivity|split; [reflexivity|exact (sq ch)]].
     * apply complete. left. left.
       rewrite (lift_core_unlifted _ nuT), (lift_core_unlifted _ nuU) in c1.
       exact (sq (conversion_retype wfΣ c1 left')).
     * apply complete. right.
       rewrite <- (lift_core_unlifted _ nuT), <- (lift_core_unlifted _ nuU).
       eapply movable_head_related_cores; try eassumption.
       constructor. now rewrite (lift_core_unlifted _ nuT), (lift_core_unlifted _ nuU).
 - exact (lifted_case (inr upU)).
 - exact (lifted_case (inl upT)).
Qed.
End Steps.
