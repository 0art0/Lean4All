(* Distributed under the terms of the MIT license. *)
(** The relevance of a fixpoint's recursive argument, read from the binder
    that the declared type gives it.

    [type_Prod] pins every product binder's relevance to the sort of its
    domain, and substituting the preceding arguments or local definitions
    keeps the binder. Product injectivity ([DeepTypeCtorInjStatement]) transports that
    binder along the application spine to the annotation of the argument's
    own application node. A checker can therefore decide whether fixpoint
    unfolding may inspect the argument without inferring its type. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICSubstitution
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICWfUniverses PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalSound
  PCUICNormalComplete PCUICChainCollapse.
From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICAnnotatedTypingUnique PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** [telescope_binder] and [fix_recursive_relevance] are defined with the
    positivity reduction ([PCUICPositivityReduction]), which reads the same
    binder. *)

Fixpoint leading_lets (t : term) : nat :=
  match t with
  | tLetIn _ _ _ _ t _ => S (leading_lets t)
  | tUp _ _ t => S (leading_lets t)
  | _ => 0
  end.

Lemma telescope_binder_subst k t σ j na :
  telescope_binder k t = Some na -> telescope_binder k (subst σ j t) = Some na.
Proof.
  induction t in k, j |- *; cbn; try discriminate.
  - apply IHt.
  - destruct k; [trivial|]. apply IHt2.
  - apply IHt3.
  - apply IHt2.
Qed.

Lemma leading_lets_subst k t σ j na :
  telescope_binder k t = Some na -> leading_lets (subst σ j t) = leading_lets t.
Proof.
  induction t in k, j |- *; cbn; try discriminate; try reflexivity.
  - intro h. now rw (IHt _ _ h).
  - intro h. now rw (IHt3 _ _ h).
Qed.

Lemma telescope_binder_assumptions k t :
  k < context_assumptions (decompose_prod_assum_up [] t).1 -> ∑ na, telescope_binder k t = Some na.
Proof.
  induction t in k |- *; cbn; try (intros; lia).
  - apply IHt.
  - rw decompose_prod_assum_up_ctx. set (r := decompose_prod_assum_up [] t2) in *.
    destruct r as [ctx t']. cbn in IHt2 |- *.
    rw /app_context context_assumptions_app /=. intro bound.
    destruct k; [eexists; reflexivity|]. apply IHt2. lia.
  - rw decompose_prod_assum_up_ctx. set (r := decompose_prod_assum_up [] t3) in *.
    destruct r as [ctx t']. cbn in IHt3 |- *.
    rw /app_context context_assumptions_app /=. intro bound.
    apply IHt3. lia.
Qed.

Lemma check_one_fix_binder d m :
  check_one_fix d = Some m -> ∑ na, telescope_binder d.(rarg) d.(dtype) = Some na.
Proof.
  destruct d; unfold check_one_fix; cbn.
  destruct (decompose_prod_assum_up [] dtype) as [ctx ty] eqn:dec.
  destruct (nth_error (List.rev (smash_context [] ctx)) rarg) as [decl|] eqn:nth; [|discriminate].
  intros _. apply telescope_binder_assumptions. rw dec /=.
  apply nth_error_Some_length in nth. rw List.length_rev smash_context_length /= in nth. lia.
Qed.

(** A binder found in a type is found in its stripped form: such a type is
    a product or a local definition, so it has no lift at its root. *)
Lemma telescope_binder_strip_up k t na :
  telescope_binder k t = Some na -> telescope_binder k (strip_up t) = Some na.
Proof. induction t; cbn; auto. Qed.

Lemma map_option_out_selected {A B} (f : A -> option B) l l' i x :
  map_option_out (map f l) = Some l' -> nth_error l i = Some x -> ∑ y, f x = Some y.
Proof.
  induction l as [|a l ih] in l', i |- *; cbn; [destruct i; discriminate|].
  destruct (f a) as [b|] eqn:fa; [|discriminate].
  destruct (map_option_out (map f l)) as [rest|] eqn:out; [|discriminate].
  intros _ selected. destruct i as [|i]; cbn in selected.
  - injection selected as <-. now exists b.
  - exact (ih _ _ eq_refl selected).
Qed.

Lemma wf_fixpoint_binder {Σ0 : global_env} {mfix idx d} :
  wf_fixpoint Σ0 mfix -> nth_error mfix idx = Some d ->
  ∑ na, telescope_binder d.(rarg) d.(dtype) = Some na.
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen. cbv zeta. move/andP => [_ checks] selected.
  destruct (map_option_out (map check_one_fix mfix)) as [l|] eqn:out; [|discriminate checks].
  destruct (map_option_out_selected _ _ _ _ _ out selected) as [m checked].
  exact (check_one_fix_binder d m checked).
Qed.

Section FixArgumentRelevance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma annotated_let_inversion {Γ na s b B t A U} :
  typing Σ Γ (tLetIn na s b B t A) U ->
  lift_typing typing Σ Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ×
  (∑ sA, typing Σ (Γ ,, vdef na s b B) A (tSort sA)) ×
  typing Σ (Γ ,, vdef na s b B) t A.
Proof using Type. clear wfΣ hInj hHeads hNorm. intro h. depind h; eauto. Qed.

Lemma annotated_app_inversion {Γ na sA sB A B f a U} :
  typing Σ Γ (tApp na sA sB A B f a) U ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ×
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ×
  typing Σ Γ f (tProd na sA sB A B) × typing Σ Γ a A.
Proof using Type. clear wfΣ hInj hHeads hNorm. intro h. depind h; eauto. Qed.

Lemma annotated_fix_inversion {Γ mfix idx U} :
  typing Σ Γ (tFix mfix idx) U ->
  ∑ d s, (nth_error mfix idx = Some d) × typing Σ Γ (tFix mfix idx) d.(dtype) ×
    typing Σ Γ d.(dtype) (tSort s) × wf_fixpoint Σ mfix.
Proof using Type.
  clear wfΣ hInj hHeads hNorm. intro h. depind h; try solve [eauto].
  match goal with
  | hn : nth_error mfix _ = Some ?decl, hall : All_def_type_c _ _ mfix |- _ =>
    exists decl, decl.(dsort); split; [exact hn|]; split; [now eapply type_Fix|];
    split; [|assumption];
    destruct (nth_error_all hn (All_def_type_of_c hall)) as [_ [s' [typed [[equal _]]]]]; cbn in equal; now subst s'
  end.
Qed.

(** A well-sorted type whose telescope has a [k]-th binder converts, by
    unfolding its leading local definitions, to a product exposing it. *)
Lemma telescope_expose n : forall Γ t S k na,
  leading_lets t = n -> typing Σ Γ t (tSort S) -> telescope_binder k t = Some na ->
  ∑ na0 sA sB A B S', typing Σ Γ (tProd na0 sA sB A B) (tSort S') ×
    Chain Σ Γ t (tProd na0 sA sB A B) ×
    match k with 0 => na0 = na | S k => telescope_binder k B = Some na end.
Proof using wfΣ hInj hNorm gc pc pst gcc.
  induction n as [|n ih]; intros Γ t S k na lets typed binder.
  - destruct t; cbn in lets, binder; try discriminate.
    2:{ exfalso.
      destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
        as (pna & psA & psB & pA & pB & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
      subst.
      pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant typed) hws hle hU) as lifted.
      pose proof (typing_unique wfΣ _ _ _ _ lifted typed) as ch. cbn [PCUICAst.arity_up] in ch, hU.
      exact (chain_prod_sort_absurd wfΣ hNorm hInj hU ch). }
    do 6 eexists. split; [exact typed|]. split; [apply chain_nil|].
    destruct k; [now injection binder|exact binder].
  - destruct t; cbn in lets, binder; try discriminate; injection lets as lets.
    { destruct (inversion_tUp typed) as (code & target & order).
      destruct (ih Γ _ _ k na lets code binder)
        as [pna [psA [psB [pA [pB [pS [product [ch shape]]]]]]]].
      exists pna, psA, psB, pA, pB, pS. split; [exact product|]. split; [|exact shape].
      exact (chain_lower code target order ch). }
    destruct (annotated_let_inversion typed) as [definition [[sA sorted] body]].
    pose proof (zeta := conv_zeta typing Σ Γ  _ _ _ _ _ _ _ definition body sorted).
    pose proof (zeta' := conv_retarget (wfΣ := wfΣ) zeta typed).
    pose proof (reduct := (conv_typing wfΣ _  _ _ _ zeta').2).
    destruct (ih Γ (t3 {0 := t1}) S k na) as [pna [psA [psB [pA [pB [pS [product [conv shape]]]]]]]].
    + now rw (leading_lets_subst _ _ _ _ _ binder).
    + exact reduct.
    + now apply telescope_binder_subst.
    + exists pna, psA, psB, pA, pB, pS. split; [exact product|]. split; [|exact shape].
      exact (chain_cons (S; zeta') conv).
Qed.

(** The target of a chain is a type when its source is. *)
Lemma chain_target_sorted {Γ A B} (ch : Chain Σ Γ A B) :
  forall s, typing Σ Γ A (tSort s) -> ∑ s', typing Σ Γ B (tSort s').
Proof using wfΣ gc pc pst gcc.
  induction ch as [A|A X B [r st] ch IH|A s0 s1 B h w l ch IH|A s0 s1 B h w l ch IH];
    intros s hA.
  - exists s. exact hA.
  - exact (IH r (conv_typing wfΣ _  _ _ _ st).2).
  - exact (IH s1 (type_Up _ _ _ _ _ h w l)).
  - exact (IH s0 h).
Qed.

(** A type is related by lowering steps to its stripped form, which is a
    type too. *)
Lemma strip_up_chain {Γ D s} :
  typing Σ Γ D (tSort s) -> ∑ s', typing Σ Γ (strip_up D) (tSort s') × Chain Σ Γ D (strip_up D).
Proof using Type.
  clear wfΣ hInj hHeads hNorm.
  induction D in s |- *; intros sorted; cbn [strip_up]; try (exists s; split; [exact sorted|apply chain_nil]).
  destruct (inversion_tUp sorted) as (code & target & order).
  destruct (IHD _ code) as [s1 [stripped ch]].
  exists s1. split; [exact stripped|]. exact (chain_lower code target order ch).
Qed.

Lemma annotated_prod_inversion {Γ na sA sB A B U} :
  typing Σ Γ (tProd na sA sB A B) U ->
  lift_typing typing Σ Γ (j_vass_s na A sA) × typing Σ (Γ ,, vass na sA A) B (tSort sB).
Proof using Type. clear wfΣ hInj hHeads hNorm. intro h. depind h; eauto. Qed.

(** Walking an application spine, the argument at the [k]-th binder of a type
    related by a chain to the head's type has that binder's relevance. *)
Lemma spine_binder_relevance args : forall Γ f U Q S k na a Targ T,
  typing Σ Γ (mkApps f args) T ->
  typing Σ Γ f U -> typing Σ Γ Q (tSort S) -> Chain Σ Γ U Q ->
  telescope_binder k Q = Some na -> nth_error args k = Some a ->
  typing Σ Γ a.(aa_arg) Targ ->
  ∑ s, typing Σ Γ Targ (tSort s) × isSortRel s na.(binder_relevance).
Proof using wfΣ hInj hNorm gc pc pst gcc.
  induction args as [|b args ih]; intros Γ f U Q S k na a Targ T typed head sorted chUQ binder selected argument;
    [destruct k; discriminate|].
  cbn in typed. destruct (annotated_mkApps_head typed) as [V node].
  destruct (annotated_app_inversion node) as [domain_sorting [codomain [function value]]].
  destruct (telescope_expose _ Γ Q S k na eq_refl sorted binder)
    as [na0 [sA0 [sB0 [A0 [B0 [S0 [product [exposed shape]]]]]]]].
  assert (annotation : typing Σ Γ (tProd b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    (tSort (Sort.sort_of_product b.(aa_sdom) b.(aa_scod))))
    by (eapply type_Prod; [exact domain_sorting|exact codomain]).
  pose proof (chProd := chain_trans (typing_unique wfΣ Γ f _ _ function head)
    (chain_trans chUQ exposed)).
  destruct (chain_product_collapse wfΣ hNorm hInj annotation chProd) as [dch codch].
  destruct (annotated_prod_inversion product) as [prod_dom codB0].
  destruct prod_dom as [_ [s0 [hA0 [[equal0 relevant0]]]]]. cbn in equal0. subst s0.
  pose proof (valueA0 := chain_retype wfΣ dch value).
  destruct k as [|k]; cbn in selected.
  - injection selected as <-. subst na0.
    pose proof (chA := chain_trans (chain_sym dch)
      (typing_unique wfΣ Γ _ _ _ value argument)).
    destruct (chain_target_sorted chA _ hA0) as [s hTarg].
    exists s. split; [exact hTarg|].
    pose proof (chain_sort_relevance wfΣ hNorm hInj chA hA0 hTarg) as e.
    cbn in relevant0. congruence.
  - pose proof (codQ := substitution0 codB0 valueA0).
    cbn in codQ.
    eapply (ih Γ _ _ _ _ k na a Targ T typed);
      [eapply type_App; [exact domain_sorting|exact codomain|exact function|exact value]
      |exact codQ|exact (codch _ value)|now apply telescope_binder_subst|exact selected|exact argument].
Qed.

Theorem fix_argument_relevance {Γ mfix idx args T d a Targ na} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T -> nth_error mfix idx = Some d ->
  telescope_binder d.(rarg) d.(dtype) = Some na -> nth_error args d.(rarg) = Some a ->
  typing Σ Γ a.(aa_arg) Targ ->
  ∑ s, typing Σ Γ Targ (tSort s) × isSortRel s na.(binder_relevance).
Proof using wfΣ hInj hNorm gc pc pst gcc.
  intros typed declared binder selected argument.
  destruct (annotated_mkApps_head typed) as [V head].
  destruct (annotated_fix_inversion head) as [d' [s [declared' [at_type [sorted _]]]]].
  rw declared in declared'. injection declared' as <-.
  exact (spine_binder_relevance args Γ _ _ _ s _ na a Targ T typed at_type sorted
    (chain_nil _ _ _) binder selected argument).
Qed.

Lemma sort_relevance_unique {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') -> relevance_of_sort s = relevance_of_sort s'.
Proof using wfΣ hInj hNorm gc pc pst gcc.
  intros h h'. eapply compare_sort_relevance.
  exact (sort_of_type_compare wfΣ hNorm hInj h h').
Qed.

(** The form used by the direct checker: a typed fixpoint application always
    has the recursive binder, and its relevance is that of any sort of the
    recursive argument's type. *)
Theorem fix_argument_binder {Γ mfix idx args T d a Targ s} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T -> nth_error mfix idx = Some d ->
  nth_error args d.(rarg) = Some a -> typing Σ Γ a.(aa_arg) Targ -> typing Σ Γ Targ (tSort s) ->
  ∑ na, (telescope_binder d.(rarg) d.(dtype) = Some na) ×
    (na.(binder_relevance) = relevance_of_sort s).
Proof using wfΣ hInj hNorm gc pc pst gcc.
  intros typed declared selected argument sorted.
  destruct (annotated_mkApps_head typed) as [V head].
  destruct (annotated_fix_inversion head) as [d' [s' [declared' [_ [_ wf]]]]].
  rw declared in declared'. injection declared' as <-.
  destruct (wf_fixpoint_binder wf declared) as [na binder].
  exists na. split; [exact binder|].
  destruct (fix_argument_relevance typed declared binder selected argument) as [s'' [sorted' relevant]].
  rw -relevant. exact (sort_relevance_unique sorted' sorted).
Qed.

(** Walking an application spine along a path to the [k]-th argument of a
    type related by a chain to the head's type, the argument has the path's
    instantiated domain. *)
Lemma spine_path_argument {Q args k a D} :
  PCUICNormalComparisonInduction.instantiated_telescope_argument Q args k a D ->
  forall Γ f U S T, typing Σ Γ (mkApps f args) T -> typing Σ Γ f U ->
  typing Σ Γ Q (tSort S) -> Chain Σ Γ U Q -> typing Σ Γ a.(aa_arg) D.
Proof using wfΣ hInj hNorm gc pc pst gcc.
  intros path. induction path as [na sa sb X Y c rest|na sa sb X Y c rest k selected A path IH
    |na sd b X Y R rest k selected A path IH|s0 s1 X rest k selected A path IH];
    intros Γ f U S T typed head sorted chUQ.
  1,2: cbn in typed; destruct (annotated_mkApps_head typed) as [V node];
    destruct (annotated_app_inversion node) as [domain_sorting [codomain [function value]]];
    assert (annotation : typing Σ Γ (tProd c.(aa_name) c.(aa_sdom) c.(aa_scod) c.(aa_dom) c.(aa_cod))
      (tSort (Sort.sort_of_product c.(aa_sdom) c.(aa_scod))))
      by (eapply type_Prod; [exact domain_sorting|exact codomain]);
    pose proof (chProd := chain_trans (typing_unique wfΣ Γ f _ _ function head) chUQ);
    destruct (chain_product_collapse wfΣ hNorm hInj annotation chProd) as [dch codch];
    pose proof (valueX := chain_retype wfΣ dch value).
  - exact valueX.
  - destruct (annotated_prod_inversion sorted) as [_ codY].
    pose proof (codQ := substitution0 codY valueX). cbn in codQ.
    eapply (IH Γ _ _ _ T typed);
      [eapply type_App; [exact domain_sorting|exact codomain|exact function|exact value]
      |exact codQ|exact (codch _ value)].
  - destruct (annotated_let_inversion sorted) as [definition [[sA sortedR] body]].
    pose proof (zeta := conv_zeta typing Σ Γ  _ _ _ _ _ _ _ definition body sortedR).
    pose proof (zeta' := conv_retarget (wfΣ := wfΣ) zeta sorted).
    pose proof (reduct := (conv_typing wfΣ _  _ _ _ zeta').2).
    exact (IH Γ f U S T typed head reduct (chain_snoc chUQ (S; zeta'))).
  - destruct (inversion_tUp sorted) as (code & target & order).
    exact (IH Γ f U s0 T typed head code
      (chain_trans chUQ (chain_lower code target order (chain_nil _ _ _)))).
Qed.

(** The recursive argument of a typed fixpoint application is typed at an
    inductive type: the guard reads an inductive domain through the lifts. *)
Theorem fix_argument_inductive {Γ mfix idx args T d a} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T -> nth_error mfix idx = Some d ->
  nth_error args d.(rarg) = Some a ->
  ∑ ind u pars, typing Σ Γ a.(aa_arg) (tInd ind u pars).
Proof using wfΣ hInj hNorm gc pc pst gcc.
  intros typed declared selected.
  destruct (annotated_mkApps_head typed) as [V head].
  destruct (annotated_fix_inversion head) as [d' [s [declared' [at_type [sorted guarded]]]]].
  rw declared in declared'. injection declared' as <-.
  destruct (PCUICNormalComparisonInduction.comparison_wf_fixpoint_argument_path (Σ := Σ)
    guarded declared selected) as [ind [u [D [path [headed _]]]]].
  pose proof (PCUICNormalComparisonInduction.comparison_typing_strip_up (Σ := Σ) wfΣ
    (spine_path_argument path Γ _ _ _ T typed at_type sorted (chain_nil _ _ _))) as typedD.
  destruct (strip_up D); try discriminate headed.
  do 3 eexists. exact typedD.
Qed.

End FixArgumentRelevance.
