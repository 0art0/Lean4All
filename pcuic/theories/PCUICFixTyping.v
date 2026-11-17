(* Distributed under the terms of the MIT license. *)
(** Unfolding a fixpoint or cofixpoint preserves its type. Substitute the
    mutually recursive definitions into the typed body, then carry the
    typing through its application spine. This proof uses only environment
    well-formedness and substitution; it needs neither normalization nor
    the conversion boundary. The reduction guard governs when a fixpoint
    may unfold, but is unnecessary for typing its unfolded body. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet
  PCUICSubstitution.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Local Open Scope type_scope.
Set Default Goal Selector "!".

Fixpoint recursive_subst (f : nat -> term) (n : nat) : list term :=
  match n with 0 => [] | S n => f n :: recursive_subst f n end.
Lemma recursive_subst_length f n : #|recursive_subst f n| = n.
Proof. induction n; cbn; congruence. Qed.

Lemma recursive_subst_fix mfix : fix_subst mfix = recursive_subst (tFix mfix) #|mfix|.
Proof. unfold fix_subst. generalize #|mfix|. intro n. induction n; cbn; congruence. Qed.
Lemma recursive_subst_cofix mfix : cofix_subst mfix = recursive_subst (tCoFix mfix) #|mfix|.
Proof. unfold cofix_subst. generalize #|mfix|. intro n. induction n; cbn; congruence. Qed.

Section Unfolding.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma recursive_subst_typed Γ f mfix :
  (forall i d, nth_error mfix i = Some d -> typing Σ Γ (f i) d.(dtype)) ->
  subslet Σ Γ (recursive_subst f #|mfix|) (fix_context mfix).
Proof.
  induction mfix using rev_ind; intro ht.
  - constructor.
  - unfold fix_context. rw mapi_app rev_app_distr. cbn.
    rw length_app /= Nat.add_1_r. cbn [recursive_subst].
    fold (fix_context mfix).
    constructor.
    + apply IHmfix. intros i d hd.
      apply ht. rw nth_error_app_lt; [eapply nth_error_Some_length; exact hd|exact hd].
    + rw Nat.add_0_r (simpl_subst_k _ _ 0 _ (eq_sym (recursive_subst_length f #|mfix|))).
      apply ht. rw nth_error_app_ge; [lia|].
      now rw Nat.sub_diag.
Qed.

(** Every recursive variable is replaced at its declared type. *)
Lemma recursive_body_typing Γ f mfix (d : def sort term) :
  (forall i d, nth_error mfix i = Some d -> typing Σ Γ (f i) d.(dtype)) ->
  typing Σ (Γ ,,, fix_context mfix) d.(dbody) (lift0 #|mfix| d.(dtype)) ->
  typing Σ Γ (subst0 (recursive_subst f #|mfix|) d.(dbody)) d.(dtype).
Proof.
  intros ht hb.
  pose proof (hs := recursive_subst_typed Γ f mfix ht).
  pose proof (h := substitution (Δ := []) hs hb).
  cbn in h.
  rw (simpl_subst_k _ _ 0 _ (eq_sym (recursive_subst_length f #|mfix|))) in h.
  exact h.
Qed.

End Unfolding.

Lemma unfold_fix_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} (ht : typing Σ Γ t T) :
  forall mfix idx narg fn, t = tFix mfix idx ->
    unfold_fix mfix idx = Some (narg, fn) -> typing Σ Γ fn T.
Proof.
  revert wfΣ. induction ht; intros wfΣ mfix0 idx0 narg fn et eu; try discriminate et.
  - noconf et. unfold unfold_fix in eu. rw e in eu. noconf eu.
    rw recursive_subst_fix.
    eapply recursive_body_typing.
    + intros j d hj. eapply type_Fix; eassumption.
    + pose proof (hb := (nth_error_all e (All_def_body_of_c a1)).1).
      cbn in hb. rw fix_context_length in hb. exact hb.
  - eapply type_Conv; [eapply IHht1; eassumption|eassumption|eassumption].
  - eapply type_Raise; [eapply IHht1; eassumption|eassumption..].
  - eapply type_Lower; [eapply IHht1; eassumption|eassumption..].
Qed.

Lemma unfold_cofix_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} (ht : typing Σ Γ t T) :
  forall mfix idx narg fn, t = tCoFix mfix idx ->
    unfold_cofix mfix idx = Some (narg, fn) -> typing Σ Γ fn T.
Proof.
  revert wfΣ. induction ht; intros wfΣ mfix0 idx0 narg fn et eu; try discriminate et.
  - noconf et. unfold unfold_cofix in eu. rw e in eu. noconf eu.
    rw recursive_subst_cofix.
    eapply recursive_body_typing.
    + intros j d hj. eapply type_CoFix; eassumption.
    + pose proof (hb := (nth_error_all e (All_def_body_of_c a1)).1).
      cbn in hb. rw fix_context_length in hb. exact hb.
  - eapply type_Conv; [eapply IHht1; eassumption|eassumption|eassumption].
  - eapply type_Raise; [eapply IHht1; eassumption|eassumption..].
  - eapply type_Lower; [eapply IHht1; eassumption|eassumption..].
Qed.

Lemma typing_app_function {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ t T}
    (ht : typing Σ Γ t T) :
  forall na sA sB A B f a g, t = tApp na sA sB A B f a ->
    (forall U, typing Σ Γ f U -> typing Σ Γ g U) ->
    typing Σ Γ (tApp na sA sB A B g a) T.
Proof.
  induction ht; intros na0 sA0 sB0 A0 B0 func argTerm newFunc et hf;
    try discriminate et.
  - noconf et. eapply type_App;
      [eassumption|eassumption|apply hf; eassumption|eassumption].
  - eapply type_Conv; [eapply IHht1; eassumption|eassumption|eassumption].
  - eapply type_Raise; [eapply IHht1; eassumption|eassumption..].
  - eapply type_Lower; [eapply IHht1; eassumption|eassumption..].
Qed.

Lemma typing_mkApps_function {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ f g args :
  (forall A, typing Σ Γ f A -> typing Σ Γ g A) ->
  forall T, typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g args) T.
Proof.
  intro hf. induction args using rev_ind; intros T ht; [exact (hf _ ht)|].
  rw mkApps_app /= in ht. rw mkApps_app /=.
  eapply typing_app_function; [exact ht|reflexivity|]. exact IHargs.
Qed.

Theorem unfold_fix_apps_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    {wfΣ : wf Σ} {Γ mfix idx args narg fn T} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) -> typing Σ Γ (mkApps fn args) T.
Proof.
  intros ht eu. eapply typing_mkApps_function; [|exact ht].
  intros A ha. exact (unfold_fix_typing ha _ _ _ _ eq_refl eu).
Qed.

Theorem unfold_cofix_apps_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    {wfΣ : wf Σ} {Γ mfix idx args narg fn T} :
  typing Σ Γ (mkApps (tCoFix mfix idx) args) T ->
  unfold_cofix mfix idx = Some (narg, fn) -> typing Σ Γ (mkApps fn args) T.
Proof.
  intros ht eu. eapply typing_mkApps_function; [|exact ht].
  intros A ha. exact (unfold_cofix_typing ha _ _ _ _ eq_refl eu).
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
