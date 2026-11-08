(* Distributed under the terms of the MIT license. *)
(** * Shared syntactic helpers for positivity reduction.

    The direct positivity worker is in [TemplateDirectPositivity]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICTyping.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma nth_error_split_at {A} (l : list A) n (a : A) :
  nth_error l n = Some a -> l = firstn n l ++ a :: skipn (S n) l /\ #|firstn n l| = n.
Proof.
  induction l in n |- *; destruct n; cbn; try discriminate.
  - intros [= ->]. split; reflexivity.
  - intro found. destruct (IHl n found) as [decomposed count]. split.
    + now rw -decomposed.
    + now rw count.
Qed.

(** The head of a spine does not depend on the arguments already read. *)
Lemma decompose_app_rec_head t l :
  fst (decompose_app_rec t l) = fst (decompose_app t).
Proof.
  induction t in l |- *; try reflexivity.
  cbn [decompose_app_rec]. unfold decompose_app. cbn [decompose_app_rec].
  now rw !IHt3.
Qed.

Lemma fix_spine_app na sA sB A B f a :
  fix_spine (tApp na sA sB A B f a) = fix_spine f.
Proof.
  unfold fix_spine, decompose_app. cbn [decompose_app_rec].
  now rw decompose_app_rec_head.
Qed.

(** ** Determinism, and completeness of the search

    The checker computes one reduct.  It decides positivity because the
    relation has at most one reduct, and because [head_reduct] finds it
    whenever there is one. *)

Lemma mkApps_cons_isApp f a l : isApp (mkApps f (a :: l)) = true.
Proof. induction l in f, a |- *; [destruct a; reflexivity|]. exact (IHl _ _). Qed.

(** A spine equal to a term that is not an application has no arguments. *)
Lemma mkApps_nonapp f args t : mkApps f args = t -> isApp t = false -> (args = []) * (f = t).
Proof.
  destruct args as [|a args]; [intros e _; exact (eq_refl, e)|].
  intros <- h. now rw mkApps_cons_isApp in h.
Qed.

Ltac spine_absurd h :=
  let nil := fresh "nil" in let head := fresh "head" in
  first [destruct (mkApps_nonapp _ _ _ h eq_refl) as [nil head]
        |symmetry in h; destruct (mkApps_nonapp _ _ _ h eq_refl) as [nil head]];
  try subst; try discriminate;
  first [match goal with hn : nth_error [] _ = Some _ |- _ => destruct _; discriminate hn end
        |match goal with hl : _ ++ _ :: _ = [] |- _ => destruct (app_cons_not_nil _ _ _ hl) end].

Lemma fix_spine_fix mfix idx args : fix_spine (mkApps (tFix mfix idx) args) = true.
Proof. unfold fix_spine. now rw decompose_app_mkApps. Qed.

Section Determinism.
Context (Σ : global_env_ext) (Γ : context).

Lemma step_shape t u : positivity_step Σ Γ t u ->
  match t with
  | tLetIn _ _ _ _ _ _ | tConst _ _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _
  | tProj _ _ _ _ _ => True
  | _ => False
  end.
Proof.
  intro step. destruct step; cbn; try exact I.
  - destruct args as [|a0 args]; [destruct narg; discriminate|].
    pose proof (mkApps_cons_isApp (tFix mfix idx) a0 args) as h.
    destruct (mkApps _ _); try exact I; discriminate h.
  - destruct pre as [|p0 pre]; cbn [app];
      [pose proof (mkApps_cons_isApp (tFix mfix idx) a suffix) as h
      |pose proof (mkApps_cons_isApp (tFix mfix idx) p0 (pre ++ a :: suffix)) as h];
      destruct (mkApps _ _); try exact I; discriminate h.
  - destruct pre as [|p0 pre]; cbn [app];
      [pose proof (mkApps_cons_isApp (tFix mfix idx) a suffix) as h
      |pose proof (mkApps_cons_isApp (tFix mfix idx) p0 (pre ++ a :: suffix)) as h];
      destruct (mkApps _ _); try exact I; discriminate h.
Qed.

Lemma let_step_inv na sB b B t T v :
  positivity_step Σ Γ (tLetIn na sB b B t T) v -> v = t{0 := b}.
Proof.
  intro step. remember (tLetIn na sB b B t T) as w eqn:shape.
  destruct step; try discriminate; try (spine_absurd shape; fail).
  injection shape; intros; subst. reflexivity.
Qed.

Lemma lambda_no_step na sA sB A B b v : positivity_step Σ Γ (tLambda na sA sB A B b) v -> False.
Proof. intro step. exact (step_shape _ _ step). Qed.
End Determinism.

(** Positivity reduction never reads the local context, so it transports to
    any other context. *)
Lemma positivity_step_context {cf : checker_flags} (Σ : global_env_ext) Γ Γ' t u :
  positivity_step Σ Γ t u -> positivity_step Σ Γ' t u.
Proof.
  induction 1.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; eassumption.
  - eapply pos_iota; eassumption.
  - eapply pos_cofix_proj; eassumption.
  - eapply pos_proj; eassumption.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; eassumption.
  - apply pos_up_app.
  - eapply pos_up_case; eassumption.
  - apply pos_up_proj.
  - eapply pos_up_fix_arg; eassumption.
  - eapply pos_step_app; eassumption.
  - eapply pos_step_case; eassumption.
  - eapply pos_step_proj; eassumption.
Qed.

Lemma positivity_reduction_context {cf : checker_flags} (Σ : global_env_ext) Γ Γ' t u :
  positivity_reduction Σ Γ t u -> positivity_reduction Σ Γ' t u.
Proof.
  induction 1.
  - apply pos_red_refl.
  - eapply pos_red_step; [exact (positivity_step_context Σ Γ Γ' _ _ p)|exact IHX].
Qed.

(** Whether a step only drops a lift at an elimination position
    (TO_REVIEW note 61). Erasure forgets lifts, so such a step is silent on
    the Template side, and every other step is simulated by a Template step. *)
Fixpoint positivity_drop {Σ Γ t u} (step : positivity_step Σ Γ t u) : bool :=
  match step with
  | pos_up_app _ _ _ _ _ _ _ _ _ => true
  | pos_up_case _ _ _ _ _ _ _ _ _ _ => true
  | pos_up_proj _ _ _ _ _ _ _ => true
  | pos_up_fix_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | pos_fix_arg _ _ _ _ _ _ _ _ _ _ _ inner => positivity_drop inner
  | pos_step_app _ _ _ _ _ _ _ _ _ inner => positivity_drop inner
  | pos_step_case _ _ _ _ _ _ _ _ _ inner => positivity_drop inner
  | pos_step_proj _ _ _ _ _ _ inner => positivity_drop inner
  | _ => false
  end.
