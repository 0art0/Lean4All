(* Distributed under the terms of the MIT license. *)
(** Unfinished inductives expose types, but no eliminators. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICCumulativitySpec PCUICTyping.

Set Default Goal Selector "!".

Lemma case_side_conditions_not_unfinished {cf : checker_flags}
    {wfl ty Σ Γ ci p ps md id indices predctx} :
  case_side_conditions wfl ty Σ Γ ci p ps md id indices predctx ->
  id.(ind_kelim) <> None.
Proof.
  intros [] he. rw he in allowed_elim. discriminate allowed_elim.
Qed.

Lemma arities_body_no_elimination id s :
  is_allowed_ind_elimination (arities_body id).(ind_kelim) s = false.
Proof. reflexivity. Qed.

(** The fresh name condition is precisely the condition at declaration
    checking time. It prevents an older declaration with the same name from
    being used in place of the temporary arity. *)
Lemma arities_env_declared_no_elimination {Σ kn md i md' id'} :
  fresh_global kn Σ.1.(declarations) ->
  declared_inductive (arities_env Σ kn md).1 (mkInd kn i) md' id' ->
  id'.(ind_kelim) = None.
Proof.
  intros hf [hd hi]. cbn in hd, hi.
  destruct hd as [he|hin].
  - injection he as <-. cbn in hi. rw nth_error_map in hi.
    destruct (nth_error (ind_bodies md) i) as [id|]; cbn in hi; [|discriminate hi].
    injection hi as <-. reflexivity.
  - unfold fresh_global in hf.
    eapply Forall_forall in hf; [|exact hin]. cbn in hf. contradiction.
Qed.

Lemma typing_Case_requires_elimination {cf : checker_flags} {Σ Γ ci p c brs T} :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  (forall md id, declared_inductive Σ ci.(ci_ind) md id -> id.(ind_kelim) = None) ->
  False.
Proof.
  intros ht. depind ht; intro hnone.
  - eapply case_side_conditions_not_unfinished; [eassumption|].
    eapply hnone; eassumption.
  - eapply IHht1; eauto.
Qed.

Theorem unfinished_inductive_no_case {cf : checker_flags} {Σ kn md Γ ci p c brs T} :
  fresh_global kn Σ.1.(declarations) ->
  ci.(ci_ind).(inductive_mind) = kn ->
  (arities_env Σ kn md ;;; Γ |- tCase ci p c brs : T) -> False.
Proof.
  intros hf hi ht. eapply typing_Case_requires_elimination; [exact ht|].
  intros md' id' hd. destruct ci as [[kn' i] npars rel]; cbn in hi, hd. subst kn'.
  exact (arities_env_declared_no_elimination hf hd).
Qed.

(** This includes empty matches, every return sort, and derivations ending in
    a conversion of the case's type. Actual empty inductives can still use
    [Some IntoAny]; only the temporary arity view has absent metadata. *)
Example empty_inductive_elimination_still_allowed s :
  is_allowed_ind_elimination (Some IntoAny) s = true.
Proof. reflexivity. Qed.

Lemma unfinished_block_no_recursion md kn r :
  md.(ind_bodies) <> [] ->
  check_recursivity_kind (fun _ => Some (InductiveDecl (arities_decl md))) kn r = false.
Proof.
  intro hn. unfold check_recursivity_kind. cbn.
  destruct (ind_bodies md); [contradiction|]. cbn. now rw andb_false_r.
Qed.
