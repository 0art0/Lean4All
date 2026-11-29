(* Distributed under the terms of the MIT license. *)
(** Structural termination and positive refinement of the lazy-delta phase.
    The domain and spine invariants are instantiated by the typed and
    almost-untyped adapters; they retain the dependencies between arguments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDelta.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module TemplateLazyDeltaCorrectness.
Import TemplateLazyDelta.

Lemma hasdef_unique {A} (p : partial A) x y : p ↦ x -> p ↦ y -> x = y.
Proof. intros [h hx] [_ hy]. transitivity (value p h); [symmetry; apply hx|apply hy]. Qed.

Lemma hasdef_bind_inv {A B} (p : partial A) (k : A -> partial B) result :
  p_bind p k ↦ result -> exists a, p ↦ a /\ k a ↦ result.
Proof.
  destruct p as [D v]. intros [[ha hb] output]. exists (v ha). split.
  - split; [exact ha|]. intro h. exact (unique_value (guarded D v) h ha).
  - split; [exact hb|]. intro h.
    transitivity (value (k (v ha)) hb); [apply unique_value|].
    exact (output (proof_pair ha hb)).
Qed.

Lemma hasdef_ret_inv {A} (a b : A) : p_ret a ↦ b -> a = b.
Proof. exact (hasdef_unique _ _ _ (hasdef_ret _ a)). Qed.

Lemma positive_or_else_accept_inv probe fallback :
  positive_or_else probe fallback ↦ Some true ->
  probe ↦ Some true \/ fallback tt ↦ Some true.
Proof.
  intro execution. destruct (hasdef_bind_inv _ _ _ execution) as [answer [computed tail]].
  destruct answer as [[|]|]; [left; exact computed|right; exact tail|right; exact tail].
Qed.

Lemma positive_or_else_result_inv probe fallback result :
  positive_or_else probe fallback ↦ result ->
  result = Some true \/ fallback tt ↦ result.
Proof.
  intro execution. destruct (hasdef_bind_inv _ _ _ execution) as [answer [computed tail]].
  destruct answer as [[|]|]; [left; symmetry; now apply hasdef_ret_inv in tail|right; exact tail|right; exact tail].
Qed.

Lemma compare_result_inv {State HeadState}
    (reference : State -> Ast.term -> Ast.term -> partial (option bool)) same_constant
    (head_state : State -> Ast.term -> Ast.term -> partial (option HeadState)) argument_state
    left state right result :
  compare reference same_constant head_state argument_state left state right ↦ result ->
  result = Some true \/ reference state left right ↦ result.
Proof.
  intro computed. destruct left; try (right; exact computed).
  match type of computed with context [compare _ _ _ _ (Ast.tApp _ ?xs) _ _] =>
    destruct xs as [|x xs] end; [right; exact computed|].
  destruct right; try (right; exact computed).
  match type of computed with context [compare _ _ _ _ _ _ (Ast.tApp _ ?ys)] =>
    destruct ys as [|y ys] end; [right; exact computed|].
  cbn [compare] in computed.
  match type of computed with context [same_constant ?f ?g] =>
    destruct (same_constant f g) end; [now apply positive_or_else_result_inv in computed|right; exact computed].
Qed.

Section Refinement.
Context {State HeadState : Type}
  (reference : State -> Ast.term -> Ast.term -> partial (option bool))
  (same_constant : Ast.term -> Ast.term -> bool)
  (head_state : State -> Ast.term -> Ast.term -> partial (option HeadState))
  (argument_state : HeadState -> Ast.term -> Ast.term -> partial (option (State * HeadState)))
  (domain accepted : State -> Ast.term -> Ast.term -> Prop)
  (spine_domain spine_accepted : HeadState -> list Ast.term -> list Ast.term -> Prop).

Definition agreement (run : partial (option bool)) state left right : Prop :=
  exists answer, run ↦ answer /\
    (answer = Some true -> accepted state left right) /\
    (reference state left right ↦ Some true -> answer = Some true).

Hypothesis reference_ready : forall state left right, domain state left right ->
  exists answer, reference state left right ↦ answer /\
    (answer = Some true -> accepted state left right).

Hypothesis heads_ready : forall state f g x xs y ys,
  domain state (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)) ->
  same_constant f g = true ->
  exists initial, head_state state f g ↦ initial /\
    forall current, initial = Some current -> spine_domain current (x :: xs) (y :: ys).

Hypothesis argument_ready : forall current a xs b ys,
  spine_domain current (a :: xs) (b :: ys) ->
  exists prepared, argument_state current a b ↦ prepared /\
    forall local next, prepared = Some (local, next) ->
      domain local a b /\ (accepted local a b -> spine_domain next xs ys).

Hypothesis spine_nil : forall current, spine_domain current [] [] -> spine_accepted current [] [].
Hypothesis spine_cons : forall current local next a b xs ys,
  argument_state current a b ↦ Some (local, next) ->
  accepted local a b -> spine_accepted next xs ys ->
  spine_accepted current (a :: xs) (b :: ys).
Hypothesis heads_accept : forall state f g x xs y ys current,
  domain state (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)) ->
  same_constant f g = true -> head_state state f g ↦ Some current ->
  spine_accepted current (x :: xs) (y :: ys) ->
  accepted state (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)).

Lemma reference_progress state left right (ready : domain state left right) :
  agreement (reference state left right) state left right.
Proof.
  destruct (reference_ready _ _ _ ready) as [answer [computed sound]].
  exists answer. split; [exact computed|]. split; [exact sound|].
  intro yes. exact (hasdef_unique _ _ _ computed yes).
Qed.

Lemma positive_progress probe state left right (ready : domain state left right)
    (probed : exists answer, probe ↦ answer /\ (answer = Some true -> accepted state left right)) :
  agreement (positive_or_else probe (fun _ => reference state left right)) state left right.
Proof.
  destruct probed as [answer [computed sound]].
  destruct answer as [[|]|].
  - exists (Some true). split; [now apply positive_or_else_accept|].
    split; [exact sound|reflexivity].
  - destruct (reference_progress _ _ _ ready) as [result [fallback [correct preserves]]].
    exists result. split; [eapply positive_or_else_reject with (answer := Some false); [discriminate|exact computed|exact fallback]|].
    now split.
  - destruct (reference_progress _ _ _ ready) as [result [fallback [correct preserves]]].
    exists result. split; [eapply positive_or_else_reject with (answer := None); [discriminate|exact computed|exact fallback]|].
    now split.
Qed.

Lemma arguments_progress recursive xs
    (earlier : All (fun a => forall state right, domain state a right ->
      agreement (recursive a state right) state a right) xs) :
  forall ys current, spine_domain current xs ys ->
  exists answer, arguments argument_state recursive xs ys current ↦ answer /\
    (answer = Some true -> spine_accepted current xs ys).
Proof.
  induction earlier as [|a xs first rest ih]; intros ys current ready;
    destruct ys as [|b ys].
  - exists (Some true). split; [apply hasdef_ret|]. intros _. now apply spine_nil.
  - exists (Some false). split; [apply hasdef_ret|discriminate].
  - exists (Some false). split; [apply hasdef_ret|discriminate].
  - destruct (argument_ready _ _ _ _ _ ready) as [prepared [computed suitable]].
    destruct prepared as [[local next]|].
    + destruct (suitable _ _ eq_refl) as [child_ready tail_ready].
      destruct (first _ _ child_ready) as [answer [compared [correct preserves]]].
      destruct answer as [[|]|].
      * pose proof (yes := correct eq_refl).
        destruct (ih _ _ (tail_ready yes)) as [result [remaining sound]].
        exists result. split.
        -- cbn [arguments]. eapply hasdef_bind; [exact computed|].
           eapply hasdef_bind; [exact compared|exact remaining].
        -- intro accepted_tail. eapply spine_cons; [exact computed|exact yes|now apply sound].
      * exists (Some false). split; [|discriminate].
        cbn [arguments]. eapply hasdef_bind; [exact computed|].
        eapply hasdef_bind; [exact compared|apply hasdef_ret].
      * exists None. split; [|discriminate].
        cbn [arguments]. eapply hasdef_bind; [exact computed|].
        eapply hasdef_bind; [exact compared|apply hasdef_ret].
    + exists None. split; [|discriminate].
      cbn [arguments]. eapply hasdef_bind; [exact computed|apply hasdef_ret].
Qed.

Lemma application_progress f xs
    (earlier : All (fun a => forall state right, domain state a right ->
      agreement (compare reference same_constant head_state argument_state a state right) state a right) xs) :
  forall state right, domain state (Ast.tApp f xs) right ->
  agreement (compare reference same_constant head_state argument_state (Ast.tApp f xs) state right)
    state (Ast.tApp f xs) right.
Proof.
  intros state right ready. destruct xs as [|x xs].
  { exact (reference_progress _ _ _ ready). }
  destruct right; try exact (reference_progress _ _ _ ready).
  match type of ready with domain _ _ (Ast.tApp _ ?ys) => destruct ys as [|y ys] end.
  { exact (reference_progress _ _ _ ready). }
  cbn [compare].
  match goal with |- context [same_constant f ?g] => destruct (same_constant f g) eqn:same end;
    [|exact (reference_progress _ _ _ ready)].
  apply (positive_progress _ _ _ _ ready).
  destruct (heads_ready _ _ _ _ _ _ _ ready same) as [initial [computed suitable]].
  destruct initial as [current|].
  - destruct (arguments_progress _ _ earlier _ _ (suitable _ eq_refl)) as [answer [probed sound]].
    exists answer. split.
    + eapply hasdef_bind; [exact computed|exact probed].
    + intro yes. eapply heads_accept; [exact ready|exact same|exact computed|now apply sound].
  - exists None. split; [eapply hasdef_bind; [exact computed|apply hasdef_ret]|discriminate].
Qed.

Theorem compare_progress left : forall state right, domain state left right ->
  agreement (compare reference same_constant head_state argument_state left state right) state left right.
Proof.
  induction left using term_forall_list_rect; intros state right ready;
    try exact (reference_progress _ _ _ ready).
  eapply application_progress; eassumption.
Qed.
End Refinement.

Section Soundness.
Context {State HeadState : Type}
  (reference : State -> Ast.term -> Ast.term -> partial (option bool))
  (same_constant : Ast.term -> Ast.term -> bool)
  (head_state : State -> Ast.term -> Ast.term -> partial (option HeadState))
  (argument_state : HeadState -> Ast.term -> Ast.term -> partial (option (State * HeadState)))
  (accepted : State -> Ast.term -> Ast.term -> Prop)
  (spine_accepted : HeadState -> list Ast.term -> list Ast.term -> Prop).

Hypothesis reference_sound : forall state left right,
  reference state left right ↦ Some true -> accepted state left right.
Hypothesis nil_sound : forall current, spine_accepted current [] [].
Hypothesis cons_sound : forall current local next a b xs ys,
  argument_state current a b ↦ Some (local, next) ->
  accepted local a b -> spine_accepted next xs ys ->
  spine_accepted current (a :: xs) (b :: ys).
Hypothesis application_accept : forall state f g x xs y ys current,
  same_constant f g = true -> head_state state f g ↦ Some current ->
  spine_accepted current (x :: xs) (y :: ys) ->
  accepted state (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)).

Lemma arguments_sound recursive xs
    (earlier : All (fun a => forall state right,
      recursive a state right ↦ Some true -> accepted state a right) xs) :
  forall ys current, arguments argument_state recursive xs ys current ↦ Some true ->
  spine_accepted current xs ys.
Proof.
  induction earlier as [|a xs first rest ih]; intros ys current computed;
    destruct ys as [|b ys].
  - apply nil_sound.
  - discriminate (hasdef_ret_inv _ _ computed).
  - discriminate (hasdef_ret_inv _ _ computed).
  - apply hasdef_bind_inv in computed as [prepared [prepare tail]].
    destruct prepared as [[local next]|]; [|discriminate (hasdef_ret_inv _ _ tail)].
    apply hasdef_bind_inv in tail as [answer [checked tail]].
    destruct answer as [[|]|]; try discriminate (hasdef_ret_inv _ _ tail).
    eapply cons_sound; [exact prepare|now apply first|now apply ih].
Qed.

Lemma application_sound f xs
    (earlier : All (fun a => forall state right,
      compare reference same_constant head_state argument_state a state right ↦ Some true ->
      accepted state a right) xs) :
  forall state right,
  compare reference same_constant head_state argument_state (Ast.tApp f xs) state right ↦ Some true ->
  accepted state (Ast.tApp f xs) right.
Proof.
  intros state right computed. destruct xs as [|x xs].
  { now apply reference_sound. }
  destruct right; try now apply reference_sound.
  match goal with |- accepted _ _ (Ast.tApp _ ?ys) => destruct ys as [|y ys] end.
  { now apply reference_sound. }
  cbn [compare] in computed.
  match type of computed with context [same_constant f ?g] =>
    destruct (same_constant f g) eqn:same end; [|now apply reference_sound].
  apply positive_or_else_accept_inv in computed as [probe|fallback]; [|now apply reference_sound].
  apply hasdef_bind_inv in probe as [initial [headed tail]].
  destruct initial as [current|]; [|discriminate (hasdef_ret_inv _ _ tail)].
  eapply application_accept; [exact same|exact headed|].
  exact (arguments_sound _ _ earlier _ _ tail).
Qed.

Theorem compare_sound left : forall state right,
  compare reference same_constant head_state argument_state left state right ↦ Some true ->
  accepted state left right.
Proof.
  induction left using term_forall_list_rect; intros state right computed;
    try now apply reference_sound.
  eapply application_sound; eassumption.
Qed.
End Soundness.
End TemplateLazyDeltaCorrectness.
