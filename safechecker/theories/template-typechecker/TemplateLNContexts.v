(* Distributed under the terms of the MIT license. *)
(** Immutable, newest-first free-variable declarations.  This module proves
    only syntax/name invariants; [TemplateLNTyping] supplies actual PCUIC typing. *)
From Stdlib Require Import List Arith Lia BinPos.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNClosing.
Import ListNotations.

Module TemplateLNContexts.
Import TemplateLN TemplateLNClosing.

Record declaration := Decl {
  name : positive;
  binder : aname;
  body : option term;
  type : term
}.
Definition context := list declaration.
Definition names (delta : context) := map name delta.

Fixpoint free_names (t : term) : list positive :=
  match t with
  | fvar x => [x]
  | prod _ A B | lam _ A B => free_names A ++ free_names B
  | letin _ v A b => free_names v ++ free_names A ++ free_names b
  | app f args => free_names f ++ fold_right (fun a rest => free_names a ++ rest) [] args
  | proj _ c => free_names c
  | _ => []
  end.
Definition supported delta t := Forall (fun x => In x (names delta)) (free_names t).
Definition valid delta t := locally_closed t /\ supported delta t.
Definition valid_body delta value := match value with None => True | Some t => valid delta t end.

Inductive ordered : context -> Prop :=
| ordered_nil : ordered []
| ordered_cons d delta : ordered delta -> ~ In (name d) (names delta) ->
    valid delta (type d) -> valid_body delta (body d) -> ordered (d :: delta).

Fixpoint position (x : positive) (delta : context) : nat :=
  match delta with
  | [] => 0
  | d :: rest => if Pos.eqb (name d) x then 0 else S (position x rest)
  end.
Definition assignment delta : closing := fun x => position x delta.

Fixpoint lookup (x : positive) (delta : context) : option (nat * declaration) :=
  match delta with
  | [] => None
  | d :: rest => if Pos.eqb (name d) x then Some (0, d) else
      option_map (fun nd => (S (fst nd), snd nd)) (lookup x rest)
  end.

Definition close_declaration delta d : Ast.Env.context_decl :=
  TemplateBasicAst.mkdecl (binder d)
    (option_map (close (assignment delta)) (body d))
    (close (assignment delta) (type d)).
Fixpoint close_context (delta : context) : Ast.Env.context :=
  match delta with
  | [] => []
  | d :: rest => close_declaration rest d :: close_context rest
  end.

Lemma assignment_cons d delta : assignment (d :: delta) = extend (name d) (assignment delta).
Proof. reflexivity. Qed.
Lemma close_context_length delta : length (close_context delta) = length delta.
Proof. induction delta; cbn; congruence. Qed.
Lemma ordered_names delta : ordered delta -> NoDup (names delta).
Proof. intro H; induction H; cbn; constructor; assumption. Qed.

Lemma lookup_position x delta : forall n d, lookup x delta = Some (n,d) ->
  position x delta = n /\ nth_error delta n = Some d /\ name d = x.
Proof.
  induction delta as [|a rest IH]; intros n d found; cbn in found; [discriminate|].
  cbn. destruct (Pos.eqb (name a) x) eqn:same.
  - inversion found; subst. apply Pos.eqb_eq in same. repeat split; auto.
  - destruct (lookup x rest) as [[i b]|] eqn:tail; cbn in found; [|discriminate].
    inversion found; subst. destruct (IH _ _ eq_refl) as [offset [selected label]].
    repeat split; auto.
Qed.

Lemma lookup_closed x delta : forall n d, lookup x delta = Some (n,d) ->
  { c : Ast.Env.context_decl & nth_error (close_context delta) n = Some c /\
    TemplateBasicAst.decl_name c = binder d }.
Proof.
  induction delta as [|a rest IH]; intros n d found; cbn in found; [discriminate|].
  destruct (Pos.eqb (name a) x) eqn:same.
  - inversion found; subst. exists (close_declaration rest d). split; reflexivity.
  - destruct (lookup x rest) as [[i b]|] eqn:tail; cbn in found; [|discriminate].
    inversion found; subst. cbn. exact (IH _ _ eq_refl).
Qed.

Lemma free_names_fresh t : forall x, fresh x t <-> ~ In x (free_names t).
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intro x; cbn; try tauto.
  - intuition congruence.
  - rewrite IHA, IHB, in_app_iff. tauto.
  - rewrite IHA, IHB, in_app_iff. tauto.
  - rewrite IHv, IHA, IHB, !in_app_iff. tauto.
  - rewrite IHf, in_app_iff. assert (spine :
      fold_right (fun a rest => fresh x a /\ rest) True args <->
      ~ In x (fold_right (fun a rest => free_names a ++ rest) [] args)).
    { induction IHargs; cbn; [tauto|]. rewrite H, IHIHargs, in_app_iff. tauto. }
    rewrite spine. tauto.
  - apply IHc.
Qed.

Lemma supported_fresh delta t x : supported delta t -> ~ In x (names delta) -> fresh x t.
Proof.
  intros support missing. apply free_names_fresh. intro occurs. apply missing.
  exact ((proj1 (Forall_forall _ _) support) x occurs).
Qed.

(** The counter is a logical positive number. Machine-integer realization
    and a cache lifetime invariant are deliberately not introduced here. *)
Definition above (next : positive) delta := Forall (fun d => Pos.lt (name d) next) delta.
Lemma above_fresh next delta : above next delta -> ~ In next (names delta).
Proof.
  intros bound present. apply in_map_iff in present as [d [same present]].
  pose proof ((proj1 (Forall_forall _ _) bound) d present) as less.
  cbn in less. rewrite same in less. exact (Pos.lt_irrefl _ less).
Qed.
Lemma above_support next delta t : above next delta -> supported delta t -> fresh next t.
Proof. intros bound support. eapply supported_fresh; [exact support|now apply above_fresh]. Qed.
Lemma above_push next delta na b A : above next delta ->
  above (Pos.succ next) (Decl next na b A :: delta).
Proof.
  intro bounded. constructor; [apply Pos.lt_succ_diag_r|].
  eapply Forall_impl; [|exact bounded]. intros d lower.
  eapply Pos.lt_trans; [exact lower|apply Pos.lt_succ_diag_r].
Qed.
Lemma ordered_push next delta na b A : ordered delta -> above next delta ->
  valid delta A -> valid_body delta b -> ordered (Decl next na b A :: delta).
Proof. intros ordered bounded HA Hb. constructor; auto. now apply above_fresh. Qed.

Lemma abstract_fresh t : forall x k, fresh x t -> abstract_at x k t = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros x k unused;
    cbn [fresh abstract_at] in *; try reflexivity.
  - apply Pos.eqb_neq in unused. now rewrite unused.
  - destruct unused. f_equal; [now apply IHA|now apply IHB].
  - destruct unused. f_equal; [now apply IHA|now apply IHB].
  - destruct unused as [? [? ?]]. f_equal; [now apply IHv|now apply IHA|now apply IHB].
  - destruct unused as [Hf Hargs]. apply fold_fresh_Forall in Hargs.
    f_equal; [now apply IHf|]. transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present. apply ((proj1 (Forall_forall _ _) IHargs) a present).
      exact ((proj1 (Forall_forall _ _) Hargs) a present).
    + apply map_id.
  - f_equal. now apply IHc.
Qed.
Lemma close_weaken_fresh t x rho : locally_closed t -> fresh x t ->
  close (extend x rho) t = Ast.lift 1 0 (close rho t).
Proof.
  intros bounded unused. unfold close. rewrite <- close_abstract, abstract_fresh by assumption.
  exact (close_lift t 0 1 rho bounded).
Qed.
Lemma close_context_extension delta d t : valid delta t -> ~ In (name d) (names delta) ->
  close (assignment (d :: delta)) t = Ast.lift 1 0 (close (assignment delta) t).
Proof.
  intros [bounded support] unused. rewrite assignment_cons. apply close_weaken_fresh; auto.
  now apply (supported_fresh delta t).
Qed.


(** The declarations older than the selected entry supply its stored type
    and value. Newer declarations shift the positions of those dependencies. *)
Lemma lookup_older_tail x delta : forall n d,
  ordered delta -> lookup x delta = Some (n,d) ->
  nth_error (close_context delta) n =
    Some (close_declaration (skipn (S n) delta) d) /\
  valid (skipn (S n) delta) (type d) /\
  valid_body (skipn (S n) delta) (body d).
Proof.
  induction delta as [|a rest IH]; intros n d order found; [discriminate|].
  inversion order; subst. cbn in found.
  destruct (Pos.eqb (name a) x).
  - inversion found; subst. cbn. auto.
  - destruct (lookup x rest) as [[i b]|] eqn:tail; cbn in found; [|discriminate].
    inversion found; subst. cbn. eapply IH; eauto.
Qed.

Lemma position_skipn delta : forall n x, ordered delta ->
  In x (names (skipn n delta)) ->
  position x delta = n + position x (skipn n delta).
Proof.
  induction delta as [|d delta IH]; intros [|n] x order present; cbn in *;
    try reflexivity; try contradiction.
  inversion order; subst.
  assert (earlier : In x (names delta)).
  { unfold names in *. apply in_map_iff in present as [decl [label present]].
    apply in_map_iff. exists decl. split; [exact label|].
    rewrite <- (firstn_skipn n delta). apply in_or_app. now right. }
  destruct (Pos.eqb (name d) x) eqn:same.
  - apply Pos.eqb_eq in same. subst x. contradiction.
  - f_equal. now apply IH.
Qed.

Lemma close_on_names t : forall k l rho sigma,
  (forall x, In x (free_names t) -> k + rho x = l + sigma x) ->
  close_at k rho t = close_at l sigma t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros k l rho sigma agrees;
    cbn [free_names close_at] in *; try reflexivity.
  - f_equal. apply agrees. now left.
  - f_equal.
    + apply IHA. intros x occurs. apply agrees. apply in_or_app. now left.
    + apply IHB. intros x occurs. cbn. f_equal.
      apply agrees. apply in_or_app. now right.
  - f_equal.
    + apply IHA. intros x occurs. apply agrees. apply in_or_app. now left.
    + apply IHB. intros x occurs. cbn. f_equal.
      apply agrees. apply in_or_app. now right.
  - f_equal.
    + apply IHv. intros x occurs. apply agrees. apply in_or_app. now left.
    + apply IHA. intros x occurs. apply agrees. apply in_or_app. right.
      apply in_or_app. now left.
    + apply IHB. intros x occurs. cbn. f_equal. apply agrees.
      apply in_or_app. right. apply in_or_app. now right.
  - f_equal.
    + apply IHf. intros x occurs. apply agrees. apply in_or_app. now left.
    + apply map_ext_in. intros a present.
      apply ((proj1 (Forall_forall _ _) IHargs) a present).
      intros x occurs. apply agrees. apply in_or_app. right.
      clear IHargs agrees IHf f. induction args as [|b args IH]; [contradiction|].
      cbn in *. destruct present as [->|present]; apply in_or_app; auto.
  - f_equal. now apply IHc.
Qed.

Lemma close_from_older_tail delta n t :
  ordered delta -> valid (skipn n delta) t ->
  close (assignment delta) t = Ast.lift n 0 (close (assignment (skipn n delta)) t).
Proof.
  intros order [bounded support]. rewrite <- (close_lift t 0 n) by exact bounded.
  apply close_on_names. intros x occurs. cbn. unfold assignment.
  apply position_skipn; [exact order|].
  exact ((proj1 (Forall_forall _ _) support) x occurs).
Qed.

(** The new declarations in a block occupy the first closing positions.
    Older names retain their positions relative to the older context. *)
Lemma assignment_app prefix delta :
  assignment (prefix ++ delta) = extend_many (names prefix) (assignment delta).
Proof.
  induction prefix as [|d prefix IH]; [reflexivity|].
  cbn [List.app names map extend_many]. rewrite assignment_cons, IH. reflexivity.
Qed.

Lemma fresh_block prefix delta t :
  ordered (prefix ++ delta) -> supported delta t ->
  Forall (fun x => fresh x t) (names prefix).
Proof.
  intros order support.
  induction prefix as [|d prefix IH]; [constructor|].
  change (ordered (d :: (prefix ++ delta))) in order.
  inversion order as [|? ? order_tail unused]; subst.
  constructor.
  - eapply supported_fresh; [exact support|].
    unfold names in *; rewrite map_app in unused.
    intro occurs. apply unused, in_or_app. now right.
  - now apply IH.
Qed.

Lemma close_open_context_prefix prefix delta t k :
  ordered (prefix ++ delta) -> supported delta t ->
  scoped (k + length prefix) t ->
  close_at k (assignment (prefix ++ delta))
    (instantiate_at k (map fvar (names prefix)) t) =
  close_at (k + length prefix) (assignment delta) t.
Proof.
  intros order support scope.
  rewrite assignment_app.
  replace (length prefix) with (length (names prefix)) by
    (unfold names; apply length_map).
  apply close_open_many.
  - apply ordered_names in order.
    unfold names in *; rewrite map_app in order.
    now apply NoDup_app_remove_r in order.
  - unfold names. now rewrite length_map.
  - exact (fresh_block prefix delta t order support).
Qed.

End TemplateLNContexts.
