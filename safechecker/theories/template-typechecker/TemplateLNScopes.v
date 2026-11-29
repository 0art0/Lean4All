(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax.
Import ListNotations.

Module TemplateLNScopes.
Import TemplateLN.

(** Pure reference function, deliberately not a cached native field. *)
Fixpoint loose_range (t : term) : nat :=
  match t with
  | bvar i => S i
  | prod _ A B | lam _ A B => Nat.max (loose_range A) (Nat.pred (loose_range B))
  | letin _ v A b => Nat.max (loose_range v)
      (Nat.max (loose_range A) (Nat.pred (loose_range b)))
  | app f args => Nat.max (loose_range f)
      (fold_right Nat.max 0 (map loose_range args))
  | proj _ c => loose_range c
  | _ => 0
  end.

Lemma range_list args :
  Forall (fun t => forall k, scoped k t <-> loose_range t <= k) args ->
  forall k,
    fold_right (fun a rest => scoped k a /\ rest) True args <->
    fold_right Nat.max 0 (map loose_range args) <= k.
Proof.
  intro IH. induction IH; intro k; cbn.
  - lia.
  - rewrite H, IHIH, Nat.max_lub_iff. tauto.
Qed.

Theorem loose_range_scoped t : forall k, scoped k t <-> loose_range t <= k.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intro k;
    cbn [scoped loose_range]; try lia.
  - rewrite IHA, IHB, Nat.max_lub_iff. lia.
  - rewrite IHA, IHB, Nat.max_lub_iff. lia.
  - rewrite IHv, IHA, IHB, !Nat.max_lub_iff. lia.
  - rewrite IHf, (range_list args IHargs), Nat.max_lub_iff. tauto.
  - apply IHc.
Qed.

Lemma instantiate_scoped_inert t : forall k values,
  scoped k t -> instantiate_at k values t = t.
Proof.
  induction t as
    [i|fv|universe|key instance|ind instance|ind index instance|ind value|
     na A B IHA IHB|na A B IHA IHB|na v A B IHv IHA IHB|
     f args IHf IHargs|p c IHc] using term_induction; intros k values scoped_t;
    cbn [scoped instantiate_at] in *; try reflexivity.
  - assert (Nat.leb k i = false) as small by (apply Nat.leb_gt; lia).
    now rewrite small.
  - destruct scoped_t. f_equal; [now apply IHA|now apply IHB].
  - destruct scoped_t. f_equal; [now apply IHA|now apply IHB].
  - destruct scoped_t as [? [? ?]]. f_equal;
      [now apply IHv|now apply IHA|now apply IHB].
  - destruct scoped_t as [Hf Hargs]. apply fold_scoped_Forall in Hargs.
    f_equal; [now apply IHf|].
    transitivity (map (fun a => a) args).
    + apply map_ext_in. intros a present.
      apply ((proj1 (Forall_forall _ _) IHargs) a present).
      exact ((proj1 (Forall_forall _ _) Hargs) a present).
    + apply map_id.
  - f_equal. now apply IHc.
Qed.

(** The optimization premise planned for the fast checker is proved against
    the ordinary recursive range function. A future cached implementation
    must separately establish that its metadata equals this function. *)
Corollary instantiate_outside_range t k values :
  loose_range t <= k -> instantiate_at k values t = t.
Proof. intro bound. apply instantiate_scoped_inert. now apply loose_range_scoped. Qed.

End TemplateLNScopes.
