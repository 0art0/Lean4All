From Stdlib Require Import Utf8 RelationClasses.
From Partial Require Import Util Monad.
From Equations Require Import Equations.

Import MonadNotations.

Set Default Goal Selector "!".
(* Set Universe Polymorphism. *)
(* Set Polymorphic Inductive Cumulativity. *)
Set Primitive Projections.
Local Unset Allow StrictProp.
Set Equations Transparent.
Unset Equations With Funext.

(**
  We define partial values as a record with
  - a mere proposition telling us whether it has a value or not;
  - the value when the proposition holds.
*)

Record partial A := guarded {
  defined : hProp ;
  value : defined → A
}.

Arguments guarded {A}.
Arguments defined {A}.
Arguments value {A}.

Lemma unique_value {A} (a : partial A) p q :
  value a p = value a q.
Proof.
  now rewrite (proof_irrelevance (defined a) p q).
Qed.

(** Equality and ordering of partial values *)

Definition partial_eq {A} (u v : partial A) :=
  (defined u ↔ defined v) ∧
  (∀ p q, value u p = value v q).

Notation "u ≈ v" := (partial_eq u v) (at level 70, no associativity).

Definition partial_le {A} (u v : partial A) :=
  (defined u → defined v) ∧
  (∀ p q, value u p = value v q).

Notation "u ≲ v" := (partial_le u v) (at level 70, no associativity).

#[export]
Instance Reflexive_partial_eq A : Reflexive (@partial_eq A).
Proof.
  intros [P v]. split. all: cbn.
  - firstorder.
  - intros p q. now rewrite (proof_irrelevance P p q).
Qed.

#[export]
Instance Symmetric_partial_eq A : Symmetric (@partial_eq A).
Proof.
  intros [P v] [Q w] [hPQ e]. cbn in *. split. all: cbn.
  all: firstorder.
Qed.

#[export]
Instance Transitive_partial_eq A : Transitive (@partial_eq A).
Proof.
  intros [P v] [Q w] [R z] [hPQ evw] [hQR ewz].
  cbn in *. split. all: cbn. 1: firstorder.
  intros x y. unshelve erewrite evw. 1: firstorder.
  eapply ewz.
Qed.

#[export]
Instance Reflexive_partial_le A : Reflexive (@partial_le A).
Proof.
  intros [P v]. split. all: cbn.
  - firstorder.
  - intros p q. now rewrite (proof_irrelevance P p q).
Qed.

#[export]
Instance Transitive_partial_le A : Transitive (@partial_le A).
Proof.
  intros [P v] [Q w] [R z] [hPQ evw] [hQR ewz].
  cbn in *. split. all: cbn. 1: firstorder.
  intros x y. unshelve erewrite evw. 1: firstorder.
  eapply ewz.
Qed.

Lemma partial_eq_value A (u v : partial A) p q :
  u ≈ v →
  value u p = value v q.
Proof.
  intros [h e].
  apply e.
Qed.

Lemma value_cong A (u v : partial A) p q :
  u = v →
  value u p = value v q.
Proof.
  intros e.
  apply partial_eq_value, reflexive_eq. 1: exact _.
  assumption.
Qed.

(** Partial equality coincides with equality with sufficient assumptions *)

Definition PropExt := ∀ (P Q : Prop), P ↔ Q → P = Q.
Definition FunExt := ∀ A B (f g : ∀ (x : A), B x), (∀ x, f x = g x) → f = g.
Definition ProofIrr := ∀ (P : Prop) (A : Type) (f : P → A) (p q : P), f p = f q.

Lemma PropExt_ProofIrr : PropExt → ProofIrr.
Proof.
  intros hpe P A f p q.
  assert (e : P = True).
  { apply hpe. firstorder. }
  subst. destruct p, q. reflexivity.
Qed.

Lemma partial_eq_eq A (u v : partial A) :
  PropExt →
  FunExt →
  u ≈ v →
  u = v.
Proof.
  intros hpe hfe [h%hpe e].
  destruct u as [[du] vu], v as [[dv] vv].
  cbn in *. subst.
  assert (vu = vv) as ->.
  { apply hfe. intros. apply e. }
  reflexivity.
Qed.

(** Definition relation *)

Definition hasdef {A} (e : partial A) (v : A) :=
  defined e ∧ (∀ p, value e p = v).

Notation "e ↦ v" := (hasdef e v) (at level 70, no associativity).

Lemma hasdef_equiv {A} (e : partial A) v h :
  e ↦ v ↔ value e h = v.
Proof.
  split.
  - intros [_ hev]. apply hev.
  - intros hev. split. 1: auto.
    intros p. rewrite <- hev. eapply unique_value.
Qed.

(** Partiality is a monad *)

Definition p_ret {A} (a : A) : partial A :=
  guarded hTrue (λ _, a).

Record ProofPair (P : Prop) (Q : P → Prop) : Prop := proof_pair {
  first_proof : P;
  second_proof : Q first_proof
}.
Arguments proof_pair {_ _} _ _.
Arguments first_proof {_ _} _.
Arguments second_proof {_ _} _.

Definition p_bind {A B} (pa : partial A) (pb : A → partial B) : partial B :=
  let (da,va) := pa in
  guarded
    (mkprop (ProofPair da (λ p, defined (pb (va p)))))
    (λ p, value (pb (value pa (first_proof p))) (second_proof p)).

#[export] Instance Monad_partial : Monad partial := {|
  ret A a := p_ret a ;
  bind A B m k := p_bind m k
|}.

(** Monad laws, relative to partial equality *)

Lemma p_ret_bind {A B} (a : A) (pb : A → partial B) :
  bind (ret a) pb ≈ pb a.
Proof.
  split.
  - cbn. split.
    + intros [i pu]. exact pu.
    + intros pu. exact (proof_pair I pu).
  - cbn. intros [i pu] pv. cbn.
    apply unique_value.
Qed.

Lemma p_bind_ret {A} (pa : partial A) :
  bind pa ret ≈ pa.
Proof.
  split.
  - cbn. split.
    + intros [h i]. exact h.
    + intros h. exact (proof_pair h I).
  - cbn. intros [h i] h'. cbn.
    apply unique_value.
Qed.

Lemma p_bind_assoc {A B C} (pa : partial A) (pb : A → partial B) (pc : B → partial C) :
  bind (bind pa pb) pc ≈ bind pa (λ a, bind (pb a) pc).
Proof.
  split.
  - cbn. split.
    + intros [[ha hb] hc]. cbn in *.
      exists ha, hb. assumption.
    + intros [ha [hb hc]].
      unshelve eexists.
      * exists ha. assumption.
      * assumption.
  - cbn. intros [[ha hb] hc] [ha' [hb' hc']]. cbn in *.
    apply value_cong. f_equal.
    apply value_cong. f_equal.
    apply unique_value.
Qed.

(** Monad and hasdef *)

Lemma hasdef_ret A (a : A) :
  ret a ↦ a.
Proof.
  unshelve rewrite hasdef_equiv. 1: constructor.
  cbn. reflexivity.
Qed.

Lemma hasdef_bind A B a f v w :
  a ↦ w →
  f w ↦ v →
  @p_bind A B a f ↦ v.
Proof.
  intros ha hf.
  unshelve rewrite hasdef_equiv.
  - cbn. destruct ha as [ha ea].
    exists ha. rewrite ea. apply hf.
  - cbn. destruct ha as [ha ea]. cbn.
    destruct hf as [hf ef].
    rewrite ea. apply ef.
Qed.

(** Partiality is easily witnessed by the undefined constant *)

Definition undefined {A} : partial A :=
  guarded hFalse (λ h, False_rect _ h).

(** The monad also supports assuming mere propositions *)

Polymorphic Inductive GuardWitness@{u} (P : Prop) : Type@{u} :=
  guard_witness : P → GuardWitness P.
Arguments guard_witness {_} _.

Definition guard (P : hProp) : partial (GuardWitness P) :=
  guarded P (λ h, guard_witness h).

Lemma hasdef_guard P h :
  guard P ↦ guard_witness h.
Proof.
  split.
  - cbn. assumption.
  - cbn. intros q. now rewrite (proof_irrelevance P q h).
Qed.
