
Record squash (A : Type) : Prop := sq { _ : A }.

(* Level 0 would make [∥ A ∥ -> ∥ B ∥] parse as an application, since the same
   symbol opens and closes the notation. *)
#[warning="-closed-notation-not-level-0"]
Notation "∥ T ∥" := (squash T) (at level 10).
Arguments sq {_} _.

Lemma map_squash {A B} (f : A -> B) : ∥ A ∥ -> ∥ B ∥.
Proof.
  intros []; constructor; auto.
Qed.

Ltac sq :=
  repeat match goal with
  | H : ∥ _ ∥ |- _ => case H; clear H; intro H
  end; try eapply sq.

(** An explicit embedding of propositions into [Type].  Unlike cumulativity,
    this leaves the proposition-valued payload visible in the syntax. *)
Polymorphic Inductive Box@{u} (P : Prop) : Type@{u} := box : P -> Box P.
Arguments box {_} _.

Polymorphic Definition unbox {P : Prop} (b : Box P) : P :=
  match b with box p => p end.

Polymorphic Definition box_map {P Q : Prop} (f : P -> Q) (b : Box P) : Box Q :=
  box (f (unbox b)).

#[global] Hint Resolve box : core.
