
Local Unset Allow StrictProp.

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

(** Hedberg's argument on a decidable carrier, with all equalities between
    proofs stated on [Box]. This does not assume proof irrelevance or UIP. *)
Module BoxedEquality.
Section Hedberg.
Context {A : Type} (x : A) (dec : forall y, x = y \/ x <> y).
Definition comp {y z : A} (u : x = y) (v : x = z) : y = z :=
  eq_ind x (fun a => a = z) v y u.
Lemma comp_self {y} (u : x = y) : box (comp u u) = box (@eq_refl A y).
Proof. destruct u. reflexivity. Defined.
Definition nu {y} (u : x = y) : x = y :=
  match dec y with or_introl e => e | or_intror ne => False_ind _ (ne u) end.
Lemma nu_constant {y} (u v : x = y) : box (nu u) = box (nu v).
Proof. unfold nu. destruct (dec y) as [e|ne]. reflexivity. destruct (ne u). Defined.
Definition nu_inv {y} (v : x = y) := comp (nu eq_refl) v.
Lemma nu_left {y} (u : x = y) : box (nu_inv (nu u)) = box u.
Proof. destruct u. unfold nu_inv. apply comp_self. Defined.
Definition unique {y} (u v : x = y) : box u = box v :=
  eq_trans (eq_sym (nu_left u))
    (eq_trans (f_equal (fun b : Box (x = y) => box (nu_inv (unbox b))) (nu_constant u v)) (nu_left v)).
End Hedberg.
Definition unique_dec {A : Type} (dec : forall x y : A, {x = y} + {x <> y})
  {x y : A} (u v : x = y) : box u = box v :=
  @unique A x (fun y => match dec x y with left e => or_introl e | right ne => or_intror ne end) y u v.

Definition map_box_eq {P : Prop} {A : Type} (f : P -> A) {p q : P}
  (e : box p = box q) : f p = f q :=
  f_equal (fun b : Box P => f (unbox b)) e.

Definition boxed_eq_rect_eq_dec {A : Type} (dec : forall x y : A, {x = y} + {x <> y})
  (p : A) (Q : A -> Type) (v : Q p) (e : p = p) :
  v = eq_rect p Q v p e :=
  f_equal (fun b : Box (p = p) => eq_rect p Q v p (unbox b))
    (unique_dec dec eq_refl e).
End BoxedEquality.
