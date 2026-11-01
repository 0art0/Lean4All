(* Recursive annotations must expose inductive heads without changing bodies. *)
Local Unset Elimination Schemes.
Definition alias := nat.
Definition alias_chain := alias.
Definition at_index (_ : nat) := alias_chain.
Definition arrow_alias := alias -> nat.

Fixpoint through_alias (n : alias_chain) : nat :=
  match n with O => O | S k => S (through_alias k) end.
Fixpoint through_application (seed : nat) (n : at_index seed) {struct n} : nat :=
  match n with O => seed | S k => through_application seed k end.
Fixpoint through_arrow : arrow_alias :=
  fun n => match n with O => O | S k => S (through_arrow k) end.
Definition through_local :=
  let local_type := nat in
  fix loop (n : local_type) : nat :=
    match n with O => O | S k => S (loop k) end.
Fixpoint mutual_left (n : alias) : nat :=
  match n with O => O | S k => S (mutual_right k) end
with mutual_right (n : alias_chain) : nat :=
  match n with O => O | S k => S (mutual_left k) end.

Inductive Indexed : nat -> Set :=
| done : Indexed O
| step : forall n, Indexed n -> Indexed (S n).
Definition indexed_alias (n : nat) := Indexed n.
Fixpoint depth (n : nat) (x : indexed_alias n) {struct x} : nat :=
  match x with done => O | step m y => S (depth m y) end.

(* Coinductive elimination is a separate restriction of the target theory;
   here we check the aliased result annotations themselves. *)
CoInductive Stream : Set := cons : nat -> Stream -> Stream.
Definition stream_alias := Stream.
Definition stream_arrow := nat -> stream_alias.
CoFixpoint ones : stream_alias := cons 1 ones.
CoFixpoint repeat : stream_arrow := fun n => cons n (repeat n).

(* Specialize equality to nat so these checks do not exercise the separate
   template-universe polymorphism limitation of standard equality. *)
Inductive NatEqual (n : nat) : nat -> Prop := nat_refl : NatEqual n n.
Example aliases_compute : NatEqual (through_alias 2) 2 := nat_refl 2.
Example application_computes : NatEqual (through_application 3 2) 3 := nat_refl 3.
Example arrow_computes : NatEqual (through_arrow 2) 2 := nat_refl 2.
Example local_computes : NatEqual (through_local 2) 2 := nat_refl 2.
Example mutual_computes : NatEqual (mutual_left 2) 2 := nat_refl 2.
Example indexed_computes : NatEqual (depth 1 (step 0 done)) 1 := nat_refl 1.

(* The two fixpoints can share their physical syntax, but their local alias
   has a different value. Quotation must keep their contexts distinct. *)
Definition shared_contexts : nat :=
  (let A := nat in (fix loop (n : A) : nat := O) O) +
  (let A := bool in (fix loop (n : A) : nat := O) true).
Example shared_contexts_compute : NatEqual shared_contexts 0 := nat_refl 0.

(** One dependency closure for the standard quoting/export pipeline. *)
Definition use_aliases (n : nat) : nat :=
  let _ := shared_contexts_compute in
  let _ := aliases_compute in
  let _ := application_computes in
  let _ := arrow_computes in
  let _ := local_computes in
  let _ := mutual_computes in
  let _ := indexed_computes in
  let _ := ones in
  let _ := repeat n in
  through_alias n + through_application n n + through_arrow n +
  through_local n + mutual_left n + depth 0 done.
