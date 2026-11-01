From Stdlib Require Import Init.Wf.
(* Distributed under the terms of the MIT license. *)
(** Reflexive transports whose Prop-valued motives need no cumulative check
    once the transport itself has been reduced. *)
Definition transport_inline (P : Prop) (p : P) : P :=
  @eq_rect Prop P (fun X : Prop => X) p P (eq_refl P).
Definition transport_local (P : Prop) (p : P) : P :=
  let e := eq_refl P in @eq_rect Prop P (fun X : Prop => X) p P e.
Module Witness.
Definition transparent_equality (P : Prop) : P = P := eq_refl P.
End Witness.
Definition transport_named (P : Prop) (p : P) : P :=
  @eq_rect Prop P (fun X : Prop => X) p P (Witness.transparent_equality P).
Definition transport_nested (P : Prop) (p : P) : P :=
  @eq_rect Prop P (fun X : Prop => X) (transport_inline P p) P (eq_refl P).
Definition transport_extra (p : forall _ : nat, True) : True :=
  @eq_rect Prop (forall _ : nat, True) (fun X : Prop => X) p
    (forall _ : nat, True) (eq_refl _) O.
Definition transport_data (n : nat) : nat :=
  @eq_rect nat O (fun _ => nat) n O (eq_refl O).
Definition transport_used_let (n : nat) : nat :=
  let x := S n in @eq_rect nat O (fun _ => nat) x O (eq_refl O).
Definition use_transports (P : Prop) (p : P) (q : forall _ : nat, True) (n : nat) : P :=
  let _ := transport_local P p in
  let _ := transport_named P p in
  let _ := transport_nested P p in
  let _ := transport_extra q in
  let _ := transport_data n in
  let _ := transport_used_let n in
  transport_inline P p.

(* Data-valued transports stay unchanged; Prop-valued ones retain their
   equality proofs while selecting the Prop eliminator. *)
Module Stuck.
  Definition transport_contexts (h : O = O) (n : nat) : nat :=
    Nat.add (let e := eq_refl O in @eq_rect nat O (fun _ => nat) n O e)
            (let e := h in @eq_rect nat O (fun _ => nat) n O e).

  Definition transport_unknown (P Q : Prop) (p : P) (h : P = Q) : Q :=
    @eq_rect Prop P (fun X : Prop => X) p Q h.
  Lemma hidden_equality (P : Prop) : P = P.
  Proof. reflexivity. Qed.
  Definition transport_opaque (P : Prop) (p : P) : P :=
    @eq_rect Prop P (fun X : Prop => X) p P (hidden_equality P).
  Definition propositional_dependent (P : nat -> Prop) (p : P O) (h : O = S O)
  : P (S O) := @eq_rect nat O P p (S O) h.
End Stuck.

Module Propositional.
Definition propositional_unknown := Stuck.transport_unknown.
Definition propositional_opaque := Stuck.transport_opaque.
Definition propositional_extra (p : forall _ : nat, True)
  (h : (forall _ : nat, True) = (forall _ : nat, True)) : True :=
  @eq_rect Prop (forall _ : nat, True) (fun X : Prop => X) p
    (forall _ : nat, True) h O.
Definition propositional_local (P Q : Prop) (p : P) (h : P = Q) : Q :=
  let motive := fun X : Prop => X in @eq_rect Prop P motive p Q h.
Definition use_propositional_transports (P Q : Prop) (p : P) (h : P = Q) : Q :=
  let _ := propositional_opaque P p in
  let _ := Stuck.propositional_dependent in
  let _ := propositional_extra in
  let _ := propositional_local P Q p h in
  propositional_unknown P Q p h.
Definition induction_unknown {A : Type} (R : A -> A -> Prop)
  (wf : well_founded R) (P : A -> Prop)
  (step : forall x, (forall y, R y x -> P y) -> P x) x : P x :=
  @well_founded_induction_type A R wf P step x.
Definition induction_set_interface {A : Type} (R : A -> A -> Prop)
  (wf : well_founded R) (P : A -> Prop)
  (step : forall x, (forall y, R y x -> P y) -> P x) x : P x :=
  @well_founded_induction A R wf P step x.
Definition induction_prop_interface {A : Type} (R : A -> A -> Prop)
  (wf : well_founded R) (P : A -> Prop)
  (step : forall x, (forall y, R y x -> P y) -> P x) x : P x :=
  @well_founded_ind A R wf P step x.
End Propositional.
Definition closed_wf_induction : True :=
  @well_founded_induction_type unit (fun _ _ => False)
    (fun x => @Acc_intro unit (fun _ _ => False) x
      (fun (_ : unit) (h : False) => match h with end))
    (fun _ => True) (fun _ _ => I) tt.

Module Helper.
Universe hidden_level.
Definition choose (P : bool -> Type) (pt : P true) (pf : P false) b : P b :=
  match b as c return P c with true => pt | false => pf end.
Definition choose_with_level (P : bool -> Type) (pt : P true) (pf : P false) b : P b :=
  match b as c return P c with
  | true => let dummy : Type@{hidden_level+1} := Type@{hidden_level} in pt
  | false => pf
  end.
Lemma hidden_choose (P : bool -> Type) (pt : P true) (pf : P false) b : P b.
Proof. exact (@choose P pt pf b). Qed.
End Helper.
Definition closed_prop_choice (b : bool) : True :=
  @Helper.choose (fun _ => True) I I b.

Module LevelFootprint.
Definition use_hidden_level (b : bool) : True :=
  @Helper.choose_with_level (fun _ => True) I I b.
End LevelFootprint.
Definition transparent_proof_identity (P : Prop) (p : P) : P := @id P p.
