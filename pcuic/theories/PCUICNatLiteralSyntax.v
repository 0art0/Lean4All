(* Distributed under the terms of the MIT license. *)
(** Constructor interpretation and exact recognition of binary literals.
    The unary expansion specifies meaning; runtime inference must retain the
    compact carrier rather than compute this expansion. No proof evaluation
    or reduction is used by the recognizer. *)
From Stdlib Require Import NArith ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatLit Reflect.
From MetaRocq.PCUIC Require Import PCUICAst.

Definition literal_nat_type key := tInd (mkInd key 0) [] [].
Definition literal_nat_zero key := tConstruct (mkInd key 0) 0 [] [].
Definition literal_nat_next key t := tConstruct (mkInd key 0) 1 [] [t].
Fixpoint literal_nat_expansion key n :=
 match n with
 | O => literal_nat_zero key
 | S n => literal_nat_next key (literal_nat_expansion key n)
 end.
Definition literal_denotation key value :=
 literal_nat_expansion key (N.to_nat (NatLit.to_N value)).

Lemma literal_denotation_zero key :
 literal_denotation key (NatLit.of_N 0) = literal_nat_zero key.
Proof. reflexivity. Qed.
Lemma literal_denotation_succ key value :
 literal_denotation key (NatLit.succ value) =
 literal_nat_next key (literal_denotation key value).
Proof. unfold literal_denotation. rw NatLit.to_N_succ N2Nat.inj_succ. reflexivity. Qed.


Fixpoint literal_readback key (t : term) : option NatLit.natlit :=
 match t with
 | tConstruct ind ctor u args =>
   if ReflectEq.eqb ind (mkInd key 0) then
     match u,ctor,args with
     | [],0,[] => Some (NatLit.of_N 0)
     | [],1,[n] => option_map NatLit.succ (literal_readback key n)
     | _,_,_ => None
     end
   else None
 | _ => None
 end.

Lemma literal_readback_expansion key n :
 literal_readback key (literal_nat_expansion key n) = Some (NatLit.of_N (N.of_nat n)).
Proof.
 induction n;cbn [literal_nat_expansion literal_nat_zero literal_nat_next literal_readback];
 rw eqb_refl;[reflexivity|].
 rw IHn. cbn [option_map]. unfold NatLit.succ. rw NatLit.to_N_of_N Nat2N.inj_succ. reflexivity.
Qed.

Theorem literal_readback_denotation key value :
 literal_readback key (literal_denotation key value) = Some value.
Proof.
 unfold literal_denotation. rw literal_readback_expansion N2Nat.id NatLit.of_N_to_N. reflexivity.
Qed.

Theorem literal_readback_exact key t value :
 literal_readback key t = Some value -> literal_denotation key value = t.
Proof.
 revert t value. fix ih 1. intros t value. destruct t;
 cbn [literal_readback];try discriminate.
 destruct (eqb_spec ind (mkInd key 0)) as [same|different];[subst ind|discriminate].
 destruct ui as [|univ us];[|discriminate].
 destruct n as [|[|n]];destruct args as [|a args];try discriminate.
 - intros same;injection same as <-. reflexivity.
 - destruct args as [|b args];[|discriminate].
   destruct (literal_readback key a) as [v|] eqn:read;[|discriminate].
   cbn [option_map]. intros same;injection same as <-.
   rw literal_denotation_succ (ih _ _ read). reflexivity.
Qed.

Corollary literal_denotation_injective key x y :
 literal_denotation key x = literal_denotation key y -> x = y.
Proof.
 intros same. apply (f_equal (literal_readback key)) in same.
 rw !literal_readback_denotation in same. now injection same.
Qed.

(** A binary predecessor query exposes the constructor without expanding the
    literal. This is the specification for future case/fixpoint shortcuts. *)
Theorem literal_denotation_view key value :
 literal_denotation key value =
 match NatLit.pred_view value with
 | None => literal_nat_zero key
 | Some predecessor => literal_nat_next key (literal_denotation key predecessor)
 end.
Proof.
 pose proof (NatLit.pred_view_spec value) as shape.
 destruct (NatLit.pred_view value) as [predecessor|];rw shape;
 [apply literal_denotation_succ|apply literal_denotation_zero].
Qed.
