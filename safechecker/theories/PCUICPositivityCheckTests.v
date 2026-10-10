(* Distributed under the terms of the MIT license. *)
(** * The positivity checker computes

    Three constructor types for a one-body block with no parameters and no
    indices: the block itself, an argument that does not mention the block
    followed by the block, and an argument in which the block stands to the
    LEFT of an arrow.  The first two are accepted and the third is rejected,
    which is what strict positivity means. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityCheck.
From Stdlib Require Import ssreflect ssrbool.

Definition test_kn : kername := (MPfile ["Positivity"], "blk").

Definition test_anon : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.

Definition test_body : one_inductive_body :=
  {| ind_name := "blk";
     ind_indices := [];
     ind_sort := Sort.type0;
     ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny;
     ind_ctors := [];
     ind_projs := [];
     ind_relevance := Relevant |}.

Definition test_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 0;
     ind_params := [];
     ind_bodies := [test_body];
     ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** The block itself, as the conclusion asks for it. *)
Definition test_self : term :=
  tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [].

Definition accepted (fuel i : nat) (t : term) : bool :=
  match check_positive_cstr test_kn test_mdecl fuel i [] t with
  | Some _ => true
  | None => false
  end.

(** The constructor with no argument. *)
Example positivity_accepts_conclusion : accepted 10 0 test_self = true.
Proof. reflexivity. Qed.

(** An argument that does not mention the block. *)
Example positivity_accepts_closed_argument :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0 (tSort Sort.type0) test_self)
  = true.
Proof. reflexivity. Qed.

(** A recursive argument: the block as the argument's own conclusion. *)
Example positivity_accepts_recursive_argument :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0 test_self test_self) = true.
Proof. reflexivity. Qed.

(** The block to the left of an arrow inside an argument, which is the
    non-positive shape. *)
Example positivity_rejects_negative_occurrence :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0
    (tProd test_anon Sort.type0 Sort.type0 test_self (tSort Sort.type0))
    test_self) = false.
Proof. reflexivity. Qed.

(** Without fuel nothing is accepted, and failure is not a refutation. *)
Example positivity_needs_fuel : accepted 0 0 test_self = false.
Proof. reflexivity. Qed.
