(* Distributed under the terms of the MIT license. *)
(** * The positivity checker computes

    Three constructor types for a one-body block with no parameters and no
    indices: the block itself, an argument that does not mention the block
    followed by the block, and an argument in which the block stands to the
    LEFT of an arrow.  The first two are accepted and the third is rejected,
    which is what strict positivity means. The last examples need the
    reduction positivity performs, as in Lean and Rocq: an argument type is
    reduced when its syntax alone does not settle the question. *)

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

(** Two transparent constants: the identity on [Type0], and a constant
    function that discards its argument. *)
Definition test_id_kn : kername := (MPfile ["Positivity"], "Rid").
Definition test_discard_kn : kername := (MPfile ["Positivity"], "K").

Definition test_type_function (body : term) : constant_body :=
  {| cst_type := tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0);
     cst_body := Some (tLambda test_anon Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type0) body);
     cst_universes := Monomorphic_ctx;
     cst_relevance := Relevant |}.

Definition test_env : global_env_ext :=
  ({| universes := ContextSet.empty;
      declarations :=
        [(test_id_kn, ConstantDecl (test_type_function (tRel 0)));
         (test_discard_kn, ConstantDecl (test_type_function (tSort Sort.type0)))];
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).

(** [c ty], for one of the two constants. *)
Definition test_apply (c : kername) (ty : term) : term :=
  tApp test_anon Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tConst c []) ty.

Definition accepted (fuel i : nat) (t : term) : bool :=
  match check_positive_cstr test_env test_kn test_mdecl fuel i [] t with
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

(** The block under a transparent identity: positive once the argument type
    reduces to the block itself. *)
Example positivity_reduces_argument :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0
    (test_apply test_id_kn test_self) test_self) = true.
Proof. reflexivity. Qed.

(** A negative occurrence that reduction discards. *)
Example positivity_reduction_erases_occurrence :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0
    (test_apply test_discard_kn
      (tProd test_anon Sort.type0 Sort.type0 test_self (tSort Sort.type0)))
    test_self) = true.
Proof. reflexivity. Qed.

(** A negative occurrence that reduction exposes is still rejected. *)
Example positivity_reduction_exposes_negative_occurrence :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0
    (test_apply test_id_kn
      (tProd test_anon Sort.type0 Sort.type0 test_self (tSort Sort.type0)))
    test_self) = false.
Proof. reflexivity. Qed.

(** A fixpoint on a constructor whose body is the block: unfolding it
    exposes the block, as in conversion only when its recursive argument is
    relevant, which the binder of its declared type says. *)
Definition test_binder (r : relevance) : aname :=
  {| binder_name := nAnon; binder_relevance := r |}.

Definition test_fix (r : relevance) : mfixpoint :=
  [{| dname := test_anon;
      dtype := tProd (test_binder r) Sort.type0 Sort.type1 (tSort Sort.type0) (tSort Sort.type0);
      dbody := tLambda (test_binder r) Sort.type0 Sort.type1
        (tSort Sort.type0) (tSort Sort.type0) test_self;
      rarg := 0;
      dsort := Sort.type1 |}].

Definition test_fix_on_constructor (r : relevance) : term :=
  tApp (test_binder r) Sort.type0 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tFix (test_fix r) 0)
    (tConstruct (mkInd (MPfile ["Positivity"], "other") 0) 0 [] []).

Example positivity_unfolds_relevant_fixpoint :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0
    (test_fix_on_constructor Relevant) test_self) = true.
Proof. reflexivity. Qed.

(** The same fixpoint on an irrelevant argument stays folded, and the block
    under it is an occurrence in a position positivity does not accept. *)
Example positivity_keeps_irrelevant_fixpoint :
  accepted 10 0 (tProd test_anon Sort.type0 Sort.type0
    (test_fix_on_constructor Irrelevant) test_self) = false.
Proof. reflexivity. Qed.
