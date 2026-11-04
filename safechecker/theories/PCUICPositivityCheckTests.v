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
     ind_npars := 0; ind_npars_rec := 0;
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
     cst_relevance := Relevant;
     cst_quot := None |}.

(** [c ty], for one of the two constants. *)
Definition test_apply (c : kername) (ty : term) : term :=
  tApp test_anon Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tConst c []) ty.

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
