(* Distributed under the terms of the MIT license. *)
(** * Verdict tests for the reduction certificates of [NestedMvpNorm]

    Accepted steps and their refused neighbours.  The checker is not wired to
    the gate yet (item 3, option N-B, part (i)), so these tests only pin the
    replay function. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpNorm.

Definition tn_x : aname := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.
Definition tn_y : aname := {| binder_name := nNamed "y"; binder_relevance := Relevant |}.
Definition tn_i : aname := {| binder_name := nNamed "x"; binder_relevance := Irrelevant |}.
Definition tn_s : sort := Sort.sProp.
Definition tn_lk0 : kername -> option global_decl := fun _ => None.

(** The application node and the lambda agree on the domain, the codomain and
    the sort of the domain; the two binder NAMES differ. *)
Definition tn_redex (na' : aname) (A' : term) : term :=
  tApp tn_x tn_s tn_s (tRel 5) (tRel 6) (tLambda na' tn_s tn_s A' (tRel 6) (tRel 0)) (tRel 3).

Example tn_beta_accepted : mvp_nred tn_lk0 nc_beta (tn_redex tn_y (tRel 5)) = Some (tRel 3).
Proof. reflexivity. Qed.
(** Refused neighbours: another domain on the lambda; another relevance. *)
Example tn_beta_domain_refused : mvp_nred tn_lk0 nc_beta (tn_redex tn_y (tRel 4)) = None.
Proof. reflexivity. Qed.
Example tn_beta_relevance_refused : mvp_nred tn_lk0 nc_beta (tn_redex tn_i (tRel 5)) = None.
Proof. reflexivity. Qed.
(** A certificate that does not match the term is refused. *)
Example tn_beta_not_redex : mvp_nred tn_lk0 nc_beta (tRel 0) = None.
Proof. reflexivity. Qed.
Example tn_iota_not_redex : mvp_nred tn_lk0 nc_iota (tn_redex tn_y (tRel 5)) = None.
Proof. reflexivity. Qed.
Example tn_scrut_not_case : mvp_nred tn_lk0 (nc_scrut nc_id) (tRel 0) = None.
Proof. reflexivity. Qed.

(** Congruences: under a lift, in the function and the argument of an
    application, in an argument of an inductive node, in sequence. *)
Example tn_up : mvp_nred tn_lk0 (nc_up nc_beta) (tUp tn_s tn_s (tn_redex tn_y (tRel 5)))
  = Some (tUp tn_s tn_s (tRel 3)).
Proof. reflexivity. Qed.
Example tn_arg : mvp_nred tn_lk0 (nc_arg nc_beta) (tApp tn_x tn_s tn_s (tRel 1) (tRel 2) (tRel 7) (tn_redex tn_y (tRel 5)))
  = Some (tApp tn_x tn_s tn_s (tRel 1) (tRel 2) (tRel 7) (tRel 3)).
Proof. reflexivity. Qed.
Example tn_seq_refused : mvp_nred tn_lk0 (nc_seq nc_beta nc_beta) (tn_redex tn_y (tRel 5)) = None.
Proof. reflexivity. Qed.
Example tn_zeta : mvp_nred tn_lk0 nc_zeta (tLetIn tn_x tn_s (tRel 3) (tRel 5) (tRel 0) (tRel 6)) = Some (tRel 3).
Proof. reflexivity. Qed.

(** Delta needs a constant WITH a body in the environment. *)
Example tn_delta_unknown : mvp_nred tn_lk0 nc_delta (tConst (MPfile [], "c") []) = None.
Proof. reflexivity. Qed.
Definition tn_lk1 (body : option term) : kername -> option global_decl := fun _ =>
  Some (ConstantDecl {| cst_type := tRel 0; cst_body := body; cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false |}).
Example tn_delta_accepted : mvp_nred (tn_lk1 (Some (tRel 1))) nc_delta (tConst (MPfile [], "c") []) = Some (tRel 1).
Proof. reflexivity. Qed.
Example tn_delta_axiom_refused : mvp_nred (tn_lk1 None) nc_delta (tConst (MPfile [], "c") []) = None.
Proof. reflexivity. Qed.
