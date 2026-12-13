(* Distributed under the terms of the MIT license. *)
(** Run 260, T2: the block check under the environment's constraints
    ([ModelNestedShapeC.nested_okcb]) on the REAL quoted [nat] and [list]
    of the elaborated [typing] environment.  A free field may be an earlier
    recursive inductive whose sort is below the block's: [nat : Set] below
    a monomorphic level without constraint, and a block [ntree : Type@{a}]
    below [Type@{b}] only under the constraint [a + 1 <= b]. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShapeC.
Local Open Scope bs_scope.

Module ModelNestedShapeCTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShapeC.ModelNestedShapeC Z C.
Set Default Goal Selector "!".

Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

(** The real [nat] and [list], as one environment. *)
Definition nl_env : global_declarations :=
  Eval vm_compute in List.app (firstn 1 (from_name "nat" el_rest_b)) (firstn 1 (from_name "list" el_rest_b)).
Lemma nl_env_eq : nl_env = List.app (firstn 1 (from_name "nat" el_rest_b)) (firstn 1 (from_name "list" el_rest_b)).
Proof. vm_compute. reflexivity. Qed.
Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition rl_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "list").

Lemma nl_cont : cont_okb nl_env.
Proof. vm_compute. reflexivity. Qed.

Definition la : Level.t := Level.level "SetModelR260.a".
Definition lb : Level.t := Level.level "SetModelR260.b".
Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.

(** A one-constructor monomorphic block [kn : Type@{l}] whose constructor
    has the fields [flds] (self occurrences are [tInd kn]). *)
Definition blk (kn : kername) (l : Level.t) (flds : list term) : mutual_inductive_body :=
  let s := sType (Universe.of_level l) in
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [{| ind_name := kn.2; ind_indices := []; ind_sort := s;
       ind_type := tSort s; ind_type_sort := Sort.super s;
       ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "mk"; cstr_args := rev (map (vass (bn "x") s) flds);
          cstr_indices := []; cstr_type := tSort s; cstr_arity := #|flds| |}];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** [ntree : Type@{a}] with [nnode : nat -> list@{a} ntree -> ntree]. *)
Definition nt_kn : kername := (MPfile ["SetModelR260"], "ntree").
Definition nt_self : term := tInd (mkInd nt_kn 0) [] [].
Definition nt_md : mutual_inductive_body :=
  blk nt_kn la [tInd (mkInd nat_kn 0) [] []; tInd (mkInd rl_kn 0) [Universe.of_level la] [nt_self]].

(** The free [nat] field is accepted from the earlier blocks [bf_of], and
    refused without them (run 259 behaviour). *)
Lemma nt_ok : nested_okcb UnivConstraintSet.empty nl_env nt_kn nt_md = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nt_not_ok_r259 : nested_okb (cs_of nl_env) nt_kn nt_md = false.
Proof. vm_compute. reflexivity. Qed.

(** [wrap : Type@{b}] with [wmk : ntree -> list@{b} wrap -> wrap], after [ntree]. *)
Definition nt_env : global_declarations := (nt_kn, InductiveDecl nt_md) :: nl_env.
Definition wr_kn : kername := (MPfile ["SetModelR260"], "wrap").
Definition wr_md : mutual_inductive_body :=
  blk wr_kn lb [nt_self; tInd (mkInd rl_kn 0) [Universe.of_level lb] [tInd (mkInd wr_kn 0) [] []]].
Definition a_lt_b : UnivConstraintSet.t :=
  UnivConstraintSet.singleton (Universe.make (la, 1), ConstraintType.Le, Universe.of_level lb).

(** [ntree] is below [Type@{b}] only under [a + 1 <= b]. *)
Lemma wr_ok : nested_okcb a_lt_b nt_env wr_kn wr_md = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wr_not_ok_free : nested_okcb UnivConstraintSet.empty nt_env wr_kn wr_md = false.
Proof. vm_compute. reflexivity. Qed.

End ModelNestedShapeCTests.
