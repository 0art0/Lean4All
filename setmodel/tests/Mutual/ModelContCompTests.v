(* Distributed under the terms of the MIT license. *)
(** Run 258, T2: composition of two registered containers in a field,
    [C1 .. (C2 .. self ..) ..] ([ModelNestedAuto.cont2b]), on the REAL
    quoted [list] and [option] of the elaborated [typing] environment:
    [list (list T)] and [option (list T)] are accepted fields. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShape.
Local Open Scope bs_scope.

Module ModelContCompTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Set Default Goal Selector "!".

Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

(** The real [option] and [list], as one environment. *)
Definition co_env : global_declarations :=
  Eval vm_compute in List.app (firstn 1 (from_name "option" el_rest_b)) (firstn 1 (from_name "list" el_rest_b)).
Lemma co_env_eq : co_env = List.app (firstn 1 (from_name "option" el_rest_b)) (firstn 1 (from_name "list" el_rest_b)).
Proof. vm_compute. reflexivity. Qed.
Definition rl_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "list").
Definition ro_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "option").

Lemma co_cs : map (fun c => (c.(ce_kn), c.(ce_p1), c.(ce_nq))) (cs_of co_env) = [(ro_kn, 0, 0); (rl_kn, 0, 0)].
Proof. vm_compute. reflexivity. Qed.

Lemma co_cont : cont_okb co_env.
Proof. vm_compute. reflexivity. Qed.

(** [ctree@{u}] with [cnode : list@{u} (list@{u} ctree@{u}) -> option@{u} (list@{u} ctree@{u}) -> ctree@{u}]. *)
Definition lv0 : sort := sType (Universe.of_level (Level.lvar 0)).
Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition ctree_kn : kername := (MPfile ["SetModelR258"], "ctree").
Definition ctree_ind : inductive := mkInd ctree_kn 0.
Definition pu : Instance.t := [Universe.of_level (Level.lvar 0)].
Definition self : term := tInd ctree_ind pu [].
Definition llist (t : term) : term := tInd (mkInd rl_kn 0) pu [t].
Definition opt (t : term) : term := tInd (mkInd ro_kn 0) pu [t].
Definition ctree_node : constructor_body :=
  {| cstr_name := "cnode";
     cstr_args := [vass (bn "o") lv0 (opt (llist self)); vass (bn "ls") lv0 (llist (llist self))];
     cstr_indices := []; cstr_type := tSort lv0; cstr_arity := 2 |}.
Definition ctree_body : one_inductive_body :=
  {| ind_name := "ctree"; ind_indices := []; ind_sort := lv0;
     ind_type := tSort lv0; ind_type_sort := Sort.super lv0;
     ind_kelim := Some IntoAny; ind_ctors := [ctree_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition ctree_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [ctree_body];
     ind_universes := Polymorphic_ctx ([nAnon], UnivConstraintSet.empty);
     ind_variance := None |}.

Definition env_ctree : global_declarations := (ctree_kn, InductiveDecl ctree_mdecl) :: co_env.

(** Both fields are compositions, neither a direct container use. *)
Lemma ctree_fields : map (fun t => (contb ctree_kn ctree_mdecl (cs_of co_env) lv0 UnivConstraintSet.empty t,
    cont2b ctree_kn ctree_mdecl (cs_of co_env) lv0 UnivConstraintSet.empty t))
    [opt (llist self); llist (llist self)] = [(false, true); (false, true)].
Proof. vm_compute. reflexivity. Qed.

Lemma ctree_cont : cont_okb env_ctree.
Proof. vm_compute. reflexivity. Qed.

Lemma ctree_shape_auto {cf : checker_flags} univs retro :
  GMB.nested_shape (g:=genv_of co_env) univs retro ctree_kn ctree_mdecl co_env.
Proof. apply (nested_shape_auto univs retro _ _ _ ctree_cont). vm_compute. reflexivity. Qed.

End ModelContCompTests.
