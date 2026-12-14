(* Distributed under the terms of the MIT license. *)
(** Run 258, T1: containers without recursive occurrence.  A block none of
    whose constructor arguments mentions it ([block_noocc]) is interpreted
    by [ind_of] as the comprehension of its constructor values, without a
    fixed point; [ModelContAuto.noocc_heq] shows that this comprehension is
    the fibre of the block operator's least fixed point, so such a block
    gets the container data of [fam_ccomp] from its constructor telescopes
    and registers in [cs_of] like a recursive one.  Tests on the REAL quoted
    [option], [prod] and [branch] of the elaborated [typing] environment. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShape.
Local Open Scope bs_scope.

Module ModelContNooccTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Set Default Goal Selector "!".

Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

(** ** The real [option] *)

Definition ro_env : global_declarations := Eval vm_compute in firstn 1 (from_name "option" el_rest_b).
Lemma ro_env_eq : ro_env = firstn 1 (from_name "option" el_rest_b).
Proof. vm_compute. reflexivity. Qed.
Definition ro_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "option").

(** It is a polymorphic variant: no constructor argument mentions it. *)
Lemma ro_noocc : match ro_env with
  | (kn, InductiveDecl md) :: _ => (kn == ro_kn) && block_noocc kn md &&
      match md.(ind_universes) with Polymorphic_ctx _ => true | _ => false end
  | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

(** It registers, at its parameter, with no index. *)
Lemma ro_cs : map (fun c => (c.(ce_kn), c.(ce_p1), c.(ce_nq))) (cs_of ro_env) = [(ro_kn, 0, 0)].
Proof. vm_compute. reflexivity. Qed.

Lemma ro_cont : cont_okb ro_env.
Proof. vm_compute. reflexivity. Qed.

(** The container facts of the real [option] in the model of its environment. *)
Lemma ro_cont_ok c cs : cs_of ro_env = c :: cs -> cont_ok (fun _ => True) (genv_of ro_env) c.
Proof. intros e. pose proof (cs_env ro_env ro_cont) as h. rw e in h. exact (fst h). Qed.

(** A polymorphic nested block over the real [option]:
    [otree@{u} : Type@{u}] with [onode : option@{u} otree@{u} -> otree@{u}]. *)
Definition lv0 : sort := sType (Universe.of_level (Level.lvar 0)).
Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition otree_kn : kername := (MPfile ["SetModelR258"], "otree").
Definition otree_ind : inductive := mkInd otree_kn 0.
Definition pu : Instance.t := [Universe.of_level (Level.lvar 0)].
Definition otree_node : constructor_body :=
  {| cstr_name := "onode";
     cstr_args := [vass (bn "t") lv0 (tInd (mkInd ro_kn 0) pu [tInd otree_ind pu []])];
     cstr_indices := []; cstr_type := tSort lv0; cstr_arity := 1 |}.
Definition otree_body : one_inductive_body :=
  {| ind_name := "otree"; ind_indices := []; ind_sort := lv0;
     ind_type := tSort lv0; ind_type_sort := Sort.super lv0;
     ind_kelim := Some IntoAny; ind_ctors := [otree_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition otree_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [otree_body];
     ind_universes := Polymorphic_ctx ([nAnon], UnivConstraintSet.empty);
     ind_variance := None |}.

Definition env_otree : global_declarations := (otree_kn, InductiveDecl otree_mdecl) :: ro_env.

Lemma otree_cont : cont_okb env_otree.
Proof. vm_compute. reflexivity. Qed.

Lemma otree_shape_auto {cf : checker_flags} univs retro :
  GMB.nested_shape (g:=genv_of ro_env) univs retro otree_kn otree_mdecl ro_env.
Proof. apply (nested_shape_auto univs retro _ _ _ otree_cont). vm_compute. reflexivity. Qed.

(** ** The real [prod] and [branch] do not register guard-free

    [prod@{v0 v1}] has parameters [Type@{v0}], [Type@{v1}] and sort
    [Type@{max(v0,v1)}]: at either family position the other parameter's
    sort and the family's sort have a level different from the block's at
    some valuation (the [qsortsb]/[pi_okb] checks).  [branch] has parameter
    [Type@{PA210}] and sort [max(Set,186,801,802)], levels equal only under
    the environment's constraints, and its field
    [list (context_decl (up term))] nests the parameter under two
    containers (the [body_okF] check).  Both are variants: they are
    refused for their levels and field shapes, not for [block_noocc]. *)
Definition rp_env : global_declarations := Eval vm_compute in firstn 1 (from_name "prod" el_rest_b).
Lemma rp_env_eq : rp_env = firstn 1 (from_name "prod" el_rest_b).
Proof. vm_compute. reflexivity. Qed.

(** Run 262: with the parameter sorts and the family's leaf sort only
    below the container's sort ([lvl_leb]), [prod] registers at its first
    parameter; the use site checks the converse under the constraints. *)
Lemma rp_reg : match rp_env with
  | (kn, InductiveDecl md) :: _ => block_noocc kn md && famc_okb kn md 0 1 (ce_okb [] (blk_sort md)) (blk_sort md) &&
      famc_okb kn md 1 0 (ce_okb [] (blk_sort md)) (blk_sort md)
  | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma rp_cs : map (fun c => (c.(ce_p1), c.(ce_nq))) (cs_of rp_env) = [(0, 1); (1, 0)].
Proof. vm_compute. reflexivity. Qed.

Definition rb_env : global_declarations := Eval vm_compute in firstn 1 (from_name "branch" el_rest_b).
Lemma rb_env_eq : rb_env = firstn 1 (from_name "branch" el_rest_b).
Proof. vm_compute. reflexivity. Qed.

Lemma rb_noreg : match rb_env with
  | (kn, InductiveDecl md) :: _ => block_noocc kn md && negb (famc_okb kn md 0 0 (ce_okb [] (blk_sort md)) (blk_sort md))
  | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

End ModelContNooccTests.
