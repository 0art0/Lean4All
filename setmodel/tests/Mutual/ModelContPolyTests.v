(* Distributed under the terms of the MIT license. *)
(** Run 256: universe-polymorphic containers.  The REAL quoted [list] of
    the elaborated [typing] environment ([el_rest_b] of
    [NestedMvpElabTests], polymorphic with parameter sort [Type@{lvar 0}]
    and block sort [max(Set, lvar 0)]) registers as a container: the
    sort checks compare levels by [lvl_eqb] instead of syntactic
    equality of sorts. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShape.
Local Open Scope bs_scope.

Module ModelContPolyTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Set Default Goal Selector "!".

(** The suffix of the quoted environment that starts at a given name. *)
Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

(** The declaration of [list] in the quoted environment (it mentions no
    other declaration), evaluated once; [rl_env_eq] certifies the value. *)
Definition rl_env : global_declarations := Eval vm_compute in firstn 1 (from_name "list" el_rest_b).
Lemma rl_env_eq : rl_env = firstn 1 (from_name "list" el_rest_b).
Proof. vm_compute. reflexivity. Qed.
Definition rl_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "list").

Definition lv0 : sort := sType (Universe.of_level (Level.lvar 0)).

(** The real [list] is polymorphic; its block sort [max(Set, lvar 0)] is
    syntactically different from its parameter sort [Type@{lvar 0}] and
    has the same level. *)
Lemma rl_poly : match rl_env with
  | (kn, InductiveDecl md) :: _ =>
      (kn == rl_kn) &&
      match md.(ind_universes) with Polymorphic_ctx _ => true | _ => false end &&
      (map decl_type md.(ind_params) == [tSort lv0]) &&
      forallb (fun i => negb (i.(ind_sort) == lv0) && lvl_eqb i.(ind_sort) lv0) md.(ind_bodies)
  | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

(** It registers, at its parameter, with no index. *)
Lemma rl_cs : map (fun c => (c.(ce_kn), c.(ce_p1), c.(ce_nq))) (cs_of rl_env) = [(rl_kn, 0, 0)].
Proof. vm_compute. reflexivity. Qed.

Lemma rl_cont : cont_okb rl_env.
Proof. vm_compute. reflexivity. Qed.

(** The semantic payoff: the real [list] is a container of the model of its
    environment (its [ccomp] at level [lvl (sub u v) (ce_s0 c)] and the
    smallness of its fibres, for every instance [u]). *)
Lemma rl_cont_ok c cs : cs_of rl_env = c :: cs -> cont_ok (fun _ => True) (genv_of rl_env) c.
Proof. intros e. pose proof (cs_env rl_env rl_cont) as h. rw e in h. exact (fst h). Qed.

(** ** T2: a universe-polymorphic nested block over the real [list]

    [prose@{u} : Type@{u}] with [pnode : list@{u} prose@{u} -> prose@{u}]:
    the container [list] is used at the instance [[u]], where its block
    sort [max(Set, lvar 0)] has the level of [Type@{u}] for every
    valuation; the block itself is polymorphic. *)
Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition prose_kn : kername := (MPfile ["SetModelR256"], "prose").
Definition prose_ind : inductive := mkInd prose_kn 0.
Definition pu : Instance.t := [Universe.of_level (Level.lvar 0)].
Definition prose_node : constructor_body :=
  {| cstr_name := "pnode";
     cstr_args := [vass (bn "ts") lv0 (tInd (mkInd rl_kn 0) pu [tInd prose_ind pu []])];
     cstr_indices := []; cstr_type := tSort lv0; cstr_arity := 1 |}.
Definition prose_body : one_inductive_body :=
  {| ind_name := "prose"; ind_indices := []; ind_sort := lv0;
     ind_type := tSort lv0; ind_type_sort := Sort.super lv0;
     ind_kelim := Some IntoAny; ind_ctors := [prose_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition prose_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [prose_body];
     ind_universes := Polymorphic_ctx ([nAnon], UnivConstraintSet.empty);
     ind_variance := None |}.

Definition env_prose : global_declarations := (prose_kn, InductiveDecl prose_mdecl) :: rl_env.

Lemma prose_cont : cont_okb env_prose.
Proof. vm_compute. reflexivity. Qed.

Lemma prose_shape_auto {cf : checker_flags} univs retro :
  GMB.nested_shape (g:=genv_of rl_env) univs retro prose_kn prose_mdecl rl_env.
Proof. apply (nested_shape_auto univs retro _ _ _ prose_cont). vm_compute. reflexivity. Qed.

End ModelContPolyTests.
