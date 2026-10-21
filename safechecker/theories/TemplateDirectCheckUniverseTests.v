(* Distributed under the terms of the MIT license. *)
(** Instance decisions exercise the universe graph with concrete metadata.
    Constant execution also checks lookup, arity and universe substitution. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion TemplateDirectCheck.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope string_scope.

Definition direct_universe_kn := (MPfile [], "DirectUniverseTest").
Definition direct_universe_u := Universe.make (Level.level "u", 0).
Definition direct_universe_v := Universe.make (Level.level "v", 0).
Definition direct_universe_var := Universe.make (Level.lvar 0, 0).
Definition direct_universe_levels :=
  LevelSet.add Level.lzero (LevelSet.singleton (Level.level "u")).
Definition direct_universe_poly required := Polymorphic_ctx ([nAnon], required).
Definition direct_universe_decl univs : Ast.Env.global_declarations :=
  [(direct_universe_kn, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tSort (Sort.sType direct_universe_var);
       Ast.Env.cst_body := None; Ast.Env.cst_universes := univs;
       Ast.Env.cst_relevance := Relevant |})].
Definition direct_universe_run univs inst :=
  direct_constant (direct_universe_decl univs)
    (direct_instanceb direct_universe_levels UnivConstraintSet.empty) direct_universe_kn inst.

Ltac direct_constant_compute :=
  unfold direct_universe_run, direct_constant;
  match goal with |- p_ret ?computed ↦ ?expected =>
    let same := fresh "same" in
    assert (same : computed = expected) by (apply eqb_eq; vm_compute; reflexivity);
    rw same; apply hasdef_ret
  end.

Example direct_constant_instantiates_universe :
  direct_universe_run (direct_universe_poly UnivConstraintSet.empty) [direct_universe_u] ↦
    Some (Ast.tSort (Sort.sType direct_universe_u)).
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_missing_instance :
  direct_universe_run (direct_universe_poly UnivConstraintSet.empty) [] ↦ None.
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_extra_instance :
  direct_universe_run Monomorphic_ctx [direct_universe_u] ↦ None.
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_undeclared_level :
  direct_universe_run (direct_universe_poly UnivConstraintSet.empty) [direct_universe_v] ↦ None.
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_missing_declaration :
  direct_constant [] (direct_instanceb direct_universe_levels UnivConstraintSet.empty)
    direct_universe_kn [] ↦ None.
Proof. direct_constant_compute. Qed.

Definition direct_universe_required :=
  UnivConstraintSet.singleton ((Universe.make LevelExpr.set), ConstraintType.Eq, direct_universe_var).
Definition direct_universe_equality :=
  UnivConstraintSet.singleton ((Universe.make LevelExpr.set), ConstraintType.Eq, direct_universe_u).

Example direct_instance_rejects_unentailed_constraint :
  direct_instanceb direct_universe_levels UnivConstraintSet.empty
    (direct_universe_poly direct_universe_required) [direct_universe_u] = false.
Proof. vm_compute. reflexivity. Qed.

Example direct_instance_accepts_entailed_constraint :
  direct_instanceb direct_universe_levels direct_universe_equality
    (direct_universe_poly direct_universe_required) [direct_universe_u] = true.
Proof. vm_compute. reflexivity. Qed.

Example direct_constant_rejects_unentailed_constraint :
  direct_universe_run (direct_universe_poly direct_universe_required) [direct_universe_u] ↦ None.
Proof. direct_constant_compute. Qed.
