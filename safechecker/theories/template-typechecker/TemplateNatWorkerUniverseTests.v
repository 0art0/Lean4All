(* Distributed under the terms of the MIT license. *)
(** Operational universe-validation controls. These do not assert that a
    fixture has been accepted by the global declaration checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes BasicAst.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectEnvCheck TemplateNatWorkerEquation.
From Partial Require Import Partial.

Definition worker_empty_universes : ContextSet.t := (LevelSet.empty,UnivConstraintSet.empty).
Definition worker_probe_key : kername := (MPfile [],"WorkerUniverseProbe").
Definition worker_probe_universes := Polymorphic_ctx ([nNamed "u"],UnivConstraintSet.empty).
Definition worker_probe_type := Ast.tSort Sort.type1.
Definition worker_probe_constant : Ast.Env.constant_body :=
 {| Ast.Env.cst_type := worker_probe_type; Ast.Env.cst_body := None;
    Ast.Env.cst_universes := worker_probe_universes;
    Ast.Env.cst_relevance := Relevant; Ast.Env.cst_quot := None; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |}.
Definition worker_probe_declarations := [(worker_probe_key,Ast.Env.ConstantDecl worker_probe_constant)].
Definition worker_type1_instance := [Universe.make LevelExpr.type1].
Definition worker_ambient_instance :=
 direct_instanceb (direct_ext_levels worker_empty_universes Monomorphic_ctx)
  (direct_ext_constraints worker_empty_universes Monomorphic_ctx).

Example worker_zero_level_is_available :
 LevelSet.mem Level.lzero (direct_ext_levels worker_empty_universes Monomorphic_ctx) = true.
Proof. vm_compute; reflexivity. Qed.
Example worker_type1_instance_is_valid : worker_ambient_instance worker_probe_universes worker_type1_instance = true.
Proof. vm_compute; reflexivity. Qed.
Example worker_raw_exported_levels_are_insufficient :
 direct_instanceb (fst worker_empty_universes) (snd worker_empty_universes)
  worker_probe_universes worker_type1_instance = false.
Proof. vm_compute; reflexivity. Qed.
Example worker_polymorphic_constant_infers :
 direct_constant worker_probe_declarations worker_ambient_instance worker_probe_key worker_type1_instance
  ↦ Some (Ast.subst_instance_constr worker_type1_instance worker_probe_type).
Proof. unfold direct_constant; vm_compute; apply hasdef_ret. Qed.
Example worker_unavailable_level_is_rejected :
 worker_ambient_instance worker_probe_universes [Universe.of_level (Level.lvar 0)] = false.
Proof. vm_compute; reflexivity. Qed.
Example worker_unavailable_instance_refuses_constant :
 direct_constant worker_probe_declarations worker_ambient_instance worker_probe_key
  [Universe.of_level (Level.lvar 0)] ↦ None.
Proof. unfold direct_constant; vm_compute; apply hasdef_ret. Qed.
Example worker_wrong_instance_arity_is_rejected :
 worker_ambient_instance worker_probe_universes [] = false.
Proof. vm_compute; reflexivity. Qed.
