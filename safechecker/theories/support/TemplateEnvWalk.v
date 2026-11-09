(* Distributed under the terms of the MIT license. *)
(** * Walking a Template global environment

    The input is unannotated Template syntax: a list of declarations in
    MetaRocq's order, most recent first.  The output is a PCUIC environment
    carrying [on_global_env], which is what [wf] is, together with a readback
    relating every checked declaration to the Template declaration it came
    from.  Nothing is assumed about the input.

    A declaration is checked in the environment that the declarations AFTER it
    in the list have built, which is what [on_global_decls] demands, so the
    walk recurses on the tail first.  The walk itself knows nothing about how
    one declaration is checked: the constant and inductive checkers are
    arguments, and so is the relation [adapt] that says what a checked term is
    allowed to change about its input.  That keeps this file independent of
    the elaborator, which has its own stack of assumptions.

    The readback is stated in Template syntax on both sides: a checked PCUIC
    declaration is sent back by [trans_global_decl] and compared with the
    input, so nothing here speaks about annotations. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Readback at the declaration level

    Every field is compared with the corresponding field of the input, the
    terms by [adapt] and everything else by equality.  [adapt] is the term
    search's own readback relation when the checker below is the elaborator,
    and plain equality would do for a checker that changes nothing. *)
Section Readback.
Context (adapt : Ast.term -> Ast.term -> Type).

Definition option_adaptation (raw t : option Ast.term) : Type :=
  match raw, t with
  | None, None => unit
  | Some r, Some b => adapt r b
  | _, _ => False
  end.

Definition decl_adaptation (raw d : Ast.Env.context_decl) : Type :=
  (raw.(TemplateBasicAst.decl_name) = d.(TemplateBasicAst.decl_name)) ×
  option_adaptation raw.(TemplateBasicAst.decl_body) d.(TemplateBasicAst.decl_body) ×
  adapt raw.(TemplateBasicAst.decl_type) d.(TemplateBasicAst.decl_type).

Definition context_adaptation (raw d : Ast.Env.context) : Type :=
  All2 decl_adaptation raw d.

Definition constructor_adaptation (raw d : Ast.Env.constructor_body) : Type :=
  (raw.(Ast.Env.cstr_name) = d.(Ast.Env.cstr_name)) ×
  context_adaptation raw.(Ast.Env.cstr_args) d.(Ast.Env.cstr_args) ×
  All2 adapt raw.(Ast.Env.cstr_indices) d.(Ast.Env.cstr_indices) ×
  adapt raw.(Ast.Env.cstr_type) d.(Ast.Env.cstr_type) ×
  (raw.(Ast.Env.cstr_arity) = d.(Ast.Env.cstr_arity)).

Definition projection_adaptation (raw d : Ast.Env.projection_body) : Type :=
  (raw.(Ast.Env.proj_name) = d.(Ast.Env.proj_name)) ×
  (raw.(Ast.Env.proj_relevance) = d.(Ast.Env.proj_relevance)) ×
  adapt raw.(Ast.Env.proj_type) d.(Ast.Env.proj_type).

Definition one_inductive_adaptation (raw d : Ast.Env.one_inductive_body) : Type :=
  (raw.(Ast.Env.ind_name) = d.(Ast.Env.ind_name)) ×
  context_adaptation raw.(Ast.Env.ind_indices) d.(Ast.Env.ind_indices) ×
  (raw.(Ast.Env.ind_sort) = d.(Ast.Env.ind_sort)) ×
  adapt raw.(Ast.Env.ind_type) d.(Ast.Env.ind_type) ×
  (raw.(Ast.Env.ind_kelim) = d.(Ast.Env.ind_kelim)) ×
  All2 constructor_adaptation raw.(Ast.Env.ind_ctors) d.(Ast.Env.ind_ctors) ×
  All2 projection_adaptation raw.(Ast.Env.ind_projs) d.(Ast.Env.ind_projs) ×
  (raw.(Ast.Env.ind_relevance) = d.(Ast.Env.ind_relevance)).

Definition mutual_inductive_adaptation (raw d : Ast.Env.mutual_inductive_body) : Type :=
  (raw.(Ast.Env.ind_finite) = d.(Ast.Env.ind_finite)) ×
  (raw.(Ast.Env.ind_npars) = d.(Ast.Env.ind_npars)) ×
  context_adaptation raw.(Ast.Env.ind_params) d.(Ast.Env.ind_params) ×
  All2 one_inductive_adaptation raw.(Ast.Env.ind_bodies) d.(Ast.Env.ind_bodies) ×
  (raw.(Ast.Env.ind_universes) = d.(Ast.Env.ind_universes)) ×
  (raw.(Ast.Env.ind_variance) = d.(Ast.Env.ind_variance)).

Definition constant_adaptation (raw d : Ast.Env.constant_body) : Type :=
  adapt raw.(Ast.Env.cst_type) d.(Ast.Env.cst_type) ×
  option_adaptation raw.(Ast.Env.cst_body) d.(Ast.Env.cst_body) ×
  (raw.(Ast.Env.cst_universes) = d.(Ast.Env.cst_universes)) ×
  (raw.(Ast.Env.cst_relevance) = d.(Ast.Env.cst_relevance)) ×
  (raw.(Ast.Env.cst_quot) = d.(Ast.Env.cst_quot)).

Definition global_decl_adaptation (raw d : Ast.Env.global_decl) : Type :=
  match raw, d with
  | Ast.Env.ConstantDecl a, Ast.Env.ConstantDecl b => constant_adaptation a b
  | Ast.Env.InductiveDecl a, Ast.Env.InductiveDecl b => mutual_inductive_adaptation a b
  | _, _ => False
  end.

End Readback.

(** The universe declaration a Template declaration carries. *)
Definition raw_universes_decl (d : Ast.Env.global_decl) : universes_decl :=
  match d with
  | Ast.Env.ConstantDecl c => c.(Ast.Env.cst_universes)
  | Ast.Env.InductiveDecl m => m.(Ast.Env.ind_universes)
  end.
