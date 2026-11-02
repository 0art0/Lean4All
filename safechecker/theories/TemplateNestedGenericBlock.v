(* Distributed under the terms of the MIT license. *)
(** Check every constructor with the generic residual-parameter policy. Inputs
    are named constructor types, grouped in mutual-body order. This is a partial
    validation pass: unsuccessful or unfinished computation gives no certificate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity TemplateNestedGenericPositivity.
From Partial Require Import Partial.

Fixpoint template_nested_generic_constructors declarations kn instance arities i
 (constructors : list Ast.term) : partial bool :=
 match constructors with
 | [] => p_ret true
 | source :: rest =>
   p_bind (template_nested_generic declarations kn instance arities
     (nt_constructor [] 0 (mkInd kn i) instance false source))
     (fun accepted => if accepted then
       template_nested_generic_constructors declarations kn instance arities i rest
       else p_ret false)
 end.
Fixpoint template_nested_generic_bodies declarations kn instance arities start
 (bodies : list (list Ast.term)) : partial bool :=
 match bodies with
 | [] => p_ret true
 | constructors :: rest =>
   p_bind (template_nested_generic_constructors declarations kn instance arities start constructors)
     (fun accepted => if accepted then
       template_nested_generic_bodies declarations kn instance arities (S start) rest
       else p_ret false)
 end.
Definition template_nested_generic_block declarations kn instance arities bodies :=
 template_nested_generic_bodies declarations kn instance arities 0 bodies.
