From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Generic checking of nonuniform parameters. Reuse the existing recursive
    inspection and abstraction policies, but quantify the remaining parameters
    before inspecting an opened constructor. Padding skips their actual values
    in the existing full-substitution callback. All recursive openings use this
    policy as well. Only the typed instance
    ([TemplateNestedPositivityTypedGeneric]) is executable: the raw untyped
    abstraction worker no longer exists upstream. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConstructorReadback TemplateDirectInductive TemplateNestedPositivityChecker.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition nested_template_generic_source md nrec abstracted :=
 let params := direct_smash_context [] md.(Ast.Env.ind_params) in
 let remaining := (#|params| - nrec)%nat in
 TemplateSyntaxSharing.shared_lift remaining 0 (template_products (firstn remaining params) abstracted).

Definition nested_generic_constructor_search (search : nested_constructor_search) : nested_constructor_search :=
 fun ind marker md nrec formal source check =>
 search ind marker md nrec formal source
   (fun abstracted => check (nested_template_generic_source md nrec abstracted)).
