(* Distributed under the terms of the MIT license. *)
(** Generic checking of nonuniform parameters. Reuse the existing recursive
    inspection and abstraction policies, but quantify the remaining parameters
    before inspecting an opened constructor. Padding skips their actual values
    in the existing full-substitution callback. All recursive openings use this
    policy as well. Declarative and typed correspondence remain to be proved. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConstructorReadback TemplateDirectProjectionFields
 TemplateNestedPositivity TemplateNestedPositivityExhaustive PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.

Definition nested_template_generic_source md nrec abstracted :=
 let params := direct_smash_context [] md.(Ast.Env.ind_params) in
 let remaining := (#|params| - nrec)%nat in
 Ast.lift remaining 0 (template_products (firstn remaining params) abstracted).

Definition nested_generic_constructor_search (search : nested_constructor_search) : nested_constructor_search :=
 fun ind marker md nrec formal source check =>
 search ind marker md nrec formal source
   (fun abstracted => check (nested_template_generic_source md nrec abstracted)).

Definition nested_direct_constructor_search : nested_constructor_search :=
 fun ind marker md nrec formal source check =>
 nested_template_call (nt_abstract ind marker (nested_template_instance md) nrec formal source)
   (fun result => match result with None => o_ret false | Some abstracted => check abstracted end).

Definition nested_generic_body_with declarations kn instance arities search
 (request : nested_template_request) :
 orec nested_template_request nested_template_response (nested_template_response request) :=
 match request as q return orec nested_template_request nested_template_response (nested_template_response q) with
 | nt_argument heads depth t => nested_exhaustive_argument_body_with declarations kn instance arities
     (nested_generic_constructor_search search) heads depth t
 | nt_constructor heads depth head u reduce t =>
     nested_template_constructor_body declarations kn heads depth head u reduce t
 | nt_abstract owner marker u nrec parameters t =>
     nested_template_abstraction_body declarations owner marker u nrec parameters t
 | nt_uniform args parameters =>
     nested_template_uniform_body declarations args parameters
 | nt_fresh candidate heads args sources =>
     nested_template_fresh_body declarations kn candidate heads args sources
 end.
Definition nested_generic_body declarations kn instance arities :=
 nested_generic_body_with declarations kn instance arities
   nested_direct_constructor_search.
Definition template_nested_generic declarations kn instance arities :=
 computational_pfix (nested_generic_body declarations kn instance arities).
Definition template_nested_generic_argument declarations kn instance arities depth t :=
 template_nested_generic declarations kn instance arities (nt_argument [] depth t).

Lemma template_nested_generic_graph_value declarations kn instance arities q result :
 graph (nested_generic_body declarations kn instance arities) q result ->
 template_nested_generic declarations kn instance arities q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.
