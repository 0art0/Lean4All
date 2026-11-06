(* Distributed under the terms of the MIT license. *)
(** Rocq-style nonuniform opening: instantiate the uniform prefix and retain
    changing parameters abstract. The typed abstraction provider classifies
    source terms before traversal and uses typed, proof-irrelevant uniformity;
    neither its preferred branch nor fallback is replaced by raw abstraction.

    This partial validation is applied after declaration typing. It strengthens
    acceptance; it does not assert general termination or equivalence of the
    older comparison-positivity relation with this policy. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker TemplateIndCheck TemplateConversion TemplateNestedPositivityTypedChecker TemplateNestedGenericPositivity PartialFixpoint.
From Partial Require Import Util Partial PFix.

Definition nested_typed_generic_body declarations environment kn instance arities
 (request : nested_template_request) :
 orec nested_template_request nested_template_response (nested_template_response request) :=
 let declared := nested_declared_set declarations in
 match request as q return orec nested_template_request nested_template_response
   (nested_template_response q) with
 | nt_argument heads bound rec depth t => nested_exhaustive_argument_body_with declarations declared kn instance arities
     (nested_generic_constructor_search (nested_typed_constructor_search declarations environment)) heads bound rec depth t
 | nt_constructor heads bound rec depth head u reduce t =>
     nested_template_constructor_body declarations declared kn heads bound rec depth head u reduce t
 | nt_fresh candidate heads args sources =>
     nested_template_fresh_body declarations kn candidate heads args sources
 | nt_abstract _ _ _ _ _ _ => o_ret None
 | nt_uniform _ _ => o_ret false
 end.
Definition template_nested_typed_generic declarations environment kn instance arities :=
 computational_pfix (nested_typed_generic_body declarations environment kn instance arities).

Fixpoint nested_typed_generic_constructors declarations environment kn md arities i
 (constructors : list Ast.Env.constructor_body) : partial bool :=
 match constructors with
 | [] => p_ret true
 | cd :: rest => p_bind
     (template_nested_typed_generic declarations environment kn (nested_template_instance md) arities
       (nt_constructor [] None [] 0 (mkInd kn i) (nested_template_instance md) false
         (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0 (nested_template_instance md) cd.(Ast.Env.cstr_type))))
     (fun accepted => if accepted then
       nested_typed_generic_constructors declarations environment kn md arities i rest else p_ret false)
 end.
Fixpoint nested_typed_generic_bodies declarations environment kn md arities i
 (bodies : list Ast.Env.one_inductive_body) : partial bool :=
 match bodies with
 | [] => p_ret true
 | body :: rest => p_bind
     (nested_typed_generic_constructors declarations environment kn md arities i body.(Ast.Env.ind_ctors))
     (fun accepted => if accepted then
       nested_typed_generic_bodies declarations environment kn md arities (S i) rest else p_ret false)
 end.
Definition nested_typed_generic_block declarations environment kn md :=
 nested_typed_generic_bodies declarations environment kn md
   (map (fun body => (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices))%nat)
     md.(Ast.Env.ind_bodies)) 0 md.(Ast.Env.ind_bodies).

(** Check against the original prefix of each already typed declaration. *)
Fixpoint nested_typed_generic_declarations environment (ds : Ast.Env.global_declarations) : partial bool :=
 match ds with
 | [] => p_ret true
 | (kn, decl) :: prefix => p_bind (nested_typed_generic_declarations environment prefix)
     (fun accepted => if accepted then
       match decl with
       | Ast.Env.ConstantDecl _ => p_ret true
       | Ast.Env.InductiveDecl md => nested_typed_generic_block prefix environment kn md
       end
       else p_ret false)
 end.
Definition nested_typed_generic_environment (env : Ast.Env.global_env) :=
 nested_typed_generic_declarations
   {| nested_global_constraints := env.(Ast.Env.universes).2;
      nested_retroknowledge := env.(Ast.Env.retroknowledge) |} env.(Ast.Env.declarations).
