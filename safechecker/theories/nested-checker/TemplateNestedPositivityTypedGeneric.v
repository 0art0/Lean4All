From MetaRocq.Template Require Import TemplateSyntaxSharing.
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
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker TemplateDirectPositivity TemplateIndCheck TemplateConversion TemplateNestedPositivityTypedChecker TemplateNestedGenericPositivity.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.

(** The generic traversal. Its constructor search
    ([nested_generic_constructor_search]) already closes every nonuniform
    parameter by a product and lifts the result past them
    ([nested_template_generic_source]), so the nonuniform parameters stay
    abstract: substituting all actual parameters into that source only
    instantiates the uniform prefix, the nonuniform actual parameters being
    discarded by the lift. The opened constructor is therefore checked in the
    request context itself, as the generic specification [gpa_nested] states,
    rather than in the context of opened nonuniform parameters used by the
    public checker since 679ddfc41 (where the product would be checked under
    binders it never mentions). Apart from that, these are the public
    [nested_exhaustive_*_with] functions. *)
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Fixpoint nested_generic_exhaustive_constructors_with (search:nested_constructor_search) heads bound rec depth ind marker u md nrec actual sources :
 orec nested_template_request nested_template_response bool :=
 match sources with
 | []=>o_ret true
 | source::sources=>
   let formal:=firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))) in
   orec_bind(search ind marker md nrec formal source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (TemplateSyntaxSharing.shared_subst0(List.rev actual)(subst_instance u abstracted)))o_ret))
     (fun accepted=>if accepted then nested_generic_exhaustive_constructors_with search
        heads bound rec depth ind marker u md nrec actual sources else o_ret false)
 end.
Fixpoint nested_generic_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates :
 orec nested_template_request nested_template_response bool :=
 match candidates with
 | [] => o_ret false
 | nrec :: candidates =>
   orec_bind (nested_generic_exhaustive_constructors_with search heads bound rec depth ind marker u md nrec actual sources)
    (fun accepted => if accepted then o_ret true else
      nested_generic_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates)
 end.
Definition nested_generic_exhaustive_open_with declarations kn search heads bound rec depth ind u args :
 orec nested_template_request nested_template_response bool :=
 match template_inductive declarations ind with
 | None => o_ret false
 | Some (md,body) =>
   let actual := firstn md.(Ast.Env.ind_npars) args in
   let nrec := nested_template_prefix kn actual in
   let singleton := match md.(Ast.Env.ind_bodies) with [_] => true | _ => false end in
   if singleton && Nat.eqb ind.(inductive_ind) 0 && negb (eqb ind.(inductive_mind) kn) &&
     Nat.eqb md.(Ast.Env.ind_npars) (template_assumptions md.(Ast.Env.ind_params)) &&
     Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices)) &&
     nested_template_indices kn u md.(Ast.Env.ind_params) actual body.(Ast.Env.ind_indices) &&
     forallb (nested_template_absent kn depth) (skipn nrec args) &&
     Ast.closedn depth (Ast.mkApps (Ast.tInd ind u) args)
   then if nested_bound_admits bound (nested_boundary declarations ind u args) then
     if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then
     let sources := map (nested_template_source ind md) body.(Ast.Env.ind_ctors) in
     nested_template_call (nt_fresh (kn.1, (kn.2 ++ "_nested")%bs) heads args sources) (fun name =>
       nested_generic_exhaustive_prefixes_with search heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd name 0) u md actual sources
         (seq nrec (S (nested_template_uniform_bound md) - nrec)))
     else o_ret false
     else o_ret false
   else o_ret false
 end.
Definition nested_generic_exhaustive_argument_body_with declarations declared kn block_instance arities search heads bound rec depth t :
 orec nested_template_request nested_template_response (bool) :=
if nested_template_absent kn depth t then o_ret true else
   match t with
   | Ast.tProd _ A B => if nested_template_absent kn depth A
     then nested_template_call (nt_argument heads bound (nested_template_binder_flag_in declared rec A :: rec) (S depth) B) o_ret else o_ret false
   | Ast.tLetIn _ b _ B => nested_template_call (nt_argument heads bound rec depth (TemplateSyntaxSharing.shared_subst0 [b] B)) o_ret
   | _ =>
     let '(head,args) := AstUtils.decompose_app t in
     match head with
     | Ast.tInd ind u =>
       if existsb (fun h => eqb h (ind,u)) heads then
         o_ret (forallb (nested_template_absent kn depth) args)
       else if eqb ind.(inductive_mind) kn then
         o_ret (direct_positive_occurrence kn block_instance arities t &&
           forallb (nested_template_absent kn depth) args)
       else nested_generic_exhaustive_open_with declarations kn search heads bound rec depth ind u args
     | _ => match nested_inspection_reduct declarations kn heads t with
       | Some reduct => nested_template_call (nt_argument heads bound rec depth reduct) o_ret
       | None => o_ret false end
     end
   end.

Definition nested_typed_generic_body declarations environment kn instance arities
 (request : nested_template_request) :
 orec nested_template_request nested_template_response (nested_template_response request) :=
 let declared := nested_declared_set declarations in
 match request as q return orec nested_template_request nested_template_response
   (nested_template_response q) with
 | nt_argument heads bound rec depth t => nested_generic_exhaustive_argument_body_with declarations declared kn instance arities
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
