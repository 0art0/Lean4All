(* Distributed under the terms of the MIT license. *)
(** Recursive positivity with the certified preferred-abstraction fallback.
    All opening restrictions and reduction guards are shared with the original
    worker. Candidate alternatives are inspected recursively by this worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivityReduction TemplateNestedPositivity TemplateNestedPositivityCandidateSearch
 TemplateNestedPositivityAbstractionCandidates PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.
(** Parameterize only the constructor-abstraction policy. Both policies use
    the same container guards, prefix enumeration, and field inspection. *)
Definition nested_constructor_search:=inductive->inductive->Ast.Env.mutual_inductive_body->
 nat->list Ast.term->Ast.term->
 (Ast.term->orec nested_template_request nested_template_response bool)->
 orec nested_template_request nested_template_response bool.
Definition nested_reduction_constructor_search declarations kn instance arities:nested_constructor_search:=
 fun ind marker md nrec formal source check=>nested_candidate_preferred declarations kn instance arities
   ind marker(nested_template_instance md)nrec formal source check.
Fixpoint nested_exhaustive_constructors_with (search:nested_constructor_search) heads bound rec depth ind marker u md nrec actual sources :
 orec nested_template_request nested_template_response bool :=
 match sources with
 | []=>o_ret true
 | source::sources=>
   let formal:=firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))) in
   orec_bind(search ind marker md nrec formal source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret))
     (fun accepted=>if accepted then nested_exhaustive_constructors_with search
        heads bound rec depth ind marker u md nrec actual sources else o_ret false)
 end.
Fixpoint nested_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates :
 orec nested_template_request nested_template_response bool :=
 match candidates with
 | [] => o_ret false
 | nrec :: candidates =>
   orec_bind (nested_exhaustive_constructors_with search heads bound rec depth ind marker u md nrec actual sources)
    (fun accepted => if accepted then o_ret true else
      nested_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates)
 end.

Definition nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args :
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
       nested_exhaustive_prefixes_with search heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd name 0) u md actual sources
         (seq nrec (S (nested_template_uniform_bound md) - nrec)))
     else o_ret false
     else o_ret false
   else o_ret false
 end.

Definition nested_exhaustive_argument_body_with declarations declared kn block_instance arities search heads bound rec depth t :
 orec nested_template_request nested_template_response (bool) :=
if nested_template_absent kn depth t then o_ret true else
   match t with
   | Ast.tProd _ A B => if nested_template_absent kn depth A
     then nested_template_call (nt_argument heads bound (nested_template_recursive_in declared A :: rec) (S depth) B) o_ret else o_ret false
   | Ast.tLetIn _ b _ B => nested_template_call (nt_argument heads bound rec depth (Ast.subst0 [b] B)) o_ret
   | _ =>
     let '(head,args) := AstUtils.decompose_app t in
     match head with
     | Ast.tInd ind u =>
       if existsb (fun h => eqb h (ind,u)) heads then
         o_ret (forallb (nested_template_absent kn depth) args)
       else if eqb ind.(inductive_mind) kn then
         o_ret (direct_positive_occurrence kn block_instance arities t &&
           forallb (nested_template_absent kn depth) args)
       else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
     | _ => match nested_inspection_reduct declarations kn heads t with
       | Some reduct => nested_template_call (nt_argument heads bound rec depth reduct) o_ret
       | None => o_ret false end
     end
   end.

Definition nested_exhaustive_constructors declarations kn instance arities:=
 nested_exhaustive_constructors_with(nested_reduction_constructor_search declarations kn instance arities).
Definition nested_exhaustive_prefixes declarations kn instance arities:=
 nested_exhaustive_prefixes_with(nested_reduction_constructor_search declarations kn instance arities).
Definition nested_exhaustive_open declarations kn instance arities:=
 nested_exhaustive_open_with declarations kn(nested_reduction_constructor_search declarations kn instance arities).
Definition nested_exhaustive_argument_body declarations declared kn instance arities:=
 nested_exhaustive_argument_body_with declarations declared kn instance arities
   (nested_reduction_constructor_search declarations kn instance arities).

Definition nested_exhaustive_body declarations kn instance arities:
 forall request:nested_template_request,orec nested_template_request nested_template_response(nested_template_response request):=
 let declared:=nested_declared_set declarations in fun request=>
 match request as q return orec nested_template_request nested_template_response(nested_template_response q) with
 | nt_argument heads bound rec depth t=>nested_exhaustive_argument_body declarations declared kn instance arities heads bound rec depth t
 | nt_constructor heads bound rec depth head u reduce t=>nested_template_constructor_body declarations declared kn heads bound rec depth head u reduce t
 | nt_abstract owner marker u nrec parameters t=>o_lift(template_nested_positivity declarations kn instance arities(nt_abstract owner marker u nrec parameters t))
 | nt_uniform args parameters=>o_lift(template_nested_positivity declarations kn instance arities(nt_uniform args parameters))
 | nt_fresh candidate heads args sources=>o_lift(template_nested_positivity declarations kn instance arities(nt_fresh candidate heads args sources))
 end.
Definition template_nested_exhaustive declarations kn instance arities :=
 computational_pfix(nested_exhaustive_body declarations kn instance arities).
Definition template_nested_exhaustive_argument declarations kn instance arities rec depth t:=
 template_nested_exhaustive declarations kn instance arities(nt_argument [] None rec depth t).
Definition template_nested_exhaustive_constructor declarations kn instance arities i t:=
 template_nested_exhaustive declarations kn instance arities(nt_constructor [] None [] 0(mkInd kn i)instance false t).

Lemma template_nested_exhaustive_graph_value declarations kn instance arities q result :
 graph(nested_exhaustive_body declarations kn instance arities)q result ->
 template_nested_exhaustive declarations kn instance arities q ↦ result.
Proof. apply(proj1(computational_pfix_graph_iff _ _ _)). Qed.
Fixpoint nested_exhaustive_check_constructors declarations kn md arities i
 (constructors : list Ast.Env.constructor_body) : partial bool :=
 match constructors with
 | [] => p_ret true
 | cd :: constructors =>
   p_bind (template_nested_exhaustive_constructor declarations kn (nested_template_instance md)
     arities i (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0
       (nested_template_instance md) cd.(Ast.Env.cstr_type))) (fun accepted =>
     if accepted then nested_exhaustive_check_constructors declarations kn md arities i constructors
     else p_ret false)
 end.
Fixpoint nested_exhaustive_check_bodies declarations kn md arities i
 (bodies : list Ast.Env.one_inductive_body) : partial bool :=
 match bodies with
 | [] => p_ret true
 | body :: bodies =>
   p_bind (nested_exhaustive_check_constructors declarations kn md arities i body.(Ast.Env.ind_ctors))
    (fun accepted => if accepted then
       nested_exhaustive_check_bodies declarations kn md arities (S i) bodies
     else p_ret false)
 end.
Definition template_nested_exhaustive_block declarations kn md :=
 nested_exhaustive_check_bodies declarations kn md
  (map (fun body => (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices))%nat)
    md.(Ast.Env.ind_bodies)) 0 md.(Ast.Env.ind_bodies).

Lemma nested_exhaustive_check_constructors_accept declarations kn md arities i constructors :
 All (fun cd => template_nested_exhaustive_constructor declarations kn (nested_template_instance md)
   arities i (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0
     (nested_template_instance md) cd.(Ast.Env.cstr_type)) ↦ true) constructors ->
 nested_exhaustive_check_constructors declarations kn md arities i constructors ↦ true.
Proof.
 intro executions. induction executions; cbn [nested_exhaustive_check_constructors].
 - apply hasdef_ret.
 - eapply hasdef_bind; [exact p|exact IHexecutions].
Qed.
