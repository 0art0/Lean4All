(* Distributed under the terms of the MIT license. *)
(** Inspection descent for the production typed checker. The opening edges
    record typed abstraction, including proof-irrelevant uniformity. Original
    helper termination is discharged separately; accessibility of these
    inspection edges is the remaining recursive premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityFresh TemplateNestedPositivityTotal TemplateNestedPositivityCandidateSearch
 TemplateNestedPositivityAbstractionCandidates TemplateNestedPositivityExhaustive
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates
 TemplateNestedPositivityTypedRawSoundness TemplateNestedPositivityTypedHelpersTotal
 TemplateNestedPositivityTypedExhaustive PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Inductive nested_typed_inspection_descent declarations constraints kn :
 nested_template_request -> nested_template_request -> Prop :=
| ntid_argument_product heads bound rec depth na A B :
 nested_template_absent kn depth (Ast.tProd na A B)=false ->
 nested_template_absent kn depth A=true ->
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound (nested_template_recursive declarations A :: rec) (S depth) B)
   (nt_argument heads bound rec depth (Ast.tProd na A B))
| ntid_argument_let heads bound rec depth na b A B :
 nested_template_absent kn depth (Ast.tLetIn na b A B)=false ->
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound rec depth (Ast.subst0 [b] B))
   (nt_argument heads bound rec depth (Ast.tLetIn na b A B))
| ntid_argument_reduction heads bound rec depth t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_template_absent kn depth t=false ->
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound rec depth next) (nt_argument heads bound rec depth t)
| ntid_constructor_domain heads bound rec depth head u reduce na A B :
 nested_typed_inspection_descent declarations constraints kn (nt_argument heads bound rec depth A)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| ntid_constructor_body heads bound rec depth head u reduce na A B :
 nested_typed_inspection_descent declarations constraints kn (nt_constructor heads bound (nested_template_recursive declarations A :: rec) (S depth) head u reduce B)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| ntid_constructor_let heads bound rec depth head u reduce na b A B :
 nested_typed_inspection_descent declarations constraints kn
   (nt_constructor heads bound rec depth head u reduce (Ast.subst0 [b] B))
   (nt_constructor heads bound rec depth head u reduce (Ast.tLetIn na b A B))
| ntid_constructor_reduction heads bound rec depth head u t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_typed_inspection_descent declarations constraints kn (nt_constructor heads bound rec depth head u true next)
   (nt_constructor heads bound rec depth head u true t)
| ntid_nested heads bound rec depth t ind u args md body marker nrec source abstracted :
 nested_template_absent kn depth t=false ->
 AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 existsb(fun h=>eqb h (ind,u)) heads=false ->
 template_inductive declarations ind=Some(md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_bound_admits bound (nested_boundary declarations ind u args) ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 In source (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_typed_constructor_abstraction declarations constraints ind (mkInd marker 0) md nrec source abstracted ->
 nested_typed_inspection_descent declarations constraints kn
   (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) rec depth (mkInd marker 0) u true
     (Ast.subst0 (List.rev(firstn md.(Ast.Env.ind_npars) args)) (subst_instance u abstracted)))
   (nt_argument heads bound rec depth t).

Definition nested_typed_sources_ready declarations constraints kn : Type :=
 forall depth ind u args md body,
 template_inductive declarations ind=Some(md,body)->nested_raw_open_valid kn depth ind u args md body->
 forall marker nrec,
 All(fun source=>
   (exists output,nested_typed_abstraction declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ output)/\
   (exists outputs,nested_typed_candidates declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ outputs))
 (map(nested_template_source ind md)body.(Ast.Env.ind_ctors)).
Section Total.
Context(declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_typed_exhaustive_body declarations constraints kn instance arities.
Let search:=nested_typed_constructor_search declarations constraints.
Lemma nested_typed_fresh_total heads args sources candidate :
 exists marker,graph worker(nt_fresh candidate heads args sources)marker /\
 nested_template_freshb declarations kn marker heads args sources=true.
Proof.
 remember(nested_fresh_bound declarations kn heads args sources)as bound.
 assert(search_fresh:forall distance candidate,bound<nested_name_depth candidate+distance->
   exists marker,graph worker(nt_fresh candidate heads args sources)marker /\
   nested_template_freshb declarations kn marker heads args sources=true).
 { induction distance as[|distance ih];intros current remaining.
   - assert(fresh:nested_template_freshb declarations kn current heads args sources=true)
       by(apply nested_freshb_deeper;subst bound;lia).
     exists current. split;[|exact fresh]. apply orec_returns_graph.
     change(orec_returns worker(nested_template_fresh_body declarations kn current heads args sources)current).
     unfold nested_template_fresh_body. rw fresh. constructor.
   - destruct(nested_template_freshb declarations kn current heads args sources)eqn:fresh.
     + exists current. split;[|exact fresh]. apply orec_returns_graph.
       change(orec_returns worker(nested_template_fresh_body declarations kn current heads args sources)current).
       unfold nested_template_fresh_body. rw fresh. constructor.
     + destruct(ih(MPdot current.1 "_nested",current.2)(ltac:(cbn[nested_name_depth nested_module_depth fst];unfold nested_name_depth in remaining;lia)))
         as[marker[checked valid]]. exists marker. split;[|exact valid].
       apply orec_returns_graph.
       change(orec_returns worker(nested_template_fresh_body declarations kn current heads args sources)marker).
       unfold nested_template_fresh_body. rw fresh. eapply returns_call;[exact checked|constructor]. }
 apply(search_fresh(S bound)candidate). lia.
Qed.
Lemma nested_typed_constructors_total heads bound rec depth ind marker u md nrec actual sources
 (normal:All(fun source=>
   (exists output,nested_typed_abstraction declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ output)/\
   (exists outputs,nested_typed_candidates declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source ↦ outputs))sources)
 (fields:forall source,In source sources -> forall abstracted,
   nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted ->
   exists accepted,graph worker(nt_constructor((marker,u)::heads) bound rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted)))accepted) :
 exists accepted,orec_returns worker
   (nested_exhaustive_constructors_with search heads bound rec depth ind marker u md nrec actual sources)accepted.
Proof.
 induction normal as [|source sources [preferred enumeration] normal ih].
 - exists true. constructor.
 - destruct(nested_typed_candidate_preferred_total worker declarations (nested_typed_container_reader declarations constraints md) ind marker
     (nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))(firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret)preferred enumeration)
     as [accepted checked].
   + intros output abstracted. destruct(fields source(or_introl eq_refl)output abstracted)as[result inspected].
     exists result. eapply returns_call;[exact inspected|constructor].
   + destruct accepted.
     * destruct ih as [result continued].
       { intros child member output abstracted. apply(fields child(or_intror member)output abstracted). }
       exists result. cbn[nested_exhaustive_constructors_with].
       eapply orec_returns_bind;[exact checked|exact continued].
     * exists false. cbn[nested_exhaustive_constructors_with].
       eapply orec_returns_bind;[exact checked|constructor].
Qed.
Lemma nested_typed_prefixes_total heads bound rec depth ind marker u md actual sources candidates
 (terminates:forall nrec,In nrec candidates -> exists accepted,orec_returns worker
   (nested_exhaustive_constructors_with search heads bound rec depth ind marker u md nrec actual sources)accepted):
 exists accepted,orec_returns worker
   (nested_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates)accepted.
Proof.
 induction candidates as [|n candidates ih].
 - exists false. constructor.
 - destruct(terminates n(or_introl eq_refl))as[accepted tested]. destruct accepted.
   + exists true. cbn[nested_exhaustive_prefixes_with]. eapply orec_returns_bind;[exact tested|constructor].
   + destruct ih as [result continued].
     * intros k member. apply terminates. now right.
     * exists result. cbn[nested_exhaustive_prefixes_with]. eapply orec_returns_bind;[exact tested|exact continued].
Qed.
Context (sources_ready:nested_typed_sources_ready declarations constraints kn).

Lemma nested_typed_open_total heads bound rec depth t ind u args
 (present:nested_template_absent kn depth t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (inactive:existsb(fun h=>eqb h (ind,u)) heads=false)
 (children:forall child, nested_typed_inspection_descent declarations constraints kn child (nt_argument heads bound rec depth t) ->
   nested_inspection_request child -> exists result, graph worker child result) :
 exists result, orec_returns worker (nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args) result.
Proof.
 unfold nested_exhaustive_open_with.
 destruct(template_inductive declarations ind) as [[md body]|] eqn:declared; [|exists false; constructor].
 change(exists result, orec_returns worker
   (if nested_raw_open_valid kn depth ind u args md body then if nested_bound_admits bound (nested_boundary declarations ind u args) then if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then 
      nested_template_call
        (nt_fresh (kn.1,(kn.2++"_nested")%bs) heads args
          (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)))
        (fun marker=>nested_exhaustive_prefixes_with search heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
          (firstn md.(Ast.Env.ind_npars) args)
          (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
          (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
            (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))))
    else o_ret false else o_ret false else o_ret false) result).
 destruct(nested_raw_open_valid kn depth ind u args md body) eqn:valid; [|exists false; constructor].
 destruct(nested_bound_admits bound (nested_boundary declarations ind u args)) eqn:admits; [|exists false; constructor].
destruct(nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)) eqn:captures; [|exists false; constructor].
 destruct(nested_typed_fresh_total heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) (kn.1,(kn.2++"_nested")%bs))
   as [marker [fresh fresh_ok]].
 destruct(nested_typed_prefixes_total heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
   (firstn md.(Ast.Env.ind_npars) args)
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
   (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))))
   as [result prefixes].
 - intros nrec candidate. apply nested_typed_constructors_total.
   + exact(sources_ready depth ind u args md body declared valid (mkInd marker 0) nrec).
   + intros source member abstracted abstraction.
     apply children; [eapply ntid_nested; eassumption|exact I].
 - exists result. eapply returns_call; [exact fresh|exact prefixes].
Qed.
Theorem nested_typed_inspection_total q
 (accessible:Acc(nested_typed_inspection_descent declarations constraints kn) q) :
 nested_inspection_request q -> exists result, graph worker q result.
Proof.
 induction accessible as [q children ih]. intro inspected.
 destruct q; cbn[nested_inspection_request] in inspected; try contradiction.
 - assert(total:exists result, orec_returns worker
     (nested_exhaustive_argument_body_with declarations (nested_declared_set declarations) kn instance arities search heads bound rec depth t) result).
   { unfold nested_exhaustive_argument_body_with.
     destruct(nested_template_absent kn depth t) eqn:present; [exists true; constructor|].
     assert(reduce_total:exists result, orec_returns worker
       (match nested_inspection_reduct declarations kn heads t with
        | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
        | None=>o_ret false end) result).
     { destruct(nested_inspection_reduct declarations kn heads t) as [next|] eqn:reduced.
       - destruct(ih (nt_argument heads bound rec depth next) (ntid_argument_reduction _ _ _ _ _ _ _ _ _ reduced present) I)
           as [result checked]. exists result. eapply returns_call; [exact checked|constructor].
       - exists false. constructor. }
     assert(fallback:exists result, orec_returns worker
       (let '(head,args):=AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u=>
          if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then
            o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
          else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
        | _=>match nested_inspection_reduct declarations kn heads t with
          | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
          | None=>o_ret false end end) result).
     { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce_total.
       destruct(existsb(fun h=>eqb h (ind,u)) heads) eqn:inactive; [eexists; constructor|].
       destruct(eqb ind.(inductive_mind) kn); [eexists; constructor|].
       eapply nested_typed_open_total; [exact present|exact shape|exact inactive|exact ih]. }
     destruct t; try exact fallback.
     - destruct(nested_template_absent kn depth t1) eqn:domain; [|exists false; constructor].
       destruct(ih (nt_argument heads bound (nested_template_recursive declarations t1 :: rec) (S depth) t2) (ltac:(constructor; assumption)) I) as [result checked].
       exists result. eapply returns_call; [exact checked|constructor].
     }
   destruct total as [result checked]. exists result.
   unfold graph. now apply orec_returns_graph.
 - assert(total:exists result, orec_returns worker
     (nested_template_constructor_body declarations (nested_declared_set declarations) kn heads bound rec depth head u reduce t) result).
   { unfold nested_template_constructor_body.
     assert(reduce_total:exists result, orec_returns worker
       (if reduce then match nested_inspection_reduct declarations kn heads t with
        | Some next=>nested_template_call(nt_constructor heads bound rec depth head u reduce next) o_ret
        | None=>o_ret false end else o_ret false) result).
     { destruct reduce; [|exists false; constructor].
       destruct(nested_inspection_reduct declarations kn heads t) as [next|] eqn:reduced.
       - destruct(ih (nt_constructor heads bound rec depth head u true next)
           (ntid_constructor_reduction _ _ _ _ _ _ _ _ _ _ _ reduced) I) as [result checked].
         exists result. eapply returns_call; [exact checked|constructor].
       - exists false. constructor. }
     assert(fallback:exists result, orec_returns worker
       (let '(h,args):=AstUtils.decompose_app t in
        if match h with Ast.tInd i v=>eqb i head && eqb v u && forallb(nested_template_absent kn depth) args
           | _=>false end then o_ret true else
        if reduce then match nested_inspection_reduct declarations kn heads t with
          | Some next=>nested_template_call(nt_constructor heads bound rec depth head u reduce next) o_ret
          | None=>o_ret false end else o_ret false) result).
     { destruct(AstUtils.decompose_app t) as [h args]. destruct h; try exact reduce_total.
       destruct(eqb ind head && eqb u0 u && forallb(nested_template_absent kn depth) args);
         [exists true; constructor|exact reduce_total]. }
     destruct t; try exact fallback.
     - destruct(ih (nt_argument heads bound rec depth t1) (ltac:(constructor)) I) as [[|] domain].
       + destruct(ih (nt_constructor heads bound (nested_template_recursive declarations t1 :: rec) (S depth) head u reduce t2) (ltac:(constructor)) I)
           as [result codomain]. exists result.
         eapply returns_call; [exact domain|]. eapply returns_call; [exact codomain|constructor].
       + exists false. eapply returns_call; [exact domain|constructor].
     - destruct(ih (nt_constructor heads bound rec depth head u reduce (Ast.subst0 [t1] t3)) (ltac:(constructor)) I)
         as [result checked]. exists result. eapply returns_call; [exact checked|constructor]. }
   destruct total as [result checked]. exists result.
   unfold graph. now apply orec_returns_graph.
Qed.

Corollary template_nested_typed_argument_terminates heads bound rec depth t
 (accessible:Acc(nested_typed_inspection_descent declarations constraints kn) (nt_argument heads bound rec depth t)) :
 exists result, template_nested_typed_exhaustive declarations constraints kn instance arities (nt_argument heads bound rec depth t) ↦ result.
Proof.
 destruct(nested_typed_inspection_total _ accessible I) as [result checked].
 exists result. now apply computational_pfix_graph_iff.
Qed.
Corollary template_nested_typed_constructor_terminates heads bound rec depth head u reduce t
 (accessible:Acc(nested_typed_inspection_descent declarations constraints kn) (nt_constructor heads bound rec depth head u reduce t)) :
 exists result, template_nested_typed_exhaustive declarations constraints kn instance arities
   (nt_constructor heads bound rec depth head u reduce t) ↦ result.
Proof.
 destruct(nested_typed_inspection_total _ accessible I) as [result checked].
 exists result. now apply computational_pfix_graph_iff.
Qed.
End Total.
