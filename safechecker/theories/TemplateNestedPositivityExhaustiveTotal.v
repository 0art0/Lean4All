(* Distributed under the terms of the MIT license. *)
(** Candidate alternatives share the existing inspection descent: every
    recursively inspected result carries an original-source raw abstraction.
    No additional termination premise is needed for finite candidate search. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityRawSoundness
 TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityFresh
 TemplateNestedPositivityTotal TemplateNestedPositivityCandidateSearch TemplateNestedPositivityAbstractionCandidates
 TemplateNestedPositivityExhaustive PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Section Total.
Context(declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_exhaustive_body declarations kn instance arities.
Lemma nested_exhaustive_fresh_graph candidate heads args sources marker :
 graph(nested_template_body declarations kn instance arities)(nt_fresh candidate heads args sources)marker ->
 graph worker(nt_fresh candidate heads args sources)marker.
Proof.
 intro checked. unfold graph. apply orec_returns_graph.
 change(orec_returns worker(o_lift(template_nested_positivity declarations kn instance arities
   (nt_fresh candidate heads args sources)))marker).
 apply nested_candidate_lift_returns. now apply(proj1(computational_pfix_graph_iff _ _ _)).
Qed.
Lemma nested_exhaustive_constructors_total heads bound rec depth ind marker u md nrec actual sources
 (normal:All(Acc(nested_abstraction_descent declarations))sources)
 (fields:forall source,In source sources -> forall abstracted,
   nested_raw_abstraction declarations ind marker(nested_template_instance md)nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source abstracted ->
   exists accepted,graph worker(nt_constructor((marker,u)::heads) bound rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted)))accepted) :
 exists accepted,orec_returns worker
   (nested_exhaustive_constructors declarations kn instance arities heads bound rec depth ind marker u md nrec actual sources)accepted.
Proof.
 induction normal as [|source sources accessible normal ih].
 - exists true. constructor.
 - destruct(nested_candidate_preferred_correct worker declarations kn instance arities ind marker
     (nested_template_instance md)nrec(firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret)accessible)
     as [accepted [checked specification]].
   + intros output abstracted. destruct(fields source(or_introl eq_refl)output abstracted)as[result inspected].
     exists result. eapply returns_call;[exact inspected|constructor].
   + destruct accepted.
     * destruct ih as [result continued].
       { intros child member output abstracted. apply(fields child(or_intror member)output abstracted). }
       exists result. cbn[nested_exhaustive_constructors].
       eapply orec_returns_bind;[exact checked|exact continued].
     * exists false. cbn[nested_exhaustive_constructors].
       eapply orec_returns_bind;[exact checked|constructor].
Qed.
Lemma nested_exhaustive_prefixes_total heads bound rec depth ind marker u md actual sources candidates
 (terminates:forall nrec,In nrec candidates -> exists accepted,orec_returns worker
   (nested_exhaustive_constructors declarations kn instance arities heads bound rec depth ind marker u md nrec actual sources)accepted):
 exists accepted,orec_returns worker
   (nested_exhaustive_prefixes declarations kn instance arities heads bound rec depth ind marker u md actual sources candidates)accepted.
Proof.
 induction candidates as [|n candidates ih].
 - exists false. constructor.
 - destruct(terminates n(or_introl eq_refl))as[accepted tested]. destruct accepted.
   + exists true. cbn[nested_exhaustive_prefixes]. eapply orec_returns_bind;[exact tested|constructor].
   + destruct ih as [result continued].
     * intros k member. apply terminates. now right.
     * exists result. cbn[nested_exhaustive_prefixes]. eapply orec_returns_bind;[exact tested|exact continued].
Qed.
Context (sources_accessible:nested_sources_accessible declarations kn).

Lemma nested_exhaustive_open_total heads bound rec depth t ind u args
 (present:nested_template_absent kn depth t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (inactive:existsb(fun h=>eqb h (ind,u)) heads=false)
 (children:forall child, nested_inspection_descent declarations kn child (nt_argument heads bound rec depth t) ->
   nested_inspection_request child -> exists result, graph worker child result) :
 exists result, orec_returns worker (nested_exhaustive_open declarations kn instance arities heads bound rec depth ind u args) result.
Proof.
 unfold nested_exhaustive_open, nested_exhaustive_open_with.
 destruct(template_inductive declarations ind) as [[md body]|] eqn:declared; [|exists false; constructor].
 change(exists result, orec_returns worker
   (if nested_raw_open_valid kn depth ind u args md body then if nested_bound_admits bound (nested_boundary declarations ind u args) then if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then 
      nested_template_call
        (nt_fresh (kn.1,(kn.2++"_nested")%bs) heads args
          (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)))
        (fun marker=>nested_exhaustive_prefixes declarations kn instance arities heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
          (firstn md.(Ast.Env.ind_npars) args)
          (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
          (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
            (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))))
    else o_ret false else o_ret false else o_ret false) result).
 destruct(nested_raw_open_valid kn depth ind u args md body) eqn:valid; [|exists false; constructor].
 destruct(nested_bound_admits bound (nested_boundary declarations ind u args)) eqn:admits; [|exists false; constructor].
destruct(nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)) eqn:captures; [|exists false; constructor].
 destruct(nested_template_fresh_total declarations kn instance arities heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) (kn.1,(kn.2++"_nested")%bs))
   as [marker fresh].
 pose proof(nested_template_fresh_sound declarations kn instance arities _ _ _ _ _ fresh) as fresh_ok.
 destruct(nested_exhaustive_prefixes_total heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
   (firstn md.(Ast.Env.ind_npars) args)
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
   (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))))
   as [result prefixes].
 - intros nrec candidate. apply nested_exhaustive_constructors_total.
   + exact(sources_accessible depth ind u args md body declared valid).
   + intros source member abstracted abstraction.
     apply children; [eapply nid_nested; eassumption|exact I].
 - exists result. eapply returns_call; [now apply nested_exhaustive_fresh_graph|exact prefixes].
Qed.
Theorem nested_exhaustive_inspection_total q
 (accessible:Acc(nested_inspection_descent declarations kn) q) :
 nested_inspection_request q -> exists result, graph worker q result.
Proof.
 induction accessible as [q children ih]. intro inspected.
 destruct q; cbn[nested_inspection_request] in inspected; try contradiction.
 - assert(total:exists result, orec_returns worker
     (nested_exhaustive_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth t) result).
   { unfold nested_exhaustive_argument_body, nested_exhaustive_argument_body_with.
     destruct(nested_template_absent kn depth t) eqn:present; [exists true; constructor|].
     assert(reduce_total:exists result, orec_returns worker
       (match nested_inspection_reduct declarations kn heads t with
        | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
        | None=>o_ret false end) result).
     { destruct(nested_inspection_reduct declarations kn heads t) as [next|] eqn:reduced.
       - destruct(ih (nt_argument heads bound rec depth next) (nid_argument_reduction _ _ _ _ _ _ _ _ reduced present) I)
           as [result checked]. exists result. eapply returns_call; [exact checked|constructor].
       - exists false. constructor. }
     assert(fallback:exists result, orec_returns worker
       (let '(head,args):=AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u=>
          if existsb(fun h=>eqb h (ind,u)) heads then o_ret(forallb(nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then
            o_ret(direct_positive_occurrence kn instance arities t && forallb(nested_template_absent kn depth) args)
          else nested_exhaustive_open declarations kn instance arities heads bound rec depth ind u args
        | _=>match nested_inspection_reduct declarations kn heads t with
          | Some next=>nested_template_call(nt_argument heads bound rec depth next) o_ret
          | None=>o_ret false end end) result).
     { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce_total.
       destruct(existsb(fun h=>eqb h (ind,u)) heads) eqn:inactive; [eexists; constructor|].
       destruct(eqb ind.(inductive_mind) kn); [eexists; constructor|].
       eapply nested_exhaustive_open_total; [exact present|exact shape|exact inactive|exact ih]. }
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
           (nid_constructor_reduction _ _ _ _ _ _ _ _ _ _ reduced) I) as [result checked].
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

Corollary template_nested_exhaustive_argument_terminates heads bound rec depth t
 (accessible:Acc(nested_inspection_descent declarations kn) (nt_argument heads bound rec depth t)) :
 exists result, template_nested_exhaustive declarations kn instance arities (nt_argument heads bound rec depth t) ↦ result.
Proof.
 destruct(nested_exhaustive_inspection_total _ accessible I) as [result checked].
 exists result. now apply template_nested_exhaustive_graph_value.
Qed.
Corollary template_nested_exhaustive_constructor_terminates heads bound rec depth head u reduce t
 (accessible:Acc(nested_inspection_descent declarations kn) (nt_constructor heads bound rec depth head u reduce t)) :
 exists result, template_nested_exhaustive declarations kn instance arities
   (nt_constructor heads bound rec depth head u reduce t) ↦ result.
Proof.
 destruct(nested_exhaustive_inspection_total _ accessible I) as [result checked].
 exists result. now apply template_nested_exhaustive_graph_value.
Qed.
End Total.

Section Blocks.
Context (declarations:Ast.Env.global_declarations) (kn:kername) (arities:list nat)
 (sources_accessible:nested_sources_accessible declarations kn).
Theorem nested_exhaustive_check_constructors_total rawmd i constructors
 (accessible:All(fun cd=>Acc(nested_inspection_descent declarations kn)
   (nt_constructor [] None [] 0 (mkInd kn i) (nested_template_instance rawmd) false
     (name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0
       (nested_template_instance rawmd) cd.(Ast.Env.cstr_type)))) constructors) :
 exists result, nested_exhaustive_check_constructors declarations kn rawmd arities i constructors ↦ result.
Proof.
 induction accessible as [|cd constructors head tail ih].
 - exists true. apply hasdef_ret.
 - destruct(template_nested_exhaustive_constructor_terminates declarations kn (nested_template_instance rawmd) arities
     sources_accessible _ _ _ _ _ _ _ _ head) as [[|] checked].
   + destruct ih as [result continued]. exists result.
     eapply hasdef_bind; [exact checked|exact continued].
   + exists false. eapply hasdef_bind; [exact checked|apply hasdef_ret].
Qed.
Theorem nested_exhaustive_check_bodies_total rawmd start bodies
 (accessible:Alli(fun i body=>All(fun cd=>Acc(nested_inspection_descent declarations kn)
   (nt_constructor [] None [] 0 (mkInd kn i) (nested_template_instance rawmd) false
     (name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0
       (nested_template_instance rawmd) cd.(Ast.Env.cstr_type)))) body.(Ast.Env.ind_ctors)) start bodies) :
 exists result, nested_exhaustive_check_bodies declarations kn rawmd arities start bodies ↦ result.
Proof.
 induction accessible as [i|i body bodies head tail ih].
 - exists true. apply hasdef_ret.
 - destruct(nested_exhaustive_check_constructors_total rawmd i _ head) as [[|] checked].
   + destruct ih as [result continued]. exists result.
     eapply hasdef_bind; [exact checked|exact continued].
   + exists false. eapply hasdef_bind; [exact checked|apply hasdef_ret].
Qed.
End Blocks.

Corollary template_nested_exhaustive_block_terminates declarations kn rawmd
 (sources_accessible:nested_sources_accessible declarations kn)
 (accessible:nested_block_accessible declarations kn rawmd) :
 exists result, template_nested_exhaustive_block declarations kn rawmd ↦ result.
Proof.
 exact(nested_exhaustive_check_bodies_total declarations kn _
   sources_accessible rawmd 0 _ accessible).
Qed.
