(* Distributed under the terms of the MIT license. *)
(** Compositional completeness for opening containers with normal original
    sources. Recursive field completeness is an explicit induction hypothesis.
    Inspection accessibility supplies termination of preceding prefix attempts;
    it is not inferred from a successful later candidate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityRawSoundness TemplateNestedPositivityAbstraction TemplateNestedPositivityAbstractionNormal
 TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityProperties
 TemplateNestedPositivityFresh TemplateNestedPositivityTotal PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Completeness.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_template_body declarations kn instance arities.

Lemma nested_argument_open_complete heads bound rec depth ind u args
 (present:nested_template_absent kn depth(Ast.mkApps(Ast.tInd ind u) args)=false)
 (inactive:existsb(fun h=>eqb h(ind,u)) heads=false)
 (foreign:ind.(inductive_mind)<>kn)
 (opened:orec_returns worker(nested_template_open declarations kn heads bound rec depth ind u args) true) :
 graph worker(nt_argument heads bound rec depth(Ast.mkApps(Ast.tInd ind u) args)) true.
Proof.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker (nested_template_argument_body declarations (nested_declared_set declarations) kn instance arities heads bound rec depth
   (Ast.mkApps(Ast.tInd ind u) args)) true).
 unfold nested_template_argument_body. rw present.
 destruct args as [|arg args]; cbn[Ast.mkApps AstUtils.decompose_app]; rw inactive;
 destruct(eqb_spec ind.(inductive_mind) kn); [contradiction|exact opened|contradiction|exact opened].
Qed.

Lemma nested_normal_executable_constructors_complete heads bound rec depth ind marker u md nrec actual sources
 (normal:All(nested_abstraction_normal declarations) sources)
 (fields:All(fun source=>∑ abstracted,
   nested_raw_abstraction declarations ind marker (nested_template_instance md) nrec
    (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars))))) source abstracted *
   graph worker(nt_constructor ((marker,u)::heads) bound rec depth marker u true
    (Ast.subst0(List.rev actual)(subst_instance u abstracted))) true) sources) :
 orec_returns worker(nested_template_constructors heads bound rec depth ind marker u md nrec actual sources) true.
Proof.
 induction fields as [|source sources [abstracted [abstraction executed]] tail ih].
 - constructor.
 - destruct(nested_all_uncons normal) as [normal_source normal_tail].
   cbn[nested_template_constructors]. eapply returns_call.
   + eapply nested_normal_abstraction_complete; eassumption.
   + eapply returns_call; [exact executed|]. now apply ih.
Qed.

Lemma nested_normal_constructors_complete heads bound rec depth ind marker u md nrec actual sources
 (normal:All(nested_abstraction_normal declarations) sources)
 (fields:nested_raw_fields declarations kn instance arities heads rec depth ind marker u md nrec actual sources)
 (complete:forall source, In source sources -> forall abstracted,
   nested_raw_abstraction declarations ind marker (nested_template_instance md) nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars))))) source abstracted ->
   nested_raw_constructor declarations kn instance arities ((marker,u)::heads) rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted)) ->
   graph worker(nt_constructor ((marker,u)::heads) bound rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted))) true) :
 orec_returns worker(nested_template_constructors heads bound rec depth ind marker u md nrec actual sources) true.
Proof.
 unfold nested_raw_fields in fields. induction fields as [|source sources [abstracted [abstraction positive]] tail ih].
 - constructor.
 - destruct(nested_all_uncons normal) as [normal_source normal_tail].
   cbn[nested_template_constructors]. eapply returns_call.
   + eapply nested_normal_abstraction_complete; eassumption.
   + eapply returns_call.
     * eapply complete; [left;reflexivity|exact abstraction|exact positive].
     * apply ih; [exact normal_tail|].
       intros child member output abstracts accepted. eapply complete; [right;exact member|exact abstracts|exact accepted].
Qed.

Context (sources_accessible:nested_sources_accessible declarations kn).
Lemma nested_open_complete heads bound rec depth t ind u args md body
 (present:nested_template_absent kn depth t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (inactive:existsb(fun h=>eqb h (ind,u)) heads=false)
 (declared:template_inductive declarations ind=Some(md,body))
 (valid:nested_raw_open_valid kn depth ind u args md body)
 (accessible:Acc(nested_inspection_descent declarations kn)(nt_argument heads bound rec depth t))
 (positive:forall marker,
   nested_template_freshb declarations kn marker heads args
     (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
   ∥ ∑ nrec,
   In nrec (seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))) *
   orec_returns worker(nested_template_constructors heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md nrec
     (firstn md.(Ast.Env.ind_npars) args)(map(nested_template_source ind md) body.(Ast.Env.ind_ctors))) true ∥)
 (admits:nested_bound_admits bound (nested_boundary declarations ind u args)=true)
  (captures:nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)=true) :
 orec_returns worker(nested_template_open declarations kn heads bound rec depth ind u args) true.
Proof.
 unfold nested_template_open. rw declared.
 change(orec_returns worker (if nested_raw_open_valid kn depth ind u args md body then if nested_bound_admits bound (nested_boundary declarations ind u args) then if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then 
   nested_template_call (nt_fresh (kn.1,(kn.2++"_nested")%bs) heads args
     (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)))
    (fun marker=>nested_template_prefixes heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd marker 0) u md
     (firstn md.(Ast.Env.ind_npars) args)(map(nested_template_source ind md) body.(Ast.Env.ind_ctors))
     (seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))
      (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))))
   else o_ret false else o_ret false else o_ret false) true).
 rw valid admits captures.
 destruct(nested_template_fresh_total declarations kn instance arities heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors))(kn.1,(kn.2++"_nested")%bs))
   as [marker fresh].
 pose proof(nested_template_fresh_sound declarations kn instance arities _ _ _ _ _ fresh) as fresh_ok.
 eapply returns_call; [exact fresh|].
 apply nested_template_prefixes_complete.
 - intros nrec candidate. apply nested_template_constructors_total.
   + exact(sources_accessible depth ind u args md body declared valid).
   + intros source member abstracted abstraction.
     eapply nested_template_inspection_total; [exact sources_accessible| |exact I].
     eapply Acc_inv; [exact accessible|]. eapply nid_nested; eassumption.
 - destruct(positive marker fresh_ok) as [[nrec [candidate executed]]].
   exists nrec. split; assumption.
Qed.

Lemma nested_normal_open_complete heads bound rec depth t ind u args md body
 (present:nested_template_absent kn depth t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind u,args))
 (inactive:existsb(fun h=>eqb h (ind,u)) heads=false)
 (declared:template_inductive declarations ind=Some(md,body))
 (valid:nested_raw_open_valid kn depth ind u args md body)
 (normal:All(nested_abstraction_normal declarations)
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)))
 (accessible:Acc(nested_inspection_descent declarations kn)(nt_argument heads bound rec depth t))
 (positive:forall marker,
   nested_template_freshb declarations kn marker heads args
     (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
   ∥ ∑ nrec,
   In nrec (seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))) *
   nested_raw_fields declarations kn instance arities heads rec depth ind (mkInd marker 0) u md nrec
     (firstn md.(Ast.Env.ind_npars) args)(map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ∥)
 (complete:forall marker nrec source abstracted,
   nested_template_freshb declarations kn marker heads args
     (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
   In nrec (seq(nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))
     (S (nested_template_uniform_bound md)-nested_template_prefix kn(firstn md.(Ast.Env.ind_npars) args))) ->
   In source (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
   nested_raw_abstraction declarations ind (mkInd marker 0) (nested_template_instance md) nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars))))) source abstracted ->
   nested_raw_constructor declarations kn instance arities ((mkInd marker 0,u)::heads) rec depth
     (mkInd marker 0) u true
     (Ast.subst0(List.rev(firstn md.(Ast.Env.ind_npars) args))(subst_instance u abstracted)) ->
   graph worker(nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) rec depth (mkInd marker 0) u true
     (Ast.subst0(List.rev(firstn md.(Ast.Env.ind_npars) args))(subst_instance u abstracted))) true)
 (admits:nested_bound_admits bound (nested_boundary declarations ind u args)=true)
  (captures:nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)=true) :
 orec_returns worker(nested_template_open declarations kn heads bound rec depth ind u args) true.
Proof.
 eapply nested_open_complete; try eassumption.
 intros marker fresh. destruct(positive marker fresh) as [[nrec [candidate fields]]].
 apply sq. exists nrec. split; [exact candidate|].
 eapply nested_normal_constructors_complete; [exact normal|exact fields|].
 intros source member abstracted abstraction accepted. eapply complete; eassumption.
Qed.
End Completeness.
