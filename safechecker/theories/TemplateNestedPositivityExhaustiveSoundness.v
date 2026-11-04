(* Distributed under the terms of the MIT license. *)
(** Exhaustive recursive inspection produces the existing raw positivity
    certificates, including the original-source abstraction witness selected
    by either the preferred path or the fallback search. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivity TemplateNestedPositivityAbstraction TemplateNestedPositivityUniform TemplateNestedPositivityFresh
 TemplateNestedPositivityRawSoundness TemplateNestedPositivityAbstractionCandidates
 TemplateNestedPositivityCandidateSearch TemplateNestedPositivityExhaustive PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Soundness.
Context(declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_exhaustive_body declarations kn instance arities.
Let post:=nested_raw_post declarations kn instance arities.
Lemma nested_exhaustive_field_sound heads bound rec depth ind marker u md nrec actual source q
 (k:bool->orec nested_template_request nested_template_response(nested_template_response q)) :
 orec_ind_step q(fun _=>True)post(k false) ->
 (forall abstracted,
   nested_raw_abstraction declarations ind marker(nested_template_instance md)nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source abstracted ->
   nested_raw_constructor declarations kn instance arities((marker,u)::heads) rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u abstracted)) ->
   orec_ind_step q(fun _=>True)post(k true)) ->
 orec_ind_step q(fun _=>True)post
   (orec_bind(nested_candidate_preferred declarations kn instance arities ind marker(nested_template_instance md)nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret))k).
Proof.
 intros failed accepted.
 set(formal:=firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars))))).
 set(check:=fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret).
 assert(search:forall candidates,
 All(nested_raw_abstraction declarations ind marker(nested_template_instance md)nrec formal source)candidates ->
 orec_ind_step q(fun _=>True)post(orec_bind(nested_candidate_search check candidates)k)).
 { intros candidates ready. induction ready as [|output outputs abstracted ready ih].
   - exact failed.
   - cbn[nested_candidate_search]. apply nested_ind_bind_assoc.
     cbn[check nested_template_call orec_bind orec_ind_step post nested_raw_post].
     split;[exact I|]. intros result checked.
     destruct result; [|exact ih]. destruct(checked eq_refl)as[positive].
     exact(accepted output abstracted positive). }
 assert(fallback:orec_ind_step q(fun _=>True)post
   (orec_bind(nested_candidate_fallback declarations kn instance arities ind marker(nested_template_instance md)nrec formal source check)k)).
 { unfold nested_candidate_fallback. apply nested_ind_bind_assoc.
   apply nested_candidate_lift_ind. intros results execution.
   pose proof(proj2(computational_pfix_graph_iff _ _ _)execution)as enumerated.
   destruct(nested_abstraction_candidates_sound declarations kn instance arities ind marker(nested_template_instance md)nrec
     formal source _ enumerated)as[checked]. exact(search _ checked). }
 unfold nested_candidate_preferred. fold formal check. apply nested_ind_bind_assoc.
 apply nested_candidate_lift_ind. intros[output|]chosen;[|exact fallback].
 pose proof(proj2(computational_pfix_graph_iff _ _ _)chosen)as execution.
 destruct(nested_template_abstraction_sound declarations kn instance arities ind marker(nested_template_instance md)nrec
   _ _ _ execution)as[abstracted].
 apply nested_ind_bind_assoc.
 cbn[check nested_template_call orec_bind orec_ind_step post nested_raw_post].
 split;[exact I|]. intros result checked. destruct result; [|exact fallback].
 destruct(checked eq_refl)as[positive]. exact(accepted output abstracted positive).
Qed.
Lemma nested_exhaustive_constructors_sound heads bound rec depth ind marker u md nrec actual sources q
 (k:bool->orec nested_template_request nested_template_response(nested_template_response q)) :
 orec_ind_step q(fun _=>True)post(k false) ->
 (nested_raw_fields declarations kn instance arities heads rec depth ind marker u md nrec actual sources ->
   orec_ind_step q(fun _=>True)post(k true)) ->
 orec_ind_step q(fun _=>True)post
   (orec_bind(nested_exhaustive_constructors declarations kn instance arities heads bound rec depth ind marker u md nrec actual sources)k).
Proof.
 revert k. induction sources as [|source sources ih]; intros k failed accepted;
 cbn[nested_exhaustive_constructors orec_bind].
 - apply accepted. constructor.
 - apply nested_ind_bind_assoc. apply nested_exhaustive_field_sound;[exact failed|].
   intros output abstracted positive. apply ih;[exact failed|]. intros rest.
   apply accepted. constructor;[exists output;now split|exact rest].
Qed.
Lemma nested_exhaustive_prefixes_sound heads bound rec depth ind marker u md actual sources candidates q
 (k : bool -> orec nested_template_request nested_template_response (nested_template_response q)) :
 orec_ind_step q (fun _ => True) post (k false) ->
 (forall nrec, In nrec candidates -> nested_raw_fields declarations kn instance arities heads rec depth ind marker u md nrec actual sources ->
   orec_ind_step q (fun _ => True) post (k true)) ->
 orec_ind_step q (fun _ => True) post
   (orec_bind (nested_exhaustive_prefixes declarations kn instance arities heads bound rec depth ind marker u md actual sources candidates) k).
Proof.
 revert k. induction candidates as [|nrec candidates ih]; intros k failed accepted;
 cbn [nested_exhaustive_prefixes orec_bind].
 - exact failed.
 - apply nested_ind_bind_assoc. apply nested_exhaustive_constructors_sound.
   + apply ih; [exact failed|]. intros n member fields. apply (accepted n); [now right|exact fields].
   + intros fields. apply (accepted nrec); [now left|exact fields].
Qed.
Lemma nested_exhaustive_open_sound heads bound rec depth t ind u args
 (shape : AstUtils.decompose_app t = (Ast.tInd ind u,args)) :
 orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
   (nested_exhaustive_open declarations kn instance arities heads bound rec depth ind u args).
Proof.
 unfold nested_exhaustive_open, nested_exhaustive_open_with.
 destruct (template_inductive declarations ind) as [[md body]|] eqn:found;
 [|cbn [orec_ind_step post nested_raw_post]; intro impossible; discriminate].
 fold (nested_raw_open_valid kn depth ind u args md body).
 destruct (nested_raw_open_valid kn depth ind u args md body) eqn:valid;
 [|cbn [orec_ind_step post nested_raw_post]; intro impossible; discriminate].
 destruct (nested_bound_admits bound (nested_boundary declarations ind u args)) eqn:admits;
 [|cbn [orec_ind_step post nested_raw_post]; intro impossible; discriminate].
 destruct (nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)) eqn:captures;
 [|cbn [orec_ind_step post nested_raw_post]; intro impossible; discriminate].
 cbn [nested_template_call orec_ind_step post nested_raw_post]. split; [exact I|].
 intros marker fresh. apply nested_ind_bind_return. apply nested_exhaustive_prefixes_sound.
 - cbn [orec_ind_step post nested_raw_post]. intro impossible. discriminate.
 - intros nrec candidate fields. cbn [orec_ind_step post nested_raw_post]. intros _. apply sq.
   eapply nrp_nested; eassumption.
Qed.

Lemma nested_exhaustive_worker_sound : funind worker (fun _ => True) post.
Proof.
 intros q _. destruct q.
 - unfold worker, nested_exhaustive_body, nested_exhaustive_argument_body, nested_exhaustive_argument_body_with.
   destruct (nested_template_absent kn depth t) eqn:absent.
   + cbn [orec_ind_step post nested_raw_post]. intros _. apply sq. now apply nrp_closed.
   + assert (reduce : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
       (match nested_inspection_reduct declarations kn heads t with
        | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
        | None => o_ret false end)).
     { destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step post nested_raw_post].
       - split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [proof].
         apply sq. eapply nrp_reduction; eassumption.
       - intro impossible. discriminate. }
     assert (fallback : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
       (let '(head,args) := AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u =>
          if existsb (fun h => eqb h (ind,u)) heads then o_ret (forallb (nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then o_ret (direct_positive_occurrence kn instance arities t &&
            forallb (nested_template_absent kn depth) args)
          else nested_exhaustive_open declarations kn instance arities heads bound rec depth ind u args
        | _ => match nested_inspection_reduct declarations kn heads t with
          | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
          | None => o_ret false end end)).
     { destruct (AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce.
       destruct (existsb (fun h => eqb h (ind,u)) heads) eqn:member.
       - cbn [orec_ind_step post nested_raw_post]. intros free. apply sq. eapply nrp_head; [exact shape| |exact free].
         apply existsb_exists in member as [h [present same]]. apply eqb_eq in same. now subst h.
       - destruct (eqb ind.(inductive_mind) kn).
         + cbn [orec_ind_step post nested_raw_post]. intros accepted.
           apply andb_and in accepted as [recursive free]. apply sq. eapply nrp_recursive; eassumption.
         + now apply nested_exhaustive_open_sound. }
     destruct t; try exact fallback.
     * destruct (nested_template_absent kn depth t1) eqn:domain;
         cbn [nested_template_call orec_ind_step post nested_raw_post]; [|intro impossible; discriminate].
       split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
       apply sq. now apply nrp_product.
 - unfold worker, nested_exhaustive_body, nested_template_constructor_body.
   assert (reduct : orec_ind_step (nt_constructor heads bound rec depth head u reduce t) (fun _ => True) post
    (if reduce then match nested_inspection_reduct declarations kn heads t with
      | Some next => nested_template_call (nt_constructor heads bound rec depth head u reduce next) o_ret
      | None => o_ret false end else o_ret false)).
   { destruct reduce; [|cbn [orec_ind_step post nested_raw_post]; intro impossible; discriminate].
     destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step post nested_raw_post]; [|intro impossible; discriminate].
     split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
     apply sq. eapply nrc_reduction; eassumption. }
   assert (fallback : orec_ind_step (nt_constructor heads bound rec depth head u reduce t) (fun _ => True) post
     (let '(h,args) := AstUtils.decompose_app t in
      if match h with Ast.tInd i v => eqb i head && eqb v u &&
          forallb (nested_template_absent kn depth) args | _ => false end
      then o_ret true else if reduce then match nested_inspection_reduct declarations kn heads t with
        | Some next => nested_template_call (nt_constructor heads bound rec depth head u reduce next) o_ret
        | None => o_ret false end else o_ret false)).
   { destruct (AstUtils.decompose_app t) as [h args] eqn:shape. destruct h; try exact reduct.
     destruct (eqb ind head && eqb u0 u && forallb (nested_template_absent kn depth) args) eqn:checks;
       [|exact reduct].
     apply andb_and in checks as [both free]. apply andb_and in both as [same instance_same].
     apply eqb_eq in same. apply eqb_eq in instance_same. subst ind u0.
     cbn [orec_ind_step post nested_raw_post]. intros _. apply sq. eapply nrc_conclusion; eassumption. }
   destruct t; try exact fallback.
   + cbn [nested_template_call orec_ind_step post nested_raw_post]. split; [exact I|].
     intros [|] checked; [|intro impossible; discriminate]. destruct (checked eq_refl) as [domain].
     split; [exact I|]. intros result checked_body accepted. destruct (checked_body accepted) as [body].
     apply sq. now apply nrc_product.
   + cbn [nested_template_call orec_ind_step post nested_raw_post]. split; [exact I|].
     intros result checked accepted. destruct (checked accepted) as [body]. apply sq. now apply nrc_let.
 - unfold worker,nested_exhaustive_body. apply nested_ind_bind_return.
   apply nested_candidate_lift_ind. intros result execution.
   exact(funind_graph(nested_template_body declarations kn instance arities)(fun _=>True)
     (nested_raw_post declarations kn instance arities) _ _
     (nested_raw_worker_sound declarations kn instance arities) I
     (proj2(computational_pfix_graph_iff _ _ _)execution)).
 - unfold worker,nested_exhaustive_body. apply nested_ind_bind_return.
   apply nested_candidate_lift_ind. intros result execution.
   exact(funind_graph(nested_template_body declarations kn instance arities)(fun _=>True)
     (nested_raw_post declarations kn instance arities) _ _
     (nested_raw_worker_sound declarations kn instance arities) I
     (proj2(computational_pfix_graph_iff _ _ _)execution)).
 - unfold worker,nested_exhaustive_body. apply nested_ind_bind_return.
   apply nested_candidate_lift_ind. intros result execution.
   exact(funind_graph(nested_template_body declarations kn instance arities)(fun _=>True)
     (nested_raw_post declarations kn instance arities) _ _
     (nested_raw_worker_sound declarations kn instance arities) I
     (proj2(computational_pfix_graph_iff _ _ _)execution)).
Qed.

Theorem nested_exhaustive_argument_raw_sound heads bound rec depth t :
 graph worker (nt_argument heads bound rec depth t) true ->
 squash (nested_raw_argument declarations kn instance arities heads rec depth t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) post (nt_argument heads bound rec depth t) true nested_exhaustive_worker_sound I execution eq_refl).
Qed.
Theorem nested_exhaustive_constructor_raw_sound heads bound rec depth head u reduce t :
 graph worker (nt_constructor heads bound rec depth head u reduce t) true ->
 squash (nested_raw_constructor declarations kn instance arities heads rec depth head u reduce t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) post (nt_constructor heads bound rec depth head u reduce t) true nested_exhaustive_worker_sound I execution eq_refl).
Qed.
End Soundness.
