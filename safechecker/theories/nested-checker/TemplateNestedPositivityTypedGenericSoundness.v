From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Successful production generic inspection retains typed abstraction evidence
    and the exact residual-parameter adapter at every nested opening. No raw
    reduction comparison is substituted for typed proof-irrelevant comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateConversion TemplateDirectPositivity TemplateNestedPositivityChecker TemplateNestedPositivitySoundness TemplateNestedPositivityTypedChecker TemplateNestedGenericPositivity TemplateNestedPositivityTypedGeneric.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
(** Raw judgments for the generic checker. They coincide with
    [nested_raw_argument_using] except at nested openings, where the generic
    constructor search already closes the nonuniform parameters under a
    product ([nested_template_generic_source]), so the full parameter
    substitution keeps the nonuniform actual parameters abstract. *)
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Section GenericRawJudgments.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (instance : Instance.t) (arities : list nat).
Context (abstraction : inductive -> inductive -> Ast.Env.mutual_inductive_body -> nat -> Ast.term -> Ast.term -> Type).
Inductive nested_generic_raw_argument_using : list nested_template_head -> list bool -> nat -> Ast.term -> Type :=
| ngr_closed heads rec depth t : nested_template_absent kn depth t -> nested_generic_raw_argument_using heads rec depth t
| ngr_product heads rec depth na A B : nested_template_absent kn depth A ->
 nested_generic_raw_argument_using heads (nested_template_binder_flag declarations rec A :: rec) (S depth) B -> nested_generic_raw_argument_using heads rec depth (Ast.tProd na A B)
| ngr_let heads rec depth na b A B : nested_generic_raw_argument_using heads rec depth (TemplateSyntaxSharing.shared_subst0 [b] B) ->
 nested_generic_raw_argument_using heads rec depth (Ast.tLetIn na b A B)
| ngr_head heads rec depth t ind u args : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 In (ind,u) heads -> forallb (nested_template_absent kn depth) args -> nested_generic_raw_argument_using heads rec depth t
| ngr_recursive heads rec depth t args ind u : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 direct_positive_occurrence kn instance arities t -> forallb (nested_template_absent kn depth) args ->
 nested_generic_raw_argument_using heads rec depth t
| ngr_reduction heads rec depth t next : nested_template_reduct declarations t = Some next ->
 nested_generic_raw_argument_using heads rec depth next -> nested_generic_raw_argument_using heads rec depth t
| ngr_nested heads rec depth t ind u args md body marker nrec :
 AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 template_inductive declarations ind = Some (md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md) - nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 All (fun source => ∑ abstracted,
   abstraction ind (mkInd marker 0) md nrec source abstracted *
   nested_generic_raw_constructor_using ((mkInd marker 0,u)::heads) rec depth (mkInd marker 0) u true
     (TemplateSyntaxSharing.shared_subst0 (List.rev (firstn md.(Ast.Env.ind_npars) args)) (subst_instance u abstracted)))
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_generic_raw_argument_using heads rec depth t
with nested_generic_raw_constructor_using : list nested_template_head -> list bool -> nat -> inductive -> Instance.t -> bool -> Ast.term -> Type :=
| ngrc_conclusion heads rec depth head u reduce t args :
 AstUtils.decompose_app t = (Ast.tInd head u,args) ->
 forallb (nested_template_absent kn depth) args -> nested_generic_raw_constructor_using heads rec depth head u reduce t
| ngrc_product heads rec depth head u reduce na A B : nested_generic_raw_argument_using heads rec depth A ->
 nested_generic_raw_constructor_using heads (nested_template_binder_flag declarations rec A :: rec) (S depth) head u reduce B ->
 nested_generic_raw_constructor_using heads rec depth head u reduce (Ast.tProd na A B)
| ngrc_let heads rec depth head u reduce na b A B :
 nested_generic_raw_constructor_using heads rec depth head u reduce (TemplateSyntaxSharing.shared_subst0 [b] B) ->
 nested_generic_raw_constructor_using heads rec depth head u reduce (Ast.tLetIn na b A B)
| ngrc_reduction heads rec depth head u t next : nested_template_reduct declarations t = Some next ->
 nested_generic_raw_constructor_using heads rec depth head u true next -> nested_generic_raw_constructor_using heads rec depth head u true t.
End GenericRawJudgments.

Definition nested_typed_generic_abstraction declarations environment ind marker md nrec source output :=
 ∑ abstracted, nested_typed_constructor_abstraction declarations environment ind marker md nrec source abstracted *
   (output = nested_template_generic_source md nrec abstracted).
Definition nested_typed_generic_raw_argument declarations constraints kn instance arities :=
 nested_generic_raw_argument_using declarations kn instance arities(nested_typed_generic_abstraction declarations constraints).
Definition nested_typed_generic_raw_constructor declarations constraints kn instance arities :=
 nested_generic_raw_constructor_using declarations kn instance arities(nested_typed_generic_abstraction declarations constraints).
Definition nested_typed_generic_raw_post declarations constraints kn instance arities q : nested_template_response q -> Prop :=
 match q with
 |nt_argument heads bound rec depth t=>fun accepted=>accepted=true->squash(nested_typed_generic_raw_argument declarations constraints kn instance arities heads rec depth t)
 |nt_constructor heads bound rec depth head u reduce t=>fun accepted=>accepted=true->squash(nested_typed_generic_raw_constructor declarations constraints kn instance arities heads rec depth head u reduce t)
 |nt_fresh candidate heads args sources=>fun result=>nested_template_freshb declarations kn result heads args sources=true
 |_=>fun _=>True
 end.
Definition nested_typed_generic_raw_fields declarations constraints kn instance arities heads rec depth ind marker u md nrec actual sources :=
 All(fun source=>∑ abstracted,
   nested_typed_generic_abstraction declarations constraints ind marker md nrec source abstracted *
   nested_typed_generic_raw_constructor declarations constraints kn instance arities((marker,u)::heads) rec depth marker u true
     (TemplateSyntaxSharing.shared_subst0(List.rev actual)(subst_instance u abstracted)))sources.
Section Soundness.
Context(declarations:Ast.Env.global_declarations)(constraints:nested_positivity_environment)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_typed_generic_body declarations constraints kn instance arities.
Let search:=nested_generic_constructor_search (nested_typed_constructor_search declarations constraints).
Let post:=nested_typed_generic_raw_post declarations constraints kn instance arities.
Lemma nested_typed_generic_field_sound heads bound rec depth ind marker u md nrec actual source q
 (k:bool->orec nested_template_request nested_template_response(nested_template_response q)) :
 orec_ind_step q(fun _=>True)post(k false) ->
 (forall abstracted,
   nested_typed_constructor_abstraction declarations constraints ind marker md nrec source abstracted ->
   nested_typed_generic_raw_constructor declarations constraints kn instance arities((marker,u)::heads) rec depth marker u true
     (Ast.subst0(List.rev actual)(subst_instance u (nested_template_generic_source md nrec abstracted))) ->
   orec_ind_step q(fun _=>True)post(k true)) ->
 orec_ind_step q(fun _=>True)post
   (orec_bind(search ind marker md nrec
     (firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))))source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret))k).
Proof.
 intros failed accepted. unfold search, nested_generic_constructor_search.
 set(formal:=firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars))))).
 set(check:=fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u (nested_template_generic_source md nrec abstracted))))o_ret).
 assert(search0:forall candidates,
 All(nested_typed_constructor_abstraction declarations constraints ind marker md nrec source)candidates ->
 orec_ind_step q(fun _=>True)post(orec_bind(nested_candidate_search check candidates)k)).
 { intros candidates ready. induction ready as [|output outputs abstracted ready ih].
   - exact failed.
   - cbn[nested_candidate_search]. apply nested_ind_bind_assoc.
     cbn[check nested_template_call orec_bind orec_ind_step post nested_typed_generic_raw_post].
     split;[exact I|]. intros result checked.
     destruct result; [|exact ih]. destruct(checked eq_refl)as[positive].
     exact(accepted output abstracted positive). }
 assert(fallback:orec_ind_step q(fun _=>True)post
   (orec_bind(orec_bind(o_lift(nested_typed_candidates declarations
     (nested_typed_container_reader declarations constraints md)ind marker(nested_template_instance md)nrec
     (nested_typed_parameter_context md.(Ast.Env.ind_params))formal source))
     (nested_candidate_search check))k)).
 { apply nested_ind_bind_assoc. apply nested_candidate_lift_ind. intros results execution.
   destruct(nested_typed_candidates_sound declarations(nested_typed_container_reader declarations constraints md)
     ind marker(nested_template_instance md)nrec _ formal source _ execution)as[checked].
   exact(search0 _ checked). }
 rw nested_typed_constructor_search_unfold. unfold nested_typed_candidate_preferred.
 fold formal check. apply nested_ind_bind_assoc.
 apply nested_candidate_lift_ind. intros[output|]chosen;[|exact fallback].
 destruct(nested_typed_abstraction_sound declarations(nested_typed_container_reader declarations constraints md)
   ind marker(nested_template_instance md)nrec _ formal source output chosen)as[abstracted].
 apply nested_ind_bind_assoc.
 cbn[check nested_template_call orec_bind orec_ind_step post nested_typed_generic_raw_post].
 split;[exact I|]. intros result checked. destruct result; [|exact fallback].
 destruct(checked eq_refl)as[positive]. exact(accepted output abstracted positive).
Qed.
Lemma nested_typed_generic_constructors_sound heads bound rec depth ind marker u md nrec actual sources q
 (k:bool->orec nested_template_request nested_template_response(nested_template_response q)) :
 orec_ind_step q(fun _=>True)post(k false) ->
 (nested_typed_generic_raw_fields declarations constraints kn instance arities heads rec depth ind marker u md nrec actual sources ->
   orec_ind_step q(fun _=>True)post(k true)) ->
 orec_ind_step q(fun _=>True)post
   (orec_bind(nested_generic_exhaustive_constructors_with search heads bound rec depth ind marker u md nrec actual sources)k).
Proof.
 revert k. induction sources as [|source sources ih]; intros k failed accepted;
 cbn[nested_generic_exhaustive_constructors_with orec_bind].
 - apply accepted. constructor.
 - apply nested_ind_bind_assoc. apply nested_typed_generic_field_sound;[exact failed|].
   intros output abstracted positive. apply ih;[exact failed|]. intros rest.
   apply accepted. constructor;[|exact rest].
   exists (nested_template_generic_source md nrec output). split; [|exact positive].
   exists output. now split.
Qed.
Lemma nested_typed_generic_prefixes_sound heads bound rec depth ind marker u md actual sources candidates q
 (k : bool -> orec nested_template_request nested_template_response (nested_template_response q)) :
 orec_ind_step q (fun _ => True) post (k false) ->
 (forall nrec, In nrec candidates -> nested_typed_generic_raw_fields declarations constraints kn instance arities heads rec depth ind marker u md nrec actual sources ->
   orec_ind_step q (fun _ => True) post (k true)) ->
 orec_ind_step q (fun _ => True) post
   (orec_bind (nested_generic_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates) k).
Proof.
 revert k. induction candidates as [|nrec candidates ih]; intros k failed accepted;
 cbn [nested_generic_exhaustive_prefixes_with orec_bind].
 - exact failed.
 - apply nested_ind_bind_assoc. apply nested_typed_generic_constructors_sound.
   + apply ih; [exact failed|]. intros n member fields. apply (accepted n); [now right|exact fields].
   + intros fields. apply (accepted nrec); [now left|exact fields].
Qed.
Lemma nested_typed_generic_open_sound heads bound rec depth t ind u args
 (shape : AstUtils.decompose_app t = (Ast.tInd ind u,args)) :
 orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
   (nested_generic_exhaustive_open_with declarations kn search heads bound rec depth ind u args).
Proof.
 unfold nested_generic_exhaustive_open_with.
 destruct (template_inductive declarations ind) as [[md body]|] eqn:found;
 [|cbn [orec_ind_step post nested_typed_generic_raw_post]; intro impossible; discriminate].
 fold (nested_raw_open_valid kn depth ind u args md body).
 destruct (nested_raw_open_valid kn depth ind u args md body) eqn:valid;
 [|cbn [orec_ind_step post nested_typed_generic_raw_post]; intro impossible; discriminate].
 destruct (nested_bound_admits bound (nested_boundary declarations ind u args)) eqn:admits;
 [|cbn [orec_ind_step post nested_typed_generic_raw_post]; intro impossible; discriminate].
 destruct (nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args)) eqn:captures;
 [|cbn [orec_ind_step post nested_typed_generic_raw_post]; intro impossible; discriminate].
 cbn [nested_template_call orec_ind_step post nested_typed_generic_raw_post]. split; [exact I|].
 intros marker fresh. apply nested_ind_bind_return. apply nested_typed_generic_prefixes_sound.
 - cbn [orec_ind_step post nested_typed_generic_raw_post]. intro impossible. discriminate.
 - intros nrec candidate fields. cbn [orec_ind_step post nested_typed_generic_raw_post]. intros _. apply sq.
   eapply ngr_nested; eassumption.
Qed.

Lemma nested_typed_generic_worker_sound : funind worker (fun _ => True) post.
Proof.
 intros q _. destruct q.
 - unfold worker, nested_typed_generic_body, nested_generic_exhaustive_argument_body_with.
 fold search.
   destruct (nested_template_absent kn depth t) eqn:absent.
   + cbn [orec_ind_step post nested_typed_generic_raw_post]. intros _. apply sq. now apply ngr_closed.
   + assert (reduce : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
       (match nested_inspection_reduct declarations kn heads t with
        | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
        | None => o_ret false end)).
     { destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step post nested_typed_generic_raw_post].
       - split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [proof].
         apply sq. eapply ngr_reduction; eassumption.
       - intro impossible. discriminate. }
     assert (fallback : orec_ind_step (nt_argument heads bound rec depth t) (fun _ => True) post
       (let '(head,args) := AstUtils.decompose_app t in
        match head with
        | Ast.tInd ind u =>
          if existsb (fun h => eqb h (ind,u)) heads then o_ret (forallb (nested_template_absent kn depth) args)
          else if eqb ind.(inductive_mind) kn then o_ret (direct_positive_occurrence kn instance arities t &&
            forallb (nested_template_absent kn depth) args)
          else nested_generic_exhaustive_open_with declarations kn search heads bound rec depth ind u args
        | _ => match nested_inspection_reduct declarations kn heads t with
          | Some next => nested_template_call (nt_argument heads bound rec depth next) o_ret
          | None => o_ret false end end)).
     { destruct (AstUtils.decompose_app t) as [head args] eqn:shape.
       destruct head; try exact reduce.
       destruct (existsb (fun h => eqb h (ind,u)) heads) eqn:member.
       - cbn [orec_ind_step post nested_typed_generic_raw_post]. intros free. apply sq. eapply ngr_head; [exact shape| |exact free].
         apply existsb_exists in member as [h [present same]]. apply eqb_eq in same. now subst h.
       - destruct (eqb ind.(inductive_mind) kn).
         + cbn [orec_ind_step post nested_typed_generic_raw_post]. intros accepted.
           apply andb_and in accepted as [recursive free]. apply sq. eapply ngr_recursive; eassumption.
         + now apply nested_typed_generic_open_sound. }
     destruct t; try exact fallback.
     * destruct (nested_template_absent kn depth t1) eqn:domain;
         cbn [nested_template_call orec_ind_step post nested_typed_generic_raw_post]; [|intro impossible; discriminate].
       split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
       apply sq. now apply ngr_product.
 - unfold worker, nested_typed_generic_body, nested_template_constructor_body.
   assert (reduct : orec_ind_step (nt_constructor heads bound rec depth head u reduce t) (fun _ => True) post
    (if reduce then match nested_inspection_reduct declarations kn heads t with
      | Some next => nested_template_call (nt_constructor heads bound rec depth head u reduce next) o_ret
      | None => o_ret false end else o_ret false)).
   { destruct reduce; [|cbn [orec_ind_step post nested_typed_generic_raw_post]; intro impossible; discriminate].
     destruct (nested_inspection_reduct declarations kn heads t) as [next|] eqn:step; [pose proof (nested_inspection_reduct_selected _ _ _ _ _ step)|];
       cbn [nested_template_call orec_ind_step post nested_typed_generic_raw_post]; [|intro impossible; discriminate].
     split; [exact I|]. intros result checked accepted. destruct (checked accepted) as [positive].
     apply sq. eapply ngrc_reduction; eassumption. }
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
     cbn [orec_ind_step post nested_typed_generic_raw_post]. intros _. apply sq. eapply ngrc_conclusion; eassumption. }
   destruct t; try exact fallback.
   + cbn [nested_template_call orec_ind_step post nested_typed_generic_raw_post]. split; [exact I|].
     intros [|] checked; [|intro impossible; discriminate]. destruct (checked eq_refl) as [domain].
     split; [exact I|]. intros result checked_body accepted. destruct (checked_body accepted) as [body].
     apply sq. now apply ngrc_product.
   + cbn [nested_template_call orec_ind_step post nested_typed_generic_raw_post]. split; [exact I|].
     intros result checked accepted. destruct (checked accepted) as [body]. apply sq. now apply ngrc_let.
 - exact I.
 - exact I.
 - unfold worker,nested_typed_generic_body.
   unfold nested_template_fresh_body. cbn.
   destruct(nested_template_freshb declarations kn candidate heads args sources)eqn:fresh;
     cbn[orec_ind_step post nested_typed_generic_raw_post].
   + exact fresh.
   + split;[exact I|]. intros result good. exact good.
Qed.

Theorem nested_typed_generic_argument_raw_sound heads bound rec depth t :
 graph worker (nt_argument heads bound rec depth t) true ->
 squash (nested_typed_generic_raw_argument declarations constraints kn instance arities heads rec depth t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) post (nt_argument heads bound rec depth t) true nested_typed_generic_worker_sound I execution eq_refl).
Qed.
Theorem nested_typed_generic_constructor_raw_sound heads bound rec depth head u reduce t :
 graph worker (nt_constructor heads bound rec depth head u reduce t) true ->
 squash (nested_typed_generic_raw_constructor declarations constraints kn instance arities heads rec depth head u reduce t).
Proof.
 intro execution.
 exact (funind_graph worker (fun _ => True) post (nt_constructor heads bound rec depth head u reduce t) true nested_typed_generic_worker_sound I execution eq_refl).
Qed.
End Soundness.

Theorem nested_typed_generic_constructors_raw_sound declarations constraints kn md arities i constructors :
 nested_typed_generic_constructors declarations constraints kn md arities i constructors ↦ true ->
 squash (All (fun cd => nested_typed_generic_raw_constructor declarations constraints kn (nested_template_instance md) arities [] [] 0
   (mkInd kn i) (nested_template_instance md) false
   (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0 (nested_template_instance md) cd.(Ast.Env.cstr_type))) constructors).
Proof.
 induction constructors as [|cd constructors ih]; intro execution.
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first rest]].
   + destruct (ih rest) as [tail].
     apply (proj2 (computational_pfix_graph_iff _ _ _)) in first.
     destruct (nested_typed_generic_constructor_raw_sound _ _ _ _ _ _ _ _ _ _ _ _ _ first) as [head].
     apply sq. now constructor.
   + destruct rest as [defined impossible]. discriminate (impossible defined).
Qed.

Definition nested_typed_generic_raw_body declarations constraints kn md arities i (body : Ast.Env.one_inductive_body) :=
 All (fun cd => nested_typed_generic_raw_constructor declarations constraints kn (nested_template_instance md) arities [] [] 0
   (mkInd kn i) (nested_template_instance md) false
   (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0 (nested_template_instance md) cd.(Ast.Env.cstr_type)))
 body.(Ast.Env.ind_ctors).

Theorem nested_typed_generic_bodies_raw_sound declarations constraints kn md arities i bodies :
 nested_typed_generic_bodies declarations constraints kn md arities i bodies ↦ true ->
 squash (Alli (nested_typed_generic_raw_body declarations constraints kn md arities) i bodies).
Proof.
 induction bodies as [|body bodies ih] in i |- *; intro execution.
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first rest]].
   + destruct (ih (S i) rest) as [tail].
     destruct (nested_typed_generic_constructors_raw_sound _ _ _ _ _ _ _ first) as [head].
     apply sq. now constructor.
   + destruct rest as [defined impossible]. discriminate (impossible defined).
Qed.

Definition nested_typed_generic_raw_block declarations constraints kn md :=
 Alli (nested_typed_generic_raw_body declarations constraints kn md
   (map (fun body => (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices))%nat)
     md.(Ast.Env.ind_bodies))) 0 md.(Ast.Env.ind_bodies).

Theorem nested_typed_generic_block_raw_sound declarations constraints kn md :
 nested_typed_generic_block declarations constraints kn md ↦ true ->
 squash (nested_typed_generic_raw_block declarations constraints kn md).
Proof. apply nested_typed_generic_bodies_raw_sound. Qed.
