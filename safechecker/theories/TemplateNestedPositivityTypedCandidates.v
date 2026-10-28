(* Distributed under the terms of the MIT license. *)
(** Exhaustive alternatives for context-aware abstraction. Classification
    happens BEFORE enumerating children, including when the identity candidate
    will be tried first. A failed field check therefore cannot make fallback
    traverse or reduce an SProp proof. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectPositivity TemplateNestedPositivityTypedUniform
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityAbstraction TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityAbstractionCandidates TemplateNestedPositivityCandidateSearch
 PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_typed_candidate_response(_:nested_typed_abstraction_request):=list Ast.term.
Definition nested_typed_candidate_call {C} Γ parameters t
 (next:list Ast.term->orec nested_typed_abstraction_request nested_typed_candidate_response C):=
 @o_rec nested_typed_abstraction_request nested_typed_candidate_response C(Γ,(parameters,t))next.
Fixpoint nested_typed_candidate_arguments Γ parameters args:
 orec nested_typed_abstraction_request nested_typed_candidate_response(list(list Ast.term)):=
 match args with
 | []=>o_ret [[]]
 | arg::args=>nested_typed_candidate_call Γ parameters arg(fun first=>
   orec_bind(nested_typed_candidate_arguments Γ parameters args)(fun rest=>
     o_ret(nested_candidate_pairs(@cons Ast.term)first rest)))
 end.
Definition nested_typed_candidate_children declarations
 (run:forall q,partial(template_split_response q))owner marker u nrec Γ parameters t:
 orec nested_typed_abstraction_request nested_typed_candidate_response(list Ast.term):=
 match t with
 | Ast.tProd na A B=>nested_typed_candidate_call Γ parameters A(fun left=>
   nested_typed_candidate_call(TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B(fun right=>
     o_ret(nested_candidate_pairs(Ast.tProd na)left right)))
 | Ast.tLambda na A B=>nested_typed_candidate_call Γ parameters A(fun left=>
   nested_typed_candidate_call(TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B(fun right=>
     o_ret(nested_candidate_pairs(Ast.tLambda na)left right)))
 | _=>let '(head,args):=AstUtils.decompose_app t in
   match head with
   | Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))(fun uniform=>
           o_ret(match uniform with
           |Some true=>[Ast.mkApps(Ast.tInd marker u)(skipn nrec args)]|_=>[]end))
       else o_ret []
     else orec_bind(nested_typed_candidate_arguments Γ parameters args)
       (fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))
   | _=>match direct_positivity_reduct declarations t with
     |Some next=>nested_typed_candidate_call Γ parameters next o_ret|None=>o_ret []end
   end
 end.
Definition nested_typed_candidate_body declarations run owner marker u nrec
 (request:nested_typed_abstraction_request):
 orec nested_typed_abstraction_request nested_typed_candidate_response
   (nested_typed_candidate_response request):=
 let '(Γ,(parameters,t)):=request in
 orec_bind(o_lift(nested_source_sort_with run Γ t))(fun sorted=>
 let identity:=if template_no_ind_occ owner.(inductive_mind)t then [t]else []in
 match sorted with
 | Some sSProp=>o_ret identity
 | Some _=>orec_bind(nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t)
   (fun results=>o_ret(identity++results))
 | None=>o_ret []
 end).
Definition nested_typed_candidates declarations run owner marker u nrec Γ parameters t:=
 computational_pfix(nested_typed_candidate_body declarations run owner marker u nrec)(Γ,(parameters,t)).

Definition nested_typed_candidate_preferred {Q R} declarations run owner marker u nrec Γ parameters source
 (check:Ast.term->orec Q R bool):orec Q R bool:=
 let fallback:=orec_bind(o_lift(nested_typed_candidates declarations run owner marker u nrec Γ parameters source))
   (nested_candidate_search check)in
 orec_bind(o_lift(nested_typed_abstraction declarations run owner marker u nrec Γ parameters source))
 (fun chosen=>match chosen with
 | Some output=>orec_bind(check output)(fun accepted=>if accepted then o_ret true else fallback)
 | None=>fallback end).

Theorem nested_typed_candidates_proof_leaf declarations run owner marker u nrec Γ parameters t
 (classified:nested_source_sort_with run Γ t ↦ Some sSProp):
 nested_typed_candidates declarations run owner marker u nrec Γ parameters t ↦
 (if template_no_ind_occ owner.(inductive_mind)t then [t]else []).
Proof.
 apply computational_pfix_graph_iff,orec_returns_graph.
 cbn[nested_typed_candidate_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - constructor.
Qed.

Theorem nested_typed_proof_fallback_rejects {Q R}(worker:forall q:Q,orec Q R(R q))
 declarations run owner marker u nrec Γ parameters t (check:Ast.term->orec Q R bool)
 (classified:nested_source_sort_with run Γ t ↦ Some sSProp)
 (checked:orec_returns worker(check t)false):
 orec_returns worker(nested_typed_candidate_preferred declarations run owner marker u nrec Γ parameters t check)false.
Proof.
 unfold nested_typed_candidate_preferred. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact(nested_typed_abstraction_proof_leaf _ _ _ _ _ _ _ _ _ classified).
 - destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:absent.
   + eapply orec_returns_bind;[exact checked|]. eapply orec_returns_bind.
     * apply nested_candidate_lift_returns. pose proof(nested_typed_candidates_proof_leaf
         declarations run owner marker u nrec Γ parameters t classified)as choices.
       rw absent in choices. exact choices.
     * cbn[nested_candidate_search]. eapply orec_returns_bind;[exact checked|constructor].
   + eapply orec_returns_bind.
     * apply nested_candidate_lift_returns. pose proof(nested_typed_candidates_proof_leaf
         declarations run owner marker u nrec Γ parameters t classified)as choices.
       rw absent in choices. exact choices.
     * constructor.
Qed.

Section Soundness.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,partial(template_split_response q))(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_typed_candidate_body declarations run owner marker u nrec.
Let relation:=nested_typed_raw_abstraction declarations run owner marker u nrec.
Definition nested_typed_candidate_post(q:nested_typed_abstraction_request)(results:nested_typed_candidate_response q) : Prop :=
 ∥All(relation q.1 q.2.1 q.2.2)results∥.
Lemma nested_typed_candidate_add_identity Γ parameters source results s
 (sorted:nested_source_sort_with run Γ source ↦ Some s):
 All(relation Γ parameters source)results ->
 nested_typed_candidate_post(Γ,(parameters,source))
 ((if template_no_ind_occ owner.(inductive_mind)source then [source] else [])++results).
Proof.
 intro checked. apply sq,All_app_inv; [|exact checked].
 destruct(template_no_ind_occ owner.(inductive_mind)source)eqn:absent; constructor.
 - eapply ntra_closed; eassumption.
 - constructor.
Qed.
Lemma nested_typed_candidate_args_sound Γ parameters args a
 (k:list(list Ast.term)->orec nested_typed_abstraction_request nested_typed_candidate_response(nested_typed_candidate_response a)) :
 (forall results,All(All2(relation Γ parameters)args)results ->
   orec_ind_step a (fun _=>True)nested_typed_candidate_post(k results)) ->
 orec_ind_step a (fun _=>True)nested_typed_candidate_post(orec_bind(nested_typed_candidate_arguments Γ parameters args)k).
Proof.
 revert k. induction args as [|arg args ih]; intros k accepted;
 cbn[nested_typed_candidate_arguments nested_typed_candidate_call orec_bind orec_ind_step].
 - apply accepted. constructor; constructor.
 - split; [exact I|]. intros results [checked].
   apply nested_ind_bind_assoc. apply ih. intros tails ready. apply accepted.
   eapply nested_candidate_pairs_All; [exact checked|exact ready|].
   intros x xs head tail. now constructor.
Qed.
Lemma nested_typed_candidate_nonproof_sound Γ parameters t s
 (sorted:nested_source_sort_with run Γ t ↦ Some s)(nonproof:s<>sSProp):
 orec_ind_step(Γ,(parameters,t))(fun _=>True)nested_typed_candidate_post
 (orec_bind(nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t)
 (fun results=>o_ret((if template_no_ind_occ owner.(inductive_mind)t then [t]else [])++results))).
Proof.
 unfold nested_typed_candidate_children.
 set(identity:=if template_no_ind_occ owner.(inductive_mind)t then [t] else []).
 assert(reduce:orec_ind_step(Γ,(parameters,t))(fun _=>True)nested_typed_candidate_post
   (orec_bind(match direct_positivity_reduct declarations t with
    |Some next=>nested_typed_candidate_call Γ parameters next o_ret|None=>o_ret [] end)
    (fun results=>o_ret(identity++results)))).
 { destruct(direct_positivity_reduct declarations t) as [next|]eqn:step;
   cbn[nested_typed_candidate_call orec_bind orec_ind_step].
   - split; [exact I|]. intros results [checked]. apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted).
     eapply All_impl; [exact checked|]. intros output abstracted. eapply ntra_reduction;eassumption.
   - apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted). constructor. }
 assert(fallback:orec_ind_step(Γ,(parameters,t))(fun _=>True)nested_typed_candidate_post
   (orec_bind(let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind v=>if eqb ind.(inductive_mind)owner.(inductive_mind) then
      if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
       orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))
         (fun uniform=>o_ret(match uniform with Some true=>[Ast.mkApps(Ast.tInd marker u)(skipn nrec args)]|_=>[]end))
      else o_ret []
     else orec_bind(nested_typed_candidate_arguments Γ parameters args)(fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))
    | _=>match direct_positivity_reduct declarations t with
      | Some next=>nested_typed_candidate_call Γ parameters next o_ret|None=>o_ret [] end end)
    (fun results=>o_ret(identity++results)))).
 { destruct(AstUtils.decompose_app t) as [head args]eqn:shape. destruct head; try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind))eqn:same.
   - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args)eqn:checks.
     + apply andb_and in checks as [names absent]. apply andb_and in names as [name universe].
       apply eqb_eq in name. apply eqb_eq in universe. subst ind u0.
       cbn[orec_bind o_lift orec_ind_step]. intro domain.
       destruct(value(nested_typed_uniform_with run Γ(firstn nrec args)parameters)domain)as[[|]|]eqn:accepted.
       * apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted). constructor;[|constructor].
         eapply ntra_recursive;try eassumption.
         apply(proj2(hasdef_equiv _ _ domain)). exact accepted.
       * apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted). constructor.
       * apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted). constructor.
     + cbn[orec_bind orec_ind_step]. apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted). constructor.
   - eapply (@nested_ind_bind_assoc nested_typed_abstraction_request nested_typed_candidate_response
       (list(list Ast.term))(list Ast.term)(Γ,(parameters,t))(fun _=>True)nested_typed_candidate_post).
     apply nested_typed_candidate_args_sound. intros results checked.
     cbn[orec_bind orec_ind_step]. apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted),All_map.
     eapply All_impl; [exact checked|]. intros output abstracted. eapply ntra_inductive.
     + exact sorted.
     + exact nonproof.
     + exact shape.
     + intro equal. rw equal eqb_refl in same. discriminate.
     + exact abstracted. }
 destruct t; try exact fallback.
 all: cbn[nested_typed_candidate_call orec_bind orec_ind_step].
 all: split; [exact I|].
 all: intros left [first]; split; [exact I|].
 all: intros right [second]; apply (nested_typed_candidate_add_identity _ _ _ _ _ sorted).
 all: eapply nested_candidate_pairs_All; [exact first|exact second|].
 all: intros x y hx hy; first[eapply ntra_product|eapply ntra_lambda];eassumption.
Qed.

Lemma nested_typed_candidate_worker_sound:funind worker(fun _=>True)nested_typed_candidate_post.
Proof.
 intros[Γ[parameters t]] _. unfold worker,nested_typed_candidate_body.
 cbn[orec_bind o_lift orec_ind_step]. intro domain.
 destruct(value(nested_source_sort_with run Γ t)domain)as[s|]eqn:classified.
 - assert(sorted:nested_source_sort_with run Γ t ↦ Some s).
   { apply(proj2(hasdef_equiv _ _ domain)). exact classified. }
   destruct s.
   + cbn[orec_ind_step nested_typed_candidate_post]. apply sq.
     destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:absent;constructor.
     * eapply ntra_closed;eassumption.
     * constructor.
   + apply nested_typed_candidate_nonproof_sound with(s:=sProp);[exact sorted|discriminate].
   + apply nested_typed_candidate_nonproof_sound with(s:=sType t0);[exact sorted|discriminate].
 - cbn[orec_ind_step nested_typed_candidate_post]. apply sq. constructor.
Qed.
Theorem nested_typed_candidates_sound Γ parameters source results:
 nested_typed_candidates declarations run owner marker u nrec Γ parameters source ↦ results ->
 ∥All(relation Γ parameters source)results∥.
Proof.
 intro execution. apply(proj2(computational_pfix_graph_iff _ _ _))in execution.
 exact(funind_graph worker(fun _=>True)nested_typed_candidate_post
   (Γ,(parameters,source))results nested_typed_candidate_worker_sound I execution).
Qed.
End Soundness.

(** Both the preferred result and an accepted fallback candidate satisfy the
    same grammar. This is the search-policy contract used by the exhaustive
    container driver. *)
Theorem nested_typed_candidate_preferred_sound {Q R}(worker:forall q:Q,orec Q R(R q))
 declarations run owner marker u nrec Γ parameters source(check:Ast.term->orec Q R bool):
 orec_returns worker(nested_typed_candidate_preferred declarations run owner marker u nrec Γ parameters source check)true ->
 ∥∑ output,nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output *
   orec_returns worker(check output)true∥.
Proof.
 assert(fallback:orec_returns worker
   (orec_bind(o_lift(nested_typed_candidates declarations run owner marker u nrec Γ parameters source))
     (nested_candidate_search check))true ->
   ∥∑ output,nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output *
     orec_returns worker(check output)true∥).
 { intro execution. apply orec_returns_bind_inv in execution as[results[enumerated checked]].
   apply nested_candidate_lift_inv in enumerated.
   destruct(nested_candidate_search_sound worker check _ checked)as[output[member accepted]].
   destruct(nested_typed_candidates_sound declarations run owner marker u nrec _ _ _ _ enumerated)as[candidates].
   destruct(All_In _ _ _ member candidates)as[abstracted].
   apply sq. exists output. split;assumption. }
 unfold nested_typed_candidate_preferred. intro execution.
 apply orec_returns_bind_inv in execution as[preferred[chosen checked]].
 apply nested_candidate_lift_inv in chosen. destruct preferred as[output|].
 - apply orec_returns_bind_inv in checked as[accepted[field rest]]. destruct accepted.
   + destruct(nested_typed_abstraction_sound declarations run owner marker u nrec _ _ _ _ chosen)as[abstracted].
     apply sq. exists output. split;assumption.
   + exact(fallback rest).
 - exact(fallback checked).
Qed.
