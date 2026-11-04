(* Distributed under the terms of the MIT license. *)
(** Declaration-wide abstraction grammar. Classification and uniformity are
    interfaces to typed readers/comparison, not proof-body reduction. A proof
    is retained opaquely, including occurrences in its body; all structural and reduction
    rules require a non-SProp classification. The interpretation used here is
    executable; its uniformity interface has the kernel-contract correctness
    theorem [nested_kernel_uniform_total]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedUniform
 TemplateNestedPositivityTypedAbstraction TemplateDeclarationUniformity TemplateNestedPositivity TemplateNestedPositivityAbstraction
 TemplateConversion TemplateConversionTwoContexts TemplateDirectPositivity
 PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Inductive declaration_uniform_raw declarations run owner marker u members nrec :
 Ast.Env.context->list Ast.term->Ast.term->Ast.term->Type:=
| dura_proof Γ parameters t:
 nested_source_sort_with run Γ t ↦ Some sSProp ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t t
| dura_closed Γ parameters t s:
 nested_source_sort_with run Γ t ↦ Some s ->
 template_no_ind_occ owner.(inductive_mind)t ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t t
| dura_recursive Γ parameters t ind args s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 ind.(inductive_mind)=owner.(inductive_mind) -> ind.(inductive_ind)<members ->
 nested_typed_uniform_with run Γ(firstn nrec args)parameters ↦ Some true ->
 forallb(template_no_ind_occ owner.(inductive_mind))args ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t
   (Ast.mkApps(Ast.tInd marker u)(skipn nrec args))
| dura_inductive Γ parameters t ind v args output s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 AstUtils.decompose_app t=(Ast.tInd ind v,args) ->
 ind.(inductive_mind)<>owner.(inductive_mind) ->
 All2(declaration_uniform_raw declarations run owner marker u members nrec Γ parameters)args output ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t
   (Ast.mkApps(Ast.tInd ind v)output)
| dura_product Γ parameters na A B A' B' s:
 nested_source_sort_with run Γ(Ast.tProd na A B) ↦ Some s -> s<>sSProp ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters A A' ->
 declaration_uniform_raw declarations run owner marker u members nrec
   (TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B B' ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters
   (Ast.tProd na A B)(Ast.tProd na A' B')
| dura_lambda Γ parameters na A B A' B' s:
 nested_source_sort_with run Γ(Ast.tLambda na A B) ↦ Some s -> s<>sSProp ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters A A' ->
 declaration_uniform_raw declarations run owner marker u members nrec
   (TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B B' ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters
   (Ast.tLambda na A B)(Ast.tLambda na A' B')
| dura_reduction Γ parameters t next output s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 direct_positivity_reduct declarations t=Some next ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters next output ->
 declaration_uniform_raw declarations run owner marker u members nrec Γ parameters t output.

Section Soundness.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,partial(template_split_response q))(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let worker:=declaration_uniform_body declarations run owner marker u members nrec.
Let relation:=declaration_uniform_raw declarations run owner marker u members nrec.
Definition declaration_uniform_post(q:nested_typed_abstraction_request)
 (result:nested_typed_abstraction_response q):=
 forall output,result=Some output -> ∥relation q.1 q.2.1 q.2.2 output∥.
Lemma declaration_uniform_args_sound Γ parameters args a
 (k:option(list Ast.term)->orec nested_typed_abstraction_request nested_typed_abstraction_response
   (nested_typed_abstraction_response a)):
 orec_ind_step a(fun _=>True)declaration_uniform_post(k None) ->
 (forall output,All2(relation Γ parameters)args output ->
   orec_ind_step a(fun _=>True)declaration_uniform_post(k(Some output))) ->
 orec_ind_step a(fun _=>True)declaration_uniform_post
   (orec_bind(nested_typed_abstraction_args Γ parameters args)k).
Proof.
 revert k. induction args as[|arg args ih];intros k failed accepted;
 cbn[nested_typed_abstraction_args nested_typed_abstraction_call orec_bind orec_ind_step].
 - apply accepted. constructor.
 - split;[exact I|]. intros[left|]checked;[|exact failed].
   destruct(checked left eq_refl)as[head].
   apply nested_ind_bind_assoc. apply ih;[exact failed|].
   intros tail rest. apply accepted. constructor;assumption.
Qed.
Lemma declaration_uniform_nonproof_sound Γ parameters t s
 (sorted:nested_source_sort_with run Γ t ↦ Some s)(nonproof:s<>sSProp):
 orec_ind_step(Γ,(parameters,t))(fun _=>True)declaration_uniform_post
   (declaration_uniform_nonproof declarations run owner marker u members nrec Γ parameters t).
Proof.
 unfold declaration_uniform_nonproof.
 destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:closed_free.
 - cbn[orec_ind_step declaration_uniform_post]. intros output same. injection same as <-.
   apply sq. eapply dura_closed; eassumption.
 - assert(reduce:orec_ind_step(Γ,(parameters,t))(fun _=>True)declaration_uniform_post
     (match direct_positivity_reduct declarations t with
      |Some next=>nested_typed_abstraction_call Γ parameters next o_ret
      |None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)end)).
   { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step;
     cbn[nested_typed_abstraction_call orec_ind_step declaration_uniform_post].
     - split;[exact I|]. intros value checked output same.
       destruct(checked output same)as[rest]. apply sq. eapply dura_reduction;eassumption.
     - destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:absent;
       intros output same;[|discriminate]. injection same as <-.
       apply sq. eapply dura_closed;eassumption. }
   assert(fallback:orec_ind_step(Γ,(parameters,t))(fun _=>True)declaration_uniform_post
     (let '(head,args):=AstUtils.decompose_app t in
      match head with
      |Ast.tInd ind v=>
       if eqb ind.(inductive_mind)owner.(inductive_mind)then
        if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))(fun uniform=>
          o_ret(match uniform with Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
        else o_ret None
       else orec_bind(nested_typed_abstraction_args Γ parameters args)
         (fun args=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))args))
      |_=>match direct_positivity_reduct declarations t with
       |Some next=>nested_typed_abstraction_call Γ parameters next o_ret
       |None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)end end)).
   { destruct(AstUtils.decompose_app t)as[head args]eqn:shape. destruct head;try exact reduce.
     destruct(eqb ind.(inductive_mind)owner.(inductive_mind))eqn:same_block.
     - destruct(Nat.ltb ind.(inductive_ind) members && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args)eqn:checks.
       + apply andb_and in checks as[names free]. apply andb_and in names as[name universe].
         apply Nat.ltb_lt in name. apply eqb_eq in universe. subst u0.
         apply eqb_eq in same_block.
         cbn[orec_bind o_lift orec_ind_step]. intro domain.
         destruct(value(nested_typed_uniform_with run Γ(firstn nrec args)parameters)domain)as[[|]|]eqn:accepted;
         cbn[declaration_uniform_post];intros output same;try discriminate.
         injection same as <-. apply sq. eapply dura_recursive;try eassumption.
         apply(proj2(hasdef_equiv _ _ domain)). exact accepted.
       + cbn[orec_ind_step declaration_uniform_post]. intros output impossible. discriminate.
     - apply declaration_uniform_args_sound.
       + cbn[orec_ind_step declaration_uniform_post]. intros output impossible. discriminate.
       + intros output mapped. cbn[orec_ind_step declaration_uniform_post].
         intros result same. injection same as <-. apply sq. eapply dura_inductive;try eassumption.
         intro equality. rw equality eqb_refl in same_block. discriminate. }
   rw closed_free in fallback.
   destruct t;try exact fallback;
     cbn[nested_typed_abstraction_call orec_ind_step declaration_uniform_post].
   all:split;[exact I|];intros[left|]left_ok;[|intros output impossible;discriminate].
   all:destruct(left_ok left eq_refl)as[left_proof];split;[exact I|].
   all:intros[right|]right_ok output same;[|discriminate].
   all:injection same as <-;destruct(right_ok right eq_refl)as[right_proof];apply sq.
   + eapply dura_product;eassumption.
   + eapply dura_lambda;eassumption.
Qed.
Lemma declaration_uniform_worker_sound:
 funind worker(fun _=>True)declaration_uniform_post.
Proof.
 intros[Γ[parameters t]] _. unfold worker,declaration_uniform_body.
 cbn[orec_bind o_lift orec_ind_step]. intro domain.
 destruct(value(nested_source_sort_with run Γ t)domain)as[s|]eqn:classified.
 - assert(sorted:nested_source_sort_with run Γ t ↦ Some s).
   { apply(proj2(hasdef_equiv _ _ domain)). exact classified. }
   destruct s.
   + cbn[orec_ind_step declaration_uniform_post].
     intros output same. injection same as <-. apply sq. now apply dura_proof.
   + apply declaration_uniform_nonproof_sound with(s:=sProp);[exact sorted|discriminate].
   + apply declaration_uniform_nonproof_sound with(s:=sType t0);[exact sorted|discriminate].
 - cbn[orec_ind_step declaration_uniform_post]. intros output impossible. discriminate.
Qed.
Theorem declaration_uniform_sound Γ parameters source output:
 declaration_uniform_abstraction declarations run owner marker u members nrec Γ parameters source ↦ Some output ->
 ∥relation Γ parameters source output∥.
Proof.
 intro execution. apply(proj2(computational_pfix_graph_iff _ _ _))in execution.
 exact(funind_graph worker(fun _=>True)declaration_uniform_post
   (Γ,(parameters,source))(Some output)declaration_uniform_worker_sound I execution output eq_refl).
Qed.
End Soundness.
