(* Distributed under the terms of the MIT license. *)
(** Context-aware abstraction grammar. Classification and uniformity are
    interfaces to typed readers/comparison, not proof-body reduction. A proof
    can only use the owner-free identity rule; all structural and reduction
    rules require a non-SProp classification. The interpretation used here is
    executable; its uniformity interface has the kernel-contract correctness
    theorem [nested_kernel_uniform_total]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedUniform
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivity TemplateNestedPositivityAbstraction
 TemplateConversion TemplateConversionTwoContexts TemplateDirectPositivity
 PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Inductive nested_typed_raw_abstraction declarations run owner marker u nrec :
 Ast.Env.context->list Ast.term->Ast.term->Ast.term->Type:=
| ntra_closed Γ parameters t s:
 nested_source_sort_with run Γ t ↦ Some s ->
 template_no_ind_occ owner.(inductive_mind)t ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters t t
| ntra_recursive Γ parameters t args s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 AstUtils.decompose_app t=(Ast.tInd owner u,args) ->
 nested_typed_uniform_with run Γ(firstn nrec args)parameters ↦ Some true ->
 forallb(template_no_ind_occ owner.(inductive_mind))args ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters t
   (Ast.mkApps(Ast.tInd marker u)(skipn nrec args))
| ntra_inductive Γ parameters t ind v args output s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 AstUtils.decompose_app t=(Ast.tInd ind v,args) ->
 ind.(inductive_mind)<>owner.(inductive_mind) ->
 All2(nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters)args output ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters t
   (Ast.mkApps(Ast.tInd ind v)output)
| ntra_product Γ parameters na A B A' B' s:
 nested_source_sort_with run Γ(Ast.tProd na A B) ↦ Some s -> s<>sSProp ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters A A' ->
 nested_typed_raw_abstraction declarations run owner marker u nrec
   (TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B B' ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters
   (Ast.tProd na A B)(Ast.tProd na A' B')
| ntra_lambda Γ parameters na A B A' B' s:
 nested_source_sort_with run Γ(Ast.tLambda na A B) ↦ Some s -> s<>sSProp ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters A A' ->
 nested_typed_raw_abstraction declarations run owner marker u nrec
   (TemplateBasicAst.mkdecl na None A::Γ)(map(Ast.lift 1 0)parameters)B B' ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters
   (Ast.tLambda na A B)(Ast.tLambda na A' B')
| ntra_reduction Γ parameters t next output s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 direct_positivity_reduct declarations t=Some next ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters next output ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters t output.

Section Soundness.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,partial(template_split_response q))(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_typed_abstraction_body declarations run owner marker u nrec.
Let relation:=nested_typed_raw_abstraction declarations run owner marker u nrec.
Definition nested_typed_abstraction_post(q:nested_typed_abstraction_request)
 (result:nested_typed_abstraction_response q):=
 forall output,result=Some output -> ∥relation q.1 q.2.1 q.2.2 output∥.
Lemma nested_typed_args_sound Γ parameters args a
 (k:option(list Ast.term)->orec nested_typed_abstraction_request nested_typed_abstraction_response
   (nested_typed_abstraction_response a)):
 orec_ind_step a(fun _=>True)nested_typed_abstraction_post(k None) ->
 (forall output,All2(relation Γ parameters)args output ->
   orec_ind_step a(fun _=>True)nested_typed_abstraction_post(k(Some output))) ->
 orec_ind_step a(fun _=>True)nested_typed_abstraction_post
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
Lemma nested_typed_nonproof_sound Γ parameters t s
 (sorted:nested_source_sort_with run Γ t ↦ Some s)(nonproof:s<>sSProp):
 orec_ind_step(Γ,(parameters,t))(fun _=>True)nested_typed_abstraction_post
   (nested_typed_abstraction_nonproof declarations run owner marker u nrec Γ parameters t).
Proof.
 unfold nested_typed_abstraction_nonproof.
 destruct(nested_template_abstraction_shortcut owner parameters t)eqn:closed_free.
 - apply andb_and in closed_free as[absent free].
   cbn[orec_ind_step nested_typed_abstraction_post]. intros output same. injection same as <-.
   apply sq. eapply ntra_closed; eassumption.
 - assert(reduce:orec_ind_step(Γ,(parameters,t))(fun _=>True)nested_typed_abstraction_post
     (match direct_positivity_reduct declarations t with
      |Some next=>nested_typed_abstraction_call Γ parameters next o_ret
      |None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)end)).
   { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step;
     cbn[nested_typed_abstraction_call orec_ind_step nested_typed_abstraction_post].
     - split;[exact I|]. intros value checked output same.
       destruct(checked output same)as[rest]. apply sq. eapply ntra_reduction;eassumption.
     - destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:absent;
       intros output same;[|discriminate]. injection same as <-.
       apply sq. eapply ntra_closed;eassumption. }
   assert(fallback:orec_ind_step(Γ,(parameters,t))(fun _=>True)nested_typed_abstraction_post
     (let '(head,args):=AstUtils.decompose_app t in
      match head with
      |Ast.tInd ind v=>
       if eqb ind.(inductive_mind)owner.(inductive_mind)then
        if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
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
     - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args)eqn:checks.
       + apply andb_and in checks as[names free]. apply andb_and in names as[name universe].
         apply eqb_eq in name. apply eqb_eq in universe. subst ind u0.
         cbn[orec_bind o_lift orec_ind_step]. intro domain.
         destruct(value(nested_typed_uniform_with run Γ(firstn nrec args)parameters)domain)as[[|]|]eqn:accepted;
         cbn[nested_typed_abstraction_post];intros output same;try discriminate.
         injection same as <-. apply sq. eapply ntra_recursive;try eassumption.
         apply(proj2(hasdef_equiv _ _ domain)). exact accepted.
       + cbn[orec_ind_step nested_typed_abstraction_post]. intros output impossible. discriminate.
     - apply nested_typed_args_sound.
       + cbn[orec_ind_step nested_typed_abstraction_post]. intros output impossible. discriminate.
       + intros output mapped. cbn[orec_ind_step nested_typed_abstraction_post].
         intros result same. injection same as <-. apply sq. eapply ntra_inductive;try eassumption.
         intro equality. rw equality eqb_refl in same_block. discriminate. }
   destruct t;try exact fallback;
     cbn[nested_typed_abstraction_call orec_ind_step nested_typed_abstraction_post].
   all:split;[exact I|];intros[left|]left_ok;[|intros output impossible;discriminate].
   all:destruct(left_ok left eq_refl)as[left_proof];split;[exact I|].
   all:intros[right|]right_ok output same;[|discriminate].
   all:injection same as <-;destruct(right_ok right eq_refl)as[right_proof];apply sq.
   + eapply ntra_product;eassumption.
   + eapply ntra_lambda;eassumption.
Qed.
Lemma nested_typed_abstraction_worker_sound:
 funind worker(fun _=>True)nested_typed_abstraction_post.
Proof.
 intros[Γ[parameters t]] _. unfold worker,nested_typed_abstraction_body.
 cbn[orec_bind o_lift orec_ind_step]. intro domain.
 destruct(value(nested_source_sort_with run Γ t)domain)as[s|]eqn:classified.
 - assert(sorted:nested_source_sort_with run Γ t ↦ Some s).
   { apply(proj2(hasdef_equiv _ _ domain)). exact classified. }
   destruct s.
   + cbn[orec_ind_step nested_typed_abstraction_post].
     destruct(template_no_ind_occ owner.(inductive_mind)t)eqn:absent;
       intros output same;[|discriminate]. injection same as <-.
     apply sq. eapply ntra_closed;eassumption.
   + apply nested_typed_nonproof_sound with(s:=sProp);[exact sorted|discriminate].
   + apply nested_typed_nonproof_sound with(s:=sType t0);[exact sorted|discriminate].
 - cbn[orec_ind_step nested_typed_abstraction_post]. intros output impossible. discriminate.
Qed.
Theorem nested_typed_abstraction_sound Γ parameters source output:
 nested_typed_abstraction declarations run owner marker u nrec Γ parameters source ↦ Some output ->
 ∥relation Γ parameters source output∥.
Proof.
 intro execution. apply(proj2(computational_pfix_graph_iff _ _ _))in execution.
 exact(funind_graph worker(fun _=>True)nested_typed_abstraction_post
   (Γ,(parameters,source))(Some output)nested_typed_abstraction_worker_sound I execution output eq_refl).
Qed.
End Soundness.

Lemma nested_partial_result_unique {A}(p:partial A)x y:
 p ↦ x -> p ↦ y -> x=y.
Proof.
 intros[domain first][_ second]. rw -(first domain) -(second domain). reflexivity.
Qed.
Theorem nested_typed_raw_proof_identity declarations run owner marker u nrec Γ parameters source output
 (classified:nested_source_sort_with run Γ source ↦ Some sSProp)
 (abstracted:nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output):
 output=source.
Proof.
 destruct abstracted;[reflexivity|..].
 all:match goal with h:nested_source_sort_with _ _ _ ↦ Some ?s |- _=>
     pose proof(nested_partial_result_unique _ _ _ classified h)as same end.
 all:injection same;intro;subst;contradiction.
Qed.
Lemma nested_typed_raw_abstraction_absent declarations run owner marker u nrec
 (different:marker.(inductive_mind)<>owner.(inductive_mind)):
 forall Γ parameters source output,
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output ->
 template_no_ind_occ owner.(inductive_mind)output.
Proof.
 fix ih 5. intros Γ parameters source output abstracted. destruct abstracted.
 - assumption.
 - rw template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn[template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + eapply forallb_skipn. eassumption.
 - rw template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn[template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + apply All_forallb. clear e. revert args output a. fix fields 3.
     intros args output mapped. destruct mapped;constructor.
     * eapply ih;eassumption.
     * eapply fields;eassumption.
 - apply andb_and. split;eapply ih;eassumption.
 - apply andb_and. split;eapply ih;eassumption.
 - eapply ih;eassumption.
Qed.
