(* Distributed under the terms of the MIT license. *)
(** Finite enumeration of every raw constructor abstraction. Owner-free syntax
    contributes its identity abstraction as well as the alternatives obtained
    by visiting children or selected reducts. Uniformity reuses the existing
    worker. Source accessibility proves termination, and list membership is
    equivalent to the original raw abstraction relation. No execution bound
    or normal-source hypothesis is used. This module supplies a fallback
    primitive; the public positivity worker is integrated separately. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityUniform TemplateNestedPositivityAbstraction
 TemplateNestedPositivityAbstractionTotal PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_candidate_request := (list Ast.term * Ast.term)%type.
Definition nested_candidate_response (_:nested_candidate_request) := list Ast.term.
Definition nested_candidate_call {C} parameters t
 (next:list Ast.term -> orec nested_candidate_request nested_candidate_response C) :=
 @o_rec nested_candidate_request nested_candidate_response C (parameters,t) next.
Definition nested_candidate_pairs {A B C}(f:A->B->C)(left:list A)(right:list B) :=
 flat_map(fun x=>map(f x)right)left.
Fixpoint nested_candidate_arguments parameters args :
 orec nested_candidate_request nested_candidate_response (list(list Ast.term)) :=
 match args with
 | []=>o_ret [[]]
 | arg::args=>nested_candidate_call parameters arg(fun first=>
   orec_bind(nested_candidate_arguments parameters args)(fun rest=>
     o_ret(nested_candidate_pairs (@cons Ast.term)first rest)))
 end.
Definition nested_candidate_children declarations kn instance arities owner marker u nrec parameters t :
 orec nested_candidate_request nested_candidate_response(list Ast.term) :=
match t with
 | Ast.tProd na A B=>nested_candidate_call parameters A(fun left=>
   nested_candidate_call(map(Ast.lift 1 0)parameters)B(fun right=>
     o_ret(nested_candidate_pairs(Ast.tProd na)left right)))
 | Ast.tLambda na A B=>nested_candidate_call parameters A(fun left=>
   nested_candidate_call(map(Ast.lift 1 0)parameters)B(fun right=>
     o_ret(nested_candidate_pairs(Ast.tLambda na)left right)))
 | _=>let '(head,args):=AstUtils.decompose_app t in
   match head with
   | Ast.tInd ind v=>
     if eqb ind.(inductive_mind) owner.(inductive_mind) then
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(template_nested_positivity declarations kn instance arities
           (nt_uniform(firstn nrec args)parameters)))(fun uniform=>
           o_ret(if uniform then [Ast.mkApps(Ast.tInd marker u)(skipn nrec args)] else []))
       else o_ret []
     else orec_bind(nested_candidate_arguments parameters args)(fun results=>
       o_ret(map(Ast.mkApps(Ast.tInd ind v))results))
   | _=>match direct_positivity_reduct declarations t with
     | Some next=>nested_candidate_call parameters next o_ret
     | None=>o_ret [] end
   end
 end.
Definition nested_candidate_body declarations kn instance arities owner marker u nrec
 (request:nested_candidate_request) :
 orec nested_candidate_request nested_candidate_response(nested_candidate_response request) :=
 let '(parameters,t):=request in
 orec_bind(nested_candidate_children declarations kn instance arities owner marker u nrec parameters t)
 (fun results=>o_ret((if template_no_ind_occ owner.(inductive_mind)t then [t] else [])++results)).
Definition nested_abstraction_candidates declarations kn instance arities owner marker u nrec parameters t :=
 computational_pfix(nested_candidate_body declarations kn instance arities owner marker u nrec)(parameters,t).
Lemma nested_candidate_lift_returns {A B C}(worker:forall a,orec A B(B a))(p:partial C)result :
 p ↦ result -> orec_returns worker (o_lift p) result.
Proof.
 intros [domain computed]. unfold o_lift. apply returns_guard with(h:=domain).
 rw(computed domain). constructor.
Qed.
Lemma nested_candidate_pairs_member {A B C}(f:A->B->C)left right result :
 In result(nested_candidate_pairs f left right) <->
 exists x y, In x left /\ In y right /\ result=f x y.
Proof.
 unfold nested_candidate_pairs. rw in_flat_map. split.
 - intros[x [member mapped]]. apply in_map_iff in mapped as [y [same present]].
   exists x,y. repeat split; auto.
 - intros[x [y [member [present same]]]]. exists x. split; [exact member|].
   subst result. now apply in_map.
Qed.
Section Total.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)
 (arities:list nat)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_candidate_body declarations kn instance arities owner marker u nrec.
Lemma nested_candidate_arguments_total parameters args :
 All(fun arg=>exists results,graph worker(parameters,arg)results)args ->
 exists results,orec_returns worker(nested_candidate_arguments parameters args)results.
Proof.
 intro ready. induction ready as [|arg args [first checked] ready [rest tail]].
 - exists[[]]. constructor.
 - cbn[nested_candidate_arguments]. eexists. eapply returns_call; [exact checked|].
   eapply orec_returns_bind; [exact tail|constructor].
Qed.
Theorem nested_abstraction_candidates_total source :
 Acc(nested_abstraction_descent declarations)source -> forall parameters,
 exists results,graph worker(parameters,source)results.
Proof.
 intro accessible. induction accessible as [t children ih]. intro parameters.
 assert(body_total:exists results,orec_returns worker
   (nested_candidate_body declarations kn instance arities owner marker u nrec(parameters,t))results).
 { unfold nested_candidate_body,nested_candidate_children.
   assert(reduce:exists results,orec_returns worker
    (match direct_positivity_reduct declarations t with
     | Some next=>nested_candidate_call parameters next o_ret|None=>o_ret [] end)results).
   { destruct(direct_positivity_reduct declarations t) as [next|]eqn:step.
     - destruct(ih next(nad_reduction _ _ _ step)parameters) as [results checked].
       exists results. eapply returns_call; [exact checked|constructor].
     - exists[]. constructor. }
   assert(fallback:exists results,orec_returns worker
     (let '(head,args):=AstUtils.decompose_app t in
      match head with
      | Ast.tInd ind v=>if eqb ind.(inductive_mind)owner.(inductive_mind) then
        if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(template_nested_positivity declarations kn instance arities
           (nt_uniform(firstn nrec args)parameters)))(fun uniform=>
           o_ret(if uniform then [Ast.mkApps(Ast.tInd marker u)(skipn nrec args)] else []))
        else o_ret []
       else orec_bind(nested_candidate_arguments parameters args)(fun results=>
         o_ret(map(Ast.mkApps(Ast.tInd ind v))results))
      | _=>match direct_positivity_reduct declarations t with
        | Some next=>nested_candidate_call parameters next o_ret|None=>o_ret [] end end)results).
   { destruct(AstUtils.decompose_app t) as [head args]eqn:shape.
     destruct head; try exact reduce.
     destruct(eqb ind.(inductive_mind)owner.(inductive_mind)); [destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args)|].
     - assert(normal:All(Acc(fun next source=>direct_positivity_reduct declarations source=Some next))(firstn nrec args)).
       { apply All_firstn,In_All. intros arg member. apply nested_abstraction_reduction_accessible,children.
         eapply nad_argument; eassumption. }
       destruct(nested_template_uniform_total declarations kn instance arities _ parameters normal) as [accepted checked].
       eexists. eapply orec_returns_bind.
       + apply nested_candidate_lift_returns,template_nested_positivity_graph_value. exact checked.
       + constructor.
     - exists[]. constructor.
     - assert(ready:All(fun arg=>exists results,graph worker(parameters,arg)results)args).
       { apply In_All. intros arg member. apply ih. eapply nad_argument; eassumption. }
       destruct(nested_candidate_arguments_total _ _ ready) as [results checked].
       eexists. eapply orec_returns_bind; [exact checked|constructor]. }
   destruct t; try (destruct fallback as [results checked]; eexists;
     eapply orec_returns_bind; [exact checked|constructor]).
   all: destruct(ih t1 (ltac:(constructor))parameters) as [left first].
   all: destruct(ih t2 (ltac:(constructor))(map(Ast.lift 1 0)parameters)) as [right second].
   all: eexists; eapply orec_returns_bind;
     [eapply returns_call; [exact first|]; eapply returns_call; [exact second|constructor]|constructor]. }
 destruct body_total as [results checked]. exists results. unfold graph. now apply orec_returns_graph.
Qed.
End Total.
Lemma nested_candidate_pairs_All {A B C}(P:A->Type)(Q:B->Type)(R:C->Type)
 (f:A->B->C)left right : All P left -> All Q right ->
 (forall x y,P x -> Q y -> R(f x y)) -> All R(nested_candidate_pairs f left right).
Proof.
 intros first second combine. induction first as [|x xs hx first ih]; unfold nested_candidate_pairs in *; cbn.
 - constructor.
 - apply All_app_inv; [|exact ih]. apply All_map.
   eapply All_impl; [exact second|]. intros y hy. now apply combine.
Qed.
Section Soundness.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)
 (arities:list nat)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_candidate_body declarations kn instance arities owner marker u nrec.
Let relation:=nested_raw_abstraction declarations owner marker u nrec.
Definition nested_candidate_post(q:nested_candidate_request)(results:nested_candidate_response q) : Prop :=
 ∥All(relation q.1 q.2)results∥.
Lemma nested_candidate_add_identity parameters source results :
 All(relation parameters source)results ->
 nested_candidate_post(parameters,source)
 ((if template_no_ind_occ owner.(inductive_mind)source then [source] else [])++results).
Proof.
 intro checked. apply sq,All_app_inv; [|exact checked].
 destruct(template_no_ind_occ owner.(inductive_mind)source)eqn:absent; constructor.
 - now apply nra_closed.
 - constructor.
Qed.
Lemma nested_candidate_args_sound parameters args a
 (k:list(list Ast.term)->orec nested_candidate_request nested_candidate_response(nested_candidate_response a)) :
 (forall results,All(All2(relation parameters)args)results ->
   orec_ind_step a (fun _=>True)nested_candidate_post(k results)) ->
 orec_ind_step a (fun _=>True)nested_candidate_post(orec_bind(nested_candidate_arguments parameters args)k).
Proof.
 revert k. induction args as [|arg args ih]; intros k accepted;
 cbn[nested_candidate_arguments nested_candidate_call orec_bind orec_ind_step].
 - apply accepted. constructor; constructor.
 - split; [exact I|]. intros results [checked].
   apply nested_ind_bind_assoc. apply ih. intros tails ready. apply accepted.
   eapply nested_candidate_pairs_All; [exact checked|exact ready|].
   intros x xs head tail. now constructor.
Qed.
Lemma nested_candidate_worker_sound : funind worker(fun _=>True)nested_candidate_post.
Proof.
 intros [parameters t] _. unfold worker,nested_candidate_body,nested_candidate_children.
 set(identity:=if template_no_ind_occ owner.(inductive_mind)t then [t] else []).
 assert(reduce:orec_ind_step(parameters,t)(fun _=>True)nested_candidate_post
   (orec_bind(match direct_positivity_reduct declarations t with
    |Some next=>nested_candidate_call parameters next o_ret|None=>o_ret [] end)
    (fun results=>o_ret(identity++results)))).
 { destruct(direct_positivity_reduct declarations t) as [next|]eqn:step;
   cbn[nested_candidate_call orec_bind orec_ind_step].
   - split; [exact I|]. intros results [checked]. apply nested_candidate_add_identity.
     eapply All_impl; [exact checked|]. intros output abstracted. now eapply nra_reduction.
   - apply nested_candidate_add_identity. constructor. }
 assert(fallback:orec_ind_step(parameters,t)(fun _=>True)nested_candidate_post
   (orec_bind(let '(head,args):=AstUtils.decompose_app t in
    match head with
    | Ast.tInd ind v=>if eqb ind.(inductive_mind)owner.(inductive_mind) then
      if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
       orec_bind(o_lift(template_nested_positivity declarations kn instance arities(nt_uniform(firstn nrec args)parameters)))
         (fun uniform=>o_ret(if uniform then [Ast.mkApps(Ast.tInd marker u)(skipn nrec args)] else []))
      else o_ret []
     else orec_bind(nested_candidate_arguments parameters args)(fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))
    | _=>match direct_positivity_reduct declarations t with
      | Some next=>nested_candidate_call parameters next o_ret|None=>o_ret [] end end)
    (fun results=>o_ret(identity++results)))).
 { destruct(AstUtils.decompose_app t) as [head args]eqn:shape. destruct head; try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind))eqn:same.
   - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args)eqn:checks.
     + apply andb_and in checks as [names absent]. apply andb_and in names as [name universe].
       apply eqb_eq in name. apply eqb_eq in universe. subst ind u0.
       cbn[orec_bind o_lift orec_ind_step]. intro domain.
       destruct(value (template_nested_positivity declarations kn instance arities(nt_uniform(firstn nrec args)parameters))domain)eqn:accepted.
       * assert(execution:graph(nested_template_body declarations kn instance arities)(nt_uniform(firstn nrec args)parameters)true).
         { apply(proj2(computational_pfix_graph_iff _ _ _)).
           apply(proj2(hasdef_equiv _ _ domain)). exact accepted. }
         destruct(nested_template_uniform_sound declarations kn instance arities _ _ execution)as[uniform].
         apply nested_candidate_add_identity. constructor; [|constructor]. eapply nra_recursive; eassumption.
       * apply nested_candidate_add_identity. constructor.
     + cbn[orec_bind orec_ind_step]. apply nested_candidate_add_identity. constructor.
   - eapply (@nested_ind_bind_assoc nested_candidate_request nested_candidate_response
       (list(list Ast.term))(list Ast.term)(parameters,t)(fun _=>True)nested_candidate_post).
     apply nested_candidate_args_sound. intros results checked.
     cbn[orec_bind orec_ind_step]. apply nested_candidate_add_identity,All_map.
     eapply All_impl; [exact checked|]. intros output abstracted. eapply nra_inductive.
     + exact shape.
     + intro equal. rw equal eqb_refl in same. discriminate.
     + exact abstracted. }
 destruct t; try exact fallback.
 all: cbn[nested_candidate_call orec_bind orec_ind_step].
 all: split; [exact I|].
 all: intros left [first]; split; [exact I|].
 all: intros right [second]; apply nested_candidate_add_identity.
 all: eapply nested_candidate_pairs_All; [exact first|exact second|].
 all: intros x y hx hy; constructor; assumption.
Qed.
Theorem nested_abstraction_candidates_sound parameters source results :
 graph worker(parameters,source)results -> ∥All(relation parameters source)results∥.
Proof.
 intro execution. exact(funind_graph worker(fun _=>True)nested_candidate_post
   (parameters,source)results nested_candidate_worker_sound I execution).
Qed.
End Soundness.
Lemma nested_candidate_lift_inv {A B C}(worker:forall a,orec A B(B a))(p:partial C)result :
 orec_returns worker(o_lift p)result -> p ↦ result.
Proof.
 intro execution. unfold o_lift in execution. depelim execution.
 apply(proj2(hasdef_equiv _ _ h)). now apply orec_returns_ret_inv in execution.
Qed.
Section Inversion.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)
 (arities:list nat)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_candidate_body declarations kn instance arities owner marker u nrec.
Lemma nested_candidate_execution_parts parameters source results :
 graph worker(parameters,source)results -> exists choices,
 orec_returns worker(nested_candidate_children declarations kn instance arities owner marker u nrec parameters source)choices /\
 results=(if template_no_ind_occ owner.(inductive_mind)source then [source] else [])++choices.
Proof.
 intro execution. apply orec_graph_returns in execution.
 change(orec_returns worker(orec_bind
   (nested_candidate_children declarations kn instance arities owner marker u nrec parameters source)
   (fun choices=>o_ret((if template_no_ind_occ owner.(inductive_mind)source then [source] else [])++choices)))results)in execution.
 apply orec_returns_bind_inv in execution as [choices [checked returned]].
 apply orec_returns_ret_inv in returned. exists choices. split; [exact checked|symmetry;exact returned].
Qed.
Lemma nested_candidate_inductive_children parameters t ind v args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind v,args)) :
 nested_candidate_children declarations kn instance arities owner marker u nrec parameters t =
 (if eqb ind.(inductive_mind)owner.(inductive_mind) then
    if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
      orec_bind(o_lift(template_nested_positivity declarations kn instance arities(nt_uniform(firstn nrec args)parameters)))
        (fun uniform=>o_ret(if uniform then [Ast.mkApps(Ast.tInd marker u)(skipn nrec args)] else []))
    else o_ret []
  else orec_bind(nested_candidate_arguments parameters args)(fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))).
Proof.
 unfold nested_candidate_children. destruct t; cbn[AstUtils.decompose_app]in shape; try discriminate;
 inversion shape; subst; reflexivity.
Qed.
Lemma nested_candidate_reduction_children parameters t next
 (step:direct_positivity_reduct declarations t=Some next) :
 nested_candidate_children declarations kn instance arities owner marker u nrec parameters t =
 nested_candidate_call parameters next o_ret.
Proof.
 unfold nested_candidate_children. destruct t; try discriminate step;
 cbn[AstUtils.decompose_app]; try now rw step.
 destruct t.
 all: try (now rw step).
 all: discriminate step.
Qed.
End Inversion.
Section Completeness.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)
 (arities:list nat)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_candidate_body declarations kn instance arities owner marker u nrec.
Theorem nested_abstraction_candidates_complete : forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 forall results,graph worker(parameters,source)results -> In output results.
Proof.
 fix complete 4. intros parameters source output abstraction results execution.
 destruct(nested_candidate_execution_parts declarations kn instance arities owner marker u nrec
   _ _ _ execution)as[choices [checked same]]. subst results.
 destruct abstraction as [parameters source absent|parameters source args shape uniform absent|
   parameters source ind v args outputs shape foreign fields|
   parameters na A B A' B' domain body|parameters na A B A' B' domain body|
   parameters source next output step rest].
 - apply in_or_app. left. rw absent. now left.
 - apply in_or_app. right.
   rw(nested_candidate_inductive_children declarations kn instance arities owner marker u nrec _ _ _ _ _ shape)
     !eqb_refl absent in checked.
   apply orec_returns_bind_inv in checked as [accepted [uniform_exec returned]].
   apply nested_candidate_lift_inv in uniform_exec.
   assert(accepted=true).
   { pose proof(nested_template_uniform_complete declarations kn instance arities _ _ uniform)as good.
     eapply graph_functional; [|exact good]. apply(proj2(computational_pfix_graph_iff _ _ _)). exact uniform_exec. }
   subst accepted. apply orec_returns_ret_inv in returned. subst choices. now left.
 - apply in_or_app. right.
   rw(nested_candidate_inductive_children declarations kn instance arities owner marker u nrec _ _ _ _ _ shape)in checked.
   destruct(eqb_spec ind.(inductive_mind)owner.(inductive_mind)); [contradiction|].
   apply orec_returns_bind_inv in checked as [candidates [arguments returned]].
   apply orec_returns_ret_inv in returned. subst choices. apply in_map.
   clear shape foreign execution. revert args outputs fields candidates arguments.
   fix traverse 3. intros args outputs fields candidates arguments.
   destruct fields as [|arg output args outputs head tail].
   + cbn[nested_candidate_arguments]in arguments. apply orec_returns_ret_inv in arguments. subst candidates. now left.
   + cbn[nested_candidate_arguments]in arguments.
     apply orec_returns_call_inv in arguments as [first [first_exec continuation]].
     apply orec_returns_bind_inv in continuation as [rest [rest_exec returned]].
     apply orec_returns_ret_inv in returned. subst candidates.
     apply nested_candidate_pairs_member. exists output,outputs. split.
     * exact(complete _ _ _ head _ first_exec).
     * split; [exact(traverse _ _ tail _ rest_exec)|reflexivity].
 - apply in_or_app. right. cbn[nested_candidate_children]in checked.
   apply orec_returns_call_inv in checked as [left [first continuation]].
   apply orec_returns_call_inv in continuation as [right [second returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   apply nested_candidate_pairs_member. exists A',B'. split.
   + exact(complete _ _ _ domain _ first).
   + split; [exact(complete _ _ _ body _ second)|reflexivity].
 - apply in_or_app. right. cbn[nested_candidate_children]in checked.
   apply orec_returns_call_inv in checked as [left [first continuation]].
   apply orec_returns_call_inv in continuation as [right [second returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   apply nested_candidate_pairs_member. exists A',B'. split.
   + exact(complete _ _ _ domain _ first).
   + split; [exact(complete _ _ _ body _ second)|reflexivity].
 - apply in_or_app. right.
   rw(nested_candidate_reduction_children declarations kn instance arities owner marker u nrec _ _ _ step)in checked.
   apply orec_returns_call_inv in checked as [outputs [next_exec returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   exact(complete _ _ _ rest _ next_exec).
Qed.
Theorem nested_abstraction_candidates_iff parameters source results
 (execution:graph worker(parameters,source)results) output :
 In output results <-> ∥nested_raw_abstraction declarations owner marker u nrec parameters source output∥.
Proof.
 split.
 - intro member. destruct(nested_abstraction_candidates_sound declarations kn instance arities owner marker u nrec
     _ _ _ execution)as[checked]. exact(All_In _ _ _ member checked).
 - intros[abstraction]. exact(nested_abstraction_candidates_complete _ _ _ abstraction _ execution).
Qed.
Theorem nested_abstraction_candidates_correct parameters source
 (accessible:Acc(nested_abstraction_descent declarations)source) :
 exists results,nested_abstraction_candidates declarations kn instance arities owner marker u nrec parameters source ↦ results /\
 forall output,In output results <-> ∥nested_raw_abstraction declarations owner marker u nrec parameters source output∥.
Proof.
 destruct(nested_abstraction_candidates_total declarations kn instance arities owner marker u nrec source accessible parameters)
   as[results execution]. exists results. split.
 - now apply(proj1(computational_pfix_graph_iff _ _ _)).
 - exact(nested_abstraction_candidates_iff _ _ _ execution).
Qed.
End Completeness.
