(* Distributed under the terms of the MIT license. *)
(** Exact abstraction completeness for sources with no selected redex in
    any computational child visited by abstraction. General reducible sources
    require a separate normalization-preservation argument. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityUniform TemplateNestedPositivityAbstraction
 TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityAbstractionReflection PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Normality concerns precisely the computational children visited by
    abstraction. Canonical inductive applications exclude empty raw app nodes. *)
Inductive nested_abstraction_normal declarations : Ast.term -> Prop :=
| nan_intro t :
 direct_positivity_reduct declarations t=None ->
 (forall ind u args, AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
   t=Ast.mkApps(Ast.tInd ind u) args) ->
 (forall child, nested_abstraction_descent declarations child t ->
   nested_abstraction_normal declarations child) ->
 nested_abstraction_normal declarations t.

Lemma nested_abstraction_normal_rel declarations n :
 nested_abstraction_normal declarations (Ast.tRel n).
Proof.
 constructor; [reflexivity|intros;discriminate|].
 intros child step. inversion step; subst; discriminate.
Qed.
Lemma nested_abstraction_normal_product declarations na A B :
 nested_abstraction_normal declarations A -> nested_abstraction_normal declarations B ->
 nested_abstraction_normal declarations (Ast.tProd na A B).
Proof.
 intros domain body. constructor; [reflexivity|intros;discriminate|].
 intros child step. inversion step; subst; try assumption; discriminate.
Qed.
Lemma nested_abstraction_normal_lambda declarations na A B :
 nested_abstraction_normal declarations A -> nested_abstraction_normal declarations B ->
 nested_abstraction_normal declarations (Ast.tLambda na A B).
Proof.
 intros domain body. constructor; [reflexivity|intros;discriminate|].
 intros child step. inversion step; subst; try assumption; discriminate.
Qed.
Lemma nested_abstraction_normal_inductive declarations ind u args :
 All(nested_abstraction_normal declarations) args ->
 nested_abstraction_normal declarations (Ast.mkApps(Ast.tInd ind u) args).
Proof.
 intro normal. assert(shape:AstUtils.decompose_app(Ast.mkApps(Ast.tInd ind u) args)=(Ast.tInd ind u,args)).
 { destruct args; reflexivity. }
 constructor.
 - destruct args; reflexivity.
 - intros ind' u' args' found. rw shape in found. injection found; intros; subst; reflexivity.
 - intros child edge. assert(member:In child args).
   { clear normal. destruct args as [|a args]; cbn[Ast.mkApps] in edge;
       inversion edge; subst; try discriminate.
     all: match goal with H:AstUtils.decompose_app _ = _ |- _ =>
       cbn[AstUtils.decompose_app] in H; injection H; intros; subst; assumption end. }
   destruct(All_In _ _ _ member normal) as [result]. exact result.
Qed.

Lemma nested_normal_abstraction_identity declarations owner marker u nrec :
 forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 nested_abstraction_normal declarations source ->
 template_no_ind_occ owner.(inductive_mind) source -> output=source.
Proof.
 fix reflect 4. intros parameters source output checked normal absent.
 destruct normal as [source stuck canonical children].
 destruct checked as [parameters source free|parameters source args shape uniform free|
     parameters source ind v args outputs shape foreign fields|
     parameters na A B A' B' domain body|parameters na A B A' B' domain body|
     parameters source next output step rest].
 - reflexivity.
 - rw (canonical _ _ _ shape) template_no_ind_occ_mkApps in absent.
   cbn[template_no_ind_occ] in absent. rw eqb_refl in absent. discriminate.
 - assert (arguments:forallb(template_no_ind_occ owner.(inductive_mind)) args).
   { rw (canonical _ _ _ shape) template_no_ind_occ_mkApps in absent.
     now apply andb_and in absent as [_ absent]. }
   assert(equal:outputs=args).
   { assert(normal_args:All(nested_abstraction_normal declarations) args).
     { apply In_All. intros arg member. apply children. eapply nad_argument; eassumption. }
     clear children shape canonical stuck absent foreign. revert args outputs fields normal_args arguments.
     fix traverse 3. intros args outputs fields normal_args arguments.
     destruct fields as [|a b args outputs head tail]; [reflexivity|].
     destruct (nested_all_uncons normal_args) as [normal_head normal_tail].
     cbn in arguments. apply andb_and in arguments as [first rest].
     f_equal; [eapply reflect; eassumption|eapply traverse; eassumption]. }
   rw equal. symmetry. exact(canonical _ _ _ shape).
 - cbn[template_no_ind_occ] in absent. apply andb_and in absent as [left right].
   f_equal; eapply reflect; try eassumption; apply children; constructor.
 - cbn[template_no_ind_occ] in absent. apply andb_and in absent as [left right].
   f_equal; eapply reflect; try eassumption; apply children; constructor.
 - rw stuck in step. discriminate.
Qed.

Lemma nested_abstraction_normal_accessible declarations t :
 nested_abstraction_normal declarations t -> Acc(nested_abstraction_descent declarations) t.
Proof. induction 1 as [t stuck canonical children ih]. constructor. exact ih. Qed.

Lemma nested_normal_inductive_body declarations owner marker u nrec parameters t ind v args
 (shortcut:nested_template_abstraction_shortcut owner parameters t=false)
 (shape:AstUtils.decompose_app t=(Ast.tInd ind v,args)) :
 nested_template_abstraction_body declarations owner marker u nrec parameters t =
 (if eqb ind.(inductive_mind) owner.(inductive_mind) then
    if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind)) args then
      nested_template_call(nt_uniform(firstn nrec args) parameters)(fun uniform=>
        o_ret(if uniform then Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args)) else None))
    else o_ret None
  else orec_bind(nested_template_abstract_args owner marker u nrec parameters args)
    (fun output=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v)) output))).
Proof.
 unfold nested_template_abstraction_body. rw shortcut.
 destruct t; cbn[AstUtils.decompose_app] in shape; try discriminate;
 injection shape; intros; subst; reflexivity.
Qed.

Section Executions.
Context (declarations:Ast.Env.global_declarations) (kn:kername)
 (instance:Instance.t) (arities:list nat).
Let worker:=nested_template_body declarations kn instance arities.

Lemma nested_normal_absent_execution owner marker u nrec source :
 nested_abstraction_normal declarations source ->
 template_no_ind_occ owner.(inductive_mind) source -> forall parameters,
 graph worker (nt_abstract owner marker u nrec parameters source) (Some source).
Proof.
 induction 1 as [t stuck canonical children ih]. intros absent parameters.
 unfold graph. apply orec_returns_graph. cbn[worker nested_template_body].
 unfold nested_template_abstraction_body.
 destruct(nested_template_abstraction_shortcut owner parameters t); [constructor|].
 assert(fallback:orec_returns worker
   (let '(head,args):=AstUtils.decompose_app t in match head with
    | Ast.tInd ind v=>
       if eqb ind.(inductive_mind) owner.(inductive_mind) then
         if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind)) args then
           nested_template_call(nt_uniform(firstn nrec args) parameters)(fun uniform=>
             o_ret(if uniform then Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args)) else None))
         else o_ret None
       else orec_bind(nested_template_abstract_args owner marker u nrec parameters args)
         (fun output=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v)) output))
    | _=>match direct_positivity_reduct declarations t with
      |Some next=>nested_template_call(nt_abstract owner marker u nrec parameters next) o_ret
      |None=>o_ret(if template_no_ind_occ owner.(inductive_mind) t then Some t else None) end end)
   (Some t)).
 { destruct(AstUtils.decompose_app t) as [head args] eqn:shape.
   destruct head; try (rw stuck absent; constructor).
   pose proof(canonical _ _ _ eq_refl) as form.
   rw form template_no_ind_occ_mkApps in absent.
   apply andb_and in absent as [foreign arguments]. cbn[template_no_ind_occ] in foreign.
   destruct(eqb_spec ind.(inductive_mind) owner.(inductive_mind)) as [same|different];
     [rw same eqb_refl in foreign; discriminate|].
   assert(calls:All(fun a=>graph worker(nt_abstract owner marker u nrec parameters a)(Some a)) args).
   { apply In_All. intros a member. apply ih.
     - eapply nad_argument; eassumption.
     - destruct(All_In _ _ _ member (forallb_All _ _ arguments)) as [free]. exact free. }
   assert(executed:orec_returns worker(nested_template_abstract_args owner marker u nrec parameters args)(Some args)).
   { clear form canonical shape arguments children ih. induction calls.
     - constructor.
     - cbn[nested_template_abstract_args]. eapply returns_call; [exact p|].
       eapply orec_returns_bind; [exact IHcalls|constructor]. }
   eapply orec_returns_bind; [exact executed|]. rw form. constructor. }
 destruct t; try exact fallback.
 all: cbn[template_no_ind_occ] in absent; apply andb_and in absent as [domain body].
 all: eapply returns_call; [apply ih; [constructor|exact domain]|].
 all: eapply returns_call; [apply ih; [constructor|exact body]|constructor].
Qed.

Theorem nested_normal_abstraction_complete owner marker u nrec :
 forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 nested_abstraction_normal declarations source ->
 graph worker(nt_abstract owner marker u nrec parameters source)(Some output).
Proof.
 fix reflect 4. intros parameters source output checked normal.
 destruct(nested_template_abstraction_shortcut owner parameters source) eqn:shortcut.
 - assert(absent:template_no_ind_occ owner.(inductive_mind) source).
   { unfold nested_template_abstraction_shortcut in shortcut.
     now apply andb_and in shortcut as [absent _]. }
   pose proof(nested_normal_abstraction_identity _ _ _ _ _ _ _ _ checked normal absent) as equal.
   subst output. unfold graph. cbn[worker nested_template_body].
   unfold nested_template_abstraction_body. rw shortcut. constructor.
 - destruct normal as [source stuck canonical children].
   destruct checked as [parameters source free|parameters source args shape uniform free|
     parameters source ind v args outputs shape foreign fields|
     parameters na A B A' B' domain body|parameters na A B A' B' domain body|
     parameters source next output step rest].
   + apply nested_normal_absent_execution; [constructor; assumption|exact free].
   + unfold graph. apply orec_returns_graph. cbn[worker nested_template_body].
     rw(nested_normal_inductive_body _ _ _ _ _ _ _ _ _ _ shortcut shape) !eqb_refl free.
     cbn. eapply returns_call.
     * exact(nested_template_uniform_complete declarations kn instance arities _ _ uniform).
     * constructor.
   + assert(normal_args:All(nested_abstraction_normal declarations) args).
     { apply In_All. intros arg member. apply children. eapply nad_argument; eassumption. }
     assert(executed:orec_returns worker
       (nested_template_abstract_args owner marker u nrec parameters args)(Some outputs)).
     { clear shape canonical children stuck shortcut foreign.
       revert args outputs fields normal_args. fix traverse 3.
       intros args outputs fields normal_args. destruct fields as [|a b args outputs head tail].
       - constructor.
       - destruct(nested_all_uncons normal_args) as [normal_head normal_tail].
         cbn[nested_template_abstract_args]. eapply returns_call.
         + eapply reflect; eassumption.
         + eapply orec_returns_bind; [eapply traverse; eassumption|constructor]. }
     unfold graph. apply orec_returns_graph. cbn[worker nested_template_body].
     rw(nested_normal_inductive_body _ _ _ _ _ _ _ _ _ _ shortcut shape).
     destruct(eqb_spec ind.(inductive_mind) owner.(inductive_mind)); [contradiction|].
     eapply orec_returns_bind; [exact executed|constructor].
   + unfold graph. apply orec_returns_graph. cbn[worker nested_template_body].
     unfold nested_template_abstraction_body. rw shortcut.
     eapply returns_call; [eapply reflect; [exact domain|apply children;constructor]|].
     eapply returns_call; [eapply reflect; [exact body|apply children;constructor]|constructor].
   + unfold graph. apply orec_returns_graph. cbn[worker nested_template_body].
     unfold nested_template_abstraction_body. rw shortcut.
     eapply returns_call; [eapply reflect; [exact domain|apply children;constructor]|].
     eapply returns_call; [eapply reflect; [exact body|apply children;constructor]|constructor].
   + rw stuck in step. discriminate.
Qed.
Corollary nested_normal_abstraction_iff owner marker u nrec parameters source output
 (normal:nested_abstraction_normal declarations source) :
 graph worker(nt_abstract owner marker u nrec parameters source)(Some output) <->
 squash(nested_raw_abstraction declarations owner marker u nrec parameters source output).
Proof.
 split; [apply nested_template_abstraction_sound|].
 intros [witness]. now apply nested_normal_abstraction_complete.
Qed.
Corollary template_nested_normal_abstraction_complete owner marker u nrec parameters source output
 (normal:nested_abstraction_normal declarations source)
 (witness:nested_raw_abstraction declarations owner marker u nrec parameters source output) :
 template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters source) ↦ Some output.
Proof. apply template_nested_positivity_graph_value. now apply nested_normal_abstraction_complete. Qed.
Corollary template_nested_normal_abstraction_terminates owner marker u nrec parameters source
 (normal:nested_abstraction_normal declarations source) :
 exists result, template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec parameters source) ↦ result.
Proof. apply template_nested_abstraction_terminates. now apply nested_abstraction_normal_accessible. Qed.
End Executions.


