From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Totality of typed preferred abstraction and exhaustive candidate generation
    on typed original sources. SProp leaves do not traverse proof bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityCandidateSearch TemplateNestedPositivityTypedReflection
 TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityAbstractionReflection
 TemplateNestedPositivityAbstractionCandidates TemplateNestedPositivityAbstractionSimulation
 TemplateNestedPositivityNormalization PCUICNestedPositivityTypedSourceNormalization
 PCUICNestedPositivityTypedAbstraction PCUICPositivityTypedReduction
 TemplateDirectKernelEnvironment TemplateDirectPositivity TemplateDirectPositivityReflection TemplateConversion
 TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel
 TemplateConversionTwoContexts TemplateDirectConversionModel PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From MetaRocq.PCUIC Require PCUICWfUniverses.
From Stdlib Require Wellfounded.Transitive_Closure.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Inductive nested_typed_call_descent declarations:
 nested_typed_abstraction_request->nested_typed_abstraction_request->Prop:=
| ntcd_product_domain Γ ps na A B:
 nested_typed_call_descent declarations(Γ,(ps,A))(Γ,(ps,Ast.tProd na A B))
| ntcd_product_body Γ ps na A B:
 nested_typed_call_descent declarations
 (TemplateBasicAst.mkdecl na None A::Γ,(map(Ast.lift 1 0)ps,B))(Γ,(ps,Ast.tProd na A B))
| ntcd_lambda_domain Γ ps na A B:
 nested_typed_call_descent declarations(Γ,(ps,A))(Γ,(ps,Ast.tLambda na A B))
| ntcd_lambda_body Γ ps na A B:
 nested_typed_call_descent declarations
 (TemplateBasicAst.mkdecl na None A::Γ,(map(Ast.lift 1 0)ps,B))(Γ,(ps,Ast.tLambda na A B))
| ntcd_argument Γ ps t ind u args a:
 AstUtils.decompose_app t=(Ast.tInd ind u,args)->In a args->
 nested_typed_call_descent declarations(Γ,(ps,a))(Γ,(ps,t))
| ntcd_reduction Γ ps t next:direct_positivity_reduct declarations t=Some next->
 nested_typed_call_descent declarations(Γ,(ps,next))(Γ,(ps,t)).

Section RawTotal.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,partial(template_split_response q))(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let preferred:=nested_typed_abstraction_body declarations run owner marker u nrec.
Let candidates:=nested_typed_candidate_body declarations run owner marker u nrec.
Lemma nested_typed_preferred_arguments_total Γ ps args:
 All(fun t=>exists result,graph preferred(Γ,(ps,t))result)args->
 exists result,orec_returns preferred(nested_typed_abstraction_args Γ ps args)result.
Proof.
 intro ready. induction ready as[|a args[first checked]ready[rest tail]].
 - exists(Some []). constructor.
 - cbn[nested_typed_abstraction_args]. destruct first as[first|].
   + eexists. eapply returns_call;[exact checked|]. eapply orec_returns_bind;[exact tail|constructor].
   + exists None. eapply returns_call;[exact checked|constructor].
Qed.
Lemma nested_typed_candidate_arguments_total Γ ps args:
 All(fun t=>exists result,graph candidates(Γ,(ps,t))result)args->
 exists result,orec_returns candidates(nested_typed_candidate_arguments Γ ps args)result.
Proof.
 intro ready. induction ready as[|a args[first checked]ready[rest tail]].
 - eexists. constructor.
 - cbn[nested_typed_candidate_arguments]. eexists.
   eapply returns_call;[exact checked|]. eapply orec_returns_bind;[exact tail|constructor].
Qed.
Lemma nested_typed_preferred_nonproof_total Γ ps t
 (children:forall q,nested_typed_call_descent declarations q(Γ,(ps,t))->exists result,graph preferred q result)
 (uniform:forall args,AstUtils.decompose_app t=(Ast.tInd owner u,args)->
   exists answer,nested_typed_uniform_with run Γ(firstn nrec args)ps ↦ Some answer):
 exists result,orec_returns preferred(nested_typed_abstraction_nonproof declarations run owner marker u nrec Γ ps t)result.
Proof.
 unfold nested_typed_abstraction_nonproof.
 destruct(nested_template_abstraction_shortcut owner ps t);[eexists;constructor|].
 assert(reduce:exists result,orec_returns preferred
   (match direct_positivity_reduct declarations t with
    |Some next=>nested_typed_abstraction_call Γ ps next o_ret
    |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end)result).
 { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step.
   - destruct(children _ (ntcd_reduction _ _ _ _ _ step))as[result checked].
     eexists. eapply returns_call;[exact checked|constructor].
   - eexists. constructor. }
 assert(fallback:exists result,orec_returns preferred
  (let '(head,args):=AstUtils.decompose_app t in
   match head with
   |Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun answer=>
           o_ret(match answer with|Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
       else o_ret None
     else orec_bind(nested_typed_abstraction_args Γ ps args)
       (fun results=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))results))
   |_=>match direct_positivity_reduct declarations t with
     |Some next=>nested_typed_abstraction_call Γ ps next o_ret
     |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end end)result).
 { destruct(AstUtils.decompose_app t)as[head args]eqn:shape.
   destruct head;try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind)).
   - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args) eqn:guard.
     + apply andb_true_iff in guard as [guard _]. apply andb_true_iff in guard as [g1 g2].
       apply eqb_eq in g1. apply eqb_eq in g2. subst ind u0.
       destruct(uniform _ eq_refl)as[answer checked]. eexists.
       eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact checked|constructor].
     + eexists. constructor.
   - assert(ready:All(fun a=>exists result,graph preferred(Γ,(ps,a))result)args).
     { apply In_All. intros a member. apply children. eapply ntcd_argument;eassumption. }
     destruct(nested_typed_preferred_arguments_total _ _ _ ready)as[result checked].
     eexists. eapply orec_returns_bind;[exact checked|constructor]. }
 destruct t;try exact fallback.
 all: destruct(children _ (ltac:(apply ntcd_product_domain||apply ntcd_lambda_domain)))as[[left|]checked].
  all: try(exists None;eapply returns_call;[exact checked|constructor]).
  all: destruct(children _ (ltac:(apply ntcd_product_body||apply ntcd_lambda_body)))as[right checked_right].
  all: eexists;eapply returns_call;[exact checked|];eapply returns_call;[exact checked_right|constructor].
Qed.
Lemma nested_typed_candidate_children_total Γ ps t
 (children:forall q,nested_typed_call_descent declarations q(Γ,(ps,t))->exists result,graph candidates q result)
 (uniform:forall args,AstUtils.decompose_app t=(Ast.tInd owner u,args)->
   exists answer,nested_typed_uniform_with run Γ(firstn nrec args)ps ↦ Some answer):
 exists result,orec_returns candidates(nested_typed_candidate_children declarations run owner marker u nrec Γ ps t)result.
Proof.
 unfold nested_typed_candidate_children.
 assert(reduce:exists result,orec_returns candidates
   (match direct_positivity_reduct declarations t with
    |Some next=>nested_typed_candidate_call Γ ps next o_ret
    |None=>o_ret [] end)result).
 { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step.
   - destruct(children _ (ntcd_reduction _ _ _ _ _ step))as[result checked].
     eexists. eapply returns_call;[exact checked|constructor].
   - eexists. constructor. }
 assert(fallback:exists result,orec_returns candidates
  (let '(head,args):=AstUtils.decompose_app t in
   match head with
   |Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun answer=>
           o_ret(match answer with|Some true=>[Ast.mkApps(Ast.tInd marker u)(skipn nrec args)]|_=>[] end))
       else o_ret []
     else orec_bind(nested_typed_candidate_arguments Γ ps args)
       (fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))
   |_=>match direct_positivity_reduct declarations t with
     |Some next=>nested_typed_candidate_call Γ ps next o_ret
     |None=>o_ret [] end end)result).
 { destruct(AstUtils.decompose_app t)as[head args]eqn:shape.
   destruct head;try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind)).
   - destruct(eqb ind owner && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args) eqn:guard.
     + apply andb_true_iff in guard as [guard _]. apply andb_true_iff in guard as [g1 g2].
       apply eqb_eq in g1. apply eqb_eq in g2. subst ind u0.
       destruct(uniform _ eq_refl)as[answer checked]. eexists.
       eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact checked|constructor].
     + eexists. constructor.
   - assert(ready:All(fun a=>exists result,graph candidates(Γ,(ps,a))result)args).
     { apply In_All. intros a member. apply children. eapply ntcd_argument;eassumption. }
     destruct(nested_typed_candidate_arguments_total _ _ _ ready)as[result checked].
     eexists. eapply orec_returns_bind;[exact checked|constructor]. }
 destruct t;try exact fallback.
 all: destruct(children _ (ltac:(constructor)))as[left checked].
  all: destruct(children _ (ltac:(apply ntcd_product_body||apply ntcd_lambda_body)))as[right checked_right].
  all: eexists;eapply returns_call;[exact checked|];eapply returns_call;[exact checked_right|constructor].
Qed.
End RawTotal.

Section Typed.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(injectivity:Property1 Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let view:=template_completed_environment_view valid declarations translated.
Let run:=template_split_run declarations(template_universes Σ).
Lemma nested_typed_call_reflect_core q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->match source with tUp _ _ _=>False|_=>True end->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,nested_source_descent Σ(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     ((forall owner u,PCUICNestedPositivityMarkerRestoration.nested_parameter_instance (Σ:=Σ) owner u Γ ps->PCUICNestedPositivityMarkerRestoration.nested_parameter_instance (Σ:=Σ) owner u Δ formals)*
     (q=(trans_local Δ,(map trans formals,trans child))))))∥.
Proof.
 destruct step as[rawΓ rawps na A B|rawΓ rawps na A B|
   rawΓ rawps na A B|rawΓ rawps na A B|rawΓ rawps t ind u args a shape member|
   rawΓ rawps t next step];intros Γ ps source T typed root parameters erased;
   assert(plain:source_surface_core source=source) by (destruct source; first[reflexivity|contradiction]);
   injection erased as ctx params source_eq;subst rawΓ rawps.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[shape left]right]]]]]. rw plain in shape. subst source.
   apply sq. exists Γ,domain,(tSort sa),ps. split;[constructor|]. split.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw left.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[shape left]right]]]]]. rw plain in shape. subst source.
   pose proof(inversion_Prod_codom typed)as body_typed.
   apply sq. exists(vass na sa domain::Γ),body,(tSort sb),(map(lift 1 0)ps). split;[constructor|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + split;[exact(fun o v i=>PCUICNestedPositivityMarkerRestoration.nested_parameter_instance_lift o v Γ ps _ i)|].
     rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - destruct(nested_trans_lambda_inv source _ _ _ root (eq_sym source_eq))as[sa[sb[domain[cache[body[[shape left]right]]]]]]. subst source.
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa),ps. split;[constructor|]. split.
   + exact(unlift_TypUniv domain_typed).
   + split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw left.
 - destruct(nested_trans_lambda_inv source _ _ _ root (eq_sym source_eq))as[sa[sb[domain[cache[body[[shape left]right]]]]]]. subst source.
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists(vass na sa domain::Γ),body,cache,(map(lift 1 0)ps). split;[constructor|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + split;[exact(fun o v i=>PCUICNestedPositivityMarkerRestoration.nested_parameter_instance_lift o v Γ ps _ i)|].
     rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - subst t. destruct(template_trans_inductive_inv valid injectivity normalization typed shape)as[actual[core arguments]]. rw plain in core. subst source.
   rw -arguments in member. apply in_map_iff in member. destruct member as[child[same member]].
   destruct(All_In _ _ _ member(nested_inductive_arguments typed))as[[U checked]].
   apply sq. exists Γ,child,U,ps. split;[now constructor|]. split;[exact checked|]. split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw same.
 - subst t. destruct(direct_positivity_reduct_sound valid injectivity normalization view _ _ _ _ typed (typed_root_unlifted valid injectivity normalization typed root) step)as[[child[reduced erased]]].
   apply sq. exists Γ,child,T,ps. split;[now constructor|]. split.
   + exact(positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ reduced _ typed).1.
   + split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw erased.
Qed.
Lemma nested_core_typed Γ t T (typed:typing Σ Γ t T) : ∑ U,typing Σ Γ (source_surface_core t) U.
Proof. destruct t; try (exists T; exact typed). destruct(source_surface_core_sorted typed) as [s0 h]. exact (tSort s0; h). Qed.
Lemma nested_type_nonproof Γ A s (typed:typing Σ Γ A (tSort s)) : nested_typed_nonproof Σ Γ A.
Proof.
 exists (tSort s),(Sort.super s). split;[split;[exact typed|]|].
 - exact(type_Sort Σ Γ s (typing_wf_local typed) (PCUICWfUniverses.typing_wf_sort valid typed)).
 - destruct s; cbn; discriminate.
Qed.
Lemma nested_typed_core_descent Γ t : forall T (typed:typing Σ Γ t T) (nonproof:nested_typed_nonproof Σ Γ t) child,
 nested_source_descent Σ child (Γ,source_surface_core t) ->
 Relation_Operators.clos_trans _ (nested_typed_source_descent Σ) child (Γ,t).
Proof.
 induction t; intros T typed nonproof child edge; try (apply Relation_Operators.t_step; split;[exact edge|exact(sq nonproof)]).
 destruct(PCUICConversionBoundary.inversion_tUp typed) as [typedA _].
 eapply Relation_Operators.t_trans.
 - eapply IHt;[exact typedA|exact(nested_type_nonproof _ _ _ typedA)|exact edge].
 - apply Relation_Operators.t_step. split;[apply nsd_up|exact(sq nonproof)].
Qed.
Lemma nested_typed_call_reflect q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->nested_typed_nonproof Σ Γ source->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     ((forall owner u,PCUICNestedPositivityMarkerRestoration.nested_parameter_instance (Σ:=Σ) owner u Γ ps->PCUICNestedPositivityMarkerRestoration.nested_parameter_instance (Σ:=Σ) owner u Δ formals)*
     (q=(trans_local Δ,(map trans formals,trans child))))))∥.
Proof.
 intros Γ ps source T typed nonproof parameters erased.
 destruct(nested_core_typed _ _ _ typed) as [Uc typedc].
 rw -(template_trans_source_surface_core source) in erased.
 destruct(nested_typed_call_reflect_core q parent step Γ ps _ Uc typedc (source_surface_core_not_lift source) parameters erased)
   as [[Δ[child[U[formals[edge rest]]]]]].
 apply sq. exists Δ,child,U,formals. split;[|exact rest].
 exact(nested_typed_core_descent Γ source T typed nonproof _ edge).
Qed.

Context(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let preferred:=nested_typed_abstraction_body declarations run owner marker u nrec.
Let candidates:=nested_typed_candidate_body declarations run owner marker u nrec.
Theorem nested_typed_helpers_accessible Γ t
 (accessible:Acc(nested_typed_source_descent Σ)(Γ,t)):
 forall T ps,typing Σ Γ t T->All(fun p=>∑ U,typing Σ Γ p U)ps->
 PCUICNestedPositivityMarkerRestoration.nested_parameter_instance (Σ:=Σ) owner u Γ ps->
 (exists result,graph preferred(trans_local Γ,(map trans ps,trans t))result)/\
 (exists results,graph candidates(trans_local Γ,(map trans ps,trans t))results).
Proof.
 apply Transitive_Closure.Acc_clos_trans in accessible.
 remember(Γ,t)as state eqn:same in accessible. revert Γ t same.
 induction accessible as[state smaller ih]. intros Γ t same T ps typed parameters instance. subst state.
 destruct(nested_source_sort_total valid injectivity normalization comparison translated Γ t T typed)
   as[[A[s[r[[[inferred sorted]classified]agree]]]]].
 assert(nonproof:r<>sSProp->nested_typed_nonproof Σ Γ t).
 { intro relevant. exists A,s. split;[split;assumption|].
   intro e. subst s. apply relevant. destruct r; cbn in agree; first[reflexivity|discriminate]. }
 assert(ready: r<>sSProp->forall q,
   nested_typed_call_descent declarations q(trans_local Γ,(map trans ps,trans t))->
   (exists result,graph preferred q result)/\(exists results,graph candidates q results)).
 { intros relevant q edge.
   destruct(nested_typed_call_reflect _ _ edge Γ ps t T typed (nonproof relevant) parameters eq_refl)
     as[[Δ[child[U[formals[step[checked[params[inst erased]]]]]]]]].
   subst q. eapply(ih(Δ,child));[exact step|reflexivity|exact checked|exact params|exact(inst _ _ instance)]. }
 assert(uniform:forall args,AstUtils.decompose_app(trans t)=(Ast.tInd owner u,args)->
   exists answer,nested_typed_uniform_with run(trans_local Γ)(firstn nrec args)(map trans ps) ↦ Some answer).
 { intros args shape.
   destruct(template_trans_inductive_inv valid injectivity normalization typed shape)as[actual[shapeT shapeArgs]].
   destruct(nested_core_typed _ _ _ typed) as [Uc typedc]. rw shapeT in typedc.
   rw -shapeArgs firstn_map.
   destruct(nested_typed_uniform_total valid
     (completed_direct_conversion_contract valid injectivity (comparison_neutral_injectivity comparison) normalization comparison declarations translated)
     Γ(firstn nrec actual)ps
     ltac:(eapply TemplateNestedPositivityTypedReflection.nested_parameter_instance_uniform_typed;[exact valid|exact instance|exact typedc]))
     as[answer[computed correct]]. exists answer. exact computed. }
 destruct r.
 - split.
   + eexists. apply orec_returns_graph. cbn[preferred nested_typed_abstraction_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|constructor].
   + eexists. apply orec_returns_graph. cbn[candidates nested_typed_candidate_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|constructor].
 - split.
   + destruct(nested_typed_preferred_nonproof_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj1(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     exists result. apply orec_returns_graph. cbn[preferred nested_typed_abstraction_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
   + destruct(nested_typed_candidate_children_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj2(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     eexists. apply orec_returns_graph. cbn[candidates nested_typed_candidate_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|].
     eapply orec_returns_bind;[exact executed|constructor].
 - split.
   + destruct(nested_typed_preferred_nonproof_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj1(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     exists result. apply orec_returns_graph. cbn[preferred nested_typed_abstraction_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
   + destruct(nested_typed_candidate_children_total declarations run owner marker u nrec _ _ _
       (fun q edge=>proj2(ready (ltac:(discriminate)) q edge))uniform)as[result executed].
     eexists. apply orec_returns_graph. cbn[candidates nested_typed_candidate_body].
     eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|].
     eapply orec_returns_bind;[exact executed|constructor].
Qed.
Theorem nested_typed_helpers_total Γ t T ps(typed:typing Σ Γ t T)
 (parameters:All(fun p=>∑ U,typing Σ Γ p U)ps)
 (instance:PCUICNestedPositivityMarkerRestoration.nested_parameter_instance (Σ:=Σ) owner u Γ ps):
 (exists result,nested_typed_abstraction declarations run owner marker u nrec
    (trans_local Γ)(map trans ps)(trans t) ↦ result)/\
 (exists results,nested_typed_candidates declarations run owner marker u nrec
    (trans_local Γ)(map trans ps)(trans t) ↦ results).
Proof.
 destruct(nested_typed_helpers_accessible Γ t
   (nested_typed_source_accessible valid injectivity normalization comparison _ _ _ typed)
   T ps typed parameters instance)as[[result first][results second]]. split.
 - exists result. now apply computational_pfix_graph_iff.
 - exists results. now apply computational_pfix_graph_iff.
Qed.
End Typed.


Section Kernel.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(kernel:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem nested_kernel_helpers_total owner marker u nrec Γ t T ps
 (typed:typing Σ Γ t T)(parameters:All(fun p=>∑ U,typing Σ Γ p U)ps)
 (instance:PCUICNestedPositivityMarkerRestoration.nested_parameter_instance (Σ:=Σ) owner u Γ ps):
 (exists result,nested_typed_abstraction declarations
   (template_split_run declarations(template_universes Σ))owner marker u nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ result)/\
 (exists results,nested_typed_candidates declarations
   (template_split_run declarations(template_universes Σ))owner marker u nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ results).
Proof.
 destruct(kernel_injectivity kernel Σ valid)as[injectivity].
 destruct(kernel_normalization kernel Σ valid)as[normalization].
 destruct(kernel_comparison kernel Σ valid)as[comparison].
 exact(nested_typed_helpers_total valid injectivity normalization comparison translated
   owner marker u nrec Γ t T ps typed parameters instance).
Qed.
End Kernel.

Section Search.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(run:forall q,partial(template_split_response q))
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(Γ:list(TemplateBasicAst.context_decl Ast.term))(ps:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Theorem nested_typed_candidate_preferred_total
 (preferred:exists result,nested_typed_abstraction declarations run owner marker u nrec Γ ps source ↦ result)
 (enumeration:exists results,nested_typed_candidates declarations run owner marker u nrec Γ ps source ↦ results)
 (fields:forall output,nested_typed_raw_abstraction declarations run owner marker u nrec Γ ps source output->
   exists accepted,orec_returns worker(check output)accepted):
 exists accepted,orec_returns worker
   (nested_typed_candidate_preferred declarations run owner marker u nrec Γ ps source check)accepted.
Proof.
 destruct enumeration as[results enumerated].
 destruct(nested_typed_candidates_sound declarations run owner marker u nrec _ _ _ _ enumerated)as[abstractions].
 assert(ready:All(fun output=>exists accepted,orec_returns worker(check output)accepted)results).
 { eapply All_impl;[exact abstractions|exact fields]. }
 destruct(nested_candidate_search_total worker check _ ready)as[accepted searched].
 assert(fallback:orec_returns worker
   (orec_bind(o_lift(nested_typed_candidates declarations run owner marker u nrec Γ ps source))
      (nested_candidate_search check))accepted).
 { eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact enumerated|exact searched]. }
 destruct preferred as[[output|]computed];unfold nested_typed_candidate_preferred.
 - destruct(nested_typed_abstraction_sound declarations run owner marker u nrec _ _ _ _ computed)as[abstracted].
   destruct(fields _ abstracted)as[answer checked]. destruct answer.
   + exists true. eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact computed|].
     eapply orec_returns_bind;[exact checked|constructor].
   + exists accepted. eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact computed|].
     eapply orec_returns_bind;[exact checked|exact fallback].
 - exists accepted. eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact computed|exact fallback].
Qed.
End Search.
