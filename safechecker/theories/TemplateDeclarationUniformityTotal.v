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
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformity TemplateDeclarationUniformityReflection TemplateNestedPositivityTypedHelpersTotal.
Section RawTotal.
Context(declarations:Ast.Env.global_declarations)
 (run:forall q,partial(template_split_response q))(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let preferred:=declaration_uniform_body declarations run owner marker u members nrec.
Lemma declaration_uniform_arguments_total Γ ps args:
 All(fun t=>exists result,graph preferred(Γ,(ps,t))result)args->
 exists result,orec_returns preferred(nested_typed_abstraction_args Γ ps args)result.
Proof.
 intro ready. induction ready as[|a args[first checked]ready[rest tail]].
 - exists(Some []). constructor.
 - cbn[nested_typed_abstraction_args]. destruct first as[first|].
   + eexists. eapply returns_call;[exact checked|]. eapply orec_returns_bind;[exact tail|constructor].
   + exists None. eapply returns_call;[exact checked|constructor].
Qed.
Lemma declaration_uniform_nonproof_total Γ ps t
 (children:forall q,nested_typed_call_descent declarations q(Γ,(ps,t))->exists result,graph preferred q result)
 (uniform:forall ind v args,AstUtils.decompose_app t=(Ast.tInd ind v,args)->
   exists answer,nested_typed_uniform_with run Γ(firstn nrec args)ps ↦ Some answer):
 exists result,orec_returns preferred(declaration_uniform_nonproof declarations run owner marker u members nrec Γ ps t)result.
Proof.
 unfold declaration_uniform_nonproof.
 destruct(template_no_ind_occ owner.(inductive_mind) t)eqn:closed;[eexists;constructor|].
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
       if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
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
   - destruct(Nat.ltb ind.(inductive_ind) members && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args).
     + destruct(uniform _ _ _ eq_refl)as[answer checked]. eexists.
       eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact checked|constructor].
     + eexists. constructor.
   - assert(ready:All(fun a=>exists result,graph preferred(Γ,(ps,a))result)args).
     { apply In_All. intros a member. apply children. eapply ntcd_argument;eassumption. }
     destruct(declaration_uniform_arguments_total _ _ _ ready)as[result checked].
     eexists. eapply orec_returns_bind;[exact checked|constructor]. }
 rw closed in fallback. destruct t;try exact fallback.
 all: destruct(children _ (ltac:(apply ntcd_product_domain||apply ntcd_lambda_domain)))as[[left|]checked].
  all: try(exists None;eapply returns_call;[exact checked|constructor]).
  all: destruct(children _ (ltac:(apply ntcd_product_body||apply ntcd_lambda_body)))as[right checked_right].
  all: eexists;eapply returns_call;[exact checked|];eapply returns_call;[exact checked_right|constructor].
Qed.
End RawTotal.
Section Typed.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(injectivity:Property1 Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_positivity_view Σ declarations)
 (run:forall q,partial(template_split_response q))
 (reader:declaration_uniform_reader_contract Σ run).
Lemma declaration_uniform_call_reflect q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,nested_source_descent Σ(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     (q=(trans_local Δ,(map trans formals,trans child)))))∥.
Proof.
 destruct step as[rawΓ rawps na A B|rawΓ rawps na A B|
   rawΓ rawps na A B|rawΓ rawps na A B|rawΓ rawps t ind u args a shape member|
   rawΓ rawps t next step];intros Γ ps source T typed parameters erased;
   injection erased as ctx params source_eq;subst rawΓ rawps.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[-> left]right]]]]].
   apply sq. exists Γ,domain,(tSort sa),ps. split;[constructor|]. split.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + split;[exact parameters|]. now rw left.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[-> left]right]]]]].
   pose proof(inversion_Prod_codom typed)as body_typed.
   apply sq. exists(vass na sa domain::Γ),body,(tSort sb),(map(lift 1 0)ps). split;[constructor|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - destruct(nested_trans_lambda_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[cache[body[[-> left]right]]]]]].
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa),ps. split;[constructor|]. split.
   + exact(unlift_TypUniv domain_typed).
   + split;[exact parameters|]. now rw left.
 - destruct(nested_trans_lambda_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[cache[body[[-> left]right]]]]]].
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists(vass na sa domain::Γ),body,cache,(map(lift 1 0)ps). split;[constructor|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - subst t. destruct(template_trans_inductive_inv valid injectivity typed shape)as[actual[-> arguments]].
   rw -arguments in member. apply in_map_iff in member. destruct member as[child[same member]].
   destruct(All_In _ _ _ member(nested_inductive_arguments typed))as[[U checked]].
   apply sq. exists Γ,child,U,ps. split;[now constructor|]. split;[exact checked|]. split;[exact parameters|]. now rw same.
 - subst t. destruct(direct_positivity_reduct_sound valid injectivity view _ _ _ _ typed step)as[[child[reduced erased]]].
   apply sq. exists Γ,child,T,ps. split;[now constructor|]. split.
   + exact(positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) _ _ _ reduced _ typed).1.
   + split;[exact parameters|]. now rw erased.
Qed.

Context(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let preferred:=declaration_uniform_body declarations run owner marker u members nrec.
Theorem declaration_uniform_accessible Γ t
 (accessible:Acc(nested_typed_source_descent Σ)(Γ,t)):
 forall T ps,typing Σ Γ t T->All(fun p=>∑ U,typing Σ Γ p U)ps->
 exists result,graph preferred(trans_local Γ,(map trans ps,trans t))result.
Proof.
 remember(Γ,t)as state eqn:same in accessible. revert Γ t same.
 induction accessible as[state smaller ih]. intros Γ t same T ps typed parameters. subst state.
 destruct(declaration_source_classification reader Γ t T typed)
   as[[A[s[[inferred sorted]classified]]]].
 assert(nonproof:s<>sSProp->nested_typed_nonproof Σ Γ t).
 { intro relevant. exists A,s. split;[split;assumption|exact relevant]. }
 assert(ready: s<>sSProp->forall q,
   nested_typed_call_descent declarations q(trans_local Γ,(map trans ps,trans t))->
   exists result,graph preferred q result).
 { intros relevant q edge.
   destruct(declaration_uniform_call_reflect _ _ edge Γ ps t T typed parameters eq_refl)
     as[[Δ[child[U[formals[step[checked[params erased]]]]]]]].
   subst q. eapply(ih(Δ,child));[split;[exact step|exact(sq(nonproof relevant))]|reflexivity|exact checked|exact params]. }
 assert(uniform:forall ind v args,AstUtils.decompose_app(trans t)=(Ast.tInd ind v,args)->
   exists answer,nested_typed_uniform_with run(trans_local Γ)(firstn nrec args)(map trans ps) ↦ Some answer).
 { intros ind v args shape.
   destruct(template_trans_inductive_inv valid injectivity typed shape)as[actual[shapeT shapeArgs]].
   subst t. rw -shapeArgs firstn_map.
   destruct(declaration_parameter_comparison reader Γ(firstn nrec actual)ps ltac:(apply All_firstn;exact(nested_inductive_arguments typed))parameters)
     as[answer[computed correct]]. exists answer. exact computed. }
 destruct s.
 - eexists. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|constructor].
 - destruct(declaration_uniform_nonproof_total declarations run owner marker u members nrec _ _ _
     (ready (ltac:(discriminate)))uniform)as[result executed].
   exists result. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
 - destruct(declaration_uniform_nonproof_total declarations run owner marker u members nrec _ _ _
     (ready (ltac:(discriminate)))uniform)as[result executed].
   exists result. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
Qed.

Theorem declaration_uniform_total Γ t T ps (typed:typing Σ Γ t T)
 (parameters:All(fun p=>∑ U,typing Σ Γ p U)ps):
 exists result,declaration_uniform_abstraction declarations run owner marker u members nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ result.
Proof.
 destruct(declaration_uniform_accessible Γ t
   (nested_typed_source_accessible valid injectivity normalization comparison _ _ _ typed)
   T ps typed parameters)as[result executed].
 exists result. now apply computational_pfix_graph_iff.
Qed.
End Typed.
