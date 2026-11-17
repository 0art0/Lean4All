From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityTypedUniform *)

(** Typed uniformity compares arguments by conversion, including proof
    irrelevance, instead of reducing them to formal variables. The context is
    required: inference checks both argument types before value comparison.
    Typed abstraction, exhaustive candidate search, and the certified
    declaration API use this interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICPrimitiveFree
 PCUICContextSubst PCUICCtxInst PCUICSubstitution.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend TemplateDirectConversionModel TemplateConversionFoundations TemplateDirectInductiveCorrectness.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateTelescopeCompleteness.
From MetaRocq.SafeChecker Require Export TemplateUniformityPrimitives.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require TemplateNestedPositivityChecker TemplateDirectPositivity.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateIndCheck.
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICAnnotatedSmash PCUICSigmaCalculus.
Import TemplateConversionTranslation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition nested_uniform_conversion {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 (Σ:global_env_ext) Γ :=
 All2(fun arg expected=>∑ A,typing Σ Γ arg A * convSpec0 typing Σ Γ  arg expected A).

(** The typing a uniformity walk needs (note 45c (1)). The i-th comparison is
    run only after the earlier ones answered true, so its two terms need a
    common type only under the earlier conversions. This is what two
    instances of one telescope give: the i-th type depends on the earlier
    arguments, and they are only convertible. Lists of different lengths
    answer false without any comparison. *)
Inductive nested_uniform_typed {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 (Σ:global_env_ext) Γ:list term->list term->Type:=
| nested_uniform_nil:nested_uniform_typed Σ Γ [] []
| nested_uniform_left arg args:nested_uniform_typed Σ Γ(arg::args)[]
| nested_uniform_right expected parameters:nested_uniform_typed Σ Γ[](expected::parameters)
| nested_uniform_cons arg expected A s args parameters:
   typing Σ Γ arg A->typing Σ Γ expected A->typing Σ Γ A(tSort s)->
   (convSpec0 typing Σ Γ  arg expected A->nested_uniform_typed Σ Γ args parameters)->
   nested_uniform_typed Σ Γ(arg::args)(expected::parameters).

Section Correctness.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){declarations backend}
 (conversion:direct_conversion_contract Σ declarations backend).
Let run:=@nested_backend_reader declarations(template_universes Σ)backend.
Theorem nested_typed_uniform_total Γ args parameters
 (uniform:nested_uniform_typed Σ Γ args parameters):
 exists answer,
 nested_typed_uniform_with run(trans_local Γ)(map trans args)(map trans parameters) ↦ Some answer /\
 (answer=true <-> ∥nested_uniform_conversion Σ Γ args parameters∥).
Proof.
 induction uniform as[| | |arg expected A s args parameters typed expected_typed sorted rest ih].
 - exists true. split;[apply hasdef_ret|]. split;intro;[apply sq;constructor|reflexivity].
 - exists false. split;[apply hasdef_ret|]. split;[discriminate|]. intros[impossible]. depelim impossible.
 - exists false. split;[apply hasdef_ret|]. split;[discriminate|]. intros[impossible]. depelim impossible.
 - destruct(@direct_model_conversion_total cf gc pc pst Σ declarations backend conversion
     Γ arg expected A s(sq typed)(sq expected_typed)(sq sorted))as[head[computed correct]].
   destruct head.
   + destruct(proj1 correct eq_refl)as[converted].
     destruct(ih converted)as[answer[execution complete]]. exists answer. split.
     * cbn[nested_typed_uniform_with map]. eapply hasdef_bind;[exact computed|exact execution].
     * split.
       -- intro accepted. destruct(proj1 complete accepted)as[tail].
          apply sq. constructor;[exists A;split;assumption|exact tail].
       -- intros[pairs]. depelim pairs.
          apply complete. apply sq. assumption.
   + exists false. split.
     * cbn[nested_typed_uniform_with map]. eapply hasdef_bind;[exact computed|apply hasdef_ret].
     * split;[discriminate|]. intros[pairs]. depelim pairs.
       match goal with h:∑ _,_ |- _=>destruct h as[T[_ same]]end.
       assert(false=true)as impossible.
       { apply correct. apply sq. exact(conversion_retype valid same typed). }
       discriminate impossible.
Qed.
End Correctness.

Section Typings.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ).

(** Pairs already known to be convertible are uniformly typed. *)
Lemma nested_uniform_typed_of_conversions Γ args parameters
 (pairs:All2(fun a b=>∑ A,convSpec0 typing Σ Γ  a b A)args parameters):
 nested_uniform_typed Σ Γ args parameters.
Proof.
 induction pairs as[|a b args parameters[A same]pairs ih];[constructor|].
 pose proof(conv_typing valid Γ  a b A same)as[left right].
 destruct(annotated_typing_boundary(wfΣ:=valid)left)as[s sorted].
 eapply nested_uniform_cons;[exact left|exact right|exact sorted|intros _;exact ih].
Qed.

(** Two instances of one telescope, each under its own substitution of the
    consumed prefix, are uniformly typed when the substitutions are
    convertible: the right argument is moved to the left one's type. *)
Lemma nested_uniform_typed_of_instances_aux Γ(base:wf_local Σ Γ) Ξ:
 forall Δ σ σ' args parameters,
 wf_local Σ(Γ,,,Δ,,,List.rev Ξ)->
 conv_subslet2(Σ:=Σ)Γ σ σ' Δ Δ->
 ctx_inst(typing Σ)Γ args(subst_telescope σ 0 Ξ)->
 ctx_inst(typing Σ)Γ parameters(subst_telescope σ' 0 Ξ)->
 nested_uniform_typed Σ Γ args parameters.
Proof.
 induction Ξ as[|d Ξ ih];intros Δ σ σ' args parameters local subs left right.
 - cbn in left,right. depelim left. depelim right. constructor.
 - cbn[List.rev]in local. rw /app_context -!app_assoc in local.
   pose proof(head:=(All_local_env_app_inv local).1).
   pose proof(prefix:=(All_local_env_tip head).1).
   pose proof(prefix_conv:=conv_ctx_refl prefix).
   destruct d as[na[b|]T sd].
   + rewrite PCUICContextSubst.subst_telescope_cons in left. rewrite PCUICContextSubst.subst_telescope_cons in right.
     depelim left. depelim right.
     pose proof(body_typed:=unlift_TermTyp(All_local_env_tip head).2). cbn in body_typed.
     pose proof(e_left:=PCUICCtxInst.subst_app_telescope[subst0 σ b]σ 0 Ξ). cbn[length Nat.add]in e_left,left. rewrite <-e_left in left. clear e_left.
     pose proof(e_right:=PCUICCtxInst.subst_app_telescope[subst0 σ' b]σ' 0 Ξ). cbn[length Nat.add]in e_right,right. rewrite <-e_right in right. clear e_right.
     eapply(ih(Δ,,vdef na sd b T)(subst0 σ b::σ)(subst0 σ' b::σ'));
       [exact local| |exact left|exact right].
     econstructor;[exact subs| | |].
     * exact(substitution(Δ:=[])(conv_subslet2_left subs)body_typed).
     * exact(substitution(Δ:=[])(conv_subslet2_right subs)body_typed).
     * exact(paired_substitution_conversion valid base prefix prefix_conv subs(conv_Refl _ _ _  _ _ body_typed)).
   + rewrite PCUICContextSubst.subst_telescope_cons in left. rewrite PCUICContextSubst.subst_telescope_cons in right.
     depelim left. depelim right.
     pose proof(domain:=unlift_TypUniv(All_local_env_tip head).2). cbn in domain.
     pose proof(types:=paired_substitution_conversion valid base prefix prefix_conv subs(conv_Refl _ _ _  _ _ domain)).
     cbn in types.
     pose proof(sorted:=(conv_typing valid _  _ _ _ types).1).
     assert(moved:typing Σ Γ i0(subst0 σ T)).
     { eapply type_Conv;[eassumption|exact sorted|]. apply conv_Sym. exact types. }
     eapply nested_uniform_cons;[eassumption|exact moved|exact sorted|]. intro converted.
     pose proof(e_left:=PCUICCtxInst.subst_app_telescope[i]σ 0 Ξ). cbn[length Nat.add]in e_left,left. rewrite <-e_left in left. clear e_left.
     pose proof(e_right:=PCUICCtxInst.subst_app_telescope[i0]σ' 0 Ξ). cbn[length Nat.add]in e_right,right. rewrite <-e_right in right. clear e_right.
     eapply(ih(Δ,,vass na sd T)(i::σ)(i0::σ'));[exact local| |exact left|exact right].
     econstructor;[exact subs|eassumption|eassumption|exact converted].
Qed.

Lemma nested_uniform_typed_of_instances Γ Ξ args parameters
 (local:wf_local Σ(Γ,,,List.rev Ξ))
 (left:ctx_inst(typing Σ)Γ args Ξ)(right:ctx_inst(typing Σ)Γ parameters Ξ):
 nested_uniform_typed Σ Γ args parameters.
Proof.
 pose proof(base:=(All_local_env_app_inv local).1).
 eapply(nested_uniform_typed_of_instances_aux Γ base Ξ[][][]);
   [exact local|constructor| |];rw PCUICCtxInst.subst_telescope_empty;assumption.
Qed.

(** Note 71: the arguments instantiate a telescope extending [Ξ] and the
    parameters are a prefix of an instance of [Ξ]; the walk stops as soon
    as either list runs out. *)
Lemma nested_uniform_typed_of_prefixes_aux Γ(base:wf_local Σ Γ) Ξ:
 forall Δ σ σ' R args rest parameters extra,
 wf_local Σ(Γ,,,Δ,,,List.rev Ξ)->
 conv_subslet2(Σ:=Σ)Γ σ σ' Δ Δ->
 ctx_inst(typing Σ)Γ (args ++ rest)(subst_telescope σ 0 Ξ ++ R)->
 ctx_inst(typing Σ)Γ (parameters ++ extra)(subst_telescope σ' 0 Ξ)->
 nested_uniform_typed Σ Γ args parameters.
Proof.
 induction Ξ as[|d Ξ ih];intros Δ σ σ' R args rest parameters extra local subs left right;
 (destruct args as [|a args], parameters as [|p parameters];
   [apply nested_uniform_nil|apply nested_uniform_right|apply nested_uniform_left|]).
 - cbn in right. depelim right.
 - cbn[List.rev]in local. rw /app_context -!app_assoc in local.
   pose proof(head:=(All_local_env_app_inv local).1).
   pose proof(prefix:=(All_local_env_tip head).1).
   pose proof(prefix_conv:=conv_ctx_refl prefix).
   rewrite PCUICContextSubst.subst_telescope_cons in left. rewrite PCUICContextSubst.subst_telescope_cons in right.
   cbn [app] in left, right.
   destruct d as[na[b|]T sd].
   + depelim left. depelim right.
     pose proof(body_typed:=unlift_TermTyp(All_local_env_tip head).2). cbn in body_typed.
     rewrite PCUICCtxInst.subst_telescope_app in left.
     pose proof(e_left:=PCUICCtxInst.subst_app_telescope[subst0 σ b]σ 0 Ξ). cbn[length Nat.add]in e_left,left. rewrite <-e_left in left. clear e_left.
     pose proof(e_right:=PCUICCtxInst.subst_app_telescope[subst0 σ' b]σ' 0 Ξ). cbn[length Nat.add]in e_right,right. rewrite <-e_right in right. clear e_right.
     eapply(ih(Δ,,vdef na sd b T)(subst0 σ b::σ)(subst0 σ' b::σ') _ (a::args) rest (p::parameters) extra);
       [exact local| |exact left|exact right].
     econstructor;[exact subs| | |].
     * exact(substitution(Δ:=[])(conv_subslet2_left subs)body_typed).
     * exact(substitution(Δ:=[])(conv_subslet2_right subs)body_typed).
     * exact(paired_substitution_conversion valid base prefix prefix_conv subs(conv_Refl _ _ _  _ _ body_typed)).
   + depelim left. depelim right.
     pose proof(domain:=unlift_TypUniv(All_local_env_tip head).2). cbn in domain.
     pose proof(types:=paired_substitution_conversion valid base prefix prefix_conv subs(conv_Refl _ _ _  _ _ domain)).
     cbn in types.
     pose proof(sorted:=(conv_typing valid _  _ _ _ types).1).
     assert(moved:typing Σ Γ p(subst0 σ T)).
     { eapply type_Conv;[eassumption|exact sorted|]. apply conv_Sym. exact types. }
     eapply nested_uniform_cons;[eassumption|exact moved|exact sorted|]. intro converted.
     rewrite PCUICCtxInst.subst_telescope_app in left.
     pose proof(e_left:=PCUICCtxInst.subst_app_telescope[a]σ 0 Ξ). cbn[length Nat.add]in e_left,left. rewrite <-e_left in left. clear e_left.
     pose proof(e_right:=PCUICCtxInst.subst_app_telescope[p]σ' 0 Ξ). cbn[length Nat.add]in e_right,right. rewrite <-e_right in right. clear e_right.
     eapply(ih(Δ,,vass na sd T)(a::σ)(p::σ'));[exact local| |exact left|exact right].
     econstructor;[exact subs|eassumption|eassumption|exact converted].
Qed.

Lemma nested_uniform_typed_of_prefixes Γ Ξ R args rest parameters extra
 (local:wf_local Σ(Γ,,,List.rev Ξ))
 (left:ctx_inst(typing Σ)Γ (args ++ rest)(Ξ ++ R))(right:ctx_inst(typing Σ)Γ (parameters ++ extra) Ξ):
 nested_uniform_typed Σ Γ args parameters.
Proof.
 pose proof(base:=(All_local_env_app_inv local).1).
 eapply(nested_uniform_typed_of_prefixes_aux Γ base Ξ[][][] R args rest parameters extra);
   [exact local|constructor| |];rw PCUICCtxInst.subst_telescope_empty;assumption.
Qed.
End Typings.

Definition nested_typed_uniform declarations universes Γ args parameters :=
 nested_typed_uniform_with
 (@nested_backend_reader declarations universes (template_completed_backend declarations universes))
 Γ args parameters.
Theorem nested_kernel_uniform_total
 {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(assumptions:direct_kernel_assumptions)
 declarations(translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 Γ args parameters(uniform:nested_uniform_typed Σ Γ args parameters):
 exists answer,
 nested_typed_uniform declarations(template_universes Σ)(trans_local Γ)
   (map trans args)(map trans parameters) ↦ Some answer /\
 (answer=true <-> ∥nested_uniform_conversion Σ Γ args parameters∥).
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 exact(nested_typed_uniform_total valid
   (completed_direct_conversion_contract valid injectivity (comparison_neutral_injectivity comparison) normalization comparison declarations translated)
   Γ args parameters uniform).
Qed.

(** At the value-comparison stage an SProp argument is never unfolded. This
    equation is uniform in both proof bodies, even if their head reduction
    would diverge. Type agreement is checked by the enclosing inference-mode
    comparison before it reaches this stage. *)
Lemma nested_sprop_value_body declarations universes Γ A Δ B t u:
 TemplateSplit.compare_step declarations universes Γ A sSProp Δ B sSProp t u=
 o_ret(Some true).
Proof. unfold TemplateSplit.compare_step. destruct(template_partial_shortcut t u);reflexivity. Qed.
Theorem nested_sprop_value_execution declarations universes Γ A Δ B t u:
 nested_completed_reader declarations universes(split_compare Γ A sSProp Δ B sSProp t u) ↦ Some true.
Proof.
 apply template_split_graph_value,orec_returns_graph.
 cbn[TemplateSplit.step]. rw nested_sprop_value_body. constructor.
Qed.

(** * TemplateNestedPositivityTypedAbstraction *)

(** Context-aware constructor abstraction. Each visit classifies the source
    before selecting a reduction or traversing children. SProp proofs are
    opaque leaves: preserve an owner-free proof, otherwise reject it without
    reducing it. Uniform parameters use typed conversion.

    The typed exhaustive worker and certified declaration API use this
    implementation and its typed candidate fallback.

    Recursive calls keep the ORIGINAL binder domains in their contexts:
    abstraction outputs may contain fresh symbolic markers, which are not
    declarations in the inference environment. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Ast AstUtils TemplateBasicAst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateDirectPositivity PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Export TemplateUniformityPrimitives.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_typed_abstraction_nonproof declarations
 (run:nested_typed_reader)owner marker u nrec Γ parameters t:
 orec nested_typed_abstraction_request nested_typed_abstraction_response(option Ast.term):=
 if nested_template_abstraction_shortcut owner parameters t then o_ret(Some t)else
 match t with
 | Ast.tProd na A B=>
   nested_typed_abstraction_call Γ parameters A(fun a=>
   match a with None=>o_ret None|Some a=>
   nested_typed_abstraction_call(mkdecl na None A::Γ)(map(TemplateSyntaxSharing.shared_lift 1 0)parameters)B
     (fun b=>o_ret(option_map(Ast.tProd na a)b))end)
 | Ast.tLambda na A b=>
   nested_typed_abstraction_call Γ parameters A(fun a=>
   match a with None=>o_ret None|Some a=>
   nested_typed_abstraction_call(mkdecl na None A::Γ)(map(TemplateSyntaxSharing.shared_lift 1 0)parameters)b
     (fun b=>o_ret(option_map(Ast.tLambda na a)b))end)
 | _=>let '(head,args):=AstUtils.decompose_app t in
   match head with
   | Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))(fun uniform=>
           o_ret(match uniform with
           | Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))
           | _=>None end))
       else o_ret None
     else orec_bind(nested_typed_abstraction_args Γ parameters args)
       (fun args=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))args))
   | _=>match direct_positivity_reduct declarations t with
     | Some reduct=>nested_typed_abstraction_call Γ parameters reduct o_ret
     | None=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)
     end
   end
 end.
Definition nested_typed_abstraction_body declarations
 (run:nested_typed_reader)owner marker u nrec
 (request:nested_typed_abstraction_request):
 orec nested_typed_abstraction_request nested_typed_abstraction_response
   (nested_typed_abstraction_response request):=
 let '(Γ,(parameters,t)):=request in
 orec_bind(o_lift(nested_source_sort_with run Γ t))(fun sorted=>
 match sorted with
 | Some sSProp=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then Some t else None)
 | Some _=>nested_typed_abstraction_nonproof declarations run owner marker u nrec Γ parameters t
 | None=>o_ret None
 end).
Definition nested_typed_abstraction declarations (run:nested_typed_reader) owner marker u nrec Γ parameters t:=
 computational_pfix(nested_typed_abstraction_body declarations run owner marker u nrec)(Γ,(parameters,t)).

(** A classified proof makes no recursive abstraction call and no selected
    reduction step, regardless of its computational behavior. *)
Theorem nested_typed_abstraction_proof_leaf declarations (run:nested_typed_reader) owner marker u nrec Γ parameters t
 (classified:nested_source_sort_with run Γ t ↦ Some sSProp):
 nested_typed_abstraction declarations run owner marker u nrec Γ parameters t ↦
 (if template_no_ind_occ owner.(inductive_mind)t then Some t else None).
Proof.
 apply computational_pfix_graph_iff,orec_returns_graph.
 cbn[nested_typed_abstraction_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - constructor.
Qed.

(** * TemplateNestedPositivityTypedAbstractionSpec *)

(** Context-aware abstraction grammar. Classification and uniformity are
    interfaces to typed readers/comparison, not proof-body reduction. A proof
    can only use the owner-free identity rule; all structural and reduction
    rules require a non-SProp classification. The interpretation used here is
    executable; its uniformity interface has the kernel-contract correctness
    theorem [nested_kernel_uniform_total]. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateNestedPositivityChecker TemplateConversion TemplateConversionTwoContexts TemplateDirectPositivity PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Inductive nested_typed_raw_abstraction declarations (run:nested_typed_reader) owner marker u nrec :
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
   (TemplateBasicAst.mkdecl na None A::Γ)(map(TemplateSyntaxSharing.shared_lift 1 0)parameters)B B' ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters
   (Ast.tProd na A B)(Ast.tProd na A' B')
| ntra_lambda Γ parameters na A B A' B' s:
 nested_source_sort_with run Γ(Ast.tLambda na A B) ↦ Some s -> s<>sSProp ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters A A' ->
 nested_typed_raw_abstraction declarations run owner marker u nrec
   (TemplateBasicAst.mkdecl na None A::Γ)(map(TemplateSyntaxSharing.shared_lift 1 0)parameters)B B' ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters
   (Ast.tLambda na A B)(Ast.tLambda na A' B')
| ntra_reduction Γ parameters t next output s:
 nested_source_sort_with run Γ t ↦ Some s -> s<>sSProp ->
 direct_positivity_reduct declarations t=Some next ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters next output ->
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters t output.

Section Soundness.
Context(declarations:Ast.Env.global_declarations)
 (run:nested_typed_reader)(owner marker:inductive)(u:Instance.t)(nrec:nat).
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
Theorem nested_typed_raw_proof_identity declarations (run:nested_typed_reader) owner marker u nrec Γ parameters source output
 (classified:nested_source_sort_with run Γ source ↦ Some sSProp)
 (abstracted:nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output):
 output=source.
Proof.
 destruct abstracted;[reflexivity|..].
 all:match goal with h:nested_source_sort_with _ _ _ ↦ Some ?s |- _=>
     pose proof(nested_partial_result_unique _ _ _ classified h)as same end.
 all:injection same;intro;subst;contradiction.
Qed.
Lemma nested_typed_raw_abstraction_absent declarations (run:nested_typed_reader) owner marker u nrec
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

(** * TemplateNestedPositivityTypedCandidates *)

(** Exhaustive alternatives for context-aware abstraction. Classification
    happens BEFORE enumerating children, including when the identity candidate
    will be tried first. A failed field check therefore cannot make fallback
    traverse or reduce an SProp proof. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionTwoContexts TemplateDirectPositivity TemplateNestedPositivityChecker PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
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
 (run:nested_typed_reader)owner marker u nrec Γ parameters t:
 orec nested_typed_abstraction_request nested_typed_candidate_response(list Ast.term):=
 match t with
 | Ast.tProd na A B=>nested_typed_candidate_call Γ parameters A(fun left=>
   nested_typed_candidate_call(TemplateBasicAst.mkdecl na None A::Γ)(map(TemplateSyntaxSharing.shared_lift 1 0)parameters)B(fun right=>
     o_ret(nested_candidate_pairs(Ast.tProd na)left right)))
 | Ast.tLambda na A B=>nested_typed_candidate_call Γ parameters A(fun left=>
   nested_typed_candidate_call(TemplateBasicAst.mkdecl na None A::Γ)(map(TemplateSyntaxSharing.shared_lift 1 0)parameters)B(fun right=>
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
Definition nested_typed_candidate_body declarations (run:nested_typed_reader) owner marker u nrec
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
Definition nested_typed_candidates declarations (run:nested_typed_reader) owner marker u nrec Γ parameters t:=
 computational_pfix(nested_typed_candidate_body declarations run owner marker u nrec)(Γ,(parameters,t)).

Definition nested_typed_candidate_preferred {Q R} declarations (run:nested_typed_reader) owner marker u nrec Γ parameters source
 (check:Ast.term->orec Q R bool):orec Q R bool:=
 let fallback:=orec_bind(o_lift(nested_typed_candidates declarations run owner marker u nrec Γ parameters source))
   (nested_candidate_search check)in
 orec_bind(o_lift(nested_typed_abstraction declarations run owner marker u nrec Γ parameters source))
 (fun chosen=>match chosen with
 | Some output=>orec_bind(check output)(fun accepted=>if accepted then o_ret true else fallback)
 | None=>fallback end).

Theorem nested_typed_candidates_proof_leaf declarations (run:nested_typed_reader) owner marker u nrec Γ parameters t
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
 declarations (run:nested_typed_reader) owner marker u nrec Γ parameters t (check:Ast.term->orec Q R bool)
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
 (run:nested_typed_reader)(owner marker:inductive)(u:Instance.t)(nrec:nat).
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

(** * TemplateNestedPositivityTypedExhaustive *)

Set Default Goal Selector "1".
(** Executable integration of typed abstraction and its typed fallback into
    exhaustive nested positivity. Container guards and inspection are shared
    with [TemplateNestedPositivityExhaustive]. Original constructor sources
    are read in the container's parameter context and abstract universes.

    The certified declaration checker uses this partial entry point. Accepted
    executions satisfy comparison-based constructor positivity; completed
    executions also preserve rejection. General definedness remains separate. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICLiftSubst PCUICAnnotatedSmash PCUICSigmaCalculus.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateIndCheck TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend TemplateDirectConversionModel TemplateNestedPositivityChecker PartialFixpoint TemplateConversionFoundations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Export TemplateUniformityPrimitives.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.

(** Keep the same abstract universe declaration and registered primitives as
    the certified source reader. *)
Lemma nested_typed_container_reader_environment declarations (Σ:global_env) md
 (translated:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations):
 nested_typed_container_reader declarations(nested_positivity_environment_of Σ)md =
 nested_completed_reader declarations(template_universes(Σ,md.(Ast.Env.ind_universes))).
Proof.
 unfold nested_typed_container_reader, nested_positivity_environment_of, template_universes.
 now rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
Qed.
Definition nested_typed_constructor_search_shared declarations global_constraints shared:nested_constructor_search:=
 fun ind marker md nrec formal source check=>
 nested_typed_candidate_preferred declarations
   (nested_typed_container_reader_shared declarations global_constraints shared md)
   ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
   formal source check.
(** The search used by the proofs; the worker below shares the prepared
    universe cache across all of its requests. *)
Definition nested_typed_constructor_search declarations global_constraints:nested_constructor_search:=
 nested_typed_constructor_search_shared declarations global_constraints
   (nested_typed_universe_cache declarations global_constraints).
Lemma nested_typed_constructor_search_unfold declarations global_constraints ind marker md nrec formal source check:
 nested_typed_constructor_search declarations global_constraints ind marker md nrec formal source check =
 nested_typed_candidate_preferred declarations(nested_typed_container_reader declarations global_constraints md)
   ind marker(nested_template_instance md)nrec(nested_typed_parameter_context md.(Ast.Env.ind_params))
   formal source check.
Proof.
 unfold nested_typed_constructor_search, nested_typed_constructor_search_shared.
 now rw nested_typed_container_reader_shared_eq.
Qed.
Definition nested_typed_exhaustive_body declarations global_constraints kn instance arities:
 forall request:nested_template_request,orec nested_template_request nested_template_response(nested_template_response request):=
 let declared:=nested_declared_set declarations in
 let shared:=nested_typed_universe_cache declarations global_constraints in fun request=>
 match request as q return orec nested_template_request nested_template_response(nested_template_response q)with
 |nt_argument heads bound rec depth t=>nested_exhaustive_argument_body_with declarations declared kn instance arities
   (nested_typed_constructor_search_shared declarations global_constraints shared)heads bound rec depth t
 |nt_constructor heads bound rec depth head u reduce t=>nested_template_constructor_body declarations declared kn heads bound rec depth head u reduce t
 |nt_fresh candidate heads args sources=>nested_template_fresh_body declarations kn candidate heads args sources
 (* Typed abstraction/uniformity run through the context-aware provider; these
    obsolete, context-free request variants cannot call the raw helpers. *)
 |nt_abstract _ _ _ _ _ _=>o_ret None
 |nt_uniform _ _=>o_ret false
 end.
Definition template_nested_typed_exhaustive declarations global_constraints kn instance arities:=
 computational_pfix(nested_typed_exhaustive_body declarations global_constraints kn instance arities).
Definition template_nested_typed_exhaustive_constructor declarations global_constraints kn instance arities i t:=
 template_nested_typed_exhaustive declarations global_constraints kn instance arities
   (nt_constructor [] None [] 0(mkInd kn i)instance false t).
Fixpoint nested_typed_exhaustive_check_constructors declarations global_constraints kn md arities i
 (constructors:list Ast.Env.constructor_body):partial bool:=
 match constructors with
 |[]=>p_ret true
 |cd::constructors=>p_bind(template_nested_typed_exhaustive_constructor declarations global_constraints kn
   (nested_template_instance md)arities i(name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0
     (nested_template_instance md)cd.(Ast.Env.cstr_type)))(fun accepted=>
   if accepted then nested_typed_exhaustive_check_constructors declarations global_constraints kn md arities i constructors
   else p_ret false)
 end.
Fixpoint nested_typed_exhaustive_check_bodies declarations global_constraints kn md arities i
 (bodies:list Ast.Env.one_inductive_body):partial bool:=
 match bodies with
 |[]=>p_ret true
 |body::bodies=>p_bind(nested_typed_exhaustive_check_constructors declarations global_constraints kn md arities i
   body.(Ast.Env.ind_ctors))(fun accepted=>if accepted then
     nested_typed_exhaustive_check_bodies declarations global_constraints kn md arities(S i)bodies
   else p_ret false)
 end.
Definition template_nested_typed_positive_block declarations global_constraints kn(md:Ast.Env.mutual_inductive_body):=
 nested_typed_exhaustive_check_bodies declarations global_constraints kn md
   (map(fun body=>(md.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)md.(Ast.Env.ind_bodies))0 md.(Ast.Env.ind_bodies).

Import TemplateConversionTranslation TemplateConversionContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Lemma nested_typed_parameter_context_trans Γ:
 nested_typed_parameter_context(trans_local Γ)=trans_local(smash_context [] Γ).
Proof.
 induction Γ as[|[na[b|]A s]Γ ih].
 - reflexivity.
 - cbn[trans_local trans_decl nested_typed_parameter_context smash_context]. exact ih.
 - cbn[trans_local trans_decl nested_typed_parameter_context smash_context].
   rw smash_context_acc_vass.
   change(TemplateBasicAst.mkdecl na None(template_expand_lets(trans_local Γ)(trans A))::
     nested_typed_parameter_context(trans_local Γ)=
     TemplateBasicAst.mkdecl na None(trans(expand_lets Γ A))::trans_local(smash_context [] Γ)).
   rw trans_expand_lets ih. reflexivity.
Qed.
