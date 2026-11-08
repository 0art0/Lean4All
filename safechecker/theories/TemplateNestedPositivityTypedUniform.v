(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateConversionBackend TemplateDirectConversionModel TemplateConversionFoundations TemplateDirectKernelEnvironment PartialFixpointGraph
 TemplateTelescopeCompleteness.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Fixpoint nested_typed_uniform_with
 (run:forall q,partial(template_split_response q)) Γ
 (args parameters:list Ast.term):partial(option bool):=
 match args,parameters with
 | [],[]=>p_ret(Some true)
 | arg::args,expected::parameters=>
   p_bind(infer_template_conversion_with run Γ arg expected)(fun same=>
    match same with
    | Some true=>nested_typed_uniform_with run Γ args parameters
    | _=>p_ret same
    end)
 | _,_=>p_ret(Some false)
 end.

Definition nested_uniform_conversion {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 (Σ:global_env_ext) Γ :=
 All2(fun arg expected=>∑ A,typing Σ Γ arg A * cumulSpec0 typing Σ Γ Conv arg expected A).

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
   (cumulSpec0 typing Σ Γ Conv arg expected A->nested_uniform_typed Σ Γ args parameters)->
   nested_uniform_typed Σ Γ(arg::args)(expected::parameters).

Section Correctness.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){declarations backend}
 (conversion:direct_conversion_contract Σ declarations backend).
Let run:=@template_backend_run declarations(template_universes Σ)backend.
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
 (pairs:All2(fun a b=>∑ A,cumulSpec0 typing Σ Γ Conv a b A)args parameters):
 nested_uniform_typed Σ Γ args parameters.
Proof.
 induction pairs as[|a b args parameters[A same]pairs ih];[constructor|].
 pose proof(cumul_typing valid Γ Conv a b A same)as[left right].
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
   pose proof(prefix_conv:=cumul_ctx_pb_refl(pb:=Conv)prefix).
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
     * exact(paired_substitution_conversion valid base prefix prefix_conv subs(cumul_Refl _ _ _ _ _ _ body_typed)).
   + rewrite PCUICContextSubst.subst_telescope_cons in left. rewrite PCUICContextSubst.subst_telescope_cons in right.
     depelim left. depelim right.
     pose proof(domain:=unlift_TypUniv(All_local_env_tip head).2). cbn in domain.
     pose proof(types:=paired_substitution_conversion valid base prefix prefix_conv subs(cumul_Refl _ _ _ _ _ _ domain)).
     cbn in types.
     pose proof(sorted:=(cumul_typing valid _ _ _ _ _ types).1).
     assert(moved:typing Σ Γ i0(subst0 σ T)).
     { eapply type_Conv;[eassumption|exact sorted|]. apply cumul_Sym. exact types. }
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
   pose proof(prefix_conv:=cumul_ctx_pb_refl(pb:=Conv)prefix).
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
     * exact(paired_substitution_conversion valid base prefix prefix_conv subs(cumul_Refl _ _ _ _ _ _ body_typed)).
   + depelim left. depelim right.
     pose proof(domain:=unlift_TypUniv(All_local_env_tip head).2). cbn in domain.
     pose proof(types:=paired_substitution_conversion valid base prefix prefix_conv subs(cumul_Refl _ _ _ _ _ _ domain)).
     cbn in types.
     pose proof(sorted:=(cumul_typing valid _ _ _ _ _ types).1).
     assert(moved:typing Σ Γ p(subst0 σ T)).
     { eapply type_Conv;[eassumption|exact sorted|]. apply cumul_Sym. exact types. }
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
 (@template_backend_run declarations universes (template_completed_backend declarations universes))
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
 template_split_run declarations universes(split_compare Γ A sSProp Δ B sSProp t u) ↦ Some true.
Proof.
 apply template_split_graph_value,orec_returns_graph.
 cbn[TemplateSplit.step]. rw nested_sprop_value_body. constructor.
Qed.
