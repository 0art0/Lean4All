(* Distributed under the terms of the MIT license. *)
(** Certified source reductions supply execution prefixes of the direct
    partial checker. All annotations occur only in these proof statements. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 PartialFixpointGraph TemplateConversionEnvironment TemplateConversionContexts TemplateConversionCase TemplateConversionPartial TemplateConversionPartialGraph
 TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionHeadReduction.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section LocalSimulation.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_simulate_beta Γ na sa sb A B na' sa' sb' A' B' t arg args :
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (mkApps (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) arg) args))
   (trans (mkApps (subst0 [arg] t) args)).
Proof.
 rw !trans_mkApps trans_subst /=.
 apply template_generic_prefix_beta.
Qed.

Lemma template_partial_simulate_zeta Γ na sa value A t B :
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tLetIn na sa value A t B)) (trans (subst0 [value] t)).
Proof. rw trans_subst /=. apply template_generic_prefix_let. Qed.

Lemma template_partial_simulate_rel Γ i value :
 option_map decl_body (nth_error Γ i) = Some (Some value) ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tRel i)) (trans (lift (S i) 0 value)).
Proof.
 intro found. destruct (nth_error Γ i) as [d|] eqn:selected; [|discriminate].
 cbn in found. injection found as defined.
 intros result execution. rw trans_lift in execution.
 eapply template_generic_whnf_definition with (d := trans_decl d).
 - unfold trans_local. rw nth_error_map selected. reflexivity.
 - unfold trans_decl. cbn. rw defined. reflexivity.
 - exact execution.
Qed.

Lemma template_partial_simulate_ind Γ ind inst args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (tInd ind inst args)))
   (Some (trans (tInd ind inst args))).
Proof. apply template_generic_whnf_atomic_spine. exact I. Qed.

Lemma template_partial_simulate_constructor Γ ind k inst args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (tConstruct ind k inst args)))
   (Some (trans (tConstruct ind k inst args))).
Proof. apply template_generic_whnf_atomic_spine. exact I. Qed.

Lemma template_partial_simulate_cofix Γ ds idx args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (mkApps (tCoFix ds idx) args)))
   (Some (trans (mkApps (tCoFix ds idx) args))).
Proof. rw !trans_mkApps /=. apply template_generic_whnf_atomic_spine. exact I. Qed.
Lemma template_partial_simulate_projection Γ p u pars s args inst arg :
 nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args))) (trans arg).
Proof.
 intros field result child.
 eapply template_generic_whnf_projection
   with (c' := trans (tConstruct p.(proj_ind) 0 inst args)).
 - apply template_partial_simulate_constructor.
 - apply template_generic_projection_constructor with (c := trans arg).
   + apply ReflectEq.eqb_refl.
   + rw nth_error_map field. reflexivity.
   + exact child.
Qed.

Lemma template_partial_simulate_cofix_projection Γ p u pars s ds idx args rarg value :
 unfold_cofix ds idx = Some (rarg,value) ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s (mkApps (tCoFix ds idx) args)))
   (trans (tProj p u pars s (mkApps value args))).
Proof.
 intros unfolded result child.
 eapply template_generic_whnf_projection
   with (c' := trans (mkApps (tCoFix ds idx) args)).
 - apply template_partial_simulate_cofix.
 - rw trans_mkApps /=.
   eapply template_generic_projection_cofix with (value := trans value).
   + rw trans_unfold_cofix unfolded. reflexivity.
   + rw /= trans_mkApps in child. exact child.
Qed.

Lemma template_partial_simulate_projection_congruence Γ p u pars s c c' :
 template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c') ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s c)) (trans (tProj p u pars s c')).
Proof. apply template_generic_prefix_projection. Qed.

(** Reading a neutral declaration returns its actual type, including the
    lift associated with its de Bruijn index; it needs no normalization. *)
Lemma template_partial_infer_source_rel Γ i d :
 nth_error Γ i = Some d ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type)))).
Proof.
 intro found. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tRel i))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type))))).
 cbn [TemplatePartial.p_infer_step trans].
 rw /trans_local nth_error_map found /= /trans_decl /= trans_lift.
 template_local_constructor.
Qed.
End LocalSimulation.


Section Delta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_simulate_delta Γ kn cb value inst :
 declared_constant Σ kn cb -> cb.(cst_body) = Some value ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tConst kn inst)) (trans (subst_instance inst value)).
Proof.
 intros declared defined result execution. rw trans_subst_instance in execution.
 eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
 - exact (template_declared_constant wfΣ translated kn cb declared).
 - unfold trans_constant_body. cbn. rw defined. reflexivity.
 - exact execution.
Qed.
Lemma template_partial_infer_source_constant Γ kn cb inst :
 declared_constant Σ kn cb ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type)))).
Proof.
 intro declared. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tConst kn inst))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type))))).
 cbn [TemplatePartial.p_infer_step trans TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_declared_constant wfΣ translated kn cb declared).
 rw trans_subst_instance. template_local_constructor.
Qed.

Lemma template_partial_simulate_case_congruence Γ ci p c c' brs md id :
 declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
 template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c') ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci p c' brs)).
Proof.
 intros declared relevant prefix.
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block raw] lookup]]].
 apply template_generic_prefix_relevant_case with (md := rawmd) (id := rawid).
 - exact lookup.
 - rw (template_translated_relevance _ _ _ _ _ _ raw). exact relevant.
 - exact prefix.
Qed.

(** Compose the primitive contractions without allocating a common fuel
    budget. Congruence and singleton steps use their own retained requests. *)
Theorem template_partial_contraction_prefix Γ t u
 (step : template_head_contraction Σ Γ t u) :
 template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
 destruct step.
 - apply template_partial_simulate_rel.
   rw e. cbn. now rw e0.
 - exact (template_partial_simulate_delta Γ _ _ _ _ d e).
 - apply template_partial_simulate_zeta.
 - exact (template_partial_simulate_beta declarations universes Γ
     na sa sb A B na' sa' sb' A' B' body a []).
 - eapply template_partial_simulate_cofix_projection. exact e.
 - apply template_partial_simulate_projection. exact e.
Qed.

Theorem template_partial_contractions_prefix Γ t u
 (trace : template_head_contractions Σ Γ t u) :
 template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
 induction trace.
 - apply template_generic_prefix_refl.
 - eapply template_generic_prefix_trans; [apply template_partial_contraction_prefix; exact t0|exact IHtrace].
Qed.
End Delta.

