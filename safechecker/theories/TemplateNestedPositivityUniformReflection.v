(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction TemplateNestedPositivity TemplateNestedPositivityUniform.
From Partial Require Import Util Partial PFix.
Import TemplateConversionEnvironment.
Local Open Scope type_scope.

(** Erasure forgets root lifts, so an argument that erases to a variable is
    that variable under lifts (TO_REVIEW.md, 56). *)
Lemma nested_up_of_trans p r : up_of p r -> trans r = trans p.
Proof. induction 1; [reflexivity|exact IHup_of]. Qed.

Lemma nested_uniform_variable_readback t n : trans t = Ast.tRel n -> up_of (tRel n) t.
Proof.
 induction t; cbn [trans]; intros same; try discriminate;
   try (injection same as ->; constructor; fail); try (constructor; eauto; fail).
 all: revert same.
 - destruct (trans t3); cbn; discriminate.
 - destruct args; cbn; discriminate.
 - destruct args; cbn; discriminate.
 - destruct prim as [? []]; cbn; discriminate.
Qed.


Section TypedUniformReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (view : template_positivity_view Σ declarations).

Lemma nested_uniform_peel Γ raw result
 (unlifted : forall t T, trans t = raw -> typing Σ Γ t T -> match t with tUp _ _ _ => False | _ => True end ->
   ∥ ∑ u, up_reduct Σ Γ t u * ((∑ U, typing Σ Γ u U) * (trans u = result)) ∥) :
 forall t T, trans t = raw -> typing Σ Γ t T ->
 ∥ ∑ u, up_reduct Σ Γ t u * ((∑ U, typing Σ Γ u U) * (trans u = result)) ∥.
Proof.
 intros t. induction t; intros T erased typed; try exact (unlifted _ _ erased typed I).
 match goal with ih : forall T : term, _ |- _ =>
   destruct (ih _ erased (PCUICConversionBoundary.inversion_tUp typed).1) as [[u [r rest]]] end.
 apply sq. exists u. split; [now apply up_reduct_peel|exact rest].
Qed.

(** Original constructor parameters are checked before abstraction or actual
    substitution. Reflection peels a root lift whenever the current term is one,
    so each reflected step starts at an unlifted spine (TO_REVIEW.md, 58). *)
Theorem nested_uniform_reduction_reflect raw result
 (reduces : nested_uniform_reduction declarations raw result) :
 forall Γ t T, typing Σ Γ t T -> trans t = raw ->
 ∥ ∑ u, up_reduct Σ Γ t u * ((∑ U, typing Σ Γ u U) * (trans u = result)) ∥.
Proof.
 induction reduces as [raw|raw next result step rest ih]; intros Γ t T typed erased.
 - apply sq. exists t. split; [apply up_reduct_red; apply pos_red_refl|]. split; [exists T; exact typed|exact erased].
 - revert t T erased typed. apply nested_uniform_peel. intros t T erased typed root. subst raw.
   destruct (direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed
     (typed_root_unlifted wfΣ hInj hNorm typed root) step) as [[mid [source_step mid_erased]]].
   pose proof (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ source_step _ typed).1 as mid_typed.
   destruct (ih Γ mid T mid_typed mid_erased) as [[last [source_rest rest']]].
   apply sq. exists last. split; [|exact rest'].
   eapply up_reduct_trans; [|exact source_rest].
   apply up_reduct_red. eapply pos_red_step; [exact source_step|apply pos_red_refl].
Qed.

Lemma nested_uniform_reduction_trans a b c :
 nested_uniform_reduction declarations a b -> nested_uniform_reduction declarations b c ->
 nested_uniform_reduction declarations a c.
Proof.
 induction 1 as [a|a next b step rest ih]; intros last; [exact last|].
 eapply nur_step; [exact step|exact (ih last)].
Qed.

Lemma nested_positivity_reduction_typing Γ t u (reduces : positivity_reduction Σ Γ t u) :
 forall T, typing Σ Γ t T -> typing Σ Γ u T.
Proof.
 induction reduces as [t|t next u step rest ih]; intros T typed; [exact typed|].
 exact (ih T (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1).
Qed.

Theorem nested_uniform_reduction_simulate Γ t result
 (reduces : positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T ->
 nested_uniform_reduction declarations (trans t) (trans result).
Proof.
 induction reduces as [t|t next result step rest ih]; intros T typed.
 - constructor.
 - eapply nur_step.
   + exact (direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed).
   + apply (ih T). exact (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1.
Qed.

Theorem nested_up_reduct_simulate Γ t result (reduces : up_reduct Σ Γ t result) :
 forall T, typing Σ Γ t T ->
 nested_uniform_reduction declarations (trans t) (trans result) * ∑ U, typing Σ Γ result U.
Proof.
 induction reduces as [a b red|s s' a b red ih|a b c ab ihab bc ihbc]; intros T typed.
 - split; [exact (nested_uniform_reduction_simulate _ _ _ red _ typed)|].
   exists T. exact (nested_positivity_reduction_typing _ _ _ red _ typed).
 - exact (ih _ (PCUICConversionBoundary.inversion_tUp typed).1).
 - destruct (ihab T typed) as [first [U typedb]]. destruct (ihbc U typedb) as [second last].
   split; [exact (nested_uniform_reduction_trans _ _ _ first second)|exact last].
Qed.

(** Uniform parameters are formal variables after parameter lets have been
    eliminated. Reflection therefore recovers exactly the required endpoint,
    rather than merely a term with the same erasure. *)
Theorem nested_uniform_parameters_sound kn u arities Γ args variables
 (typed : All (fun t => ∑ T, typing Σ Γ t T) args)
 (execution : graph (nested_template_body declarations kn u arities)
   (nt_uniform (map trans args) (map Ast.tRel variables)) true) :
 ∥ All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) args (map tRel variables) ∥.
Proof.
 destruct (nested_template_uniform_sound _ _ _ _ _ _ execution) as [traces].
 pose proof (All2_All_mix_left typed (All2_map_inv traces)) as paired.
 clear typed traces execution.
 induction paired as [|arg index args variables [[T typed] reduction] rest ih].
 - apply sq. constructor.
 - destruct (nested_uniform_reduction_reflect _ _ reduction Γ arg T typed eq_refl)
     as [[result [reduced [_ erased]]]].
   apply nested_uniform_variable_readback in erased.
   destruct ih as [tail]. apply sq. constructor; [exists result; split; assumption|exact tail].
Qed.

Theorem nested_uniform_parameters_complete kn u arities Γ args parameters
 (typed : All (fun t => ∑ T, typing Σ Γ t T) args)
 (reductions : All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) args parameters) :
 graph (nested_template_body declarations kn u arities)
   (nt_uniform (map trans args) (map trans parameters)) true.
Proof.
 apply nested_template_uniform_complete. apply All2_map.
 pose proof (All2_All_mix_left typed reductions) as paired.
 eapply All2_impl; [exact paired|]. intros a b [[T checked] [r [reduced up]]].
 pose proof (nested_up_of_trans _ _ up) as erased.
 rewrite <- erased. exact (nested_up_reduct_simulate _ _ _ reduced _ checked).1.
Qed.
End TypedUniformReduction.
