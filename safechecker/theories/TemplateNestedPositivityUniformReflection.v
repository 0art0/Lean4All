(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction TemplateNestedPositivity TemplateNestedPositivityUniform.
From Partial Require Import Util Partial PFix.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionEnvironment.
Local Open Scope type_scope.

Lemma nested_uniform_variable_readback t n : trans t = Ast.tRel n -> t = tRel n.
Proof.
 destruct t; cbn [trans]; try discriminate.
 - congruence.
 - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Section TypedUniformReduction.
Context {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (view : template_positivity_view Σ declarations).

(** Original constructor parameters are checked before abstraction or actual
    substitution. At this stage ordinary typed reduction reflection applies. *)
Theorem nested_uniform_reduction_reflect raw result
 (reduces : nested_uniform_reduction declarations raw result) :
 forall Γ t T, typing Σ Γ t T -> trans t = raw ->
 ∥ ∑ u, positivity_reduction Σ Γ t u * (typing Σ Γ u T * (trans u = result)) ∥.
Proof.
 induction reduces as [raw|raw next result step rest ih]; intros Γ t T typed erased; subst raw.
 - apply sq. exists t. split; [constructor|]. split; [exact typed|reflexivity].
 - destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed step)
     as [[mid [source_step mid_erased]]].
   pose proof (positivity_step_typing wfΣ hInj hHeads _ _ _ source_step _ typed).1 as mid_typed.
   destruct (ih Γ mid T mid_typed mid_erased) as [[last [source_rest [last_typed last_erased]]]].
   apply sq. exists last. split; [eapply pos_red_step; eassumption|].
   split; assumption.
Qed.

Theorem nested_uniform_reduction_simulate Γ t result
 (reduces : positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T ->
 nested_uniform_reduction declarations (trans t) (trans result).
Proof.
 induction reduces as [t|t next result step rest ih]; intros T typed.
 - constructor.
 - eapply nur_step.
   + exact (direct_positivity_step_trans wfΣ view _ _ _ step _ typed).
   + apply (ih T). exact (positivity_step_typing wfΣ hInj hHeads _ _ _ step _ typed).1.
Qed.
(** Uniform parameters are formal variables after parameter lets have been
    eliminated. Reflection therefore recovers exactly the required endpoint,
    rather than merely a term with the same erasure. *)
Theorem nested_uniform_parameters_sound kn u arities Γ args variables
 (typed : All (fun t => ∑ T, typing Σ Γ t T) args)
 (execution : graph (nested_template_body declarations kn u arities)
   (nt_uniform (map trans args) (map Ast.tRel variables)) true) :
 ∥ All2 (positivity_reduction Σ Γ) args (map tRel variables) ∥.
Proof.
 destruct (nested_template_uniform_sound _ _ _ _ _ _ execution) as [traces].
 pose proof (All2_All_mix_left typed (All2_map_inv traces)) as paired.
 clear typed traces execution.
 induction paired as [|arg index args variables [[T typed] reduction] rest ih].
 - apply sq. constructor.
 - destruct (nested_uniform_reduction_reflect _ _ reduction Γ arg T typed eq_refl)
     as [[result [reduced [_ erased]]]].
   apply nested_uniform_variable_readback in erased. subst result.
   destruct ih as [tail]. apply sq. constructor; assumption.
Qed.

Theorem nested_uniform_parameters_complete kn u arities Γ args parameters
 (typed : All (fun t => ∑ T, typing Σ Γ t T) args)
 (reductions : All2 (positivity_reduction Σ Γ) args parameters) :
 graph (nested_template_body declarations kn u arities)
   (nt_uniform (map trans args) (map trans parameters)) true.
Proof.
 apply nested_template_uniform_complete. apply All2_map.
 pose proof (All2_All_mix_left typed reductions) as paired.
 eapply All2_impl; [exact paired|]. intros a b [[T checked] reduced].
 exact (nested_uniform_reduction_simulate _ _ _ reduced _ checked).
Qed.
End TypedUniformReduction.
