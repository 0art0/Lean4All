(* Distributed under the terms of the MIT license. *)
(** Original constructor abstractions survive normalization beneath products
    and lambdas.
    Source typing stays in the owner's original staged checking environment.
    Residual output reductions transport to the completed environment and
    commute with universes and actual parameters, preserving argument and
    container positivity. No typing of symbolic outputs is required. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction
 PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICNestedPositivityContextTransport
 PCUICNestedPositivityBinderNormalization PCUICNestedPositivityBinderTyping PCUICNestedPositivityConstructorPrefix
 PCUICNestedPositivityReductionMetadata PCUICNestedPositivityResidualInstantiation.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Inversion.
Context {cf:checker_flags}(Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Theorem nested_abstraction_product_inv : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall na sa sb A B, source=tProd na sa sb A B ->
 ∑ Aout Bout, (output=tProd na sa sb Aout Bout) *
 (abstract_nested_constructor Σ owner marker u nrec parameters Γ A Aout *
 abstract_nested_constructor Σ owner marker u nrec(map(lift 1 0)parameters)(vass na sa A::Γ)B Bout).
Proof.
 fix invert 5. intros parameters Γ source output abstraction na sa sb A B same.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na0 sa0 sb0 A0 B0 Aout Bout domain body
 |parameters Γ na0 sa0 sb0 A0 B0 b Aout bout domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s0 s0' U U']; try discriminate same.
 - subst t. cbn in absent. apply andb_and in absent as [domain body].
   exists A,B. split; [reflexivity|]. split; now apply anc_closed.
 - inversion same; subst. exists Aout,Bout. split; [reflexivity|]. split; assumption.
 - change(positivity_reduction Σ Γ source middle) in reduction.
   destruct reduction as [source|source middle target step steps].
   + exact(invert _ _ _ _ rest _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
Theorem nested_abstraction_lambda_inv : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall na sa sb A B b, source=tLambda na sa sb A B b ->
 ∑ Aout bout, (output=tLambda na sa sb Aout B bout) *
 (abstract_nested_constructor Σ owner marker u nrec parameters Γ A Aout *
 abstract_nested_constructor Σ owner marker u nrec(map(lift 1 0)parameters)(vass na sa A::Γ)b bout).
Proof.
 fix invert 5. intros parameters Γ source output abstraction na sa sb A B b same.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na0 sa0 sb0 A0 B0 Aout Bout domain body
 |parameters Γ na0 sa0 sb0 A0 B0 b0 Aout bout domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s0 s0' U U']; try discriminate same.
 - subst t. cbn in absent. apply andb_and in absent as [domain body].
   exists A,b. split; [reflexivity|]. split; now apply anc_closed.
 - inversion same; subst. exists Aout,bout. split; [reflexivity|]. split; assumption.
 - change(positivity_reduction Σ Γ source middle) in reduction.
   destruct reduction as [source|source middle target step steps].
   + exact(invert _ _ _ _ rest _ _ _ _ _ _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
End Inversion.
Section Residual.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(name:kername)(md:mutual_inductive_body)
 (fresh:lookup_env Σ name=None)(staged:wf(arities_env Σ name md))
 (injectivity:Property1(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (marker:inductive)(u:Instance.t)(nrec:nat).
Lemma nested_original_binders_absent Γ source target
 (steps:nested_binder_reduction(arities_env Σ name md)Γ source target) :
 forall T, typing(arities_env Σ name md)Γ source T -> no_ind_occ name source -> no_ind_occ name target.
Proof.
 induction steps; intros T typed absent.
 - exact(nested_original_owner_absent_reduction valid name md fresh staged injectivity neutral_heads normalization _ _ _ _ typed p absent).
 - cbn in absent |- *. apply andb_and in absent as [domain body]. apply andb_and; split.
   + exact(IHsteps1 _ (unlift_TypUniv(annotated_prod_decl typed))domain).
   + exact(IHsteps2 _ (inversion_Prod_codom typed)body).
 - cbn in absent |- *. apply andb_and in absent as [domain body].
   destruct(ComputationalSoundness.annotated_lambda_parts typed) as [domain_typed [codomain_typed body_typed]].
   apply andb_and; split.
   + exact(IHsteps1 _ (unlift_TypUniv domain_typed) domain).
   + exact(IHsteps2 _ body_typed body).
 - apply IHsteps2 with(T:=T).
   + exact(nested_binder_reduction_typing staged injectivity neutral_heads normalization _ _ _ _ steps1 typed).
   + exact(IHsteps1 _ typed absent).
Qed.
Theorem nested_original_abstraction_binders Γ source target
 (steps:nested_binder_reduction(arities_env Σ name md)Γ source target) :
 forall parameters output T, typing(arities_env Σ name md)Γ source T ->
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ source output ->
 ∑ result, nested_binder_reduction(arities_env Σ name md)Γ output result *
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ target result.
Proof.
 induction steps; intros parameters output T typed abstraction.
 - destruct(nested_original_abstraction_reduction valid name md fresh staged marker u nrec injectivity neutral_heads normalization
     _ _ _ p _ _ abstraction _ typed) as [result [reduced final]].
   exists result. split; [now apply nbr_head|exact final].
 - destruct(nested_abstraction_product_inv (arities_env Σ name md)(mkInd name 0)marker u nrec
     _ _ _ _ abstraction _ _ _ _ _ eq_refl) as [Aout [Bout [same [domain body]]]].
   subst output.
   destruct(IHsteps1 _ _ _ (unlift_TypUniv(annotated_prod_decl typed))domain) as [Ares [domain_steps domain_final]].
   destruct(IHsteps2 _ _ _ (inversion_Prod_codom typed)body) as [Bres [body_steps body_final]].
   exists(tProd na sa sb Ares Bres). split.
   + apply nbr_product; [exact domain_steps|]. eapply nested_binder_reduction_context; exact body_steps.
   + apply anc_product; [exact domain_final|]. eapply nested_abstraction_context; exact body_final.
 - destruct(nested_abstraction_lambda_inv (arities_env Σ name md)(mkInd name 0)marker u nrec
     _ _ _ _ abstraction _ _ _ _ _ _ eq_refl) as [Aout [bout [same [domain body]]]].
   subst output.
   destruct(ComputationalSoundness.annotated_lambda_parts typed) as [domain_typed [codomain_typed body_typed]].
   destruct(IHsteps1 _ _ _ (unlift_TypUniv domain_typed)domain) as [Ares [domain_steps domain_final]].
   destruct(IHsteps2 _ _ _ body_typed body) as [bres [body_steps body_final]].
   exists(tLambda na sa sb Ares B bres). split.
   + apply nbr_lambda; [exact domain_steps|]. eapply nested_binder_reduction_context; exact body_steps.
   + apply anc_lambda; [exact domain_final|]. eapply nested_abstraction_context; exact body_final.
 - destruct(IHsteps1 _ _ _ typed abstraction) as [middle [first abstract_middle]].
   pose proof(nested_binder_reduction_typing staged injectivity neutral_heads normalization _ _ _ _ steps1 typed) as typed_middle.
   destruct(IHsteps2 _ _ _ typed_middle abstract_middle) as [result [last final]].
   exists result. split; [eapply nbr_trans; eassumption|exact final].
Qed.
End Residual.
Section Completion.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 (Σ completed:global_env_ext) name md
 (staged:wf(arities_env Σ name md))(wfCompleted:wf completed)
 (extension:extends Σ.1 completed.1).
Lemma nested_metadata_binders_completed Γ t result
 (steps:nested_binder_reduction(arities_env Σ name md)Γ t result) :
 nested_reduction_metadata(arities_env Σ name md).1 t ->
 nested_binder_reduction completed Γ t result.
Proof.
 induction steps; intro metadata.
 - apply nbr_head. eapply nested_metadata_arities_reduction_completed; eassumption.
 - cbn in metadata. apply andb_and in metadata as [domain body]. apply nbr_product; auto.
 - cbn in metadata. apply andb_and in metadata as [domain body]. apply nbr_lambda; auto.
 - eapply nbr_trans; [now apply IHsteps1|]. apply IHsteps2.
   exact(nested_binder_reduction_metadata staged _ _ _ steps1 metadata).
Qed.
End Completion.
Section Instantiation.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(name:kername)(md:mutual_inductive_body)
 (fresh:lookup_env Σ name=None)(staged:wf(arities_env Σ name md))
 (injectivity:Property1(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1).
Theorem nested_original_instantiated_binder_output marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:nested_binder_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ target result *
 nested_binder_reduction completed Δ(nested_constructor_instance instance actual output)
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_abstraction_binders valid name md fresh staged injectivity neutral_heads normalization marker u nrec
   _ _ _ steps _ _ _ typed abstraction) as [result [reduces residual]].
 exists result. split; [exact residual|].
 eapply nested_binder_reduction_constructor_instance.
 eapply nested_metadata_binders_completed; [exact staged|exact wfCompleted|exact extension|exact reduces|].
 eapply nested_abstraction_reduction_metadata; [exact staged|exact abstraction|].
 exact(nested_typed_reduction_metadata staged typed).
Qed.
Theorem nested_original_instantiated_positive_binder_residual marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:nested_binder_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ current block heads head head_instance
 (fresh_current:lookup_env completed current=None)
 (positive:nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual output)) :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ target result *
 nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_instantiated_binder_output marker u nrec parameters Γ source output T target
   abstraction typed steps instance actual Δ) as [result [residual reduced]].
 exists result. split; [exact residual|].
 exact(nested_positive_container_binders wfCompleted current block fresh_current _ _ _ reduced _ _ _ positive).
Qed.
Theorem nested_original_instantiated_argument_binder_residual marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:nested_binder_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ current block heads
 (fresh_current:lookup_env completed current=None)
 (positive:nested_positive_argument completed current block heads Δ(nested_constructor_instance instance actual output)) :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ target result *
 nested_positive_argument completed current block heads Δ(nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_instantiated_binder_output marker u nrec parameters Γ source output T target
   abstraction typed steps instance actual Δ) as [result [residual reduced]].
 exists result. split; [exact residual|].
 exact(nested_positive_argument_binders wfCompleted current block fresh_current _ _ _ reduced _ positive).
Qed.
End Instantiation.
