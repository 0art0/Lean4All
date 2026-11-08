(* Distributed under the terms of the MIT license. *)
(** Residual abstractions after original source reduction survive declaration
    completion and actual-parameter instantiation. Preserved computational
    metadata permits removal of staged arities without typing symbolic outputs;
    checked environment extension then restores the full declaration prefix.
    The final corollaries retain nested argument/container positivity. These
    results concern selected head reductions, not normalization under children. *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
 PCUICPositivityReduction PCUICGuardSpecification PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICNestedPositivityPreservation PCUICPositivityStaged
 PCUICNestedPositivityReductionMetadata PCUICNestedPositivitySourceTyping
 PCUICNestedPositivityConstructorPrefix PCUICNestedPositivitySubstitutionReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_metadata_case_eliminable Σ ci p md body
 (lookup:lookup_inductive Σ ci.(ci_ind)=Some(md,body))
 (metadata:nested_case_head_metadata Σ ci p) : body.(ind_kelim)<>None.
Proof.
 unfold nested_case_head_metadata in metadata. rw lookup in metadata.
 destruct body.(ind_kelim); [discriminate|discriminate metadata].
Qed.
Section Prefix.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 (Σ Σ':global_env_ext)(prefix:positivity_environment_prefix Σ Σ').
Theorem nested_metadata_step_prefix Γ t result :
 positivity_step Σ' Γ t result -> nested_reduction_metadata Σ'.1 t ->
 positivity_step Σ Γ t result.
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md body cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B s s' f a
 |ci p s s' c brs md body lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count lifted
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md body lookup relevant step ih
 |p u pars s c c' step ih]; intro metadata.
 - apply pos_beta.
 - apply pos_zeta.
 - eapply pos_delta; [eapply positivity_prefix_constant; eassumption|exact has_body|exact bodyclosed].
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata children].
   eapply pos_iota; try eassumption. eapply positivity_prefix_eliminable; [exact prefix|exact lookup|].
   exact(nested_metadata_case_eliminable _ _ _ _ _ lookup head_metadata).
 - eapply pos_cofix_proj; eassumption.
 - eapply pos_proj; eassumption.
 - eapply pos_fix; eassumption.
 - assert(selected:nth_error(pre++a::suffix)narg=Some a).
   { rw -count (nth_error_app_ge pre(a::suffix)#|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
   rw nested_reduction_metadata_spine in metadata. apply andb_and in metadata as [head_metadata arguments].
   eapply pos_fix_arg; try eassumption. apply ih.
   exact(nth_error_all selected (forallb_All _ _ arguments)).
 - apply pos_up_app.
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata children].
   eapply pos_up_case; [|exact relevant].
   eapply positivity_prefix_eliminable; [exact prefix|exact lookup|].
   exact(nested_metadata_case_eliminable _ _ _ _ _ lookup head_metadata).
 - apply pos_up_proj.
 - eapply pos_up_fix_arg; eassumption.
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata argument].
   apply pos_step_app; [exact notfix|now apply ih].
 - cbn[nested_reduction_metadata] in metadata. apply andb_and in metadata as [head_metadata children].
   apply andb_and in children as [main branches]. apply andb_and in main as [predicate_valid child].
   eapply pos_step_case; [|exact relevant|exact(ih child)].
   eapply positivity_prefix_eliminable; [exact prefix|exact lookup|].
   exact(nested_metadata_case_eliminable _ _ _ _ _ lookup head_metadata).
 - apply pos_step_proj. now apply ih.
Qed.
Theorem nested_metadata_reduction_prefix (wfΣ':wf Σ') Γ t result :
 positivity_reduction Σ' Γ t result -> nested_reduction_metadata Σ'.1 t ->
 positivity_reduction Σ Γ t result.
Proof.
 induction 1; intro metadata; [constructor|]. eapply pos_red_step.
 - exact(nested_metadata_step_prefix _ _ _ p metadata).
 - apply IHX. exact(nested_reduction_metadata_step wfΣ' _ _ _ p metadata).
Qed.
End Prefix.

Section Completion.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 (Σ completed:global_env_ext) name md
 (staged:wf(arities_env Σ name md)) (wfCompleted:wf completed)
 (extension:extends Σ.1 completed.1).
Theorem nested_metadata_arities_reduction_completed Γ t result
 (steps:positivity_reduction(arities_env Σ name md) Γ t result)
 (metadata:nested_reduction_metadata(arities_env Σ name md).1 t) :
 positivity_reduction completed Γ t result.
Proof.
 pose proof(nested_metadata_reduction_prefix Σ (arities_env Σ name md)
   (arities_positivity_prefix Σ name md) staged Γ t result steps metadata) as reduced.
 destruct Σ as [prefix universes], completed as [global target_universes].
 pose proof(weakening_env_positivity_reduction prefix global universes Γ t result
   wfCompleted extension reduced) as weakened.
 exact(nested_positivity_reduction_universes global universes target_universes Γ t result weakened).
Qed.
End Completion.

Section ResidualInstantiation.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ) name md (fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md)) (injectivity:Property1(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1).
Theorem nested_original_instantiated_output_reduction marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ target result *
 positivity_reduction completed Δ (nested_constructor_instance instance actual output)
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_abstraction_reduction valid name md fresh staged marker u nrec
   injectivity neutral_heads staged_normalization Γ source target steps parameters output abstraction T typed) as [result [reduces residual]].
 exists result. split; [exact residual|].
 eapply positivity_reduction_context. apply nested_positivity_reduction_constructor_instance.
 eapply nested_metadata_arities_reduction_completed; [exact staged|exact wfCompleted|exact extension|exact reduces|].
 eapply nested_abstraction_reduction_metadata; [exact staged|exact abstraction|].
 exact(nested_typed_reduction_metadata staged typed).
Qed.
Theorem nested_original_instantiated_positive_residual marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ current block heads head head_instance
 (positive:nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual output)) :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ target result *
 nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_instantiated_output_reduction marker u nrec parameters Γ source output T target
   abstraction typed steps instance actual Δ) as [result [residual reduced]].
 exists result. split; [exact residual|]. eapply nested_positive_container_reduction; eassumption.
Qed.
Theorem nested_original_instantiated_argument_residual marker u nrec parameters Γ source output T target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source target)
 instance actual Δ current block heads
 (fresh_current:lookup_env completed current=None)
 (positive:nested_positive_argument completed current block heads Δ
   (nested_constructor_instance instance actual output)) :
 ∑ result,
 abstract_nested_constructor(arities_env Σ name md)(mkInd name 0) marker u nrec parameters Γ target result *
 nested_positive_argument completed current block heads Δ
   (nested_constructor_instance instance actual result).
Proof.
 destruct(nested_original_instantiated_output_reduction marker u nrec parameters Γ source output T target
   abstraction typed steps instance actual Δ) as [result [residual reduced]].
 exists result. split; [exact residual|].
 eapply(nested_positive_argument_reduction wfCompleted current block fresh_current); eassumption.
Qed.
End ResidualInstantiation.
