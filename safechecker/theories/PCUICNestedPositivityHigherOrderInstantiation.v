(* Distributed under the terms of the MIT license. *)
(** A neutral application of a formal constructor parameter survives recursive
    head abstraction unchanged, for any number of supplied arguments.
    Completion and actual-parameter substitution
    expose an application of the selected actual function, including any new
    beta redex it creates. When this is the fresh-variable application from
    [PCUICNestedPositivityHigherOrderDescent], its residuals have smaller rank
    than the enclosing container. More generally, a converted application
    inherits the rank of any actual-parameter residual it computes to. The
    conversion obligation is explicit; it is not assumed for arbitrary
    supplied arguments. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICLiftSubst PCUICUnivSubst PCUICNestedPositivity PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICNestedPositivityParameterDescent PCUICNestedPositivityHigherOrderDescent
 PCUICNestedPositivitySourceNormalization PCUICNestedPositivityPreservation PCUICNestedPositivityResidualInstantiation
 PCUICNestedPositivityReductionMetadata PCUICNestedPositivityConstructorPrefix
 PCUICNestedPositivitySubstitutionReduction PCUICNestedPositivityUniverseReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalRenaming PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_parameter_head_no_step Σ Γ t result index
 (step:positivity_step Σ Γ t result):head t<>tRel index.
Proof.
 induction step;intro same;try discriminate same.
 all: try solve[rw head_mkApps in same;discriminate same].
 apply IHstep. change(head(mkApp(mk_app_annot na sA sB A B a)f)=tRel index)in same.
 now rw head_tapp in same.
Qed.
Lemma nested_parameter_spine_no_step Σ Γ index args result:
 positivity_step Σ Γ(mkApps(tRel index)args)result -> False.
Proof.
 intro step. apply(nested_parameter_head_no_step _ _ _ _ index step).
 now rw head_mkApps.
Qed.
Lemma nested_parameter_application_no_step Σ Γ na sa sb A B index arg result :
 positivity_step Σ Γ(tApp na sa sb A B(tRel index)arg)result -> False.
Proof.
 exact(nested_parameter_spine_no_step Σ Γ index
   [mk_app_annot na sa sb A B arg]result).
Qed.
Section ApplicationSource.
Context {cf:checker_flags}(Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Lemma nested_abstraction_parameter_spine_inv : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall index args,source=mkApps(tRel index)args -> output=source.
Proof.
 fix invert 5. intros parameters Γ source output abstraction index args same.
 pose proof(f_equal head same)as heads. rw head_mkApps in heads.
 destruct abstraction as[parameters Γ t absent
 |parameters Γ arguments uniform absent
 |parameters Γ ind inst arguments outputs foreign fields
 |parameters Γ na sa sb A B Aout Bout domain body
 |parameters Γ na sa sb A B b Aout bout domain body
 |parameters Γ t middle output reduction rest
 |parameters Γ s s' A A' inner];try discriminate heads.
 - reflexivity.
 - change(positivity_reduction Σ Γ t middle)in reduction.
   destruct reduction as[t|t next middle step steps].
   + exact(invert _ _ _ _ rest _ _ same).
   + rw same in step. exfalso. exact(nested_parameter_spine_no_step _ _ _ _ _ step).
Qed.
Lemma nested_abstraction_parameter_application_inv parameters Γ source output
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output):
 forall na sa sb A B index arg, source=tApp na sa sb A B(tRel index)arg -> output=source.
Proof.
 intros na sa sb A B index arg same.
 exact(nested_abstraction_parameter_spine_inv _ _ _ _ abstraction
   index[mk_app_annot na sa sb A B arg]same).
Qed.
End ApplicationSource.

Lemma nested_substitution_parameter_spine values offset index parameter args
 (selected:nth_error values index=Some parameter):
 subst values offset(mkApps(tRel(offset+index))args)=
 mkApps(lift0 offset parameter)(map(map_annot_k(subst values)offset)args).
Proof. rw subst_mkApps. now rw(nested_substitution_parameter _ _ _ _ selected). Qed.

Lemma nested_substitution_parameter_application values offset index parameter na sa sb A B arg
 (selected:nth_error values index=Some parameter):
 subst values offset(tApp na sa sb A B(tRel(offset+index))arg)=
 tApp na sa sb(subst values offset A)(subst values(S offset)B)
   (lift0 offset parameter)(subst values offset arg).
Proof.
 change(tApp na sa sb(subst values offset A)(subst values(S offset)B)
   (subst values offset(tRel(offset+index)))(subst values offset arg)=
   tApp na sa sb(subst values offset A)(subst values(S offset)B)
     (lift0 offset parameter)(subst values offset arg)).
 now rw(nested_substitution_parameter _ _ _ _ selected).
Qed.

Section Residual.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)name md(fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md))(injectivity:Property1(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1).
Theorem nested_original_parameter_spine_reduction marker u nrec parameters Γ source output T
 offset index instance actual parameter Δ args
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source
   (mkApps(tRel(offset+index))args))
 (selected:nth_error(List.rev actual)index=Some parameter):
 positivity_reduction completed Δ
   (subst(List.rev actual)offset(subst_instance instance output))
   (mkApps(lift0 offset parameter)
     (map(map_annot_k(subst(List.rev actual))offset)(map(subst_instance instance)args))).
Proof.
 destruct(nested_original_abstraction_reduction valid name md fresh staged marker u nrec
   injectivity neutral_heads staged_normalization Γ source _ steps parameters output abstraction T typed)
   as[result[reduces residual]].
 pose proof(nested_abstraction_parameter_spine_inv _ _ _ _ _ _ _ _ _ residual
   _ _ eq_refl)as same. subst result.
 pose proof(nested_typed_reduction_metadata staged typed)as metadata.
 assert(output_metadata:nested_reduction_metadata(arities_env Σ name md).1 output).
 { eapply nested_abstraction_reduction_metadata;[exact staged|exact abstraction|exact metadata]. }
 pose proof(nested_metadata_arities_reduction_completed _ _ _ _ staged wfCompleted extension
   _ _ _ reduces output_metadata)as completed_steps.
 pose proof(nested_positivity_reduction_instance completed instance _ _ _ completed_steps)as instantiated.
 pose proof(nested_positivity_reduction_substitution completed(List.rev actual)offset _ _ _ instantiated)as substituted.
 rw subst_instance_mkApps in substituted.
 cbn[subst_instance subst_instance_constr]in substituted.
 rw(nested_substitution_parameter_spine _ _ _ _ _ selected)in substituted.
 eapply positivity_reduction_context;exact substituted.
Qed.

Theorem nested_original_parameter_application_reduction marker u nrec parameters Γ source output T
 offset index instance actual parameter Δ na sa sb A B arg
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source
   (tApp na sa sb A B(tRel(offset+index))arg))
 (selected:nth_error(List.rev actual)index=Some parameter):
 positivity_reduction completed Δ
   (subst(List.rev actual)offset(subst_instance instance output))
   (tApp na (subst_instance_sort instance sa)(subst_instance_sort instance sb)
     (subst(List.rev actual)offset(subst_instance instance A))
     (subst(List.rev actual)(S offset)(subst_instance instance B))
     (lift0 offset parameter)(subst(List.rev actual)offset(subst_instance instance arg))).
Proof.
 exact(nested_original_parameter_spine_reduction marker u nrec parameters Γ source output T
   offset index instance actual parameter Δ[mk_app_annot na sa sb A B arg]
   abstraction typed steps selected).
Qed.
End Residual.

Section OpeningRank.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)name md(fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md))(injectivity:Property1(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1)
 (completed_injectivity:Property1 completed)
 (normalization:TypingCertificates.DeepNormalizationIn completed)
 (comparison:DeclarativeComparisonInjectivity completed).
(** The rank may come from a different actual parameter than the function
    head: an identity/projection function can expose one of its supplied
    parameters. Conversion relates the complete instantiated application to
    that parameter's residual; it need not be syntactically an eta expansion. *)
Theorem nested_original_converted_parameter_spine_descent
 marker u nrec parameters Γ source output T offset index instance
 rootΓ ind actual n U nU s count parameter args
 rank_index rank_parameter Δ reference V Ξ target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source
   (mkApps(tRel(offset+index))args))
 (normal:TypingCertificates.deep_normal completed rootΓ(tInd ind instance actual)n U nU s)
 (selected:nth_error(List.rev(firstn count actual))index=Some parameter)
 (rank_selected:nth_error(List.rev(firstn count actual))rank_index=Some rank_parameter)
 (origin:nested_parameter_residual completed rootΓ rank_parameter Δ reference)
 (converted:cumulSpec0 typing completed Δ Conv reference
   (mkApps(lift0 offset parameter)
     (map(map_annot_k(subst(List.rev(firstn count actual)))offset)
       (map(subst_instance instance)args))) V)
 (residual:nested_parameter_residual completed Δ
   (mkApps(lift0 offset parameter)
     (map(map_annot_k(subst(List.rev(firstn count actual)))offset)
       (map(subst_instance instance)args))) Ξ target):
 positivity_reduction completed Δ
   (subst(List.rev(firstn count actual))offset(subst_instance instance output))
   (mkApps(lift0 offset parameter)
     (map(map_annot_k(subst(List.rev(firstn count actual)))offset)
       (map(subst_instance instance)args))) *
 nested_term_below(Σ:=completed)Ξ target(PCUICNestedPositivityNormalizationOrder.nf_core_size n).
Proof.
 split.
 - exact(nested_original_parameter_spine_reduction valid name md fresh staged injectivity neutral_heads staged_normalization
     completed wfCompleted extension marker u nrec parameters Γ source output T
     offset index instance(firstn count actual)parameter Δ args abstraction typed steps selected).
 - eapply nested_parameter_residual_below;
     [exact wfCompleted|exact completed_injectivity|exact normalization|exact comparison|exact residual|].
   eapply nested_term_below_conversion;
     [exact wfCompleted|exact completed_injectivity|exact normalization|exact comparison| |exact converted].
   eapply nested_parameter_residual_below;
     [exact wfCompleted|exact completed_injectivity|exact normalization|exact comparison|exact origin|].
   pose proof(nested_inductive_term_children wfCompleted completed_injectivity (comparison_neutral_injectivity comparison) normalization comparison
     _ _ _ _ _ _ _ _ normal)as children.
   exact(All_nth_error _ _ _ _ _ (All_rev _ _ _ (All_firstn children))rank_selected).
Qed.

Theorem nested_original_fresh_parameter_application_descent
 marker u nrec parameters Γ source output T offset index instance
 rootΓ Ξ ind actual n U nU s count parameter
 na sa sb A B arg binder domain_sort codomain_sort domain codomain Δ target
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source
   (tApp na sa sb A B(tRel(offset+index))arg))
 (normal:TypingCertificates.deep_normal completed rootΓ(tInd ind instance actual)n U nU s)
 (selected:nth_error(List.rev(firstn count actual))index=Some parameter)
 (local:wf_local completed(rootΓ,,,Ξ))
 (function_typed:typing completed(rootΓ,,,Ξ)(lift0 #|Ξ| parameter)
   (tProd binder domain_sort codomain_sort domain codomain))
 (application_shape:
   subst(List.rev(firstn count actual))offset
     (subst_instance instance(tApp na sa sb A B(tRel(offset+index))arg))=
   tApp binder domain_sort codomain_sort(lift0 1 domain)(lift 1 1 codomain)
     (lift0 1(lift0 #|Ξ| parameter))(tRel 0))
 (residual:nested_parameter_residual completed
   ((rootΓ,,,Ξ),,vass binder domain_sort domain)
   (tApp binder domain_sort codomain_sort(lift0 1 domain)(lift 1 1 codomain)
     (lift0 1(lift0 #|Ξ| parameter))(tRel 0)) Δ target):
 positivity_reduction completed((rootΓ,,,Ξ),,vass binder domain_sort domain)
   (subst(List.rev(firstn count actual))offset(subst_instance instance output))
   (tApp binder domain_sort codomain_sort(lift0 1 domain)(lift 1 1 codomain)
     (lift0 1(lift0 #|Ξ| parameter))(tRel 0)) *
 nested_term_below(Σ:=completed)Δ target(PCUICNestedPositivityNormalizationOrder.nf_core_size n).
Proof.
 split.
 - pose proof(nested_original_parameter_application_reduction valid name md fresh staged injectivity neutral_heads staged_normalization
     completed wfCompleted extension marker u nrec parameters Γ source output T
     offset index instance(firstn count actual)parameter
     ((rootΓ,,,Ξ),,vass binder domain_sort domain)na sa sb A B arg abstraction typed steps selected)as reduced.
   cbn[subst_instance subst_instance_constr]in application_shape.
   rw(nested_substitution_parameter_application _ _ _ _ _ _ _ _ _ _ selected)in application_shape.
   now rw application_shape in reduced.
 - eapply nested_parameter_residual_below;[exact wfCompleted|exact completed_injectivity|exact normalization|exact comparison|exact residual|].
   eapply nested_fresh_application_below;[exact wfCompleted|exact completed_injectivity|exact normalization|exact comparison| |exact function_typed].
   exact(nested_actual_parameter_rank wfCompleted completed_injectivity (comparison_neutral_injectivity comparison) normalization comparison
     _ _ _ _ _ _ _ _ _ _ _ _ normal selected local).
Qed.
End OpeningRank.
