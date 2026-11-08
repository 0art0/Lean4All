(* Distributed under the terms of the MIT license. *)
(** Direct parameter descent through constructor substitution. A constructor
    field that reduces to a formal parameter exposes an actual argument of the
    original container, with a strictly smaller normal-form rank. The rank is
    unchanged by lifting under the constructor's local binders. Higher-order
    applications of parameters require a separate argument. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICLiftSubst PCUICNestedPositivity PCUICSigmaCalculus PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming
 PCUICNormalCertificate PCUICNormalCertificateRename PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySourceNormalization
 PCUICNestedPositivityNormalizationOrder PCUICNestedPositivityResidualInstantiation
 PCUICNestedPositivitySubstitutionReduction PCUICNestedPositivityUniverseReduction PCUICNestedPositivityConstructorPrefix
 PCUICNestedPositivityReductionMetadata PCUICPositivityReduce TemplateDirectKernelEnvironment.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module C:=TypingCertificates.

Lemma nested_nf_rename_sizes n : forall f,
 (nf_size(rename_nf f n)=nf_size n) *
 ((nf_size(rename_nf_ctx f n)=nf_size n) *
 (forall k,nf_size(rename_nf_mfix k f n)=nf_size n)).
Proof.
 induction n using(well_founded_induction_type(well_founded_ltof _ nf_size)).
 rename H into ih. intro f.
 assert(main:nf_size(rename_nf f n)=nf_size n).
 { destruct n;rw ?rename_nf_case ?rename_nf_branch ?rename_nf_fix ?rename_nf_cofix;
     cbn[rename_nf nf_size];try reflexivity.
   all:repeat match goal with
   | |- context[nf_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))
   | |- context[nf_size(rename_nf_ctx ?g ?x)] => rw (fst(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)))
   | |- context[nf_size(rename_nf_mfix ?k ?g ?x)] => rw (snd(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))k)
   end.
   all:reflexivity. }
 split;[exact main|split].
 - destruct n;try exact main.
   rw rename_nf_ctx_cons. cbn[nf_size].
   rw (fst(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))). f_equal. f_equal.
   destruct n1;cbn[rename_nf_decl];
     try match goal with |- nf_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_size].
   all:repeat match goal with
   | |- context[nf_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
 - intro k. destruct n;try exact main.
   rw rename_nf_mfix_cons. cbn[nf_size].
   rw (snd(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))k). f_equal. f_equal.
   destruct n1;cbn[rename_nf_def];
     try match goal with |- nf_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_size].
   all:repeat match goal with
   | |- context[nf_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
Qed.
Lemma nested_nf_rename_core_sizes n : forall f,
 (nf_core_size(rename_nf f n)=nf_core_size n) *
 ((nf_core_size(rename_nf_ctx f n)=nf_core_size n) *
 (forall k,nf_core_size(rename_nf_mfix k f n)=nf_core_size n)).
Proof.
 induction n using(well_founded_induction_type(well_founded_ltof _ nf_size)).
 rename H into ih. intro f.
 assert(main:nf_core_size(rename_nf f n)=nf_core_size n).
 { destruct n;rw ?rename_nf_case ?rename_nf_branch ?rename_nf_fix ?rename_nf_cofix;
     cbn[rename_nf nf_core_size];try reflexivity.
   all:repeat match goal with
   | |- context[nf_core_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))
   | |- context[nf_core_size(rename_nf_ctx ?g ?x)] => rw (fst(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)))
   | |- context[nf_core_size(rename_nf_mfix ?k ?g ?x)] => rw (snd(snd(ih x ltac:(unfold ltof;cbn[nf_size];lia) g))k)
   end.
   all:reflexivity. }
 split;[exact main|split].
 - destruct n;try exact main.
   rw rename_nf_ctx_cons. cbn[nf_core_size].
   rw (fst(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))). f_equal. f_equal.
   destruct n1;cbn[rename_nf_decl];
     try match goal with |- nf_core_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_core_size].
   all:repeat match goal with
   | |- context[nf_core_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
 - intro k. destruct n;try exact main.
   rw rename_nf_mfix_cons. cbn[nf_core_size].
   rw (snd(snd(ih n2 ltac:(unfold ltof;cbn[nf_size];lia) f))k). f_equal. f_equal.
   destruct n1;cbn[rename_nf_def];
     try match goal with |- nf_core_size(rename_nf ?g ?x)=_ =>
       exact(fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:cbn[nf_core_size].
   all:repeat match goal with
   | |- context[nf_core_size(rename_nf ?g ?x)] => rw (fst(ih x ltac:(unfold ltof;cbn[nf_size];lia) g)) end.
   all:reflexivity.
Qed.
Lemma nested_nf_rename_core_size f n : nf_core_size(rename_nf f n)=nf_core_size n.
Proof. exact(fst(nested_nf_rename_core_sizes n f)). Qed.
Lemma nested_nf_rename_size f n : nf_size(rename_nf f n)=nf_size n.
Proof. exact(fst(nested_nf_rename_sizes n f)). Qed.

Section Rank.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ).
Lemma nested_normal_lift Γ Ξ t n A nA s
 (local:wf_local Σ(Γ,,,Ξ))(normal:C.deep_normal Σ Γ t n A nA s):
 C.deep_normal Σ(Γ,,,Ξ)(lift0 #|Ξ| t)(rename_nf(lift_renaming #|Ξ| 0)n)
   (lift0 #|Ξ| A)(rename_nf(lift_renaming #|Ξ| 0)nA)s.
Proof.
 unfold C.deep_normal. rw !lift_rename.
 exact(certified_derivation_rename(wfΣ:=valid)normal _ _ (nren_weaken local)).
Qed.
Lemma nested_term_below_lift Γ Ξ t bound
 (local:wf_local Σ(Γ,,,Ξ))(below:nested_term_below (Σ:=Σ) Γ t bound):
 nested_term_below (Σ:=Σ)(Γ,,,Ξ)(lift0 #|Ξ| t)bound.
Proof.
 destruct below as[n[A[nA[s[normal smaller]]]]].
 exists(rename_nf(lift_renaming #|Ξ| 0)n),(lift0 #|Ξ| A),
   (rename_nf(lift_renaming #|Ξ| 0)nA),s. split.
 - exact(nested_normal_lift _ _ _ _ _ _ _ local normal).
 - now rw nested_nf_rename_core_size.
Qed.
Context(injectivity:Property1 Σ)(neutral_heads:DeclarativeNeutralInjectivity Σ)(normalization:C.DeepNormalizationIn Σ)
 (comparison:DeclarativeComparisonInjectivity Σ).
Lemma nested_term_below_reduction Γ t result bound
 (steps:positivity_reduction Σ Γ t result):
 nested_term_below(Σ:=Σ)Γ t bound -> nested_term_below(Σ:=Σ)Γ result bound.
Proof.
 induction steps as[t|t middle result step steps ih];intro below;[exact below|].
 apply ih. destruct below as[n[A[nA[s[normal smaller]]]]].
 exists n,A,nA,s. split;[|exact smaller].
 exact(nested_normal_reduct valid injectivity neutral_heads normalization _ _ _ _ _ _ _ normal step).
Qed.

Theorem nested_actual_parameter_rank Γ Ξ ind u args n T nT s count index parameter
 (normal:C.deep_normal Σ Γ(tInd ind u args)n T nT s)
 (selected:nth_error(List.rev(firstn count args))index=Some parameter)
 (local:wf_local Σ(Γ,,,Ξ)):
 nested_term_below (Σ:=Σ)(Γ,,,Ξ)(lift0 #|Ξ| parameter)(nf_core_size n).
Proof.
 apply nested_term_below_lift;[exact local|].
 pose proof(nested_inductive_term_children valid injectivity neutral_heads normalization comparison
   _ _ _ _ _ _ _ _ normal)as children.
 exact(All_nth_error _ _ _ _ _ (All_rev _ _ _ (All_firstn children))selected).
Qed.
End Rank.

Lemma nested_substitution_parameter values offset index parameter
 (selected:nth_error values index=Some parameter):
 subst values offset(tRel(offset+index))=lift0 offset parameter.
Proof.
 cbn. assert(above:Nat.leb offset(offset+index)=true)by(apply Nat.leb_le;lia).
 rw above. replace(offset+index-offset)%nat with index by lia. now rw selected.
Qed.

Section VariableSource.
Context {cf:checker_flags}(Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Lemma nested_abstraction_variable_inv : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall index, source=tRel index -> output=tRel index.
Proof.
 fix invert 5. intros parameters Γ source output abstraction index same.
 destruct abstraction as[parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B Aout Bout domain body
 |parameters Γ na sa sb A B b Aout bout domain body
 |parameters Γ t middle output reduction rest
 |parameters Γ s s' A A' inner];try discriminate same.
 - exact same.
 - change(positivity_reduction Σ Γ t middle)in reduction.
   destruct reduction as[t|t next middle step steps].
   + exact(invert _ _ _ _ rest _ same).
   + rw same in step. exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
End VariableSource.

Section Residual.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)name md(fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md))(injectivity:Property1(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1).
Theorem nested_original_parameter_reduction marker u nrec parameters Γ source output T
 offset index instance actual parameter Δ
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source(tRel(offset+index)))
 (selected:nth_error(List.rev actual)index=Some parameter):
 positivity_reduction completed Δ
   (subst(List.rev actual)offset(subst_instance instance output))(lift0 offset parameter).
Proof.
 destruct(nested_original_abstraction_reduction valid name md fresh staged marker u nrec
   injectivity neutral_heads staged_normalization Γ source(tRel(offset+index))steps parameters output abstraction T typed)
   as[result[reduces residual]].
 pose proof(nested_abstraction_variable_inv _ _ _ _ _ _ _ _ _ residual _ eq_refl)as same.
 subst result.
 pose proof(nested_typed_reduction_metadata staged typed)as metadata.
 assert(output_metadata:nested_reduction_metadata(arities_env Σ name md).1 output).
 { eapply nested_abstraction_reduction_metadata;[exact staged|exact abstraction|exact metadata]. }
 pose proof(nested_metadata_arities_reduction_completed _ _ _ _ staged wfCompleted extension
   _ _ _ reduces output_metadata)as completed_steps.
 pose proof(nested_positivity_reduction_instance completed instance _ _ _ completed_steps)as instantiated.
 pose proof(nested_positivity_reduction_substitution completed(List.rev actual)offset _ _ _ instantiated)as substituted.
 cbn[subst_instance subst_instance_constr]in substituted.
 rw (nested_substitution_parameter _ _ _ _ selected)in substituted.
 eapply positivity_reduction_context;exact substituted.
Qed.
End Residual.

(** Substitution alone cannot create a new inductive head anywhere else. This
    dichotomy deliberately excludes steps activated by substitution, such as a
    beta redex whose function was a parameter. *)
Lemma nested_substitution_inductive_origin values offset source ind u args
 (shape:subst values offset source=tInd ind u args):
 (∑ original, (source=tInd ind u original) *
   (args=map(subst values offset)original)) +
 (∑ index parameter, (source=tRel(offset+index)) *
   ((nth_error values index=Some parameter) *
   (lift0 offset parameter=tInd ind u args))).
Proof.
 destruct source;cbn[subst]in shape;try discriminate shape.
 - destruct(Nat.leb offset n)eqn:above;[|discriminate shape].
   destruct(nth_error values(n-offset))as[parameter|]eqn:selected;[|discriminate shape].
   right. exists(n-offset),parameter. split.
   + apply Nat.leb_le in above. f_equal;lia.
   + split;assumption.
 - injection shape as <- <- <-. left. eexists. split;reflexivity.
Qed.

Section ParameterRankResidual.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)name md(fresh:lookup_env Σ name=None)
 (staged:wf(arities_env Σ name md))(injectivity:Property1(arities_env Σ name md))
 (neutral_heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (staged_normalization:C.DeepNormalizationIn(arities_env Σ name md))
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1)
 (completed_injectivity:Property1 completed)
 (normalization:C.DeepNormalizationIn completed)
 (comparison:DeclarativeComparisonInjectivity completed).
Theorem nested_original_parameter_descent marker u nrec parameters Γ source output T
 index instance rootΓ Ξ ind actual n A nA s count parameter
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec
   parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 (steps:positivity_reduction(arities_env Σ name md)Γ source(tRel(#|Ξ|+index)))
 (normal:C.deep_normal completed rootΓ(tInd ind instance actual)n A nA s)
 (selected:nth_error(List.rev(firstn count actual))index=Some parameter)
 (local:wf_local completed(rootΓ,,,Ξ)):
 positivity_reduction completed(rootΓ,,,Ξ)
   (subst(List.rev(firstn count actual))#|Ξ|(subst_instance instance output))
   (lift0 #|Ξ| parameter) *
 nested_term_below(Σ:=completed)(rootΓ,,,Ξ)(lift0 #|Ξ| parameter)(nf_core_size n).
Proof.
 split.
 - eapply(nested_original_parameter_reduction valid name md fresh staged injectivity neutral_heads
     staged_normalization completed wfCompleted extension);eassumption.
 - exact(nested_actual_parameter_rank wfCompleted completed_injectivity (comparison_neutral_injectivity comparison) normalization comparison
     _ _ _ _ _ _ _ _ _ _ _ _ normal selected local).
Qed.
End ParameterRankResidual.

(** This entry point obtains the normal certificates from the existing kernel
    contract. It adds no normalization or accessibility obligation to callers. *)
Theorem nested_typed_actual_parameter_rank
 {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 Γ Ξ ind u args T count index parameter
 (typed:typing Σ Γ(tInd ind u args)T)
 (selected:nth_error(List.rev(firstn count args))index=Some parameter)
 (local:wf_local Σ(Γ,,,Ξ)):
 ∥∑ n nT s, C.deep_normal Σ Γ(tInd ind u args)n T nT s *
   (forall target, positivity_reduction Σ(Γ,,,Ξ)(lift0 #|Ξ| parameter)target ->
    nested_term_below(Σ:=Σ)(Γ,,,Ξ)target(nf_core_size n))∥.
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)
   as[nT[n normal]].
 apply sq. exists n,nT,s. split;[exact normal|]. intros target reduced.
 eapply nested_term_below_reduction;[exact valid|exact injectivity|exact(comparison_neutral_injectivity comparison)|exact normalization|exact reduced|].
 exact(nested_actual_parameter_rank valid injectivity (comparison_neutral_injectivity comparison) normalization comparison
   _ _ _ _ _ _ _ _ _ _ _ _ normal selected local).
Qed.
