(* Distributed under the terms of the MIT license. *)
(** Exact reflection and local termination of non-opening inspection calls.
    Symbolic sources need saturation and accessibility for product/head
    inspection, but no typing judgment. Sorted sources derive this narrower
    accessibility in either sort mode; hereditary source accessibility also
    suffices. Computational representatives may be typed in a checked
    extension of the completed prefix used by raw declaration lookup. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations
 TemplateNestedPositivity TemplateNestedPositivityTotal TemplateNestedPositivityOpeningTermination
 TemplateNestedPositivityNormalization TemplateNestedPositivityReductionReflection
 TemplateNestedPositivityReduction TemplateNestedPositivityFieldReadback
 PCUICNestedPositivitySaturation PCUICNestedPositivitySaturationReduction
 PCUICNestedPositivityTypeNormalization.
From Stdlib Require Import ssreflect ssrbool Wellfounded.Inclusion.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_inspection_depth q : nat :=
 match q with nt_argument _ _ rec depth _ | nt_constructor _ _ rec depth _ _ _ _ => depth | _=>0 end.
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (signature:nested_head_signature)(models:nested_signature_models Σ signature).
Lemma nested_symbolic_raw_type_reduct Γ t raw
 (saturated:nested_head_saturated signature t)
 (step:nested_template_reduct declarations(trans t)=Some raw):
 ∥∑ child,nested_type_descent Σ(Γ,child)(Γ,t) *
  (nested_head_saturated signature child * (trans child=raw))∥.
Proof.
 destruct(nested_positivity_reduct_reflect wfΣ translated signature models _ Γ _ saturated step)
   as[[child[reduced erased]]].
 apply sq. exists child. split;[now apply ntd_reduction|]. split;[|exact erased].
 eapply nested_head_saturated_step;eassumption.
Qed.
Lemma nested_computation_type_reflect kn child parent
 (edge:nested_computation_descent declarations kn child parent):
 forall Γ source,#|Γ|=nested_inspection_depth parent -> trans source=nested_inspection_term parent ->
 nested_head_saturated signature source ->
 ∥∑ Δ t,(#|Δ|=nested_inspection_depth child) *
  (nested_type_descent Σ(Δ,t)(Γ,source) *
   (nested_head_saturated signature t * (trans t=nested_inspection_term child)))∥.
Proof.
 destruct edge as[edge ordinary]. destruct edge;cbn[nested_opens_container]in ordinary;try discriminate;
 intros Γ original context_depth erased saturated;cbn[nested_inspection_term nested_inspection_depth]in *.
 - destruct(template_trans_product_inv _ _ _ _ erased)as[sa[sb[domain[body[[same domain_erased]body_erased]]]]]. subst original.
   apply andb_and in saturated as[left right]. apply sq. exists(vass na sa domain::Γ),body.
   split;[cbn;now rw context_depth|]. split;[apply ntd_product_body|now split].
 - assert(step:nested_template_reduct declarations(trans original)=Some(Ast.subst0[b]B))by(now rw erased).
   destruct(nested_symbolic_raw_type_reduct Γ original _ saturated step)as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
 - rw -erased in H. destruct(nested_symbolic_raw_type_reduct Γ original _ saturated (nested_inspection_reduct_selected _ _ _ _ _ H))as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
 - destruct(template_trans_product_inv _ _ _ _ erased)as[sa[sb[domain[body[[same domain_erased]body_erased]]]]]. subst original.
   apply andb_and in saturated as[left right]. apply sq. exists Γ,domain.
   split;[exact context_depth|]. split;[apply ntd_product_domain|now split].
 - destruct(template_trans_product_inv _ _ _ _ erased)as[sa[sb[domain[body[[same domain_erased]body_erased]]]]]. subst original.
   apply andb_and in saturated as[left right]. apply sq. exists(vass na sa domain::Γ),body.
   split;[cbn;now rw context_depth|]. split;[apply ntd_product_body|now split].
 - assert(step:nested_template_reduct declarations(trans original)=Some(Ast.subst0[b]B))by(now rw erased).
   destruct(nested_symbolic_raw_type_reduct Γ original _ saturated step)as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
 - rw -erased in H. destruct(nested_symbolic_raw_type_reduct Γ original _ saturated (nested_inspection_reduct_selected _ _ _ _ _ H))as[[source_next[reduced[valid same]]]].
   apply sq. exists Γ,source_next. split;[exact context_depth|]. split;[exact reduced|now split].
Qed.
Theorem nested_symbolic_type_computation_accessible Γ source
 (normal:Acc(nested_type_descent Σ)(Γ,source)):
 forall q,#|Γ|=nested_inspection_depth q -> trans source=nested_inspection_term q ->
 nested_head_saturated signature source -> forall kn,Acc(nested_computation_descent declarations kn)q.
Proof.
 remember(Γ,source)as state eqn:erased in normal. revert Γ source erased.
 induction normal as[state children ih]. intros Γ source erased q depth same saturated kn. subst state.
 constructor. intros next edge.
 destruct(nested_computation_type_reflect kn next q edge Γ source depth same saturated)
   as[[Δ[t[count[reduced[valid matched]]]]]].
 eapply(ih (Δ,t)reduced Δ t eq_refl next count matched valid kn).
Qed.
Lemma nested_symbolic_raw_reduct Γ t raw
 (saturated:nested_head_saturated signature t)
 (step:nested_template_reduct declarations(trans t)=Some raw):
 ∥∑ child,nested_source_descent Σ(Γ,child)(Γ,t) *
  (nested_head_saturated signature child * (trans child=raw))∥.
Proof.
 destruct(nested_symbolic_raw_type_reduct Γ t raw saturated step)as[[child[reduced rest]]].
 apply sq. exists child. split;[now apply nested_type_descent_source|exact rest].
Qed.

Lemma nested_computation_reflect kn child parent
 (edge:nested_computation_descent declarations kn child parent):
 forall Γ source,#|Γ|=nested_inspection_depth parent -> trans source=nested_inspection_term parent ->
 nested_head_saturated signature source ->
 ∥∑ Δ t,(#|Δ|=nested_inspection_depth child) *
  (nested_source_descent Σ(Δ,t)(Γ,source) *
   (nested_head_saturated signature t * (trans t=nested_inspection_term child)))∥.
Proof.
 intros Γ source depth erased saturated.
 destruct(nested_computation_type_reflect kn child parent edge Γ source depth erased saturated)
   as[[Δ[t[count[reduced rest]]]]].
 apply sq. exists Δ,t. split;[exact count|]. split;[now apply nested_type_descent_source|exact rest].
Qed.

Theorem nested_symbolic_computation_accessible Γ source
 (normal:Acc(nested_source_descent Σ)(Γ,source)):
 forall q,#|Γ|=nested_inspection_depth q -> trans source=nested_inspection_term q ->
 nested_head_saturated signature source -> forall kn,Acc(nested_computation_descent declarations kn)q.
Proof.
 eapply nested_symbolic_type_computation_accessible.
 eapply Acc_incl;[intros child parent;apply nested_type_descent_source|exact normal].
Qed.

(** A sorted source has the required local accessibility in either sort
    mode. This theorem concerns inspection calls; abstraction/uniformity
    helper termination and successive openings remain separate. *)
Theorem nested_sorted_computation_accessible
 (injectivity:PCUICNormalInjectivity.Property1 Σ)
 (neutral_heads:PCUICNormalInjectivity.DeclarativeNeutralInjectivity Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ) Γ source s
 (typed:typing Σ Γ source(tSort s)):
 forall q,#|Γ|=nested_inspection_depth q -> trans source=nested_inspection_term q ->
 nested_head_saturated signature source -> forall kn,Acc(nested_computation_descent declarations kn)q.
Proof.
 apply nested_symbolic_type_computation_accessible.
 exact(nested_sorted_type_accessible wfΣ injectivity neutral_heads normalization _ _ _ typed).
Qed.
End Reflection.
