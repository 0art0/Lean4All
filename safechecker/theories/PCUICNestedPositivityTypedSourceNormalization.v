From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
(* Distributed under the terms of the MIT license. *)
(** Source traversal for typed abstraction. Proof inhabitants are leaves;
    nonproof head steps consume their certified weak-head reduction, and
    structural visits decrease normal-form size in the actual child context. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICAnnotatedTypingBoundary PCUICSigmaCalculus PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalForms
 PCUICNormalRenaming PCUICNormalComplete PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTypedAbstraction
 PCUICNestedPositivitySourceNormalization PCUICNestedPositivityHigherOrderDescent
 PCUICNestedPositivityParameterDescent PCUICNestedPositivityNormalizationOrder
 TemplateNestedPositivityNormalization TemplateNestedPositivityHeadNormalization
 TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivity TemplateNestedPositivityUniform.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module C:=TypingCertificates.
Definition nested_typed_source_descent {cf:checker_flags}{gc:GuardChecker}
 (Σ:global_env_ext)(child parent:context*term):Prop:=
 nested_source_descent Σ child parent /\ ∥nested_typed_nonproof Σ parent.1 parent.2∥.
Section Normalization.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(injectivity:Property1 Σ)
 (normalization:C.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ).
Lemma nested_lambda_body_context_rank Γ na sa sb A B b n T nT s
 (normal:C.deep_normal Σ Γ(tLambda na sa sb A B b)n T nT s):
 nested_term_below(Σ:=Σ)(Γ,,vass na sa A)b(nf_core_size n).
Proof.
 pose proof(C.deep_normal_soundness Σ _ _ _ _ _ _ normal)as typed.
 pose proof(ComputationalSoundness.annotated_lambda_principal_typing typed)as principal.
 destruct(nested_normal_rank_retype valid injectivity normalization comparison
   _ _ _ _ _ _ _ normal principal)as[m[nU[su[retyped size]]]].
 destruct(nested_fresh_application_rank valid injectivity normalization comparison
   _ _ _ _ _ _ _ _ _ _ retyped)as[k[U[nV[sv[applied smaller]]]]].
 assert(step:positivity_step Σ (Γ,,vass na sa A)
   (tApp na sa sb(lift0 1 A)(lift 1 1 B)(lift0 1(tLambda na sa sb A B b))(tRel 0)) b).
 { replace b with (subst0 [tRel 0](lift 1 1 b)) at 2.
   - constructor.
   - rw (subst_reli_lift_id 0 0 b (Nat.le_refl 0)) lift0_id. reflexivity. }
 exists k,U,nV,sv. split.
 - exact(nested_normal_reduct valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ _ _ _ applied step).
 - lia.
Qed.
Lemma nested_source_exact_context_rank Γ t Δ child n T nT s
 (normal:C.deep_normal Σ Γ t n T nT s)
 (edge:nested_source_descent Σ (Δ,child)(Γ,t)):
 ∥ ((Δ=Γ)*positivity_step Σ Γ t child) + nested_term_below(Σ:=Σ)Δ child(nf_core_size n)
   + ((Δ = Γ) * (∑ s s', t = tUp s s' child) * ∑ m U nU su, C.deep_normal Σ Γ child m U nU su * (nf_core_size m = nf_core_size n)) ∥.
Proof.
 depelim edge.
 - apply sq;left;right. exact(nested_product_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ normal).1.
 - apply sq;left;right. exact(nested_product_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ normal).2.
 - apply sq;left;right. exact(nested_lambda_normal_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ _ normal).1.
 - apply sq;left;right. exact(nested_lambda_body_context_rank _ _ _ _ _ _ _ _ _ _ _ normal).
 - match goal with member:In _ _ |- _ =>
     destruct(All_In _ _ _ member(nested_inductive_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ normal))as[below]end.
   apply sq;left;right;exact below.
 - apply sq;left;left;split;[reflexivity|assumption].
 - apply sq;right. split; [split; [reflexivity|do 2 eexists; reflexivity]|].
   destruct(nested_up_child valid injectivity normalization comparison _ _ _ _ _ _ _ _ normal) as [m [nS [cert size]]].
   do 4 eexists. split; [exact cert|exact size].
Qed.
Lemma nested_nonproof_normal_sort Γ t n T nT s
 (normal:C.deep_normal Σ Γ t n T nT s)(nonproof:nested_typed_nonproof Σ Γ t):
 Sort.is_sprop s=false.
Proof.
 destruct s;try reflexivity. exfalso.
 eapply(nested_typed_nonproof_excludes_proof valid injectivity normalization Γ t T nonproof).
 - exact(C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 - exact(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal)).
Qed.
Theorem nested_typed_source_normal_accessible Γ t n T nT s
 (normal:C.deep_normal Σ Γ t n T nT s):
 Acc(nested_typed_source_descent Σ)(Γ,t).
Proof.
 remember(nf_core_size n)as bound eqn:rank. revert Γ t n T nT s normal rank.
 induction bound using lt_wf_ind. intros Γ t n T nT s normal rank.
 destruct(Sort.is_sprop s)eqn:proof_sort.
 { constructor. intros child[edge[nonproof]].
   pose proof(nested_nonproof_normal_sort _ _ _ _ _ _ normal nonproof). congruence. }
 assert(head:Acc(nested_head_descent Σ Γ) t).
 { apply(nested_head_typed_accessible valid injectivity (comparison_neutral_injectivity comparison) normalization).
   exists T, s. split; [split|exact proof_sort].
   - exact(C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
   - exact(C.deep_type_has_type Σ _ _ _ _(C.deep_normal_boundary Σ _ _ _ _ _ _ normal)). }
 enough(general:forall x, Acc(nested_head_descent Σ Γ) x -> forall t n T nT s,
   C.deep_normal Σ Γ t n T nT s -> Sort.is_sprop s = false -> bound = nf_core_size n ->
   source_surface_core t = source_surface_core x -> Acc(nested_typed_source_descent Σ)(Γ,t)).
 { exact(general t head t n T nT s normal proof_sort rank eq_refl). }
 clear t n T nT s normal rank head proof_sort.
 intros x head. induction head as [x below head_ih].
 intros t n T nT s normal proof_sort rank core_same.
 remember(nested_root_lifts t) as lifts eqn:depth.
 revert t n T nT s normal proof_sort rank core_same depth.
 induction lifts as [lifts lifts_ih] using lt_wf_ind. intros t n T nT s normal proof_sort rank core_same depth.
 constructor. intros [Δ child] [edge _].
 destruct(nested_source_exact_context_rank _ _ _ _ _ _ _ _ normal edge) as [choice].
 destruct choice as [[[same step] | [m [U [nU [su [next smaller]]]]]]|[[same [s0 [s1 shape]]] [m [U [nU [su [next size]]]]]]].
 - subst Δ. destruct(term_up_shape t) as [[a [b [t0 ->]]]|unlifted].
   + exfalso. exact(positivity_step_not_up _ _ _ _ _ step).
   + rewrite(surface_core_unlifted t unlifted) in core_same.
     refine(head_ih child _ child n T nT s
       (nested_normal_reduct valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ _ _ _ normal step) proof_sort rank eq_refl).
     unfold nested_head_descent. rewrite -core_same. exact(sq step).
 - exact(H (nf_core_size m) (ltac:(lia)) Δ child m U nU su next eq_refl).
 - subst Δ t. cbn in depth, core_same.
   destruct(Sort.is_sprop su) eqn:child_sort.
   + constructor. intros grand [_ [nonproof]].
     pose proof(nested_nonproof_normal_sort _ _ _ _ _ _ next nonproof). congruence.
   + exact(lifts_ih (nested_root_lifts child) ltac:(lia) child m U nU su next child_sort ltac:(lia) core_same eq_refl).
Qed.
Theorem nested_typed_source_accessible Γ t T(typed:typing Σ Γ t T):
 Acc(nested_typed_source_descent Σ)(Γ,t).
Proof.
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)as[nT[n normal]].
 exact(nested_typed_source_normal_accessible _ _ _ _ _ _ normal).
Qed.

Corollary nested_template_prop_uniform_terminates
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations)
 kn instance arities Γ args parameters
 (inputs:All(fun t=>∑ T,typing Σ Γ t T) args) :
 exists result, template_nested_positivity declarations kn instance arities
   (nt_uniform(map trans args) parameters) ↦ result.
Proof.
 apply(nested_template_typed_uniform_terminates valid injectivity(comparison_neutral_injectivity comparison)normalization view kn instance arities Γ args parameters).
 eapply All_impl; [exact inputs|]. intros t [T typed]. split.
 - exists T. exact typed.
 - apply(nested_head_typed_accessible valid injectivity (comparison_neutral_injectivity comparison) normalization).
   destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
   exists T, s. split;[split;[exact typed|exact sorted]|].
   pose proof(typing_wf_sort valid sorted) as valid_sort.
   destruct s; cbn in *; congruence.
Qed.
End Normalization.
