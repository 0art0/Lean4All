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
 TemplateNestedPositivityNormalization TemplateNestedPositivityHeadNormalization.
From Stdlib Require Import ssreflect ssrbool Lia.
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
 nested_term_below(Σ:=Σ)(Γ,,vass na sa A)b(nf_size n).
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
 ∥ ((Δ=Γ)*positivity_step Σ Γ t child) + nested_term_below(Σ:=Σ)Δ child(nf_size n) ∥.
Proof.
 depelim edge.
 - apply sq;right. exact(nested_product_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ normal).1.
 - apply sq;right. exact(nested_product_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ normal).2.
 - apply sq;right. exact(nested_lambda_normal_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ _ _ _ normal).1.
 - apply sq;right. exact(nested_lambda_body_context_rank _ _ _ _ _ _ _ _ _ _ _ normal).
 - match goal with member:In _ _|-_=>
     destruct(All_In _ _ _ member(nested_inductive_term_children valid injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ _ _ _ _ _ normal))as[below]end.
   apply sq;right;exact below.
 - apply sq;left;split;[reflexivity|assumption].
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
 remember(nf_size n)as bound eqn:size. revert Γ t n T nT s normal size.
 induction bound using lt_wf_ind. intros Γ t n T nT s normal size.
 destruct(Sort.is_sprop s)eqn:proof_sort.
 - constructor. intros child[edge[nonproof]].
   pose proof(nested_nonproof_normal_sort _ _ _ _ _ _ normal nonproof). congruence.
 - pose proof(positivity_normal_accessible valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ _ _ normal proof_sort)as access.
   revert n T nT s normal size proof_sort.
   induction access as[t below head_ih]. intros n T nT s normal size proof_sort.
   constructor. intros[Δ child][edge nonproof].
   destruct(nested_source_exact_context_rank _ _ _ _ _ _ _ _ normal edge)as[choice].
   destruct choice as[[same step]|[m[U[nU[su[next smaller]]]]]].
   + subst Δ. exact(head_ih child(sq step)n T nT s
       (nested_normal_reduct valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ _ _ _ _ normal step)size proof_sort).
   + exact(H(nf_size m)(ltac:(lia))Δ child m U nU su next eq_refl).
Qed.
Theorem nested_typed_source_accessible Γ t T(typed:typing Σ Γ t T):
 Acc(nested_typed_source_descent Σ)(Γ,t).
Proof.
 destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
 destruct(@C.deep_type_normalization_in _ _ Σ normalization _ _ _ _ typed sorted)as[nT[n normal]].
 exact(nested_typed_source_normal_accessible _ _ _ _ _ _ normal).
Qed.
End Normalization.
