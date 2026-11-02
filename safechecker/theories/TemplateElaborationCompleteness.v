(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Conversion agreement for executable annotation recovery

    The reference judgment is [annotation_derivation]. Its reconstructions
    need not have identical annotations or inferred types: casts can change
    the assigned type, and product exposure can choose convertible caches.
    These lemmas compare reconstructions using PCUIC conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionChain
  PCUICConversionBoundary PCUICWfUniverses PCUICEquality PCUICGlobalEnv PCUICCtxInst PCUICSize.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  PCUICSafeConversionComplete.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AssignmentAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A second reconstruction's assigned type agrees with the reference
    assigned type whenever their subjects agree. *)
Lemma reconstructed_type_conversion {Γ t t' A A'}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' A)
    (assigned : typing Σ Γ t' A') :
  {s & cumulSpec0 typing Σ Γ Conv A A' (tSort s)}.
Proof.
  pose proof (endpoints := cumul_typing wfΣ Γ Conv t t' A subjects).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) endpoints.1) as [s sorted].
  exists s. exact (chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t' A A' endpoints.2 assigned) sorted).
Qed.

Lemma reconstructed_subject_retype {Γ t t' A B}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' A)
    (assigned : typing Σ Γ t B) : cumulSpec0 typing Σ Γ Conv t t' B.
Proof.
  pose proof (old_assigned := (cumul_typing wfΣ Γ Conv t t' A subjects).1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old_assigned) as [s sorted].
  pose proof (types := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t A B old_assigned assigned) sorted).
  eapply cumul_Cumul; [exact subjects| |exact types].
  exact (cumul_typing wfΣ Γ Conv A B (tSort s) types).2.
Qed.
End AssignmentAgreement.

Section ApplicationAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

(** Product injectivity recovers every cache comparison needed by application
    congruence from the two typings of the reconstructed function. *)
Lemma reconstructed_application_conversion
    {Γ na na' sA sA' sB sB' A A' B B' f f' a a'}
    (heads : cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B))
    (arguments : cumulSpec0 typing Σ Γ Conv a a' A)
    (new_head : typing Σ Γ f' (tProd na' sA' sB' A' B')) :
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a') (subst0 [a] B).
Proof.
  pose proof (old_head := (cumul_typing wfΣ Γ Conv f f'
    (tProd na sA sB A B) heads).1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old_head) as [s old_product].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) new_head) as [s' new_product].
  destruct (reconstructed_type_conversion wfΣ heads new_head) as [r products].
  destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
    s s' r old_product new_product products)
    as [names [domains [wf_domains [codomains [wf_codomains [domain_types codomain_types]]]]]].
  eapply cumul_App; try eassumption.
  exact (annotated_prod_decl old_product).
Qed.
End ApplicationAgreement.

Section ContextAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A related domain extends context conversion. The right-hand typing
    decoration is obtained from conversion itself. *)
Lemma reconstruction_context_assumption {Γ Γ' na na' s s' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vass na s A) (Γ' ,, vass na' s' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vass; [exact names|exact sorts|].
  split; [exact domains|exact (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2].
Qed.

Lemma reconstruction_context_definition {Γ Γ' na na' s s' b b' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (values : cumulSpec0 typing Σ Γ Conv b b' A)
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vdef na s b A) (Γ' ,, vdef na' s' b' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vdef; [exact names|exact sorts| |].
  - split; [exact values|exact (cumul_typing wfΣ Γ Conv b b' A values).2].
  - split; [exact domains|exact (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2].
Qed.
End ContextAgreement.

Section BinderAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The two reconstructed domains determine convertible binder sorts and
    therefore the same relevance. *)
Lemma reconstructed_domain_sort {Γ A A' s s'}
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s))
    (sorted : typing Σ Γ A' (tSort s')) : compare_sort Σ Conv s s'.
Proof.
  exact (sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2 sorted).
Qed.

Lemma reconstructed_product_conversion
    {Γ na sA sA' sB sB' A A' B B'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort sA))
    (new_codom : typing Σ (Γ ,, vass na sA' A') B' (tSort sB'))
    (codomains : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB)) :
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na sA' sB' A' B') (tSort (Sort.sort_of_product sA sB)).
Proof.
  pose proof (sorts := reconstructed_domain_sort domains new_domain).
  pose proof (old_decl := recovered_assumption old_domain relevance).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_abs wfΓ old_decl).
  pose proof (contexts := reconstruction_context_assumption wfΣ
    (cumul_ctx_pb_refl wfΓ) (eq_binder_annot_refl na) sorts domains).
  pose proof (new_codom_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_codom).
  pose proof (codom_sorts := reconstructed_domain_sort codomains new_codom_old).
  eapply cumul_Prod; try eassumption; try reflexivity.
  - exact (typing_wf_sort wfΣ new_domain).
  - exact (typing_wf_sort wfΣ new_codom).
Qed.
End BinderAgreement.

Section DefinitionAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma reconstructed_let_conversion
    {Γ na sA sA' sB A A' B B' value value' body body'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort sA))
    (values : cumulSpec0 typing Σ Γ Conv value value' A)
    (old_codom : typing Σ (Γ ,, vdef na sA value A) B (tSort sB) )
    (bodies : cumulSpec0 typing Σ (Γ ,, vdef na sA value A) Conv body body' B)
    (new_body : typing Σ (Γ ,, vdef na sA' value' A') body' B') :
  cumulSpec0 typing Σ Γ Conv
    (tLetIn na sA value A body B) (tLetIn na sA' value' A' body' B') (subst0 [value] B).
Proof.
  pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm domains new_domain).
  pose proof (old_value := (cumul_typing wfΣ Γ Conv value value' A values).1).
  pose proof (old_decl := recovered_definition old_domain relevance old_value).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_def wfΓ old_decl).
  pose proof (contexts := reconstruction_context_definition wfΣ
    (cumul_ctx_pb_refl wfΓ) (eq_binder_annot_refl na) sorts values domains).
  pose proof (new_body_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_body).
  pose proof (codomains := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ _ body' B B'
      (cumul_typing wfΣ _ Conv body body' B bodies).2 new_body_old) old_codom).
  eapply cumul_LetIn; try eassumption; try reflexivity.
  exact (typing_wf_sort wfΣ new_domain).
Qed.
End DefinitionAgreement.

Section ExecutableCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Application nodes produced by the derivation have a head outside an
    application node and a nonempty argument list. *)
Definition application_shape (raw : Ast.term) : Type :=
  match raw with
  | Ast.tApp f args => (Ast.isApp f = false) * (0 < #|args|)
  | _ => unit
  end.
End ExecutableCompleteness.
