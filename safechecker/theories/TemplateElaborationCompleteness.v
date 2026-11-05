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
  PCUICNormalComplete PCUICNormalSound PCUICChainCollapse PCUICNormalForms PCUICQuotReductRetyping.
From MetaRocq.PCUIC Require Import PCUICTelescopeWf PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  PCUICSafeConversionComplete.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AssignmentAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma reconstructed_subject_retype {Γ t t' A B}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' A)
    (assigned : typing Σ Γ t B) : cumulSpec0 typing Σ Γ Conv t t' B.
Proof.
  exact (conversion_retype wfΣ subjects assigned).
Qed.
End AssignmentAgreement.

Section ApplicationAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** A reconstruction typed at an inductive type agrees with the reference
    one: chains between inductive types collapse to conversions. *)
Lemma reconstructed_inductive_conversion {Γ t t' i u l i' u' l'}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' (tInd i u l))
    (assigned : typing Σ Γ t' (tInd i' u' l')) :
  {s & cumulSpec0 typing Σ Γ Conv (tInd i u l) (tInd i' u' l') (tSort s)}.
Proof.
  pose proof (endpoints := cumul_typing wfΣ Γ Conv t t' _ subjects).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) endpoints.1) as [s sorted].
  exists s. exact (chain_ind_collapse wfΣ hNorm hInj sorted
    (typing_unique wfΣ Γ t' _ _ endpoints.2 assigned)).
Qed.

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
  pose proof (hf' := (cumul_typing wfΣ _ _ _ _ _ heads).2).
  pose proof (hc := typing_unique wfΣ Γ f' _ _ hf' new_head).
  destruct (cumul_typing wfΣ _ _ _ _ _ heads) as [hf hf'L].
  destruct (cumul_typing wfΣ _ _ _ _ _ arguments) as [ha ha'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hp].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) new_head) as [r' hp'].
  pose proof (annotated_prod_decl hp) as hj.
  pose proof (annotated_prod_decl hp') as hj'.
  pose proof (inversion_Prod_codom hp) as hB.
  pose proof (inversion_Prod_codom hp') as hB'.
  destruct (chain_product_collapse wfΣ hNorm hInj hp hc) as [[r0 hA] _].
  pose proof (chain_product_codomains wfΣ hNorm hInj hp hc) as chB.
  pose proof (unlift_TypUniv hj) as hAs.
  pose proof (unlift_TypUniv hj') as hA's.
  pose proof (conv_sorts_agree wfΣ hNorm hInj hAs hA's hA) as eS.
  assert (hna' : eq_binder_annot na na').
  { pose proof (vass_relevance hj) as e1.
    pose proof (vass_relevance hj') as e2.
    pose proof (normal_sort_eqb_relevance _ _ _ eS) as e3.
    unfold eq_binder_annot in *. congruence. }
  pose proof (typing_wf_local ha) as wfΓ.
  pose proof (normal_ctx_bridge_vass wfΣ (normal_ctx_bridge_refl wfΓ)
    (typing_wf_local hB) (typing_wf_local hB') hna'
    (conversion_retype wfΣ hA hAs) eS) as bridge.
  pose proof (cumul_App typing Σ Γ Conv na na f f' a a' A A B B sA sA sB sB
    eq_refl (compare_sort_refl Σ Conv sA)
    (typing_wf_sort wfΣ hAs)
    (compare_sort_refl Σ Conv sB) (typing_wf_sort wfΣ hB)
    hj (cumul_Refl typing Σ Γ Conv A (tSort sA) hAs)
    (cumul_Refl typing Σ _ Conv B (tSort sB) hB) heads arguments) as c1.
  pose proof (normal_app_codomain_transport wfΣ Γ Γ na na' sA sA' sB sB' A A' B B' f' a'
    (normal_ctx_bridge_refl wfΓ) bridge hj hB hj' hB' hf'L new_head ha' (chain_sym chB)) as c2.
  pose proof (conversion_retype wfΣ c2 (cumul_typing wfΣ _ _ _ _ _ c1).2) as c2'.
  exact (cumul_Trans typing Σ Γ Conv _ _ _ _ (typing_closed_context ha) c1 c2').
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
  pose proof (wf_new := typing_wf_local new_body).
  pose proof (new_decl := (All_local_env_tip wf_new).2). cbn in new_decl.
  pose proof (back := conv_ctx_sym (wfΣ := wfΣ) wf_old wf_new contexts).
  pose proof (body_new := context_conversion_typing (wfΣ := wfΣ) back wf_new
    (cumul_typing wfΣ _ Conv body body' B bodies).2).
  pose proof (codom_new := context_conversion_typing (wfΣ := wfΣ) back wf_new old_codom).
  pose proof (c1 := cumul_LetIn typing Σ Γ Conv na na value value' A A' B B sA sA' sB body body'
    (eq_binder_annot_refl na) sorts (typing_wf_sort wfΣ new_domain) old_decl values domains
    (cumul_Refl typing Σ _ Conv B (tSort sB) old_codom) bodies).
  pose proof (c2 := cumul_zeta typing Σ Γ Conv na A' body' value' B sA' sB
    new_decl body_new codom_new).
  pose proof (c2' := conversion_retype wfΣ c2 (cumul_typing wfΣ _ _ _ _ _ c1).2).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) new_body) as [sB' hB'].
  pose proof (c3 := cumul_zeta typing Σ Γ Conv na A' body' value' B' sA' sB'
    new_decl new_body hB').
  pose proof (c3' := cumul_Sym typing Σ Γ Conv _ _ _ c3).
  pose proof (c3'' := conversion_retype wfΣ c3' (cumul_typing wfΣ _ _ _ _ _ c2').2).
  pose proof (closed := typing_closed_context old_value).
  exact (cumul_Trans typing Σ Γ Conv _ _ _ _ closed c1
    (cumul_Trans typing Σ Γ Conv _ _ _ _ closed c2' c3'')).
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
