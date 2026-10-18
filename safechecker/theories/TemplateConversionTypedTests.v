(* Distributed under the terms of the MIT license. *)
(** Comparisons with constructed source typing derivations. Unlike the
    synthetic family fixtures, these tests assume no typing of the inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalComparison.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete
  TemplateConversion TemplateConversionCorrectness TemplateConversionVariables
  TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionReduction TemplateConversionHeadReduction TemplateConversionComparison TemplateMetadataCompleteness
  TemplateConversionSyntactic TemplateFixpointCompleteness TemplateBidirectional TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition typed_test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition typed_test_decl := vass typed_test_name (Sort.super Sort.type0) (tSort Sort.type0).
Definition typed_test_context := [typed_test_decl;typed_test_decl].

Section Typings.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma typed_test_domain Γ (wfΓ : wf_local Σ Γ) :
  lift_typing typing Σ Γ (j_vass_s typed_test_name (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
  - now split.
Qed.

Lemma typed_test_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_decl :: Γ).
Proof. intro wfΓ. exact (localenv_cons_abs wfΓ (typed_test_domain Γ wfΓ)). Qed.

Lemma typed_test_context_wf : wf_local Σ typed_test_context.
Proof. apply typed_test_extend. apply typed_test_extend. constructor. Qed.

Definition typed_test_left : typing Σ typed_test_context (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 0 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_right : typing Σ typed_test_context (tRel 1) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 1 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_sorted : typing Σ typed_test_context (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ typed_test_context Sort.type0 typed_test_context_wf (wf_sort_type0 Σ).

Definition typed_test_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0) (tRel 0))
    (tRel 0).

Definition typed_test_beta_codomain :
  typing Σ (typed_test_decl :: typed_test_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_context_wf) (wf_sort_type0 Σ).
Definition typed_test_beta_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ _ 0 typed_test_decl (typed_test_extend _ typed_test_context_wf) eq_refl.

Definition typed_test_beta_conversion :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_beta (tRel 0) (tSort Sort.type0) :=
  cumul_beta typing Σ typed_test_context Conv typed_test_name (tSort Sort.type0) (tRel 0) (tRel 0)
    (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain typed_test_beta_body typed_test_left.

Context (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Definition typed_test_beta_typed : typing Σ typed_test_context typed_test_beta (tSort Sort.type0) :=
  (cumul_typing wfΣ _ _ _ _ _ typed_test_beta_conversion).1.

Example established_type_variables_agree_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans (tRel 0)) (trans (tRel 1)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted))).
Proof.
  apply (template_assumptions_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0 (di := typed_test_decl) (dj := typed_test_decl)); reflexivity.
Qed.

Example established_type_variables_are_rejected :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_beta_agrees_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_beta) (trans (tRel 0)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_beta_typed) (sq typed_test_left) (sq typed_test_sorted))).
Proof.
  exact (template_beta_agrees (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0
    (sq typed_test_beta_typed) (sq typed_test_left) (sq typed_test_sorted)).
Qed.

Example established_beta_is_accepted :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_beta) (trans (tRel 0)) = Some true.
Proof. reflexivity. Qed.

(** A genuine cache change: the source lambda records a let-expression as
    its codomain; the bare reader infers the let's reduct from the body. *)
Definition typed_test_cached_codomain :=
  tLetIn typed_test_name (Sort.super (Sort.super Sort.type0))
    (tSort Sort.type0) (tSort (Sort.super Sort.type0)) (tRel 0) (tSort (Sort.super Sort.type0)).

Lemma typed_test_cached_codomain_conversion Γ (wfΓ : wf_local Σ Γ) :
  cumulSpec0 typing Σ Γ Conv typed_test_cached_codomain (tSort Sort.type0)
    (tSort (Sort.super Sort.type0)).
Proof.
  assert (definition : lift_typing typing Σ Γ
    (Judge (Some (tSort Sort.type0)) (tSort (Sort.super Sort.type0))
      (Some (Sort.super (Sort.super Sort.type0))) (Some Relevant))).
  { split.
    - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
    - exists (Sort.super (Sort.super Sort.type0)). split.
      + exact (type_Sort Σ Γ _ wfΓ (wf_sort_super (wf_sort_type0 Σ))).
      + now split. }
  pose proof (extended := localenv_cons_def (na := typed_test_name) wfΓ definition).
  apply cumul_zeta with (sB := Sort.super (Sort.super Sort.type0)); [exact definition| |].
  - exact (type_Rel Σ _ 0 _ extended eq_refl).
  - exact (type_Sort Σ _ _ extended (wf_sort_super (wf_sort_type0 Σ))).
Qed.

Definition typed_test_cached_lambda :=
  tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) typed_test_cached_codomain (tRel 0).

Lemma typed_test_cached_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) typed_test_cached_codomain.
Proof.
  pose proof (conversion := typed_test_cached_codomain_conversion _
    (typed_test_extend _ typed_test_context_wf)).
  eapply type_Cumul.
  - exact typed_test_beta_body.
  - exact (cumul_typing wfΣ _ Conv _ _ _ conversion).1.
  - now apply cumul_Sym.
Qed.

Example established_lambda_reader_changes_the_cache :
  (template_infer [] (template_constraint_universes Σ) 2 (trans_local typed_test_context)
    (trans typed_test_cached_lambda) =
    Some (trans (tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)))) *
  typing Σ typed_test_context typed_test_cached_lambda
    (tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)).
Proof.
  exact (template_lambda_reader_sound_step wfΣ hInj hNorm [] (template_constraint_universes Σ) 1
    (na := typed_test_name)
    typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body typed_test_beta_codomain typed_test_beta_body eq_refl).
Qed.

(** The application records the reduct as its codomain, while its lambda
    records the let-expression. Both typings below are constructed. *)
Definition typed_test_mixed_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) typed_test_cached_lambda (tRel 0).

Definition typed_test_mixed_beta_typed :
  typing Σ typed_test_context typed_test_mixed_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context typed_test_cached_lambda typed_test_name
    (tSort Sort.type0) (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0) (tRel 0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    established_lambda_reader_changes_the_cache.2 typed_test_left.

Example established_beta_with_distinct_annotations_agrees :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_mixed_beta) (trans (tRel 0)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_mixed_beta_typed) (sq typed_test_left) (sq typed_test_sorted))).
Proof.
  exact (template_beta_agrees (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0
    (sq typed_test_mixed_beta_typed) (sq typed_test_left) (sq typed_test_sorted)).
Qed.

Example established_cached_lambda_reader_eventually :
  eventually (template_reader_success Σ [] (template_constraint_universes Σ)
    typed_test_context typed_test_cached_lambda).
Proof.
  apply (template_lambda_reader_eventually wfΣ hInj hNorm [] (template_constraint_universes Σ)
    (na := typed_test_name) typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body).
  exact (template_rel_reader_eventually wfΣ [] (template_constraint_universes Σ) typed_test_cached_body).
Qed.

Example established_application_reader_changes_the_cache :
  (template_infer [] (template_constraint_universes Σ) 3 (trans_local typed_test_context)
    (trans typed_test_mixed_beta) = Some (trans (tSort Sort.type0))) *
  typing Σ typed_test_context typed_test_mixed_beta (tSort Sort.type0).
Proof.
  exact (template_application_reader_sound_step wfΣ hInj [] (template_constraint_universes Σ) 2
    (C := tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0))
    established_lambda_reader_changes_the_cache.2 typed_test_left
    established_lambda_reader_changes_the_cache.2 eq_refl eq_refl).
Qed.

Example established_cached_lambda_has_fixed_reader_type :
  template_reader_complete Σ [] (template_constraint_universes Σ)
    typed_test_context typed_test_cached_lambda.
Proof.
  apply (template_lambda_reader_complete wfΣ hInj hNorm [] (template_constraint_universes Σ)
    (na := typed_test_name) typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body).
  exact (template_rel_reader_complete wfΣ [] (template_constraint_universes Σ) typed_test_cached_body).
Qed.

(** Two successive head contractions exercise the general surface trace
    theorem on a source whose typing is constructed from the kernel rules. *)
Definition typed_test_two_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) typed_test_beta.

Definition typed_test_two_beta_typed :
  typing Σ typed_test_context typed_test_two_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context _ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) typed_test_beta
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    (annotated_app_head typed_test_beta_typed) typed_test_beta_typed.

Definition typed_test_two_beta_steps :
  template_surface_steps (trans typed_test_two_beta) (trans (tRel 0)) :=
  template_surface_cons (trans typed_test_two_beta) (trans typed_test_beta) (trans (tRel 0)) eq_refl
    (template_surface_cons (trans typed_test_beta) (trans (tRel 0)) (trans (tRel 0))
      eq_refl (template_surface_refl (trans (tRel 0)))).

Example established_two_beta_steps_preserve_typing_and_conversion :
  {u : term & (trans u = trans (tRel 0)) *
    cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta u (tSort Sort.type0)}.
Proof.
  exact (template_surface_steps_sound wfΣ hInj _ _ typed_test_two_beta_steps
    _ _ _ typed_test_two_beta_typed eq_refl).
Qed.

Example established_two_beta_steps_are_accepted :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_two_beta) (trans (tRel 0)) = Some true.
Proof. reflexivity. Qed.

Definition typed_test_alias_decl :=
  vass typed_test_name (Sort.super Sort.type0) typed_test_cached_codomain.
Definition typed_test_alias_context := typed_test_alias_decl :: typed_test_context.

Lemma typed_test_alias_context_wf : wf_local Σ typed_test_alias_context.
Proof.
  constructor; [exact typed_test_context_wf|].
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ typed_test_context_wf)).1.
  - now split.
Qed.

Definition typed_test_alias_variable :
  typing Σ typed_test_alias_context (tRel 0) typed_test_cached_codomain :=
  type_Rel Σ typed_test_alias_context 0 typed_test_alias_decl typed_test_alias_context_wf eq_refl.

Definition typed_test_alias_head_steps :
  template_head_contractions Σ typed_test_alias_context typed_test_cached_codomain (tSort Sort.type0).
Proof. econstructor; [apply template_head_zeta|constructor]. Defined.

(** The reader actually returns a let-expression as the variable's type.
    Its sort is obtained by reducing that type, with a bound for every
    larger budget and no assumed sort-reader completeness. *)
Example established_alias_sort_reader_complete declarations
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) :
  template_sort_complete Σ declarations (template_constraint_universes Σ)
    typed_test_alias_context (tRel 0).
Proof.
  apply (template_sort_reader_from_head_contractions wfΣ hInj translated
    (template_constraint_universes Σ) typed_test_alias_variable typed_test_alias_head_steps).
  exists 1. intros [|fuel] enough; [lia|]. reflexivity.
Qed.

Definition typed_test_two_beta_head_steps :
  template_head_contractions Σ typed_test_context typed_test_two_beta (tRel 0).
Proof.
  econstructor; [apply template_head_beta|].
  econstructor; [apply template_head_beta|constructor].
Defined.

Example established_two_beta_head_steps_preserve_type :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta (tRel 0) (tSort Sort.type0).
Proof.
  exact (template_head_contractions_sound wfΣ hInj typed_test_two_beta_head_steps
    _ typed_test_two_beta_typed).
Qed.

Definition typed_test_product_domain (index : nat) :=
  vass typed_test_name Sort.type0 (tRel index).
Definition typed_test_product (index : nat) :=
  tProd typed_test_name Sort.type0 (Sort.super Sort.type0) (tRel index) (tSort Sort.type0).
Definition typed_test_product_sort := Sort.sort_of_product Sort.type0 (Sort.super Sort.type0).

Lemma typed_test_product_typed index (domain : typing Σ typed_test_context (tRel index) (tSort Sort.type0)) :
  typing Σ typed_test_context (typed_test_product index) (tSort typed_test_product_sort).
Proof.
  assert (declaration : lift_typing typing Σ typed_test_context
    (j_vass_s typed_test_name (tRel index) Sort.type0)).
  { split; [exact tt|]. exists Sort.type0. exact (domain, conj eq_refl eq_refl). }
  exact (type_Prod Σ typed_test_context typed_test_name (tRel index) (tSort Sort.type0)
    Sort.type0 (Sort.super Sort.type0) declaration
    (type_Sort Σ _ Sort.type0 (localenv_cons_abs typed_test_context_wf declaration) (wf_sort_type0 Σ))).
Qed.

Lemma established_variables_not_convertible :
  ∥ cumulSpec0 typing Σ typed_test_context Conv (tRel 0) (tRel 1) (tSort Sort.type0) ∥ -> False.
Proof.
  intro converted.
  pose proof ((isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).2 converted) as accepted.
  change (false = true) in accepted. discriminate.
Qed.

(** This uses the actual recursive evaluator and the proved product step.
    The domain rejection makes codomain typing transport unnecessary. *)
Example established_product_step_rejects_distinct_domains :
  template_verdict Σ typed_test_context (tSort typed_test_product_sort)
    (typed_test_product 0) (typed_test_product 1) false.
Proof.
  pose proof (left := typed_test_product_typed 0 typed_test_left).
  pose proof (right := typed_test_product_typed 1 typed_test_right).
  refine (template_compare_step_products_correct wfΣ hInj hNorm []
    (template_constraint_universes Σ)
    (template_whnf [] (template_constraint_universes Σ) 2)
    (template_sort [] (template_constraint_universes Σ) 2)
    (template_infer [] (template_constraint_universes Σ) 2)
    (template_compare_with 2 (template_compare_worker [] (template_constraint_universes Σ) 2))
    (template_compare_neutral [] (template_constraint_universes Σ) 2)
    (assigned := typed_test_product_sort) left right _ _ _ _ _
    (Sort.super typed_test_product_sort) _).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros read_sa read answer computed.
    change (Some Sort.type0 = Some read_sa) in read. injection read as <-.
    change (Some false = Some answer) in computed.
    injection computed as <-. split; [discriminate|].
    intro converted. exfalso. exact (established_variables_not_convertible converted).
  - intros annots impossible. exact (False_rect _ (established_variables_not_convertible impossible)).
  - reflexivity.
Qed.

Example established_product_worker_rejects_distinct_domains :
  template_compare_worker [] (template_constraint_universes Σ) 3 (trans_local typed_test_context)
    (trans (tSort typed_test_product_sort)) (Sort.super typed_test_product_sort)
    (trans (typed_test_product 0)) (trans (typed_test_product 1)) = Some false.
Proof. reflexivity. Qed.

Definition typed_test_arrow :=
  tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0).
Definition typed_test_arrow_sort := Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0).
Definition typed_test_function_decl := vass typed_test_name typed_test_arrow_sort typed_test_arrow.
Definition typed_test_function_context := [typed_test_function_decl; typed_test_function_decl].

Lemma typed_test_arrow_sorted Γ (wfΓ : wf_local Σ Γ) :
  typing Σ Γ typed_test_arrow (tSort typed_test_arrow_sort).
Proof.
  exact (type_Prod Σ Γ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) (typed_test_domain Γ wfΓ)
    (type_Sort Σ _ Sort.type0 (typed_test_extend Γ wfΓ) (wf_sort_type0 Σ))).
Qed.

Lemma typed_test_function_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_function_decl :: Γ).
Proof.
  intro wfΓ. constructor; [exact wfΓ|].
  split; [exact tt|]. exists typed_test_arrow_sort.
  split; [exact (typed_test_arrow_sorted Γ wfΓ)|]. now split.
Qed.

Lemma typed_test_function_context_wf : wf_local Σ typed_test_function_context.
Proof. apply typed_test_function_extend. apply typed_test_function_extend. constructor. Qed.

Definition typed_test_function_left : typing Σ typed_test_function_context (tRel 0) typed_test_arrow :=
  type_Rel Σ _ 0 typed_test_function_decl typed_test_function_context_wf eq_refl.
Definition typed_test_function_right : typing Σ typed_test_function_context (tRel 1) typed_test_arrow :=
  type_Rel Σ _ 1 typed_test_function_decl typed_test_function_context_wf eq_refl.
Definition typed_test_function_sorted := typed_test_arrow_sorted _ typed_test_function_context_wf.
Definition typed_test_eta_body index :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) (tRel (S index)) (tRel 0).

Definition typed_test_eta_body_left :
  typing Σ (typed_test_decl :: typed_test_function_context) (typed_test_eta_body 0) (tSort Sort.type0) :=
  ComputationalComparison.comp_eta_expansion_typing wfΣ typed_test_function_sorted typed_test_function_left.
Definition typed_test_eta_body_right :
  typing Σ (typed_test_decl :: typed_test_function_context) (typed_test_eta_body 1) (tSort Sort.type0) :=
  ComputationalComparison.comp_eta_expansion_typing wfΣ typed_test_function_sorted typed_test_function_right.
Definition typed_test_eta_codomain :
  typing Σ (typed_test_decl :: typed_test_function_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_function_context_wf) (wf_sort_type0 Σ).

Lemma established_eta_bodies_not_convertible :
  ∥ cumulSpec0 typing Σ (typed_test_decl :: typed_test_function_context) Conv
      (typed_test_eta_body 0) (typed_test_eta_body 1) (tSort Sort.type0) ∥ -> False.
Proof.
  intro converted.
  pose proof ((isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_eta_body_left) (sq typed_test_eta_body_right) (sq typed_test_eta_codomain)).2 converted) as accepted.
  change (false = true) in accepted. discriminate.
Qed.

Example established_eta_step_rejects_distinct_functions :
  template_verdict Σ typed_test_function_context typed_test_arrow (tRel 0) (tRel 1) false.
Proof.
  refine (template_compare_step_eta_correct wfΣ [] (template_constraint_universes Σ)
    (template_whnf [] (template_constraint_universes Σ) 3)
    (template_sort [] (template_constraint_universes Σ) 3)
    (template_infer [] (template_constraint_universes Σ) 3)
    (template_compare_with 3 (template_compare_worker [] (template_constraint_universes Σ) 3))
    (template_compare_neutral [] (template_constraint_universes Σ) 3)
    typed_test_function_left (sq typed_test_function_sorted)
    (sq typed_test_function_left) (sq typed_test_function_right) _ _ typed_test_arrow_sort _).
  - reflexivity.
  - intros read_sb read answer computed.
    change (Some (Sort.super Sort.type0) = Some read_sb) in read. injection read as <-.
    change (Some false = Some answer) in computed.
    injection computed as <-. split; [discriminate|].
    intro converted. exfalso. exact (established_eta_bodies_not_convertible converted).
  - reflexivity.
Qed.

Example established_eta_checker_rejects_distinct_functions :
  isconv_template_direct [] (template_constraint_universes Σ) 4 (trans_local typed_test_function_context)
    (trans typed_test_arrow) typed_test_arrow_sort (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_eta_checker_agrees_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 4 (trans_local typed_test_function_context)
    (trans typed_test_arrow) typed_test_arrow_sort (trans (tRel 0)) (trans (tRel 1)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_function_left) (sq typed_test_function_right) (sq typed_test_function_sorted))).
Proof.
  pose proof ((proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_function_left) (sq typed_test_function_right) (sq typed_test_function_sorted)))
    established_eta_step_rejects_distinct_functions) as correct.
  rw -correct. reflexivity.
Qed.

Example established_product_checker_agrees_with_certified :
  let left := typed_test_product_typed 0 typed_test_left in
  let right := typed_test_product_typed 1 typed_test_right in
  let sorted := type_Sort Σ typed_test_context typed_test_product_sort typed_test_context_wf
    (typing_wf_sort wfΣ left) in
  isconv_template_direct [] (template_constraint_universes Σ) 3 (trans_local typed_test_context)
    (trans (tSort typed_test_product_sort)) (Sort.super typed_test_product_sort)
    (trans (typed_test_product 0)) (trans (typed_test_product 1)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq left) (sq right) (sq sorted))).
Proof.
  intros left right sorted.
  pose proof ((proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq left) (sq right) (sq sorted))) established_product_step_rejects_distinct_domains) as correct.
  rw -correct. reflexivity.
Qed.

(** A product whose domain reduces by beta exercises structural shortcut
    recursion: the roots neither have equal erasures nor reduce themselves. *)
Definition typed_test_shortcut_sort := Sort.sort_of_product Sort.type0 (Sort.super Sort.type0).
Definition typed_test_shortcut_product domain :=
  tProd typed_test_name Sort.type0 (Sort.super Sort.type0) domain (tSort Sort.type0).

Lemma typed_test_shortcut_product_typed domain
  (typed_domain : typing Σ typed_test_context domain (tSort Sort.type0)) :
  typing Σ typed_test_context (typed_test_shortcut_product domain) (tSort typed_test_shortcut_sort).
Proof.
  assert (declaration : lift_typing typing Σ typed_test_context
    (j_vass_s typed_test_name domain Sort.type0)).
  { split; [exact tt|]. exists Sort.type0. split; [exact typed_domain|now split]. }
  apply type_Prod; [exact declaration|].
  apply type_Sort; [exact (localenv_cons_abs typed_test_context_wf declaration)|exact (wf_sort_type0 Σ)].
Qed.

Example established_structural_shortcut_computes :
  eqb_template_term (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) = false /\
  TemplateSyntacticComparison.template_syntax_equal 2
    (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) = true.
Proof. split; reflexivity. Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ)).

Example established_structural_shortcut_sound :
  ∥ cumulSpec0 typing Σ typed_test_context Conv
    (typed_test_shortcut_product typed_test_beta) (typed_test_shortcut_product (tRel 0))
    (tSort typed_test_shortcut_sort) ∥.
Proof.
  exact (template_syntactic_sound wfΣ hInj hNorm hComparison guards compatible
    2 typed_test_context (typed_test_shortcut_product typed_test_beta)
    (typed_test_shortcut_product (tRel 0)) eq_refl _ _
    (typed_test_shortcut_product_typed _ typed_test_beta_typed)
    (typed_test_shortcut_product_typed _ typed_test_left)).
Qed.

Example established_structural_shortcut_agrees_with_certified budget (enough : 2 <= budget) :
  let left := typed_test_shortcut_product_typed _ typed_test_beta_typed in
  let right := typed_test_shortcut_product_typed _ typed_test_left in
  let sorted := type_Sort Σ typed_test_context typed_test_shortcut_sort typed_test_context_wf
    (typing_wf_sort wfΣ left) in
  isconv_template_direct [] (template_constraint_universes Σ) budget (trans_local typed_test_context)
    (trans (tSort typed_test_shortcut_sort)) (Sort.super typed_test_shortcut_sort)
    (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq left) (sq right) (sq sorted))).
Proof.
  intros left right sorted.
  destruct (template_syntactic_certified_agreement wfΣ hInj hNorm hComparison guards compatible
    [] (template_constraint_universes Σ) budget (sq left) (sq right) (sq sorted)
    (template_syntax_equal_monotone 2 budget
      (trans (typed_test_shortcut_product typed_test_beta))
      (trans (typed_test_shortcut_product (tRel 0))) enough eq_refl))
    as [direct certified].
  now rw direct certified.
Qed.

End Typings.
