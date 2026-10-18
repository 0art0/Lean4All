(* Distributed under the terms of the MIT license. *)
(** Soundness of the syntactic shortcut under dependent binders. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionSpine
  TemplateConversionComparison TemplateConversionCorrectness TemplateSyntaxEquality
  PCUICConversionCongruence.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The exact-syntax shortcut also supplies smaller-budget comparisons of
    the domain and body. Binder names are ignored; relevance must agree. *)
Lemma template_syntactic_binder_components fuel is_lambda na na' A A' b b'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
    (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b') = true) :
  eq_binder_annot na na' /\
  TemplateSyntacticComparison.template_syntax_equal fuel A A' = true /\
  TemplateSyntacticComparison.template_syntax_equal fuel b b' = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
    (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b') =
    if eqb_template_term
      (if is_lambda then Ast.tLambda na A b else Ast.tProd na A b)
      (if is_lambda then Ast.tLambda na' A' b' else Ast.tProd na' A' b')
    then true else eqb na.(binder_relevance) na'.(binder_relevance) &&
      TemplateSyntacticComparison.template_syntax_equal fuel A A' &&
      TemplateSyntacticComparison.template_syntax_equal fuel b b').
  { destruct is_lambda; reflexivity. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    destruct is_lambda; injection identical as <- <- <-;
      split; [reflexivity|split; apply template_syntax_equal_refl
             |reflexivity|split; apply template_syntax_equal_refl].
  - repeat rw andb_true_iff in accepted. destruct accepted as [[annots domains] bodies].
    apply ReflectEq.eqb_eq in annots. exact (conj annots (conj domains bodies)).
Qed.

Section BinderCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Domain acceptance transports the right codomain into the left context
    before the heterogeneous recursive comparison is used. *)
Theorem template_product_heterogeneous_conversion {Γ na na' sa sa' sb sb' A A' B B'}
  (annots : eq_binder_annot na na')
  (domains : template_heterogeneous_conversion Σ Γ A A')
  (codomains : template_heterogeneous_conversion Σ (Γ ,, vass na sa A) B B') :
  template_heterogeneous_conversion Σ Γ
    (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  intros T U left right.
  pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  destruct (domains _ _ domain_left domain_right) as [converted_domains].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_domains).2 domain_right).
  destruct (carry_binder (sq wfΣ) annots sorts (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2)) as [right_codom].
  destruct (codomains _ _ inv_left.2 right_codom) as [converted_codomains].
  apply (proj2 (template_products_conversion_iff wfΣ hInj hNorm left right)).
  exact (conj annots (conj (sq converted_domains) (sq converted_codomains))).
Qed.

(** The lambda's erased codomain cache is recovered from the two typings of
    the right body, after comparing that body at the left codomain. *)
Theorem template_lambda_heterogeneous_conversion {Γ na na' sa sa' sb sb' A A' B B' b b'}
  (annots : eq_binder_annot na na')
  (domains : template_heterogeneous_conversion Σ Γ A A')
  (bodies : template_heterogeneous_conversion Σ (Γ ,, vass na sa A) b b') :
  template_heterogeneous_conversion Σ Γ
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  intros T U left right.
  pose proof (inv_left := inversion_tLambda (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tLambda (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  destruct (domains _ _ domain_left domain_right) as [converted_domains].
  pose proof (sortsA := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_domains).2 domain_right).
  destruct (carry_binder (sq wfΣ) annots sortsA (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2.1)) as [right_codom].
  destruct (carry_binder (sq wfΣ) annots sortsA (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2.2)) as [right_body].
  destruct (bodies _ _ inv_left.2.2 right_body) as [converted_bodies].
  pose proof (converted_codomains := ComputationalSoundness.typing_types_comparison wfΣ
    (cumul_typing wfΣ _ Conv _ _ _ converted_bodies).2 right_body inv_left.2.1).
  pose proof (sortsB := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_codomains).2 right_codom).
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b') (tProd na sa sb A B)).
  { eapply cumul_Lambda; try eassumption.
    - exact (typing_wf_sort wfΣ domain_right).
    - exact (typing_wf_sort wfΣ inv_right.2.1).
    - exact inv_left.1. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_syntactic_product_sound fuel Γ na na' sa sa' sb sb' A A' B B'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tProd na sa sb A B)) (trans (tProd na' sa' sb' A' B')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  destruct (template_syntactic_binder_components fuel false na na'
    (trans A) (trans A') (trans B) (trans B') accepted) as [annots [domains bodies]].
  apply template_product_heterogeneous_conversion; [exact annots| |].
  - exact (smaller Γ A A' domains).
  - exact (smaller (Γ ,, vass na sa A) B B' bodies).
Qed.

Theorem template_syntactic_lambda_sound fuel Γ na na' sa sa' sb sb' A A' B B' b b'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tLambda na sa sb A B b)) (trans (tLambda na' sa' sb' A' B' b')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  destruct (template_syntactic_binder_components fuel true na na'
    (trans A) (trans A') (trans b) (trans b') accepted) as [annots [domains bodies]].
  apply template_lambda_heterogeneous_conversion; [exact annots| |].
  - exact (smaller Γ A A' domains).
  - exact (smaller (Γ ,, vass na sa A) b b' bodies).
Qed.
End BinderCongruence.
