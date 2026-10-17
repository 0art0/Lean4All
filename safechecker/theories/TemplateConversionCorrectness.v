(* Distributed under the terms of the MIT license. *)
(** Proven cases of agreement for the executable Template comparator.
    The reduction and congruence simulation is a separate proof obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete
  TemplateConversion TemplateSyntaxEquality TemplateConversionTranslation.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma template_syntax_equal_refl fuel t :
  TemplateSyntacticComparison.template_syntax_equal fuel t t = true.
Proof.
  pose proof (@ReflectEq.eqb_refl _ template_term_reflect t) as same.
  change (eqb_template_term t t = true) in same.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal]; now rw same.
Qed.

Lemma template_compare_reflexive Σ universes fuel Γ A s t :
  isconv_template_direct Σ universes fuel Γ A s t t = Some true.
Proof.
  unfold isconv_template_direct, template_compare, template_compare_with.
  now rw template_syntax_equal_refl.
Qed.

Lemma template_compare_irrelevant Σ universes fuel Γ A t u :
  isconv_template_direct Σ universes fuel Γ A Sort.sSProp t u = Some true.
Proof.
  unfold isconv_template_direct, template_compare, template_compare_with.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel t u); reflexivity.
Qed.

Lemma template_syntax_equal_surface_step fuel t u :
  template_surface_step t = Some u ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) t u = true.
Proof.
  intro step. cbn [TemplateSyntacticComparison.template_syntax_equal].
  destruct (eqb_template_term t u); [reflexivity|].
  rw step. apply template_syntax_equal_refl.
Qed.

Lemma template_compare_surface_step Σ universes fuel Γ A s t u :
  template_surface_step t = Some u ->
  isconv_template_direct Σ universes (S fuel) Γ A s t u = Some true.
Proof.
  intro step. unfold isconv_template_direct, template_compare, template_compare_with.
  now rw (template_syntax_equal_surface_step fuel t u step).
Qed.

Lemma template_syntax_equal_sorts fuel sl sr :
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tSort sl) (Ast.tSort sr) = eqb sl sr.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal eqb_template_term template_surface_step];
    destruct (eqb sl sr); reflexivity.
Qed.

Lemma template_compare_sorts declarations constraints fuel Γ assigned sl sr :
  isconv_template_direct declarations (template_constraint_universes constraints)
    (S (S fuel)) Γ (Ast.tSort assigned) (Sort.super assigned) (Ast.tSort sl) (Ast.tSort sr) =
  Some (normal_sort_eqb constraints sl sr).
Proof.
  unfold isconv_template_direct, template_compare, template_compare_with.
  rw template_syntax_equal_sorts.
  destruct (eqb sl sr) eqn:same.
  - apply eqb_eq in same. subst sr. now rw normal_sort_eqb_refl.
  - destruct assigned; reflexivity.
Qed.

Section Certified.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem template_reflexivity_agrees declarations universes fuel {Γ t A s}
  (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  isconv_template_direct declarations universes fuel (trans_local Γ)
    (trans A) s (trans t) (trans t) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof. rw template_compare_reflexive isconv_term_view_reflexive. reflexivity. Qed.

Theorem template_proof_irrelevance_agrees declarations universes fuel {Γ t u A}
  (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
  (hAs : ∥ typing Σ Γ A (tSort Sort.sSProp) ∥) :
  isconv_template_direct declarations universes fuel (trans_local Γ)
    (trans A) Sort.sSProp (trans t) (trans u) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof. rw template_compare_irrelevant isconv_term_view_proof. reflexivity. Qed.

(** Source typing suffices even when the application and lambda carry
    different annotations. The kernel's product injectivity justifies beta
    contraction at the caller's assigned type. *)
Theorem template_beta_agrees declarations universes fuel
  {Γ na sA sB A B na' sA' sB' A' B' body a T s}
  (ht : ∥ typing Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) a) T ∥)
  (hu : ∥ typing Σ Γ (subst0 [a] body) T ∥)
  (hAs : ∥ typing Σ Γ T (tSort s) ∥) :
  isconv_template_direct declarations universes (S fuel) (trans_local Γ)
    (trans T) s (trans (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) a))
    (trans (subst0 [a] body)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof.
  rw (template_compare_surface_step _ _ _ _ _ _ _ _
    (trans_surface_beta na sA sB A B na' sA' sB' A' B' body a)).
  assert (accepted : conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = true).
  { apply isconv_term_view_iff. destruct wfΣ as [w], hInj as [injective], ht as [typed].
    apply sq. exact (ComputationalSoundness.beta_step_comparison_injective w injective typed). }
  now rw accepted.
Qed.

Theorem template_zeta_agrees declarations universes fuel {Γ na sA A B body a T s}
  (ht : ∥ typing Σ Γ (tLetIn na sA a A body B) T ∥)
  (hu : ∥ typing Σ Γ (subst0 [a] body) T ∥)
  (hAs : ∥ typing Σ Γ T (tSort s) ∥) :
  isconv_template_direct declarations universes (S fuel) (trans_local Γ)
    (trans T) s (trans (tLetIn na sA a A body B)) (trans (subst0 [a] body)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof.
  rw (template_compare_surface_step _ _ _ _ _ _ _ _ (trans_surface_zeta na sA a A body B)).
  assert (accepted : conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = true).
  { apply isconv_term_view_iff. destruct wfΣ as [w], ht as [typed].
    apply sq. exact (ComputationalSoundness.let_step_comparison_sound w typed). }
  now rw accepted.
Qed.

Theorem certified_sort_answer {Γ sl sr A s}
  (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
  (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) =
  normal_sort_eqb Σ sl sr.
Proof.
  destruct (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)
    as [converted|error rejected]; cbn.
  - symmetry. exact (sort_conversion_universe_agreement wfΣ hInj ht hu converted).
  - destruct (normal_sort_eqb Σ sl sr) eqn:equal; [|reflexivity].
    exfalso. exact (rejected (sort_conversion wfΣ hInj ht hu equal)).
Qed.

(** Agreement includes rejection, with the same constraint-aware universe
    decision as the certified checker. Two units of budget suffice. *)
Theorem template_sorts_agree declarations fuel {Γ sl sr assigned}
  (ht : ∥ typing Σ Γ (tSort sl) (tSort assigned) ∥)
  (hu : ∥ typing Σ Γ (tSort sr) (tSort assigned) ∥)
  (hAs : ∥ typing Σ Γ (tSort assigned) (tSort (Sort.super assigned)) ∥) :
  isconv_template_direct declarations (template_constraint_universes Σ)
    (S (S fuel)) (trans_local Γ) (trans (tSort assigned)) (Sort.super assigned)
    (trans (tSort sl)) (trans (tSort sr)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof. rw certified_sort_answer. apply template_compare_sorts. Qed.

End Certified.
