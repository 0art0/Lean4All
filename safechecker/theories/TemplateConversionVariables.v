(* Distributed under the terms of the MIT license. *)
(** Agreement for local assumptions compared at a universe. Local definitions
    are excluded here: different defined variables can reduce to equal terms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete
  TemplateConversion TemplateConversionCorrectness TemplateConversionTranslation TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma template_whnf_trans_assumption declarations universes fuel Γ i d :
  nth_error Γ i = Some d -> d.(decl_body) = None ->
  template_whnf declarations universes (S fuel) (trans_local Γ) (Ast.tRel i) = Some (Ast.tRel i).
Proof.
  intros found assumption.
  change (match nth_error (trans_local Γ) i with
    | Some d => match d.(TemplateBasicAst.decl_body) with
      | Some b => template_whnf declarations universes fuel (trans_local Γ) (Ast.lift (S i) 0 b)
      | None => Some (Ast.tRel i) end
    | None => None end = Some (Ast.tRel i)).
  rw /trans_local nth_error_map found /= /trans_decl /= assumption. reflexivity.
Qed.

Lemma template_infer_trans_rel declarations universes fuel Γ i d :
  nth_error Γ i = Some d ->
  template_infer declarations universes (S fuel) (trans_local Γ) (Ast.tRel i) =
    Some (trans (lift (S i) 0 d.(decl_type))).
Proof.
  intro found.
  change (option_map (fun d => Ast.lift (S i) 0 d.(TemplateBasicAst.decl_type))
    (nth_error (trans_local Γ) i) = Some (trans (lift (S i) 0 d.(decl_type)))).
  rw /trans_local nth_error_map found /= /trans_decl /= trans_lift. reflexivity.
Qed.

Lemma template_syntax_equal_rels fuel i j :
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tRel i) (Ast.tRel j) = Nat.eqb i j.
Proof.
  assert (same_test : eqb i j = Nat.eqb i j).
  { destruct (ReflectEq.eqb_spec i j) as [same|different].
    - subst j. symmetry. apply Nat.eqb_refl.
    - symmetry. now apply Nat.eqb_neq. }
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal eqb_template_term template_surface_step];
    rw same_test; destruct (Nat.eqb i j); reflexivity.
Qed.

Local Opaque TemplateSyntacticComparison.template_syntax_equal.

Lemma template_compare_neutral_rels declarations universes fuel Γ i j :
  template_compare_neutral declarations universes (S fuel) Γ (Ast.tRel i) (Ast.tRel j) = Some (Nat.eqb i j).
Proof.
  change ((if TemplateSyntacticComparison.template_syntax_equal (S fuel) (Ast.tRel i) (Ast.tRel j)
    then Some true else Some (Nat.eqb i j)) = Some (Nat.eqb i j)).
  rw template_syntax_equal_rels. now destruct (Nat.eqb i j).
Qed.

Local Opaque template_compare_neutral.
Lemma template_compare_assumptions declarations universes fuel Γ i j di dj assigned :
  nth_error Γ i = Some di -> di.(decl_body) = None ->
  nth_error Γ j = Some dj -> dj.(decl_body) = None ->
  isconv_template_direct declarations universes (S (S fuel)) (trans_local Γ)
    (Ast.tSort assigned) (Sort.super assigned) (Ast.tRel i) (Ast.tRel j) = Some (Nat.eqb i j).
Proof.
  intros left_lookup left_assumption right_lookup right_assumption.
  destruct (Nat.eqb i j) eqn:same.
  - apply Nat.eqb_eq in same. subst j. apply template_compare_reflexive.
  - unfold isconv_template_direct, template_compare, template_compare_with.
    rw template_syntax_equal_rels same.
    assert (relevant : Sort.is_sprop (Sort.super assigned) = false)
      by (destruct assigned; reflexivity).
    rw relevant.
    rw template_compare_worker_step /template_compare_step.
    rw (template_whnf_trans_assumption _ _ _ _ _ _ left_lookup left_assumption).
    rw (template_whnf_trans_assumption _ _ _ _ _ _ right_lookup right_assumption).
    change (template_compare_neutral declarations universes (S fuel) (trans_local Γ)
      (Ast.tRel i) (Ast.tRel j) = Some false).
    rw template_compare_neutral_rels same. reflexivity.
Qed.

Section Certified.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem certified_assumption_answer {Γ i j di dj assigned s}
  (left_lookup : nth_error Γ i = Some di) (left_assumption : di.(decl_body) = None)
  (right_lookup : nth_error Γ j = Some dj) (right_assumption : dj.(decl_body) = None)
  (ht : ∥ typing Σ Γ (tRel i) (tSort assigned) ∥)
  (hu : ∥ typing Σ Γ (tRel j) (tSort assigned) ∥)
  (hAs : ∥ typing Σ Γ (tSort assigned) (tSort s) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = Nat.eqb i j.
Proof.
  destruct (Nat.eqb i j) eqn:same.
  - apply Nat.eqb_eq in same. subst j. apply isconv_term_view_reflexive.
  - destruct (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)
      as [converted|error rejected]; [|reflexivity].
    exfalso. destruct converted as [converted], hComparison as [injective].
    assert (left_neutral : TypingCertificates.whne Σ Γ (tRel i)).
    { constructor. now rw left_lookup /= left_assumption. }
    assert (right_neutral : TypingCertificates.whne Σ Γ (tRel j)).
    { constructor. now rw right_lookup /= right_assumption. }
    pose proof (agreement := declarative_neutral_injectivity
      injective.(comparison_neutral_injectivity) Γ (tRel i) (tRel j) (tSort assigned)
      (dpt_sort Σ Γ assigned) left_neutral right_neutral converted).
    pose proof (equal := declarative_neutral_rel_left agreement).
    injection equal as indices. subst j. now rw Nat.eqb_refl in same.
Qed.

Theorem template_assumptions_agree declarations universes fuel {Γ i j di dj assigned}
  (left_lookup : nth_error Γ i = Some di) (left_assumption : di.(decl_body) = None)
  (right_lookup : nth_error Γ j = Some dj) (right_assumption : dj.(decl_body) = None)
  (ht : ∥ typing Σ Γ (tRel i) (tSort assigned) ∥)
  (hu : ∥ typing Σ Γ (tRel j) (tSort assigned) ∥)
  (hAs : ∥ typing Σ Γ (tSort assigned) (tSort (Sort.super assigned)) ∥) :
  isconv_template_direct declarations universes (S (S fuel)) (trans_local Γ)
    (trans (tSort assigned)) (Sort.super assigned) (trans (tRel i)) (trans (tRel j)) =
  Some (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs)).
Proof.
  rw (certified_assumption_answer left_lookup left_assumption right_lookup right_assumption ht hu hAs).
  exact (template_compare_assumptions _ _ _ _ _ _ _ _ _
    left_lookup left_assumption right_lookup right_assumption).
Qed.

End Certified.
