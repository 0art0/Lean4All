(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Set Default Goal Selector "!".
Local Open Scope string_scope.

Definition ctor_test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition ctor_test_ind : inductive :=
  {| inductive_mind := (MPfile [], "ConstructorComparison"); inductive_ind := 0 |}.
Definition ctor_test_type := tInd ctor_test_ind [] [].
Definition ctor_test_type_alias :=
  tLetIn ctor_test_name (Sort.super Sort.type1) ctor_test_type (tSort Sort.type1)
    (tRel 0) (tSort Sort.type1).
Definition ctor_test_node args := tConstruct ctor_test_ind 0 [] args.
Definition ctor_test_base : inductive :=
  {| inductive_mind := (MPfile [], "ConstructorField"); inductive_ind := 0 |}.
Definition ctor_test_base_type := tInd ctor_test_base [] [].
Definition ctor_test_env_at finite fields signature s kelim : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := [(ctor_test_ind.(inductive_mind), InductiveDecl
       {| ind_finite := finite; ind_npars := 0; ind_params := [];
          ind_bodies := [{| ind_name := "ConstructorComparison";
            ind_indices := []; ind_sort := s;
            ind_type := tSort s; ind_type_sort := Sort.super s;
            ind_kelim := kelim; ind_relevance := Relevant; ind_projs := [];
            ind_ctors := [{| cstr_name := "construct"; cstr_args := fields;
              cstr_indices := []; cstr_type := signature;
              cstr_arity := context_assumptions fields |}] |}];
          ind_universes := Monomorphic_ctx; ind_variance := None |});
       (ctor_test_base.(inductive_mind), InductiveDecl
         {| ind_finite := Finite; ind_npars := 0; ind_params := [];
            ind_bodies := [{| ind_name := "ConstructorField";
              ind_indices := []; ind_sort := Sort.type0;
              ind_type := tSort Sort.type0; ind_type_sort := Sort.type1;
              ind_kelim := Some IntoAny; ind_relevance := Relevant;
              ind_projs := []; ind_ctors := [] |}];
            ind_universes := Monomorphic_ctx; ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.
Definition ctor_test_env finite fields signature :=
  ctor_test_env_at finite fields signature Sort.type1 (Some IntoAny).
Definition ctor_test_field := vass ctor_test_name Sort.type1 (tSort Sort.type0).
Definition ctor_test_signature :=
  tProd ctor_test_name Sort.type1 Sort.type1 (tSort Sort.type0) ctor_test_type.
Definition ctor_test_context := [ctor_test_field; ctor_test_field].

(** The abstract backend makes each reflexivity test check that the field
    refutation is returned without calling deep normalization. *)
Section SingleField.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} (finite : recursivity_kind).
Let Σ := ctor_test_env finite [ctor_test_field] ctor_test_signature.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : normalization_function (Σ := Σ))
  (ht : ∥ typing Σ ctor_test_context (ctor_test_node [tRel 0]) ctor_test_type ∥)
  (hu : ∥ typing Σ ctor_test_context (ctor_test_node [tRel 1]) ctor_test_type ∥)
  (hAs : ∥ typing Σ ctor_test_context ctor_test_type (tSort Sort.type1) ∥).

Example finite_or_coinductive_constructor_field_refutation :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_constructor_field_refutation :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_constructor_at_type_alias
    (ht_alias : ∥ typing Σ ctor_test_context (ctor_test_node [tRel 0]) ctor_test_type_alias ∥)
    (hu_alias : ∥ typing Σ ctor_test_context (ctor_test_node [tRel 1]) ctor_test_type_alias ∥)
    (hAlias : ∥ typing Σ ctor_test_context ctor_test_type_alias (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht_alias hu_alias hAlias) = false.
Proof. reflexivity. Qed.

Example constructor_error_retains_inputs :
  match isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs with
  | ConvError e _ => (e.(error_left), e.(error_right))
  | _ => (trans (tRel 0), trans (tRel 0))
  end = (trans (ctor_test_node [tRel 0]), trans (ctor_test_node [tRel 1])).
Proof. reflexivity. Qed.

Example structural_constructor_error_retains_inputs :
  match isconv_view_well_founded wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hAs with
  | ConvError e _ => (e.(error_left), e.(error_right))
  | _ => (trans (tRel 0), trans (tRel 0))
  end = (trans (ctor_test_node [tRel 0]), trans (ctor_test_node [tRel 1])).
Proof. reflexivity. Qed.

Example constructor_zeta_field_accepts
    (hz : ∥ typing Σ ctor_test_context
      (ctor_test_node [tLetIn ctor_test_name Sort.type1 (tRel 0)
        (tSort Sort.type0) (tRel 0) (tSort Sort.type0)]) ctor_test_type ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison hz ht hAs) = true.
Proof. reflexivity. Qed.
End SingleField.

Definition ctor_test_dependent_fields :=
  [vass ctor_test_name Sort.type0 (tRel 0); ctor_test_field].
Definition ctor_test_dependent_signature :=
  tProd ctor_test_name Sort.type1 Sort.type1 (tSort Sort.type0)
    (tProd ctor_test_name Sort.type0 Sort.type1 (tRel 0) ctor_test_type).
Definition ctor_test_dependent_context :=
  [vass ctor_test_name Sort.type0 ctor_test_base_type;
   vass ctor_test_name Sort.type0 ctor_test_base_type].

Section DependentFields.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Let Σ := ctor_test_env Finite ctor_test_dependent_fields ctor_test_dependent_signature.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : normalization_function (Σ := Σ))
  (ht : ∥ typing Σ ctor_test_dependent_context
    (ctor_test_node [ctor_test_base_type; tRel 0]) ctor_test_type ∥)
  (hu : ∥ typing Σ ctor_test_dependent_context
    (ctor_test_node [ctor_test_base_type; tRel 1]) ctor_test_type ∥)
  (hAs : ∥ typing Σ ctor_test_dependent_context ctor_test_type (tSort Sort.type1) ∥).

Example dependent_constructor_later_field_refutation :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_dependent_constructor_later_field_refutation :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.
End DependentFields.

Definition ctor_test_let_fields :=
  [ctor_test_field;
   vdef ctor_test_name (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)].
Definition ctor_test_let_signature :=
  tLetIn ctor_test_name (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
    ctor_test_signature (tSort Sort.type1).

Section LetFields.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Let Σ := ctor_test_env Finite ctor_test_let_fields ctor_test_let_signature.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : normalization_function (Σ := Σ))
  (ht : ∥ typing Σ ctor_test_context (ctor_test_node [tRel 0]) ctor_test_type ∥)
  (hu : ∥ typing Σ ctor_test_context (ctor_test_node [tRel 1]) ctor_test_type ∥)
  (hAs : ∥ typing Σ ctor_test_context ctor_test_type (tSort Sort.type1) ∥).

Example constructor_let_binding_does_not_consume_argument :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_constructor_let_binding_does_not_consume_argument :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.
End LetFields.

(** A relevant Prop family whose metadata permits elimination only into Prop. *)
Definition ctor_test_prop_field := vass ctor_test_name Sort.type0 (tSort sProp).
Definition ctor_test_prop_signature :=
  tProd ctor_test_name Sort.type0 sProp (tSort sProp) ctor_test_type.
Definition ctor_test_prop_context := [ctor_test_prop_field; ctor_test_prop_field].

Section RestrictedElimination.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Let Σ := ctor_test_env_at Finite [ctor_test_prop_field]
  ctor_test_prop_signature sProp (Some IntoProp).
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : normalization_function (Σ := Σ))
  (ht : ∥ typing Σ ctor_test_prop_context (ctor_test_node [tRel 0]) ctor_test_type ∥)
  (hu : ∥ typing Σ ctor_test_prop_context (ctor_test_node [tRel 1]) ctor_test_type ∥)
  (hAs : ∥ typing Σ ctor_test_prop_context ctor_test_type (tSort sProp) ∥).

Example prop_constructor_field_refutation :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_prop_constructor_field_refutation :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.
End RestrictedElimination.
