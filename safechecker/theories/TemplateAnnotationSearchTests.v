(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateAnnotationSearch
  TemplateAnnotationRecovery.
Set Default Goal Selector "!".

Definition search_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition search_context := [vass search_name (Sort.super Sort.type0) (tSort Sort.type0)].
Definition search_value_context := vass search_name Sort.type0 (tRel 0) :: search_context.
Definition search_identity := Ast.tLambda search_name (Ast.tRel 0) (Ast.tRel 0).
Definition annotated_search_identity :=
  tLambda search_name Sort.type0 Sort.type0 (tRel 0) (tRel 1) (tRel 0).

Section ExecutableSearch.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (hw : ∥ wf_local Σ search_context ∥).
Local Abbreviation normalize :=
  (principal_head_exposure (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)).
Local Abbreviation search :=
  (infer_template_annotations wfΣ hInj hNorm hComparison guards).

(** Visible heads and reflexive checks evaluate through the concrete search
    interface without requesting a normalization bound or invoking guards. *)
Example search_variable :
  match search 1 search_context hw (Ast.tRel 0) with
  | Some result => inferred_annotations result = tRel 0
  | None => False end.
Proof. reflexivity. Qed.

Example search_identity_annotations :
  match search 2 search_context hw search_identity with
  | Some result => inferred_annotations result = annotated_search_identity
  | None => False end.
Proof. reflexivity. Qed.

Example validate_inferred_identity :
  match validate_annotations (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize guards
    3 search_context hw annotated_search_identity with
  | Some result => result.π1 = tProd search_name Sort.type0 Sort.type0 (tRel 0) (tRel 1)
  | None => False end.
Proof. reflexivity. Qed.

Example search_missing_variable : search 1 search_context hw (Ast.tRel 2) = None.
Proof. reflexivity. Qed.

Example search_no_fuel : search 0 search_context hw search_identity = None.
Proof. reflexivity. Qed.
Context (hw_value : ∥ wf_local Σ search_value_context ∥).
Definition value_identity := Ast.tLambda search_name (Ast.tRel 1) (Ast.tRel 0).
Definition annotated_value_identity :=
  tLambda search_name Sort.type0 Sort.type0 (tRel 1) (tRel 2) (tRel 0).

Example search_cast_removes_cast kind :
  match search 2 search_value_context hw_value (Ast.tCast (Ast.tRel 0) kind (Ast.tRel 1)) with
  | Some result => inferred_annotations result = tRel 0
  | None => False end.
Proof. reflexivity. Qed.

Example search_application_annotations :
  match search 3 search_value_context hw_value (Ast.mkApps value_identity [Ast.tRel 0]) with
  | Some result => inferred_annotations result =
      tApp search_name Sort.type0 Sort.type0 (tRel 1) (tRel 2) annotated_value_identity (tRel 0)
  | None => False end.
(* The product exposure reads the inferred type through several projections
   of the search result, and lazy conversion recomputes the search for each;
   the virtual machine shares it. *)
Proof. vm_compute. reflexivity. Qed.

Example search_let_annotations :
  match search 2 search_value_context hw_value
    (Ast.tLetIn search_name (Ast.tRel 0) (Ast.tRel 1) (Ast.tRel 0)) with
  | Some result => inferred_annotations result =
      tLetIn search_name Sort.type0 (tRel 0) (tRel 1) (tRel 0) (tRel 2)
  | None => False end.
Proof. reflexivity. Qed.

Example search_relevance_mismatch :
  search 2 search_context hw
    (Ast.tLambda {| binder_name := nAnon; binder_relevance := Irrelevant |} (Ast.tRel 0) (Ast.tRel 0)) = None.
Proof. reflexivity. Qed.
Example search_sprop_flag :
  match search 1 search_context hw (Ast.tSort sSProp) with
  | Some result => use_sprop = true /\ inferred_annotations result = tSort sSProp
  | None => use_sprop = false end.
Proof. destruct cf as [[]]; cbn; try reflexivity; split; reflexivity. Qed.

Example search_prop_flag :
  match search 1 search_context hw (Ast.tSort sProp) with
  | Some result => use_sprop = false /\ inferred_annotations result = tSort sProp
  | None => use_sprop = true end.
Proof. destruct cf as [[]]; cbn; try reflexivity; split; reflexivity. Qed.
(** The exposure recovery uses computes a type's weak-head form with no
    normalization function: these reduce a let and a beta redex standing for a
    type to the sort and the product they denote. *)
Definition exposure_let_type :=
  tLetIn search_name (Sort.super Sort.type0) (tSort Sort.type0) (tSort (Sort.super Sort.type0))
    (tRel 0) (tSort (Sort.super Sort.type0)).
Definition exposure_beta_type :=
  tApp search_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort (Sort.super Sort.type0))
    (tLambda search_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort (Sort.super Sort.type0))
      (tProd search_name Sort.type0 Sort.type0 (tRel 0) (tRel 1)))
    (tRel 0).

Example exposure_reduces_let
    (hA : ∥ ∑ s, typing Σ search_context exposure_let_type (tSort s) ∥) :
  projT1 (normalize search_context exposure_let_type hA) = tSort Sort.type0.
Proof. reflexivity. Qed.

Example exposure_reduces_beta_to_product
    (hA : ∥ ∑ s, typing Σ search_context exposure_beta_type (tSort s) ∥) :
  projT1 (normalize search_context exposure_beta_type hA) =
    tProd search_name Sort.type0 Sort.type0 (tRel 0) (tRel 1).
Proof. reflexivity. Qed.

End ExecutableSearch.

Example empty_constraints_decide_computationally :
  match computational_constraints_dec UnivConstraintSet.empty UnivConstraintSet.empty with
  | left _ => True
  | right _ => False end.
Proof. vm_compute. exact I. Qed.
