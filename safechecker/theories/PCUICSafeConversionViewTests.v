(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView.
Set Default Goal Selector "!".

Definition view_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition view_identity := tLambda view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0).
Definition view_beta := tApp view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) view_identity (tRel 0).
Definition view_zeta := tLetIn view_name Sort.type1
  (tRel 0) (tSort Sort.type0) (tRel 0) (tSort Sort.type0).

Section ComputationalViews.
Context {cf : checker_flags} {Σ : global_env_ext}.
Definition head_target Γ t := option_map (fun r => r.π1) (shallow_head_step (Σ := Σ) Γ t).

Example beta_head_target Γ : head_target Γ view_beta = Some (tRel 0).
Proof. reflexivity. Qed.

Example zeta_head_target Γ : head_target Γ view_zeta = Some (tRel 0).
Proof. reflexivity. Qed.

Example lambda_body_is_not_normalized Γ :
  head_target Γ (tLambda view_name Sort.type1 Sort.type1
    (tSort Sort.type0) (tSort Sort.type0) view_beta) = None.
Proof. reflexivity. Qed.

Example stuck_application_argument_is_not_normalized :
  head_target [] (tApp view_name Sort.type1 Sort.type1
    (tSort Sort.type0) (tSort Sort.type0) (tRel 0) view_beta) = None.
Proof. reflexivity. Qed.

Example step_inside_application_head Γ :
  head_target Γ (tApp view_name Sort.type1 Sort.type1
    (tSort Sort.type0) (tSort Sort.type0)
    (tLetIn view_name Sort.type1 view_identity (tSort Sort.type0)
      (tRel 0) (tSort Sort.type0)) (tRel 0)) = Some view_beta.
Proof. reflexivity. Qed.

Example step_inside_projection_scrutinee Γ p :
  head_target Γ (tProj p [] [] Sort.type0 view_zeta) =
    Some (tProj p [] [] Sort.type0 (tRel 0)).
Proof. reflexivity. Qed.

Example local_definition_head_target :
  head_target [vdef view_name Sort.type1 (tSort Sort.type0) (tSort Sort.type1)]
    (tRel 0) = Some (tSort Sort.type0).
Proof. reflexivity. Qed.
End ComputationalViews.

Section FastBranches.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
(** An arbitrary backend stays unevaluated in these tests. *)
Context (normalize : normalization_function (Σ := Σ)).
Context {Γ : context} {A : term}.

Example identical_redex_skips_normalization {s}
    (ht hu : ∥ typing Σ Γ view_beta A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison 0 normalize ht hu hAs) = true.
Proof. apply isconv_term_view_reflexive. Qed.

Example sprop_proofs_skip_normalization {t u}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 0 normalize ht hu hAs) = true.
Proof. apply isconv_view_at_proof. Qed.

Example beta_left_skips_normalization
    (ht : ∥ typing Σ Γ view_beta A ∥) (hu : ∥ typing Σ Γ (tRel 0) A ∥)
    (hAs : ∥ typing Σ Γ A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example beta_right_skips_normalization
    (ht : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) (tRel 0) A ∥)
    (hu : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) view_beta A ∥)
    (hAs : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example zeta_left_skips_normalization
    (ht : ∥ typing Σ Γ view_zeta A ∥) (hu : ∥ typing Σ Γ (tRel 0) A ∥)
    (hAs : ∥ typing Σ Γ A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End FastBranches.

Section SortComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥).
Example sort_comparison_uses_universe_constraints {Γ sl sr}
    (ht : ∥ typing Σ Γ (tSort sl) (tSort (Sort.super sr)) ∥)
    (hu : ∥ typing Σ Γ (tSort sr) (tSort (Sort.super sr)) ∥)
    (equal : normal_sort_eqb Σ sl sr = true) :
  option_map (fun _ => true) (check_sort_conversion wfΣ hInj ht hu) = Some true.
Proof.
  revert equal. unfold check_sort_conversion.
  destruct (eq_dec (tSort (Sort.super sr)) (tSort (Sort.super sr))) as [same|different].
  - generalize (sort_conversion wfΣ hInj ht hu same).
    generalize (normal_sort_eqb Σ sl sr).
    intros b certify equal. destruct b; [reflexivity|discriminate].
  - intro equal. exfalso. apply different. reflexivity.
Qed.
End SortComparison.

Section RelevanceViews.
Context {cf : checker_flags} {Σ : global_env_ext} {A : term}.
Example prop_proofs_do_not_use_irrelevance
    (hAs : ∥ typing Σ [] A (tSort sProp) ∥) :
  conversion_viewc hAs (tRel 0) (tRel 1) = ViewDeep.
Proof. reflexivity. Qed.

Example sprop_view_uses_irrelevance
    (hAs : ∥ typing Σ [] A (tSort sSProp) ∥) :
  (match conversion_viewc hAs (tRel 0) (tRel 1) with
   | ViewProof _ => true
   | _ => false end) = true.
Proof. reflexivity. Qed.
End RelevanceViews.
