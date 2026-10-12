(* Distributed under the terms of the MIT license. *)
(** Occurrence preservation for arbitrary recovered bodies after substitution. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICClosed PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import PCUICFreshAbsence PCUICPositivityAnnotations
  PCUICSubstitutionSupport TemplateRecoveryVariables TemplateRecoveryOccurrence
  TemplateAnnotationSearch TemplateMetadataCompleteness TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Bodies.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (block : mutual_inductive_body)
  (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
  (settings : validation_settings (arities_env Σ kn block)).
Local Abbreviation Ψ := (arities_env Σ kn block).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_conversion_budget) settings.(validation_head_fuel) settings.(validation_guard)).

(** Recovered bodies need not have the source's computational structure.
    Variable preservation prevents an unused recursive alias from being
    introduced into an index or a negative domain during recovery. *)
Theorem recovered_body_substitution_absence fuel Γ hw body result σ τ k
    (found : search fuel Γ hw (trans body) = Some result)
    (values : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ)
    (source : no_ind_occ kn (subst σ k body)) :
  no_ind_occ kn (subst τ k result.π1).
Proof.
  pose proof (original_absent := no_ind_occ_subst_reflect kn body σ k source).
  assert (recovered_absent : no_ind_occ kn result.π1).
  { exact (inferred_arity_extension_absent Σ kn block prefix_wf fresh
      (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
      (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
      settings.(validation_normalizer) settings.(validation_conversion_budget)
      settings.(validation_head_fuel) settings.(validation_guard) fuel Γ hw (trans body)
      result found ltac:(now rw no_ind_occ_trans)). }
  pose proof (source_variables := substitution_absence_support kn σ body k source).
  assert (recovered_variables : on_free_vars (substitution_occurrence_mask kn σ k)
    (annotation_skeleton result.π1)).
  { apply inferred_subject_variables. now rw computational_variables_translation. }
  apply support_substitution_absence; [exact recovered_absent|].
  rw -(on_free_vars_ext _ _ (annotation_skeleton result.π1)
    (substitution_masks_equivalent kn σ τ values k)).
  exact recovered_variables.
Qed.

Theorem checked_body_substitution_absence fuel Γ hw body A s
    (expected : ∥ typing Ψ Γ A (tSort s) ∥) result σ τ k
    (found : check_template (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_guard) fuel hw (trans body) expected = Some result)
    (values : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ)
    (source : no_ind_occ kn (subst σ k body)) :
  no_ind_occ kn (subst τ k result.π1).
Proof.
  unfold check_template in found.
  destruct (search fuel Γ hw (trans body)) as [inferred|] eqn:inferred_found;
    [|discriminate found].
  pose proof (same := check_inferred_retains_subject settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    expected inferred result found).
  rw same. exact (recovered_body_substitution_absence fuel Γ hw body inferred σ τ k
    inferred_found values source).
Qed.

Theorem recovered_body_substitution_no_block_occ fuel Γ hw body result σ τ Γ'
    (found : search fuel Γ hw (trans body) = Some result)
    (values : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ)
    (source : no_ind_occ kn (subst0 σ body))
    (lengths : #|Γ| = (#|Γ'| + #|τ|)%nat)
    (closed_values : forallb (closedn #|Γ'|) τ) :
  no_block_occ kn Γ' (subst0 τ result.π1).
Proof.
  unfold no_block_occ. apply/andP; split.
  - apply closedn_subst0; [exact closed_values|].
    rw -lengths. pose proof (typed := map_squash fst result.π2.π2).
    destruct typed as [typed]. exact (subject_closed (wfΣ := settings.(validation_environment)) typed).
  - exact (recovered_body_substitution_absence fuel Γ hw body result σ τ 0 found values source).
Qed.

Theorem checked_body_substitution_no_block_occ fuel Γ hw body A s
    (expected : ∥ typing Ψ Γ A (tSort s) ∥) result σ τ Γ'
    (found : check_template (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_guard) fuel hw (trans body) expected = Some result)
    (values : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') σ τ)
    (source : no_ind_occ kn (subst0 σ body))
    (lengths : #|Γ| = (#|Γ'| + #|τ|)%nat)
    (closed_values : forallb (closedn #|Γ'|) τ) :
  no_block_occ kn Γ' (subst0 τ result.π1).
Proof.
  unfold no_block_occ. apply/andP; split.
  - apply closedn_subst0; [exact closed_values|].
    rw -lengths. pose proof (typed := map_squash fst result.π2).
    destruct typed as [typed]. exact (subject_closed (wfΣ := settings.(validation_environment)) typed).
  - exact (checked_body_substitution_absence fuel Γ hw body A s expected result σ τ 0
      found values source).
Qed.
End Bodies.
