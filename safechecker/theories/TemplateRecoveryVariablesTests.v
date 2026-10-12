(* Distributed under the terms of the MIT license. *)
(** Variable support for erased caches and substitution of recursive aliases. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICOnFreeVars.
From MetaRocq.SafeChecker Require Import PCUICPositivityAnnotations PCUICSubstitutionSupport
  TemplateBidirectional TemplateRecoveryVariables.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Set Default Goal Selector "!".

Definition support_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition support_kn : kername := (MPfile ["RecoverySupport"], "I").
Definition support_self := tInd (mkInd support_kn 0) Instance.empty [].
Definition support_mask := substitution_occurrence_mask support_kn [support_self] 0.
Definition support_cached_term :=
  tApp support_name Sort.type0 Sort.type0 (tRel 0) (tRel 0) (tRel 1) (tSort Sort.type0).

Example recursive_alias_is_excluded_from_support : support_mask 0 = false.
Proof. reflexivity. Qed.

Example external_variable_remains_available : support_mask 1 = true.
Proof. reflexivity. Qed.

Example cached_references_do_not_use_the_alias :
  on_free_vars support_mask (annotation_skeleton support_cached_term) = true.
Proof. reflexivity. Qed.

Example substituting_the_alias_in_erased_caches_preserves_absence :
  no_ind_occ support_kn (subst0 [support_self] support_cached_term) = true.
Proof.
  exact (support_substitution_absence support_kn [support_self] support_cached_term 0 eq_refl eq_refl).
Qed.

Example using_the_alias_in_a_visible_index_is_detected :
  no_ind_occ support_kn (subst0 [support_self] (tRel 0)) = false.
Proof. reflexivity. Qed.

Definition support_telescope := [vass support_name Sort.type0 (tSort Sort.type0)].
Definition support_eta := it_mkLambda_or_LetIn support_telescope (tSort Sort.type0) Sort.type0
  (tInd (mkInd support_kn 0) Instance.empty (to_extended_list support_telescope)).

Example eta_expansion_introduces_no_external_variable :
  template_free_vars (fun _ => false) (trans support_eta) = true.
Proof.
  apply closed_computational_variables.
  apply computational_inductive_eta_closed. reflexivity.
Qed.

Example eta_readback_respects_any_variable_mask P :
  template_free_vars P (trans support_eta).
Proof.
  eapply (readback_preserves_variables (Ast.tInd (mkInd support_kn 0) Instance.empty)
    (trans support_eta)).
  - apply adapt_ind_eta. reflexivity.
  - reflexivity.
Qed.
