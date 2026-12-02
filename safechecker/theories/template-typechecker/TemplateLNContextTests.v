(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Arith Lia BinPos.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNContexts
  TemplateLNTyping TemplateLNReduction TemplateLNReadback TemplateLNReconstruction
  TemplateLNBinderStep.
Import ListNotations.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Import TemplateLNTyping.
Module R := TemplateLNReadback.
Module A := TemplateLNReconstruction.
Module B := TemplateLNBinderStep.

Definition ln_ctx_na : aname := mkBindAnn nAnon Relevant.
Definition ln_ctx_one := C.Decl 1%positive ln_ctx_na None (L.sort Sort.type0).
Definition ln_ctx_two := C.Decl 2%positive ln_ctx_na None (L.fvar 1%positive).
Definition ln_ctx_three := C.Decl 3%positive ln_ctx_na (Some (L.fvar 2%positive)) (L.fvar 1%positive).
Definition ln_ctx_delta := [ln_ctx_two; ln_ctx_one].

Example names_close_at_their_newest_first_positions :
  C.lookup 1%positive ln_ctx_delta = Some (1,ln_ctx_one) /\
  C.lookup 2%positive ln_ctx_delta = Some (0,ln_ctx_two) /\
  C.lookup 3%positive ln_ctx_delta = None.
Proof. repeat split; reflexivity. Qed.
Example dependent_types_close_in_the_older_tail :
  C.close_context ln_ctx_delta =
  [Ast.Env.vass ln_ctx_na (Ast.tRel 0); Ast.Env.vass ln_ctx_na (Ast.tSort Sort.type0)].
Proof. reflexivity. Qed.
Example definition_values_and_types_have_distinct_positions :
  hd_error (C.close_context (ln_ctx_three :: ln_ctx_delta)) =
  Some (Ast.Env.vdef ln_ctx_na (Ast.tRel 0) (Ast.tRel 1)).
Proof. reflexivity. Qed.
Example closing_a_stored_type_accounts_for_all_newer_binders :
  L.close (C.assignment (ln_ctx_three :: ln_ctx_delta)) (C.type ln_ctx_three) = Ast.tRel 2.
Proof. reflexivity. Qed.
Example ordinary_names_do_not_shadow : ~ C.ordered [ln_ctx_one;ln_ctx_one].
Proof.
  intro H; inversion H; subst.
  match goal with | unused : ~ In _ _ |- _ => apply unused; left; reflexivity end.
Qed.
Example a_self_referential_declaration_is_not_ordered :
  ~ C.ordered [C.Decl 1%positive ln_ctx_na None (L.fvar 1%positive)].
Proof.
  intro H; inversion H; subst. match goal with
  | valid : C.valid [] _ |- _ => destruct valid as [_ supported]; inversion supported
  end. contradiction.
Qed.
Example a_forward_reference_is_not_ordered : ~ C.ordered [ln_ctx_one;ln_ctx_two].
Proof.
  intro H. inversion H; subst.
  match goal with | tail : C.ordered [ln_ctx_two] |- _ => inversion tail; subst end.
  match goal with | valid : C.valid [] _ |- _ => destruct valid as [_ supported] end.
  inversion supported. contradiction.
Qed.
Example fresh_counter_never_reuses_an_existing_name : C.above 3%positive ln_ctx_delta.
Proof. repeat constructor. Qed.
Example fresh_counter_also_avoids_supported_terms :
  L.fresh 3%positive (L.fvar 1%positive).
Proof. apply (C.above_support 3%positive ln_ctx_delta); [exact fresh_counter_never_reuses_an_existing_name|].
  constructor; [vm_compute; tauto|constructor].
Qed.
Example closedness_is_checked_for_declaration_types :
  ~ C.ordered [C.Decl 1%positive ln_ctx_na None (L.bvar 0)].
Proof.
  intro H; inversion H; subst.
  match goal with | valid : C.valid [] _ |- _ => destruct valid as [bounded _] end.
  change (0 < 0)%nat in bounded. lia.
Qed.


Example readback_separates_bound_and_context_variables :
  R.read ln_ctx_delta (Ast.tLambda ln_ctx_na (Ast.tRel 1)
    (Ast.mkApps (Ast.tRel 2) [Ast.tRel 0; Ast.tRel 1])) =
  Some (L.lam ln_ctx_na (L.fvar 1%positive)
    (L.app (L.fvar 1%positive) [L.bvar 0; L.fvar 2%positive])).
Proof. reflexivity. Qed.

Example readback_declines_a_missing_local : R.read ln_ctx_delta (Ast.tRel 2) = None.
Proof. reflexivity. Qed.

Example readback_declines_an_empty_application :
  R.read ln_ctx_delta (Ast.tApp (Ast.tRel 0) []) = None.
Proof. reflexivity. Qed.

Example readback_declines_a_nested_application_head :
  R.read ln_ctx_delta (Ast.tApp (Ast.tApp (Ast.tRel 0) [Ast.tRel 1]) [Ast.tRel 0]) = None.
Proof. reflexivity. Qed.

Example readback_declines_evars : R.read ln_ctx_delta (Ast.tEvar 0 []) = None.
Proof. reflexivity. Qed.

Example readback_declines_ambiguous_names :
  R.read [ln_ctx_one; ln_ctx_one] (Ast.tRel 1) = None.
Proof. reflexivity. Qed.

Example proof_results_and_irrelevant_definitions_are_inert :
  let proof := C.Decl 3%positive (mkBindAnn nAnon Irrelevant)
    (Some (L.fvar 2%positive)) (L.fvar 1%positive) in
  B.step (proof :: ln_ctx_delta) Relevant (L.fvar 3%positive) = None /\
  B.step ln_ctx_delta Irrelevant
    (L.letin ln_ctx_na (L.fvar 2%positive) (L.fvar 1%positive) (L.bvar 0)) = None.
Proof. split; reflexivity. Qed.

Example binder_step_declines_a_loose_argument :
  B.step ln_ctx_delta Relevant
    (L.app (L.lam ln_ctx_na (L.fvar 1%positive) (L.bvar 0)) [L.bvar 0]) = None.
Proof. reflexivity. Qed.

Section ActualAnnotatedContexts.
Context {cf : checker_flags} {gc : GuardChecker} (Sigma : global_env_ext).
Hypothesis sort_ok : wf_sort Sigma Sort.type0.
Definition ln_ctx_gamma_one := [vass ln_ctx_na (Sort.super Sort.type0) (tSort Sort.type0)].
Definition ln_ctx_gamma_two := vass ln_ctx_na Sort.type0 (tRel 0) :: ln_ctx_gamma_one.
Definition ln_ctx_gamma_three := vdef ln_ctx_na Sort.type0 (tRel 0) (tRel 1) :: ln_ctx_gamma_two.

Example actual_first_declaration : realizes Sigma [ln_ctx_one] ln_ctx_gamma_one.
Proof.
  eapply realizes_assumption.
  - apply realizes_empty.
  - cbn; tauto.
  - split; [exact I|constructor].
  - reflexivity.
  - apply type_Sort; [constructor|exact sort_ok].
  - reflexivity.
Qed.
Example actual_dependent_declaration : realizes Sigma ln_ctx_delta ln_ctx_gamma_two.
Proof.
  eapply realizes_assumption.
  - exact actual_first_declaration.
  - vm_compute; intuition discriminate.
  - split; [exact I|]. constructor; [vm_compute; tauto|constructor].
  - reflexivity.
  - change (Sigma ⨾ ln_ctx_gamma_one ⊢ tRel 0 : lift0 1 (tSort Sort.type0)).
    eapply type_Rel with (decl := vass ln_ctx_na (Sort.super Sort.type0) (tSort Sort.type0)); [exact (wellformed_context _ _ _ actual_first_declaration)|reflexivity].
  - reflexivity.
Qed.
Example actual_dependent_definition :
  realizes Sigma (ln_ctx_three :: ln_ctx_delta) ln_ctx_gamma_three.
Proof.
  eapply realizes_definition.
  - exact actual_dependent_declaration.
  - vm_compute; intuition discriminate.
  - split; [exact I|]. constructor; [vm_compute; tauto|constructor].
  - split; [exact I|]. constructor; [vm_compute; tauto|constructor].
  - reflexivity.
  - reflexivity.
  - change (Sigma ⨾ ln_ctx_gamma_two ⊢ tRel 1 : lift0 2 (tSort Sort.type0)).
    eapply type_Rel with (decl := vass ln_ctx_na (Sort.super Sort.type0) (tSort Sort.type0)); [exact (wellformed_context _ _ _ actual_dependent_declaration)|reflexivity].
  - reflexivity.
  - change (Sigma ⨾ ln_ctx_gamma_two ⊢ tRel 0 : lift0 1 (tRel 0)).
    eapply type_Rel with (decl := vass ln_ctx_na Sort.type0 (tRel 0)); [exact (wellformed_context _ _ _ actual_dependent_declaration)|reflexivity].
Qed.

Example actual_free_variable_uses_the_reference_type :
  Sigma ⨾ ln_ctx_gamma_three ⊢ tRel 1 : tRel 2.
Proof.
  change (Sigma ⨾ ln_ctx_gamma_three ⊢ tRel 1 : lift0 2 (tRel 0)).
  eapply type_Rel with (decl := vass ln_ctx_na Sort.type0 (tRel 0)); [exact (wellformed_context _ _ _ actual_dependent_definition)|reflexivity].
Qed.

Section AnnotatedComputations.
Context {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Hypothesis wfSigma : wf Sigma.
Import TemplateLNReduction.

Local Lemma sample_sorting :
  Sigma ⨾ ln_ctx_gamma_one ⊢ tSort Sort.type0 : tSort (Sort.super Sort.type0).
Proof. apply type_Sort; [exact (wellformed_context _ _ _ actual_first_declaration)|exact sort_ok]. Qed.
Local Lemma sample_argument : Sigma ⨾ ln_ctx_gamma_one ⊢ tRel 0 : tSort Sort.type0.
Proof.
  change (Sigma ⨾ ln_ctx_gamma_one ⊢ tRel 0 : lift0 1 (tSort Sort.type0)).
  eapply type_Rel with (decl := vass ln_ctx_na (Sort.super Sort.type0) (tSort Sort.type0));
    [exact (wellformed_context _ _ _ actual_first_declaration)|reflexivity].
Qed.
Local Lemma sample_domain : lift_typing typing Sigma ln_ctx_gamma_one
  (j_vass_s ln_ctx_na (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
  split; [exact tt|]. exists (Sort.super Sort.type0). split; [exact sample_sorting|].
  exact (box (conj eq_refl eq_refl)).
Qed.
Local Lemma sample_let : lift_typing typing Sigma ln_ctx_gamma_one
  (Judge (Some (tRel 0)) (tSort Sort.type0) (Some (Sort.super Sort.type0)) (Some Relevant)).
Proof.
  split; [exact sample_argument|]. exists (Sort.super Sort.type0). split; [exact sample_sorting|].
  exact (box (conj eq_refl eq_refl)).
Qed.

Example typed_identity_beta_preserves_the_free_argument :
  annotated_step (Sigma := Sigma) [ln_ctx_one] ln_ctx_gamma_one
    (L.app (L.lam ln_ctx_na (L.sort Sort.type0) (L.bvar 0)) [L.fvar 1%positive])
    (L.fvar 1%positive)
    (tApp ln_ctx_na (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)
      (tLambda ln_ctx_na (Sort.super Sort.type0) (Sort.super Sort.type0)
        (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) (tRel 0)) (tSort Sort.type0).
Proof.
  eapply (annotated_beta wfSigma); try reflexivity; try exact I.
  - exact actual_first_declaration.
  - exact sample_domain.
  - apply type_Sort; [|exact sort_ok].
    apply wf_local_c_of_wf_local.
    apply (All_local_env_snoc (wellformed_context _ _ _ actual_first_declaration)). exact sample_domain.
  - change (Sigma ⨾ ln_ctx_gamma_one ,, vass ln_ctx_na (Sort.super Sort.type0) (tSort Sort.type0)
      ⊢ tRel 0 : lift0 1 (tSort Sort.type0)).
    eapply type_Rel with (decl := vass ln_ctx_na (Sort.super Sort.type0) (tSort Sort.type0)); [|reflexivity].
    apply wf_local_c_of_wf_local.
    apply (All_local_env_snoc (wellformed_context _ _ _ actual_first_declaration)). exact sample_domain.
  - exact sample_argument.
Qed.

Example typed_zeta_preserves_the_free_argument :
  annotated_step (Sigma := Sigma) [ln_ctx_one] ln_ctx_gamma_one
    (L.letin ln_ctx_na (L.fvar 1%positive) (L.sort Sort.type0) (L.bvar 0))
    (L.fvar 1%positive)
    (tLetIn ln_ctx_na (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0)
      (tRel 0) (tSort Sort.type0)) (tSort Sort.type0).
Proof.
  eapply (annotated_zeta wfSigma); try reflexivity; try exact I.
  - exact actual_first_declaration.
  - exact sample_let.
  - change (Sigma ⨾ ln_ctx_gamma_one ,, vdef ln_ctx_na (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0)
      ⊢ tRel 0 : lift0 1 (tSort Sort.type0)).
    eapply type_Rel with (decl := vdef ln_ctx_na (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0)); [|reflexivity].
    apply wf_local_c_of_wf_local.
    apply (All_local_env_snoc (wellformed_context _ _ _ actual_first_declaration)). exact sample_let.
  - apply type_Sort; [|exact sort_ok].
    apply wf_local_c_of_wf_local.
    apply (All_local_env_snoc (wellformed_context _ _ _ actual_first_declaration)). exact sample_let.
Qed.

Example typed_local_definition_uses_the_stored_free_value :
  annotated_step (Sigma := Sigma) (ln_ctx_three :: ln_ctx_delta) ln_ctx_gamma_three
    (L.fvar 3%positive) (L.fvar 2%positive) (tRel 0) (tRel 2).
Proof.
  eapply (annotated_local_delta wfSigma) with (d := ln_ctx_three)
    (decl := vdef ln_ctx_na Sort.type0 (tRel 0) (tRel 1)) (b := tRel 0).
  - exact actual_dependent_definition.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Local Definition ln_ctx_four := C.Decl 4%positive ln_ctx_na None (L.fvar 1%positive).
Local Definition ln_ctx_gamma_four :=
  vass ln_ctx_na Sort.type0 (tRel 2) :: ln_ctx_gamma_three.

Local Lemma actual_newer_assumption :
  realizes Sigma (ln_ctx_four :: ln_ctx_three :: ln_ctx_delta) ln_ctx_gamma_four.
Proof.
  eapply realizes_assumption.
  - exact actual_dependent_definition.
  - vm_compute. intuition discriminate.
  - split; [exact I|]. constructor; [vm_compute; tauto|constructor].
  - reflexivity.
  - change (Sigma ⨾ ln_ctx_gamma_three ⊢ tRel 2 : lift0 3 (tSort Sort.type0)).
    eapply type_Rel with (decl := vass ln_ctx_na (Sort.super Sort.type0) (tSort Sort.type0));
      [exact (wellformed_context _ _ _ actual_dependent_definition)|reflexivity].
  - reflexivity.
Qed.

Example annotated_lookup_reconstructs_the_shifted_dependent_type :
  trans (A.annotated_type _ _ _ _ _
    (A.variable_annotation Sigma _ _ 3%positive 1 ln_ctx_three actual_newer_assumption eq_refl)) =
  Ast.tRel 3.
Proof. rewrite A.annotated_type_closes. reflexivity. Qed.

Example executable_lookup_preserves_the_stored_value_of_an_older_definition :
  (B.step (ln_ctx_four :: ln_ctx_three :: ln_ctx_delta) Relevant (L.fvar 3%positive) =
    Some (L.fvar 2%positive)) *
  { decl : context_decl &
    (nth_error ln_ctx_gamma_four 1 = Some decl) *
    annotated_step (Sigma := Sigma) (ln_ctx_four :: ln_ctx_three :: ln_ctx_delta)
      ln_ctx_gamma_four (L.fvar 3%positive) (L.fvar 2%positive)
      (tRel 1) (lift0 2 decl.(decl_type)) }%type.
Proof.
  apply (B.step_definition wfSigma _ _ _ _ ln_ctx_three);
    [exact actual_newer_assumption|reflexivity|reflexivity|reflexivity].
Qed.

Example annotated_source_and_type_survive_readback :
  option_map (fun result => (projT1 result, projT1 (projT2 result)))
    (A.read_annotation Sigma [ln_ctx_one] ln_ctx_gamma_one
      (tRel 0) (tSort Sort.type0) sample_argument) =
    Some (L.fvar 1%positive, L.sort Sort.type0).
Proof. reflexivity. Qed.

End AnnotatedComputations.
End ActualAnnotatedContexts.
