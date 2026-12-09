(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedCaptureMinimality.
Require MetaRocq.PCUIC.PCUICPositivityReduction MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Require MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.SetModel.SupportedSpec.
Require MetaRocq.SetModel.Nested.NestedCaptureIndependence MetaRocq.SetModel.Nested.NestedCaptureReduction.
Require MetaRocq.SetModel.Nested.NestedCaptureReduction MetaRocq.Common.config MetaRocq.Common.BasicAst.
Require MetaRocq.Common.Universes MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICWfUniverses.
Require MetaRocq.PCUIC.PCUICSubslet MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualSyntaxTests.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualChecking.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Require MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.SupportedDec.
Require MetaRocq.SetModel.ConsistencySpec MetaRocq.SetModel.Nested.NestedPositivityExpansion.
Require MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedCopyCaptures.
Require MetaRocq.SetModel.Nested.NestedOriginalConstructorRecords.
Require MetaRocq.SetModel.Nested.NestedConstructorRecords MetaRocq.SetModel.Nested.NestedGenericCompilation.
Require MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion.
Require MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.
Require MetaRocq.SetModel.Nested.NestedCompiledArity.
(** Scope and dependency regressions, not typing claims for the raw fixtures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning.
Definition cp_name := mkBindAnn nAnon Relevant.
Definition cp_type := vass cp_name (Sort.super Sort.type0) (tSort Sort.type0).
Definition cp_context := [vass cp_name Sort.type0 (tRel 0); cp_type; cp_type].

Example cp_retains_transitive_dependencies :
 capture_prune cp_context [tRel 0] (fun _ => false) = Some [true;true;false].
Proof. reflexivity. Qed.
Example cp_removes_unused_dependent_binder :
 capture_prune cp_context [tRel 1] (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example cp_renumbers_capture : capture_term [false;true;false] (tRel 1) = tRel 0.
Proof. reflexivity. Qed.
Example cp_preserves_protected_parameter :
 capture_prune cp_context [tRel 1] (fun i => Nat.eqb i 2) = Some [false;true;true].
Proof. reflexivity. Qed.
Example cp_checks_definition_body :
 capture_prune [vdef cp_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0); cp_type]
 [tRel 0] (fun _ => false) = Some [true;true].
Proof. reflexivity. Qed.
Example cp_checks_annotation_dependencies :
 capture_prune cp_context
 [tLambda cp_name (Sort.super Sort.type0) Sort.type0 (tSort Sort.type0) (tRel 2) (tRel 0)]
 (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example cp_rejects_dangling_reference :
 capture_prune cp_context [tRel 3] (fun _ => false) = None.
Proof. reflexivity. Qed.
Definition cp_recursive_type := tInd (mkInd (MPfile [], "recursive_owner") 0) [] [].
Example cp_does_not_discard_required_recursive_capture :
 capture_prune [vass cp_name Sort.type0 cp_recursive_type] [tRel 0] (fun _ => false) = Some [true].
Proof. reflexivity. Qed.

(* ---- run 212: merged from NestedCaptureMinimalityTests.v ---- *)
Module NestedCaptureMinimalityTests.
(** Required captures and complete nonrecursive-mask obstructions.
    Raw syntax fixtures assert scope/dependency facts, not source typing. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCaptureMinimality MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive.
Set Default Goal Selector "!".
Definition ncm_owner := (MPfile [], "recursive_owner").
Definition ncm_recursive := vass cp_name Sort.type0 cp_recursive_type.
Definition ncm_decision_accepts {A B : Type} (result : A + B) :=
 match result with inl _ => true | inr _ => false end.

Example ncm_transitive_capture_necessary other :
 capture_check cp_context [tRel 0] (fun _ => false) other -> capture_selected other 1.
Proof.
 intro valid. exact (capture_prune_least _ _ _ _ _ cp_retains_transitive_dependencies valid 1 eq_refl).
Qed.
Example ncm_unused_recursive_removed :
 ncm_decision_accepts (capture_prune_nonrecursive_decision ncm_owner
  [ncm_recursive;cp_type] [tRel 1] (fun _ => false) [false;true] eq_refl) = true.
Proof. reflexivity. Qed.
Example ncm_required_recursive_rejected :
 ncm_decision_accepts (capture_prune_nonrecursive_decision ncm_owner
  [ncm_recursive] [tRel 0] (fun _ => false) [true] eq_refl) = false.
Proof. reflexivity. Qed.
Example ncm_required_recursive_impossible other :
 capture_check [ncm_recursive] [tRel 0] (fun _ => false) other ->
 capture_only (capture_block_free ncm_owner) other [ncm_recursive] = false.
Proof.
 eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity.
Qed.
Example ncm_transitive_recursive_impossible other :
 capture_check [vass cp_name Sort.type0 (tRel 0);ncm_recursive] [tRel 0] (fun _ => false) other ->
 capture_only (capture_block_free ncm_owner) other [vass cp_name Sort.type0 (tRel 0);ncm_recursive] = false.
Proof.
 eapply (capture_prune_only_obstruction _ _ _ [true;true]); reflexivity.
Qed.
Example ncm_protected_recursive_impossible other :
 capture_check [ncm_recursive] [] (fun _ => true) other ->
 capture_only (capture_block_free ncm_owner) other [ncm_recursive] = false.
Proof.
 eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity.
Qed.
Example ncm_definition_body_checked :
 ncm_decision_accepts (capture_prune_nonrecursive_decision ncm_owner
  [vdef cp_name Sort.type0 cp_recursive_type (tSort Sort.type0)] [tRel 0]
  (fun _ => false) [true] eq_refl) = false.
Proof. reflexivity. Qed.
End NestedCaptureMinimalityTests.

(* ---- run 212: merged from NestedCaptureIndependenceTests.v ---- *)
Module NestedCaptureIndependenceTests.
(** Independence and reduction regressions for scoped syntax. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICPositivityReduction MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.PCUICSigmaCalculus.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SupportedSpec MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCaptureMinimality NestedCapturePruningTests.NestedCaptureMinimalityTests MetaRocq.SetModel.Nested.NestedCaptureMinimality.NestedCaptureNonrecursive MetaRocq.SetModel.Nested.NestedCaptureIndependence MetaRocq.SetModel.Nested.NestedCaptureReduction MetaRocq.SetModel.Nested.NestedCaptureReduction.NestedCaptureZeta.
Set Default Goal Selector "!".
Definition nci_context := [ncm_recursive; cp_type].
Definition nci_container := mkInd (MPfile [], "capture_container") 0.
Definition nci_arguments := [cp_recursive_type; tRel 1].
Definition nci_field := tInd nci_container [] nci_arguments.
Definition nci_beta :=
 tApp cp_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
  (tLambda cp_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
   (tInd nci_container [] [cp_recursive_type; tRel 2])) (tSort Sort.type0).
Lemma nci_assumptions : All (fun d => d.(decl_body) = None) nci_context.
Proof. repeat constructor. Qed.
Example nci_direct_independent :
 rec_args_ok ncm_owner [] (List.rev nci_context ++ [vass cp_name Sort.type0 nci_field]).
Proof. reflexivity. Qed.
Example nci_rejects_recursive_dependency :
 rec_args_ok ncm_owner [] (List.rev nci_context ++
  [vass cp_name Sort.type0 (tInd nci_container [] [cp_recursive_type;tRel 0])]) = false.
Proof. reflexivity. Qed.
Example nci_capture : capture_prune nci_context nci_arguments (fun _ => false) = Some [false;true].
Proof. reflexivity. Qed.
Example nci_nonrecursive :
 All (fun d => capture_block_free ncm_owner d) (capture_context [false;true] nci_context).
Proof.
 exact (capture_rec_args_opening_nonrecursive ncm_owner nci_context cp_name Sort.type0
  nci_container [] nci_arguments [false;true]
  nci_assumptions eq_refl eq_refl nci_direct_independent nci_capture).
Qed.
Lemma nci_beta_reduction Σ : positivity_reduction Σ nci_context nci_beta nci_field.
Proof.
 eapply pos_red_step; [apply pos_beta|]. cbn. apply pos_red_refl.
Qed.
Example nci_reduced_nonrecursive (Σ : global_env_ext) :
 All (fun d => capture_block_free ncm_owner d) (capture_context [false;true] nci_context).
Proof.
 exact (capture_rec_args_reduced_opening_nonrecursive Σ ncm_owner nci_context cp_name Sort.type0
  nci_beta nci_container [] nci_arguments [false;true]
  nci_assumptions eq_refl eq_refl eq_refl
  (nci_beta_reduction Σ) nci_capture).
Qed.
Example nci_beta_support (Σ : global_env_ext) :
 on_free_vars (capture_selected [false;true]) nci_field.
Proof.
 exact (capture_support_reduction Σ _ _ _ (nci_beta_reduction Σ) (capture_selected [false;true]) eq_refl).
Qed.

(** Raw capture feasibility is not invariant under positivity reduction. The
    dead let is a type parameter after a recursive constructor field. *)
Definition nci_dead_parameter :=
 tLetIn cp_name Sort.type0 (tRel 0) cp_recursive_type cp_recursive_type
   (tSort Sort.type0).
Example nci_dead_parameter_capture :
 capture_prune [ncm_recursive] [nci_dead_parameter] (fun _ => false) = Some [true].
Proof. reflexivity. Qed.
Example nci_dead_parameter_obstruction other :
 capture_check [ncm_recursive] [nci_dead_parameter] (fun _ => false) other ->
 capture_only (capture_block_free ncm_owner) other [ncm_recursive] = false.
Proof. eapply (capture_prune_only_obstruction _ _ _ [true]); reflexivity. Qed.
Example nci_dead_parameter_step Σ :
 positivity_step Σ [ncm_recursive] nci_dead_parameter cp_recursive_type.
Proof. apply pos_zeta. Qed.
Example nci_dead_parameter_reduced_capture :
 capture_prune [ncm_recursive] [cp_recursive_type] (fun _ => false) = Some [false].
Proof. reflexivity. Qed.
Example nci_dead_parameter_reduced_nonrecursive :
 All (fun d => capture_block_free ncm_owner d)
   (capture_context [false] [ncm_recursive]).
Proof. constructor. Qed.
Example nci_dead_parameter_restored_up_to_reduction Σ :
 All2 (fun original compiled =>
   (closedn (capture_count [false]) compiled *
    positivity_reduction Σ [ncm_recursive] original
      (rename (capture_up [false]) compiled))%type)
   [nci_dead_parameter] (map (capture_term [false]) [cp_recursive_type]).
Proof.
 apply (capture_prune_reducts_restore Σ [ncm_recursive]
   [nci_dead_parameter] [cp_recursive_type] (fun _ => false) [false]); [|reflexivity].
 constructor; [|constructor]. eapply pos_red_step; [apply pos_zeta|apply pos_red_refl].
Qed.

(** The model-facing pass computes the certificate; no caller supplies a
    reduction or normalization premise for the accepted dead-let example. *)
Definition nci_automatic_capture := capture_type_plan_total [ncm_recursive]
 [nci_dead_parameter] (fun _ => false) eq_refl eq_refl.
Example nci_automatic_capture_drops_recursive_local :
 ctp_mask _ _ _ nci_automatic_capture = [false].
Proof. reflexivity. Qed.
Example nci_automatic_capture_is_nonrecursive :
 All (fun d => capture_block_free ncm_owner d)
   (capture_context (ctp_mask _ _ _ nci_automatic_capture) [ncm_recursive]).
Proof. constructor. Qed.
Definition nci_nested_dead_parameter :=
 tLetIn cp_name Sort.type0 (tRel 0) cp_recursive_type nci_dead_parameter (tSort Sort.type0).
Example nci_nested_lets_drop_recursive_local :
 capture_type_prune [ncm_recursive] [nci_nested_dead_parameter] (fun _ => false) = Some [false].
Proof. reflexivity. Qed.
Example nci_used_local_remains :
 capture_type_prune cp_context
 [tLetIn cp_name (Sort.super Sort.type0) (tRel 1) (tSort Sort.type0)
   (tRel 0) (tSort Sort.type0)] (fun _ => false) = Some [false;true;false].
Proof. reflexivity. Qed.
Example nci_proof_body_unchanged :
 capture_type_zeta (tLetIn cp_name Sort.sSProp (tRel 0) (tRel 1) (tRel 0) (tRel 2)) =
   tLetIn cp_name Sort.sSProp (tRel 0) (tRel 1) (tRel 0) (tRel 2).
Proof. reflexivity. Qed.
Example nci_protected_local_remains :
 capture_type_prune [ncm_recursive] [nci_dead_parameter] (fun _ => true) = Some [true].
Proof. reflexivity. Qed.
End NestedCaptureIndependenceTests.

(* ---- run 212: merged from NestedMutualTypingTests.v ---- *)
Module NestedMutualTypingTests.
(** Actual PCUIC typing derivations for assembled rose/list declarations in
    the arities-only staging environment. No successful checker run or global
    well-formedness of the generated block is assumed. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICSubslet MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Section Rose.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Let staged := arities_env Σ nm_target nmd_rose.
Lemma nmt_rose_family Γ i : i < 2 -> wf_local staged Γ ->
 staged ⨾ Γ ⊢ tInd (mkInd nm_target i) [] [] : tSort Sort.type0.
Proof.
 intros small hw. replace Sort.type0 with (subst_instance_sort [] Sort.type0) by (apply closedu_subst_instance_univ; reflexivity).
 destruct i as [|[|i]]; [| |lia].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nmd_rose)
     (idecl := arities_body (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view));
     [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
 - eapply type_Ind with (u := []) (mdecl := arities_decl nmd_rose)
     (idecl := arities_body (nested_declaration_body nm_target [] 1 [] 1 nmd_list_view));
     [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
Qed.
Lemma nmt_rose_field Γ i : i < 2 -> wf_local staged Γ ->
 lift_typing typing staged Γ (j_vass_s nm_name (tInd (mkInd nm_target i) [] []) Sort.type0).
Proof.
 intros small hw. split; [exact tt|]. exists Sort.type0. split.
 - now apply nmt_rose_family.
 - constructor; split; reflexivity.
Qed.
Ltac rose_context := first [assumption | apply localenv_nil |
 apply localenv_cons_abs; [rose_context|eapply nmt_rose_field; [lia|rose_context]]].
Lemma nmt_rose_views Γ : wf_local staged Γ ->
 (nested_constructor_typed staged nm_target [] 1 0 Sort.type0 Γ nm_node *
  nested_constructor_typed staged nm_target [] 1 1 Sort.type0 Γ nm_nil *
  nested_constructor_typed staged nm_target [] 1 1 Sort.type0 Γ nm_cons)%type.
Proof.
 intro hw. split; [split|].
 - apply nct_argument; [apply nmt_rose_field; [lia|exact hw]|].
   apply nct_result. apply nmt_rose_family; [lia|rose_context].
 - apply nct_result. apply nmt_rose_family; [lia|exact hw].
 - apply nct_argument; [apply nmt_rose_field; [lia|exact hw]|].
   apply nct_argument; [apply nmt_rose_field; [lia|rose_context]|].
   apply nct_result. apply nmt_rose_family; [lia|rose_context].
Qed.
Theorem nmt_rose_constructor_typing :
 Alli (fun i body => All (fun c => staged ⨾ [] ⊢ c.(cstr_type) :
   tSort (it_sort_of_prod nmd_rose.(ind_params) (it_sort_of_prod c.(cstr_args) body.(ind_sort))))
   body.(ind_ctors)) 0 nmd_rose.(ind_bodies).
Proof.
 destruct (nmt_rose_views [] localenv_nil) as [[node nil] cons].
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 all: eapply nested_declaration_constructor_typed; [constructor; constructor|eassumption].
Qed.
Theorem nmt_rose_arity_typing :
 All (fun body => Σ ⨾ [] ⊢ body.(ind_type) : tSort body.(ind_type_sort)) nmd_rose.(ind_bodies).
Proof.
 repeat first [apply All_cons | apply All_nil].
 all: apply type_Sort; [constructor|apply wf_sort_type0].
Qed.
End Rose.

(** Two distinct original parameters specialize to the same captured type.
    The dependent index survives as an index over that capture. *)
Definition nmt_capture := {| nb_name := nm_name; nb_sort := Sort.super Sort.type0;
                            nb_type := tSort Sort.type0 |}.
Definition nmt_capture_index := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := tRel 0 |}.
Definition nmt_capture_view :=
 {| nbv_name := "captured"; nbv_captures := [nmt_capture]; nbv_indices := [nmt_capture_index];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := [] |}.
Definition nmt_original_parameters := [nested_binder_decl nmt_capture; nested_binder_decl nmt_capture].
Definition nmt_original_indices := [vass nm_name Sort.type0 (tRel 1)].
Section Capture.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Lemma nmt_capture_binder Γ : wf_local Σ Γ ->
 lift_typing typing Σ Γ (j_vass_s nm_name (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
 intro hw. split; [exact tt|]. exists (Sort.super Sort.type0). split.
 - apply type_Sort; [exact hw|apply wf_sort_type0].
 - constructor; split; reflexivity.
Qed.
Lemma nmt_capture_context : wf_local Σ [nested_binder_decl nmt_capture].
Proof. apply localenv_cons_abs; [constructor|apply nmt_capture_binder; constructor]. Qed.
Lemma nmt_capture_argument : Σ ⨾ [nested_binder_decl nmt_capture] ⊢ tRel 0 : tSort Sort.type0.
Proof. eapply type_Rel with (n := 0) (decl := nested_binder_decl nmt_capture); [apply wf_local_c_of_wf_local, nmt_capture_context|reflexivity]. Qed.
Lemma nmt_capture_repeated_substitution :
 subslet Σ [nested_binder_decl nmt_capture] [tRel 0;tRel 0] nmt_original_parameters.
Proof.
 apply cons_let_ass; [apply cons_let_ass; [constructor|exact nmt_capture_argument]|exact nmt_capture_argument].
Qed.
Lemma nmt_capture_original_context :
 wf_local Σ ([nested_binder_decl nmt_capture] ,,, nmt_original_parameters ,,, nmt_original_indices).
Proof.
 assert (three : wf_local Σ [nested_binder_decl nmt_capture; nested_binder_decl nmt_capture; nested_binder_decl nmt_capture]).
 { repeat (apply localenv_cons_abs; [|apply nmt_capture_binder]); constructor. }
 apply localenv_cons_abs; [exact three|]. split; [exact tt|]. exists Sort.type0. split.
 - eapply type_Rel with (n := 1) (decl := nested_binder_decl nmt_capture); [exact three|reflexivity].
 - constructor; split; reflexivity.
Qed.
Example nmt_capture_substituted_indices :
 nested_binders_context nmt_capture_view.(nbv_indices) = subst_context [tRel 0;tRel 0] 0 nmt_original_indices.
Proof. reflexivity. Qed.
Theorem nmt_capture_specialized_arity {gcc : GuardCheckerCorrect} (wfΣ : wf Σ) :
 Σ ⨾ [] ⊢ ind_type (nested_declaration_body nm_target [] 1 [] 1 nmt_capture_view) :
   tSort (ind_type_sort (nested_declaration_body nm_target [] 1 [] 1 nmt_capture_view)).
Proof.
 eapply nested_declaration_specialized_arity_typed with
  (formal_parameters := nmt_original_parameters) (original_indices := nmt_original_indices)
  (actual_parameters := [tRel 0;tRel 0]);
 [exact wfΣ|exact nmt_capture_repeated_substitution|exact nmt_capture_original_context|
 exact nmt_capture_substituted_indices|apply wf_sort_type0].
Qed.
End Capture.
End NestedMutualTypingTests.

(* ---- run 212: merged from NestedMutualCheckingTests.v ---- *)
Module NestedMutualCheckingTests.
(** A generated rose/list block satisfies the full production declaration
    judgment, including universe bounds and elimination permissions. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICWfUniverses.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping NestedCapturePruningTests.NestedMutualTypingTests MetaRocq.SetModel.SupportedSpec MetaRocq.SetModel.SupportedDec MetaRocq.SetModel.ConsistencySpec.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section Rose.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Lemma nmc_rose_bodies :
 Alli (nested_body_check Σ nm_source nm_target nmd_rose 1 []) 0 [nmd_tree_view; nmd_list_view].
Proof.
 destruct (nmd_rose_constructor_views []) as [[node_valid nil_valid] cons_valid].
 destruct (nmt_rose_views Σ [] localenv_nil) as [[node_typed nil_typed] cons_typed].
 constructor; [|constructor; [|constructor]].
 - constructor.
   + apply type_Sort; [constructor|apply wf_sort_type0].
   + constructor; [|constructor]. constructor;
       [exact node_valid|reflexivity|exact node_typed|constructor].
   + split; [constructor; left; reflexivity|constructor].
     unfold check_constructors_smaller.
     repeat first [apply Forall_nil | apply Forall_cons]. right. reflexivity.
   + reflexivity.
 - constructor.
   + apply type_Sort; [constructor|apply wf_sort_type0].
   + constructor; [|constructor; [|constructor]].
     * constructor; [exact nil_valid|reflexivity|exact nil_typed|constructor].
     * constructor; [exact cons_valid|reflexivity|exact cons_typed|constructor].
   + split; [constructor; left; reflexivity|constructor].
     unfold check_constructors_smaller.
     repeat first [apply Forall_nil | apply Forall_cons]; right; reflexivity.
   + reflexivity.
Qed.

Theorem nmc_rose_checked : on_inductive (lift_typing typing) Σ nm_target nmd_rose.
Proof.
 apply (nested_declaration_block_checked Σ nm_source nm_target Monomorphic_ctx [] [nmd_tree_view] [nmd_list_view]);
 [constructor|constructor; constructor|constructor; constructor|exact nmc_rose_bodies].
Qed.
End Rose.

Theorem nmc_rose_supported : supported_decl nm_target nmd_rose /\ plain_decl nm_target nmd_rose.
Proof.
 split; [apply (proj1 (supported_declb_spec nm_target nmd_rose))|
   apply (proj1 (plain_declb_spec nm_target nmd_rose))]; reflexivity.
Qed.

(** Shared parameters exercise the distinction between the saturated result
    arguments and the constructor's indices, which omit those parameters. *)
Lemma nmc_type1_super : Sort.type1 = Sort.super Sort.type0.
Proof. unfold Sort.type1, Sort.super, Sort.type0. cbn [Sort.super_].
 apply f_equal. apply Universe.eq_univ. apply LevelExprSet.eq_leibniz.
 vm_compute. tauto. Qed.
Lemma nmc_parameter_capture : nmd_parameter = nmt_capture.
Proof. unfold nmd_parameter, nmt_capture. now rw nmc_type1_super. Qed.
Section ParameterBox.
Context {cf : checker_flags} {gc : GuardChecker}.
Lemma nmc_parameter_binders Σ : nested_binders_typed Σ [] [nmd_parameter].
Proof.
 rw nmc_parameter_capture. constructor.
 - apply nmt_capture_binder. constructor.
 - constructor. apply nmt_capture_context.
Qed.
Lemma nmc_parameter_field Σ :
 lift_typing typing Σ [nested_binder_decl nmd_parameter]
   (j_vass_s nm_name (tRel 0) Sort.type0).
Proof.
 rw nmc_parameter_capture. split; [exact tt|]. exists Sort.type0. split; [apply nmt_capture_argument|]. constructor; split; reflexivity.
Qed.
Lemma nmc_parameter_view_typed Σ :
 nested_constructor_typed (arities_env Σ nm_target nmd_parameter_block) nm_target [] 1 0 Sort.type0
   [nested_binder_decl nmd_parameter] nmd_parameter_constructor.
Proof.
 set (staged := arities_env Σ nm_target nmd_parameter_block).
 assert (context_typed : wf_local staged [vass nm_name Sort.type0 (tRel 0); nested_binder_decl nmd_parameter]).
 { apply localenv_cons_abs; [rw nmc_parameter_capture; apply nmt_capture_context|apply nmc_parameter_field]. }
 apply nct_argument; [apply nmc_parameter_field|]. apply nct_result.
 replace (tSort Sort.type0) with (tSort (subst_instance_sort [] Sort.type0)) by
   (f_equal; apply closedu_subst_instance_univ; reflexivity).
 eapply type_Ind with (u := []) (mdecl := arities_decl nmd_parameter_block)
   (idecl := arities_body (nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view));
   [exact context_typed|split; [left; reflexivity|reflexivity]|reflexivity|].
 constructor.
 - change (typing staged [vass nm_name Sort.type0 (tRel 0); nested_binder_decl nmd_parameter] (tRel 1) (tSort (subst_instance_sort [] Sort.type0))).
   replace (subst_instance_sort [] Sort.type0) with Sort.type0 by
     (symmetry; apply closedu_subst_instance_univ; reflexivity).
   eapply type_Rel with (n := 1) (decl := nested_binder_decl nmd_parameter); [exact context_typed|reflexivity].
 - constructor.
Qed.
Theorem nmc_parameter_checked Σ : on_inductive (lift_typing typing) Σ nm_target nmd_parameter_block.
Proof.
 apply (nested_declaration_block_checked Σ nm_source nm_target Monomorphic_ctx [nmd_parameter] [nmd_parameter_view] []);
 [repeat constructor|apply nmc_parameter_binders|apply nmc_parameter_binders|].
 constructor; [|constructor]. constructor.
 - change (typing Σ [] (tProd nm_name Sort.type1 (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0))
     (tSort (Sort.sort_of_product Sort.type1 (Sort.super Sort.type0)))).
   rw nmc_type1_super. apply type_Prod; [apply nmt_capture_binder; constructor|].
   apply type_Sort; [apply wf_local_c_of_wf_local, nmt_capture_context|apply wf_sort_type0].
 - constructor; [|constructor]. constructor.
   + apply ncv_valid_argument; [constructor; reflexivity|constructor; repeat constructor].
   + exact nmd_parameter_uniform.
   + apply nmc_parameter_view_typed.
   + constructor.
 - split; [constructor; left; reflexivity|constructor]. unfold check_constructors_smaller.
   repeat first [apply Forall_nil | apply Forall_cons]. right. reflexivity.
 - reflexivity.
Qed.
End ParameterBox.
End NestedMutualCheckingTests.

(* ---- run 212: merged from NestedCopyCapturesTests.v ---- *)
Module NestedCopyCapturesTests.
(** Concrete copy contexts exercise pruning and protection. The final regression
    instantiates the complete planning theorem from a checked declaration. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests NestedCapturePruningTests.NestedMutualCheckingTests MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedCopyCaptures.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Definition ncc_empty_view : nested_body_view :=
 {| nbv_name := "phantom"; nbv_captures := []; nbv_indices := [];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [] |}.
Definition ncc_container := nested_declaration_block nm_target Monomorphic_ctx
 [nmd_parameter] [ncc_empty_view] [].
Definition ncc_body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 ncc_empty_view.
Definition ncc_base := mk_global_env ContextSet.empty
 [(nm_target,InductiveDecl ncc_container)] Retroknowledge.empty.
Definition ncc_environment := (ncc_base,Monomorphic_ctx).
Definition ncc_marker := mkInd (MPfile [], "capture_marker") 0.
Definition ncc_copy :=
 {| nncopy_ind := mkInd nm_target 0; nncopy_instance := []; nncopy_arguments := [tRel 1];
    nncopy_marker := ncc_marker; nncopy_constructors := [] |}.

Section Concrete.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ncc_origin : nested_copy_origin ncc_environment nm_source nmd_rose ncc_copy.
Proof.
 refine (@Build_nested_copy_origin cf gc ncc_environment nm_source nmd_rose ncc_copy
   cp_context [] _ _ _ ncc_container ncc_body 1 _ _ _ _ _).
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - constructor.
 - reflexivity.
Defined.

Example ncc_capture_plan : nested_copy_capture_plan ncc_environment nm_source nmd_rose ncc_copy (fun _ => false).
Proof. exact (nested_copy_capture_total _ _ _ _ ncc_origin (fun _ => false)). Defined.
Example ncc_unused_dependent_removed :
 capture_prune (nco_context _ _ _ _ ncc_origin) ncc_copy.(nncopy_arguments) (fun _ => false) =
 Some [false;true;false].
Proof. reflexivity. Qed.
Example ncc_protected_parameter :
 capture_prune (nco_context _ _ _ _ ncc_origin) ncc_copy.(nncopy_arguments) (fun i => Nat.eqb i 2) =
 Some [false;true;true].
Proof. reflexivity. Qed.
Example ncc_arguments_reindexed : map (capture_term [false;true;false]) ncc_copy.(nncopy_arguments) = [tRel 0].
Proof. reflexivity. Qed.
Example ncc_compressed_context : capture_context [false;true;false] (nco_context _ _ _ _ ncc_origin) = [cp_type].
Proof. reflexivity. Qed.
Example ncc_assessed_plan : nested_copy_capture_assessed_plan ncc_environment nm_source nmd_rose ncc_copy (fun _ => false).
Proof. apply nested_copy_capture_assess_plan, ncc_capture_plan. Defined.
End Concrete.

Section Checked.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (fresh : fresh_global nm_target base.(declarations)).
Example ncc_checked_rose :
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion (base,Monomorphic_ctx) nm_target nmd_rose [] []
      (mkInd nm_target source.1) (abstract_ind_instance nmd_rose) source.2.(cstr_type) c)
      (nested_block_constructor_sources nmd_rose) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => nested_copy_capture_plan (base,Monomorphic_ctx) nm_target nmd_rose entry.2 (fun _ => false))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 eapply (nested_capture_checked_block base wfbase nm_target nmd_rose (fun _ _ => false));
   [exact fresh| |apply nmc_rose_checked].
 exact (unbox (on_global_env_ext_empty_ext (lift_typing typing) base wfbase).2).
Qed.
End Checked.
End NestedCopyCapturesTests.

(* ---- run 212: merged from NestedOriginalConstructorRecordsTests.v ---- *)
Module NestedOriginalConstructorRecordsTests.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedOriginalConstructorRecords MetaRocq.SetModel.Nested.NestedConstructorRecords MetaRocq.SetModel.Nested.NestedGenericCompilation MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.NestedLexicalHeadBindings MetaRocq.SetModel.Nested.NestedCompiledArity MetaRocq.SetModel.Nested.NestedMutualSyntaxTests MetaRocq.SetModel.Nested.NestedMutualDeclarationsTests NestedCapturePruningTests.NestedMutualCheckingTests.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition nor_target := (MPfile [],"original_records").
Definition nor_parameter_numbered :=
 nnc_field nm_name Sort.type1 (Sort.sort_of_product Sort.type0 Sort.type0) (nnf_closed (tSort Sort.type0))
 (nnc_field nm_name Sort.type0 Sort.type0 (nnf_closed (tRel 0)) (nnc_result [tRel 1])).
Definition nor_parameter_emitted := nested_compile_roots nm_target [] nor_target [] 1 []
 (nested_original_head_bindings nm_target [] nor_target [] 1)
 (nested_block_constructor_sources nmd_parameter_block) [nor_parameter_numbered].
Definition nor_parameter_records := match nor_parameter_emitted with
 | Some terms => nested_record_originals nmd_parameter_block (nested_block_constructor_sources nmd_parameter_block) terms
 | None => None end.
Example nor_parameter_metadata :
 option_map (map (fun record => ((nrecord_body record).(cstr_name),record.(nrecord_family),
   (nrecord_body record).(cstr_arity),(nrecord_body record).(cstr_indices)))) nor_parameter_records =
 Some [("box",mkInd nor_target 0,2,[tRel 1])].
Proof. reflexivity. Qed.
Example nor_original_parameter_is_field :
 option_map (map (fun record => map decl_type (nrecord_body record).(cstr_args))) nor_parameter_records =
 Some [[tRel 0;tSort Sort.type0]].
Proof. reflexivity. Qed.
Example nor_canonical_source_unchanged :
 option_map (map (fun record => (nrecord_body record).(cstr_type))) nor_parameter_records =
 Some [nested_compile_term (nested_original_head_bindings nm_target [] nor_target [] 1)
   nmd_parameter_ctor.(cstr_type)].
Proof. reflexivity. Qed.
Example nor_missing_source_body_rejected :
 nested_record_originals nmd_parameter_block [(1,nmd_parameter_ctor)] [(1,tInd (mkInd nor_target 1) [] [])] = None.
Proof. reflexivity. Qed.
Example nor_missing_compiled_constructor_rejected :
 nested_record_originals nmd_parameter_block (nested_block_constructor_sources nmd_parameter_block) [] = None.
Proof. reflexivity. Qed.
Section Pipeline.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Definition nor_positive : generic_block_positive Σ nm_target nmd_parameter_block.
Proof.
 unfold generic_block_positive.
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 apply gpc_outer_product; [apply gpa_closed; reflexivity|].
 apply gpc_outer_product; [apply gpa_closed; reflexivity|].
 apply gpc_outer_conclusion. repeat constructor; reflexivity.
Defined.
Definition nor_scoped : All (fun source => closedn 0 source.2.(cstr_type))
 (nested_block_constructor_sources nmd_parameter_block).
Proof. repeat constructor; reflexivity. Defined.
Definition nor_pipeline := generic_compile_block Σ nm_target nor_target nmd_parameter_block [] (fun _ _ => false)
 wfΣ nor_scoped nor_positive.
Example nor_pipeline_records_compute :
 map (fun record => ((nrecord_body record).(cstr_arity),(nrecord_body record).(cstr_indices)))
   (gcc_recorded_originals _ _ _ _ _ _ nor_pipeline) = [(2,[tRel 1])].
Proof. reflexivity. Qed.
Example nor_checked_source_arity :
 All2 (fun source record => (nrecord_body record).(cstr_arity) = 1 + source.2.(cstr_arity))
 (nested_block_constructor_sources nmd_parameter_block) (gcc_recorded_originals _ _ _ _ _ _ nor_pipeline).
Proof. exact (generic_compiled_original_record_arities _ _ _ _ _ _ nor_pipeline (nmc_parameter_checked Σ)). Qed.
Definition nor_rose_positive : generic_block_positive Σ nm_target nmd_rose.
Proof.
 unfold generic_block_positive.
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 all: repeat (apply gpc_outer_product;
   [eapply gpa_recursive; [|constructor|split; reflexivity]; reflexivity|]).
 all: apply gpc_outer_conclusion; constructor.
Defined.
Definition nor_rose_scoped : All (fun source => closedn 0 source.2.(cstr_type))
 (nested_block_constructor_sources nmd_rose).
Proof. repeat constructor; reflexivity. Defined.
Definition nor_rose_pipeline := generic_compile_block Σ nm_target nor_target nmd_rose [] (fun _ _ => false)
 wfΣ nor_rose_scoped nor_rose_positive.
Example nor_mutual_pipeline_records_compute :
 map (fun record => ((nrecord_body record).(cstr_name),record.(nrecord_family).(inductive_ind),
   (nrecord_body record).(cstr_arity)))
   (gcc_recorded_originals _ _ _ _ _ _ nor_rose_pipeline) =
 [("node",0,1);("nil",1,0);("cons",1,2)].
Proof. reflexivity. Qed.
End Pipeline.
End NestedOriginalConstructorRecordsTests.
