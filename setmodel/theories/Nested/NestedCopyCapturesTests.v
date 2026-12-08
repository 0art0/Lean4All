(* Distributed under the terms of the MIT license. *)
(** Concrete copy contexts exercise pruning and protection. The final regression
    instantiates the complete planning theorem from a checked declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedMutualCheckingTests
 NestedCapturePruning NestedCapturePruningTests NestedPositivityExpansion
 NestedExpansionNumbering NestedCopyCaptures.
From Stdlib Require Import ssreflect ssrbool.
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
