(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedOriginalConstructorRecords NestedConstructorRecords
 NestedGenericCompilation NestedGenericPositivity NestedGenericExpansion NestedExpansionNumbering
 NestedNumberedCompilation NestedLexicalHeadBindings NestedCompiledArity
 NestedMutualSyntaxTests NestedMutualDeclarationsTests NestedMutualCheckingTests.
From Stdlib Require Import ssreflect ssrbool.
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
