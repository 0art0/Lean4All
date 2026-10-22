From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveSorts
  TemplateDirectConstructorCheck TemplateDirectConstructorTests TemplateDirectCheckHeadTests
  TemplateDirectBlockConstructors TemplateDirectBlockConstructorTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition sort_test_named args indices := constructor_test_raw args indices 1.
Definition sort_test_data := sort_test_named constructor_test_args [].
Definition sort_test_indexed := sort_test_named constructor_test_args [Ast.tRel 0].
Definition sort_test_proof := sort_test_named
  [Ast.Env.vass {| binder_name := nAnon; binder_relevance := Irrelevant |} (Ast.tRel 0)] [].
Definition sort_test_let := sort_test_named block_test_let_args [].
Definition sort_test_run := direct_inductive_sorts UnivConstraintSet.empty.
Definition sort_test_block := direct_block_sorts heads_box.(inductive_mind) 1 1 [] UnivConstraintSet.empty.
Ltac sort_test_exec := vm_compute; reflexivity.

Example sort_extract_assumptions :
  direct_assumption_sorts (constructor_test_args ++ block_test_let_args)
    [Sort.type0; Sort.super Sort.type0] = Some [Sort.type0].
Proof. sort_test_exec. Qed.
Example sort_missing_metadata : direct_assumption_sorts constructor_test_args [] = None.
Proof. sort_test_exec. Qed.
Example sort_excess_metadata : direct_assumption_sorts [] [Sort.type0] = None.
Proof. sort_test_exec. Qed.
Example sort_empty_sprop : sort_test_run (Some IntoAny) [] [] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_uncovered_data :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.type0]] Finite Sort.sSProp = false.
Proof. sort_test_exec. Qed.
Example sort_sprop_indexed_data :
  sort_test_run (Some IntoAny) [sort_test_indexed] [[Sort.type0]] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_wrong_index :
  sort_test_run (Some IntoAny) [sort_test_named constructor_test_args [Ast.tRel 1]]
    [[Sort.type0]] Finite Sort.sSProp = false.
Proof. sort_test_exec. Qed.
Example sort_sprop_proof_field :
  sort_test_run (Some IntoAny) [sort_test_proof] [[Sort.sSProp]] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_let_field : sort_test_run (Some IntoAny) [sort_test_let] [[]] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_multiple_constructors :
  sort_test_run (Some IntoAny) [sort_test_proof; sort_test_proof] [[Sort.sSProp]; [Sort.sSProp]]
    Finite Sort.sSProp = false.
Proof. sort_test_exec. Qed.
Example sort_sprop_restricted_elimination :
  sort_test_run (Some IntoSProp) [sort_test_data; sort_test_data] [[Sort.type0]; [Sort.type0]]
    Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_prop_empty : sort_test_run (Some IntoAny) [] [] Finite Sort.sProp = true.
Proof. sort_test_exec. Qed.
Example sort_prop_proof : sort_test_run (Some IntoAny) [sort_test_proof] [[Sort.sProp]] Finite Sort.sProp = true.
Proof. sort_test_exec. Qed.
Example sort_prop_data_elimination :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.type0]] Finite Sort.sProp = false.
Proof. sort_test_exec. Qed.
Example sort_prop_restricted_elimination :
  sort_test_run (Some IntoProp) [sort_test_data] [[Sort.type0]] Finite Sort.sProp = true.
Proof. sort_test_exec. Qed.
Example sort_type_bounded :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.type0]] Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_type_unbounded :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.super Sort.type0]] Finite Sort.type0 = false.
Proof. sort_test_exec. Qed.
Example sort_type_sprop_field :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.sSProp]] Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_type_prop_field :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.sProp]] Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_type_requires_permission : sort_test_run (Some IntoSProp) [] [] Finite Sort.type0 = false.
Proof. sort_test_exec. Qed.
Example sort_encoded_constructor :
  sort_test_block (Some IntoAny) [block_test_data 1 0 block_test_recursive_args 1 [Sort.type0]]
    Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_encoded_let :
  sort_test_block (Some IntoAny) [block_test_data 1 0 block_test_let_args 0 [Sort.super Sort.type0]]
    Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_encoded_missing_metadata :
  sort_test_block (Some IntoAny) [block_test_data 1 0 constructor_test_args 1 []] Finite Sort.type0 = false.
Proof. sort_test_exec. Qed.
