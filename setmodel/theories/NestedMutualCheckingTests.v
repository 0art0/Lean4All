(* Distributed under the terms of the MIT license. *)
(** A generated rose/list block satisfies the full production declaration
    judgment, including universe bounds and elimination permissions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualTyping
 NestedMutualTypingTests NestedMutualChecking SupportedSpec SupportedDec ConsistencySpec.
From Stdlib Require Import ssreflect ssrbool.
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
