(* Distributed under the terms of the MIT license. *)
(** Shape/semantics regressions for simultaneous growth of two distinct heads.
    These are not assertions of full constructor typing. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointPositivity
 NestedMutualDeclarationsTests NestedMutualSyntaxTests.
Module ModelNestedJointPositivityTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivity.ModelNestedJointPositivity Z C.
Import L.
Set Default Goal Selector "!".
Definition joint_test_name x : kername := (MPfile ["JointPositivity"],x).
Definition first_head := mkInd (joint_test_name "First") 0.
Definition second_head := mkInd (joint_test_name "Second") 0.
Definition joint_test_heads : list nesting_head := [(first_head,[]);(second_head,[])].
Definition joint_test_prefix (_ : kername) := false.
Definition joint_test_na : aname := {|binder_name := nAnon; binder_relevance := Relevant|}.
Definition joint_test_source :=
 tProd joint_test_na Sort.type0 Sort.type0 (tInd first_head [] [tRel 0])
 (tProd joint_test_na Sort.type0 Sort.type0
   (tProd joint_test_na Sort.type0 Sort.type0 (tRel 1) (tInd second_head [] [tRel 2]))
   (tInd first_head [] [tRel 2])).
Lemma two_head_constructor : joint_constructor joint_test_prefix joint_test_heads 1 joint_test_source.
Proof.
 apply jc_field.
 - apply jp_head; [now left|constructor; [reflexivity|constructor]].
 - apply jc_field.
   + apply jp_product; [reflexivity|].
     apply jp_head; [now right; left|constructor; [reflexivity|constructor]].
   + apply jc_result. constructor; [reflexivity|constructor].
Qed.
Example two_head_shape_computed : joint_constructor_check joint_test_prefix joint_test_heads 1 joint_test_source = true.
Proof. reflexivity. Qed.
Example negative_shape_refused : joint_positive_check joint_test_prefix joint_test_heads 1
 (tProd joint_test_na Sort.type0 Sort.type0 (tInd first_head [] [tRel 0]) (tSort Sort.type0)) = false.
Proof. reflexivity. Qed.
Example constructor_let_computed : joint_constructor_check joint_test_prefix joint_test_heads 1
 (tLetIn joint_test_na Sort.type0 (tRel 0) (tSort Sort.type0)
   (tProd joint_test_na Sort.type0 Sort.type0 (tInd first_head [] [tRel 0])
      (tInd second_head [] [tRel 1])) (tSort Sort.type0)) = true.
Proof. reflexivity. Qed.
Lemma both_families_grow g g' :
 genv_agree joint_test_prefix g g' ->
 (forall v args, g_ind g first_head [] v args ⊂ g_ind g' first_head [] v args) ->
 (forall v args, g_ind g second_head [] v args ⊂ g_ind g' second_head [] v args) ->
 forall v E result x,
 joint_observed_values g v E [joint_test_source] result x ->
 joint_observed_values g' v E [joint_test_source] result x.
Proof.
 intros agreement first_grows second_grows.
 apply (joint_checked_values_mono joint_test_prefix joint_test_heads g g' [joint_test_source] 1 agreement).
 - intros ind u [one|[two|impossible]]; [inversion one; subst|inversion two; subst|contradiction]; assumption.
 - reflexivity.
Qed.
Lemma retained_parameter_let :
 joint_positive joint_test_prefix joint_test_heads 1
 (tLetIn joint_test_na Sort.type0 (tRel 0) (tSort Sort.type0)
   (tInd first_head [] [tRel 0]) (tSort Sort.type0)).
Proof.
 apply jp_let. cbn. apply jp_head; [now left|constructor; [reflexivity|constructor]].
Qed.
Lemma active_negative_domain_excluded :
 joint_positive joint_test_prefix joint_test_heads 1
 (tProd joint_test_na Sort.type0 Sort.type0 (tInd first_head [] [tRel 0]) (tSort Sort.type0)) -> False.
Proof. intro checked. inversion checked; cbn in *; discriminate. Qed.

(** Feed both generated rose/list bodies to the real block operator. These
    records also have a full checking proof in NestedMutualCheckingTests. *)
Definition rose_joint_heads : list nesting_head := [(mkInd nm_target 0,[]);(mkInd nm_target 1,[])].
Lemma rose_joint_sources j body : nth_error nmd_rose.(ind_bodies) j = Some body ->
 All (fun cd => joint_constructor (fun c => negb (nm_target == c)) rose_joint_heads 0
   (joint_constructor_source (mkInd nm_target j) [] body cd)) body.(ind_ctors).
Proof.
 destruct j as [|[|j]]; intro found.
 - inversion found; subst. constructor; [|constructor].
   apply joint_constructor_check_sound. reflexivity.
 - inversion found; subst. constructor; [|constructor; [|constructor]];
   apply joint_constructor_check_sound; reflexivity.
 - destruct j; discriminate.
Qed.
Theorem rose_block_operator_monotone g R S : vfam_le R S ->
 vfam_le (blockΨ g nm_target nmd_rose R) (blockΨ g nm_target nmd_rose S).
Proof.
 apply (joint_block_monotone g nm_target nmd_rose rose_joint_heads); [reflexivity|].
 exact rose_joint_sources.
Qed.
End ModelNestedJointPositivityTests.
