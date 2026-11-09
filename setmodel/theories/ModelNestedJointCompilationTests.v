(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointCompilation
 ModelNestedJointPositivityTests NestedHeadTranslation NestedHeadCaptureSupport
 NestedNumberedCompilation NestedGenericActiveRefinement NestedGenericActiveRefinementTests NestedActiveCompilationTests.
Module ModelNestedJointCompilationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointCompilation.ModelNestedJointCompilation Z C.
Module F := ModelNestedJointPositivityTests.ModelNestedJointPositivityTests Z C.
Import L.
Set Default Goal Selector "!".
Definition target_name := F.joint_test_name "Mutual".
Definition target_heads : list nesting_head := [(mkInd target_name 0,[]);(mkInd target_name 1,[])].
Definition bindings : nested_head_bindings :=
 [((F.first_head,[]), {| nht_inductive := mkInd target_name 0; nht_instance := []; nht_prefix := [tRel 0] |});
  ((F.second_head,[]), {| nht_inductive := mkInd target_name 1; nht_instance := []; nht_prefix := [tRel 0] |})].
Lemma bindings_valid : joint_compilation_bindings F.joint_test_prefix F.joint_test_prefix
 F.joint_test_heads target_heads 1 bindings.
Proof.
 apply joint_compilation_bindings_of_lookup.
 - intros name absent. exact absent.
 - intros ind u target found absent. discriminate absent.
 - intros ind u target found.
   unfold nested_head_lookup, bindings in found.
   destruct (eqb (ind,u) (F.first_head,[]));
     [|destruct (eqb (ind,u) (F.second_head,[]))]; inversion found; subst.
   all: cbn; constructor; [reflexivity|constructor].
 - intros ind u [first|[second|impossible]];
     [inversion first; subst|inversion second; subst|contradiction];
     cbn; [now left|now right; left].
Qed.
Lemma two_heads_compiled : joint_constructor F.joint_test_prefix target_heads 1
 (nested_compile_term bindings F.joint_test_source).
Proof.
 apply (joint_compiled_constructor F.joint_test_prefix F.joint_test_prefix
   F.joint_test_heads target_heads 1 bindings bindings_valid).
 reflexivity.
Qed.
Example captures_follow_binders : nested_compile_term bindings F.joint_test_source =
 tProd F.joint_test_na Sort.type0 Sort.type0 (tInd (mkInd target_name 0) [] [tRel 0;tRel 0])
 (tProd F.joint_test_na Sort.type0 Sort.type0
   (tProd F.joint_test_na Sort.type0 Sort.type0 (tRel 1)
     (tInd (mkInd target_name 1) [] [tRel 2;tRel 2]))
   (tInd (mkInd target_name 0) [] [tRel 2;tRel 2])).
Proof. reflexivity. Qed.
Definition source_let := tLetIn F.joint_test_na Sort.type0 (tRel 0) (tSort Sort.type0)
 (tProd F.joint_test_na Sort.type0 Sort.type0 (tInd F.first_head [] [tRel 0])
    (tInd F.second_head [] [tRel 1])) (tSort Sort.type0).
Lemma constructor_let_compiled : joint_constructor F.joint_test_prefix target_heads 1
 (nested_compile_term bindings source_let).
Proof.
 apply (joint_compiled_constructor F.joint_test_prefix F.joint_test_prefix
   F.joint_test_heads target_heads 1 bindings bindings_valid).
 reflexivity.
Qed.
Theorem compiled_observations_grow g g' :
 genv_agree F.joint_test_prefix g g' ->
 (forall ind u, In (ind,u) target_heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall v E result x,
 joint_observed_values g v E (map (nested_compile_term bindings) [F.joint_test_source;source_let]) result x ->
 joint_observed_values g' v E (map (nested_compile_term bindings) [F.joint_test_source;source_let]) result x.
Proof.
 intros agree grows. eapply joint_compiled_values_mono;
 [exact bindings_valid|reflexivity|exact agree|exact grows].
Qed.
Definition bad_bindings : nested_head_bindings :=
 [((F.first_head,[]), {| nht_inductive := mkInd target_name 0; nht_instance := [];
     nht_prefix := [tInd (mkInd target_name 1) [] []] |})].
Lemma active_capture_excluded :
 joint_compilation_bindings F.joint_test_prefix F.joint_test_prefix
 F.joint_test_heads target_heads 1 bad_bindings -> False.
Proof.
 intro valid.
 pose proof (jcb_captures _ _ _ _ _ _ valid 0 F.first_head [] _ eq_refl) as captured.
 inversion captured; subst. discriminate.
Qed.
(** This is a missing source shape, not just an incomplete boolean check.
    Even allowing the Box name as retained data cannot certify Box(active). *)
Definition nested_prefix name := negb (name == active_emitted_name).
Lemma nested_active_has_no_joint_certificate k args :
 joint_positive nested_prefix [(active_emitted_head,[])] k
   (tInd active_test_box [] [tInd active_emitted_head [] args]) -> False.
Proof.
 intro positive. inversion positive; subst.
 - discriminate.
 - cbn in *. intuition discriminate.
Qed.
Lemma refined_nested_not_joint : forall emitted,
 active_emit (refine_active_closed active_test_heads active_test_nested) = Some emitted ->
 joint_positive nested_prefix [(active_emitted_head,[])] 1 emitted -> False.
Proof.
 intros emitted computed. rw nested_active_emission in computed.
 inversion computed; subst. apply nested_active_has_no_joint_certificate.
Qed.
Lemma bare_nested_not_joint : forall emitted,
 nested_active_bare_emit = Some emitted ->
 joint_positive nested_prefix [(active_emitted_head,[])] 0 emitted -> False.
Proof.
 intros emitted computed. rw nested_active_bare_emission in computed.
 inversion computed; subst. apply nested_active_has_no_joint_certificate.
Qed.
End ModelNestedJointCompilationTests.
