(* Distributed under the terms of the MIT license. *)
(** Positivity transport with recursive local definitions and rebuilt indices. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityCheck PCUICPositivityCheckTests
  PCUICPositivityAnnotations PCUICPositivityCompleteness PCUICPositivityUniformCompleteness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Module RecursiveDefinition.
Definition source_value := tProd test_anon Sort.type0 Sort.type0
  (tSort Sort.type0) test_self.
Definition target_value := tProd test_anon Sort.type1 Sort.type1
  (tSort Sort.type0) test_self.
Definition source := tLetIn test_anon Sort.type1 source_value (tSort Sort.type0)
  (tProd test_anon Sort.type0 Sort.type0 (tRel 0) test_self) (tSort Sort.type0).
Definition target := tLetIn test_anon Sort.type0 target_value (tSort Sort.type0)
  (tProd test_anon Sort.type1 Sort.type1 (tRel 0) test_self) test_self.

Example definition_value_contains_recursive_occurrence : no_ind_occ test_kn source_value = false.
Proof. reflexivity. Qed.

Example definition_values_have_different_annotations : source_value <> target_value.
Proof. discriminate. Qed.

Example reconstructed_constructor_annotations : same_computational_annotations source target.
Proof. reflexivity. Qed.

Example source_positive : positive_cstr test_env test_kn test_mdecl 0 [] source.
Proof.
  apply pos_let. cbn. apply pos_ass.
  - apply pos_arg_ass; [reflexivity|].
    apply pos_arg_concl with (idecl := test_body); [reflexivity|constructor|split; reflexivity].
  - apply pos_concl. constructor.
Qed.

Example target_positive : positive_cstr test_env test_kn test_mdecl 0 [] target.
Proof.
  exact (positive_constructor_annotation_transport test_env test_kn test_mdecl 0 [] source
    source_positive [] target reconstructed_constructor_annotations eq_refl).
Qed.

Example target_checker_complete :
  TemplateMetadataCompleteness.eventually (fun fuel =>
    {result & check_positive_cstr test_env test_kn test_mdecl fuel 0 [] target = Some result}).
Proof. exact (positive_constructor_complete test_env test_kn test_mdecl target_positive). Qed.

Example target_checker_computes : accepted 10 0 target = true.
Proof. reflexivity. Qed.
(** Recovery may choose different cached annotations at successive budgets.
    A single positivity bound still applies to every resulting constructor. *)
Example varying_annotations_share_a_bound :
  TemplateMetadataCompleteness.eventually (fun fuel =>
    {result & check_positive_cstr test_env test_kn test_mdecl fuel 0 []
      (if Nat.even fuel then source else target) = Some result}).
Proof.
  destruct (positive_constructor_uniform_complete test_env test_kn test_mdecl
    0 [] source source_positive) as [bound complete].
  exists bound. intros fuel enough.
  apply (complete fuel enough test_mdecl eq_refl).
  - constructor; [reflexivity|constructor].
  - destruct (Nat.even fuel); reflexivity.
  - destruct (Nat.even fuel); reflexivity.
Qed.
End RecursiveDefinition.

Module RecoveredIndices.
Definition source_index := tApp test_anon Sort.type0 Sort.type0
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel 1).
Definition target_index := tApp test_anon Sort.type1 Sort.type1
  test_self test_self (tRel 0) (tRel 1).
Definition source := tProd test_anon Sort.type0 Sort.type0 (tSort Sort.type0)
  (tProd test_anon Sort.type0 Sort.type0 (tSort Sort.type0)
    (tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [source_index])).
Definition target := tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
  (tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
    (tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [target_index])).

Example indices_differ : source_index <> target_index.
Proof. discriminate. Qed.

Example reconstructed_index_annotations : same_computational_annotations source target.
Proof. reflexivity. Qed.

Example source_positive : positive_cstr test_env test_kn test_mdecl 0 [] source.
Proof.
  apply pos_ass; [apply pos_arg_closed; reflexivity|].
  apply pos_ass; [apply pos_arg_closed; reflexivity|].
  apply pos_concl. constructor; [reflexivity|constructor].
Qed.

Example target_positive : positive_cstr test_env test_kn test_mdecl 0 [] target.
Proof.
  exact (positive_constructor_annotation_transport test_env test_kn test_mdecl 0 [] source
    source_positive [] target reconstructed_index_annotations eq_refl).
Qed.

Example target_checker_computes : accepted 10 0 target = true.
Proof. reflexivity. Qed.

(** A recursive occurrence in the visible index remains disallowed. *)
Example recursive_index_rejected : accepted 10 0
  (tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [test_self]) = false.
Proof. reflexivity. Qed.
End RecoveredIndices.
