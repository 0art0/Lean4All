(* Distributed under the terms of the MIT license. *)
(** A defined parameter lies between two assumptions. Semantic actuals contain
    only those assumptions, and a one-parameter recursive prefix selects A. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCaseInstantiation.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedParameterLetsTests
  ModelNestedStagedConstructorLocality.
Module ModelNestedStagedConstructorLocalityTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedStagedConstructorLocality.ModelNestedStagedConstructorLocality Z C.
Import L.
Set Default Goal Selector "!".
Example mixed_parameter_assignment g v A B :
 A ∈ interp_sort v Sort.type0 -> B ∈ interp_sort v Sort.type0 ->
 sat_ctx g v
   (subst_env g v (List.rev (staged_value_variables [A;B])) 0 (staged_value_assignment [A;B]))
   (smash_context [] npl_mixed_params).
Proof.
 intros first second. apply staged_values_smashed_satisfied; [reflexivity|reflexivity|].
 split; [exact first|]. split; [exact second|exact ttS].
Qed.
Example mixed_parameter_prefix g v w A B :
 map (interp g w (subst_env g v (List.rev (staged_value_variables [A;B])) 0
   (staged_value_assignment [A;B])))
   (firstn 1 (to_extended_list (smash_context [] npl_mixed_params))) ≡ [A].
Proof. exact (staged_values_formal_prefix g v w npl_mixed_params [A;B] 1 eq_refl). Qed.
End ModelNestedStagedConstructorLocalityTests.
