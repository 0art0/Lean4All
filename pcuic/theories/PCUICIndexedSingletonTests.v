(* Distributed under the terms of the MIT license. *)
(** Index recovery and the current boundary of singleton elimination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICIndexedSingleton.

Module IndexedSingletonTests.

Definition data_name : aname := mkBindAnn nAnon Relevant.
Definition proof_name : aname := mkBindAnn nAnon Irrelevant.

(** Under [A : Type], the constructor fields are [x y : A]. *)
Definition two_data_fields : context :=
  [vass data_name Sort.type0 (tRel 1);
   vass data_name Sort.type0 (tRel 0)].

Example permuted_indices_recover_both_fields :
  constructor_arguments_recoverable_from 0 two_data_fields [tRel 0; tRel 1] = true.
Proof. reflexivity. Qed.

Example index_parameters_do_not_recover_fields :
  constructor_arguments_recoverable_from 0 two_data_fields [tRel 2] = false.
Proof. reflexivity. Qed.

Example one_index_does_not_recover_two_fields :
  constructor_arguments_recoverable_from 0 two_data_fields [tRel 0] = false.
Proof. reflexivity. Qed.

Example reducible_index_is_not_a_direct_variable :
  constructor_arguments_recoverable_from 0 two_data_fields
    [tLetIn data_name Sort.type0 (tRel 0) (tRel 2) (tRel 0) (tRel 3);
     tRel 1] = false.
Proof. reflexivity. Qed.

Example duplicated_indices_are_allowed :
  constructor_index_position 1 [tRel 1; tRel 1] = Some 0.
Proof. reflexivity. Qed.

(** In a branch for [Acc.intro x h], [h] is a proof and [x] is the index. *)
Definition accessibility_fields (A H : term) : context :=
  [vass proof_name sSProp H;
   vass data_name Sort.type0 A].

Example accessibility_data_is_recoverable (A H : term) :
  constructor_arguments_recoverable_from 0 (accessibility_fields A H) [tRel 1] = true.
Proof. reflexivity. Qed.

(** A let occupies a de Bruijn position, but requires no supplied argument. *)
Example lets_count_as_positions :
  constructor_arguments_recoverable_from 0
    [vdef data_name Sort.type0 (tRel 0) (tRel 1);
     vass data_name Sort.type0 (tRel 0)] [tRel 1] = true.
Proof. reflexivity. Qed.

Example let_position_cannot_stand_for_the_previous_argument :
  constructor_arguments_recoverable_from 0
    [vdef data_name Sort.type0 (tRel 0) (tRel 1);
     vass data_name Sort.type0 (tRel 0)] [tRel 0] = false.
Proof. reflexivity. Qed.

Example recovered_values_follow_the_index_permutation (a b : term) :
  recover_constructor_index_argument 1 [tRel 0; tRel 1]
    (map (subst0 [a; b]) [tRel 0; tRel 1]) = Some b.
Proof.
  apply recover_constructor_index_argument_subst; [reflexivity|discriminate].
Qed.

Definition indexed_constructor args indices : constructor_body :=
  {| cstr_name := "indexed"; cstr_args := args; cstr_indices := indices;
     cstr_type := tSort sSProp; cstr_arity := context_assumptions args |}.

Example indexed_data_allows_large_elimination {cf : checker_flags} Σ :
  check_ind_sorts Σ (Some IntoAny)
    [indexed_constructor two_data_fields [tRel 0; tRel 1]]
    [[Sort.type0; Sort.type0]] Finite sSProp.
Proof.
  split; [constructor; left; reflexivity|].
  constructor. apply constructor_arguments_recoverable_spec. reflexivity.
Qed.

Example accessibility_fields_allow_large_elimination {cf : checker_flags} Σ A H :
  check_ind_sorts Σ (Some IntoAny)
    [indexed_constructor (accessibility_fields A H) [tRel 1]]
    [[sSProp; Sort.type0]] Finite sSProp.
Proof.
  split; [constructor; left; reflexivity|].
  constructor. apply constructor_arguments_recoverable_spec. reflexivity.
Qed.

Example unforced_data_cannot_have_large_elimination {cf : checker_flags} Σ :
  check_ind_sorts Σ (Some IntoAny) [indexed_constructor two_data_fields []]
    [[Sort.type0; Sort.type0]] Finite sSProp -> False.
Proof.
  intros [_ [covered]].
  pose proof (covered 0 (vass data_name Sort.type0 (tRel 1)) eq_refl eq_refl eq_refl) as absurd.
  inversion absurd.
Qed.

Example multiple_constructors_cannot_have_large_elimination {cf : checker_flags} Σ :
  check_ind_sorts Σ (Some IntoAny)
    [indexed_constructor [] []; indexed_constructor [] []] [[]; []] Finite sSProp -> False.
Proof. intros [_ [impossible]]. exact impossible. Qed.

End IndexedSingletonTests.
