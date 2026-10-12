(* Distributed under the terms of the MIT license. *)
(** Substitution transport through a telescope with nested recursive aliases.
    These are kernel positivity tests, independently of annotation inference. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import PCUICRecursiveSubstitution
  PCUICPositivityAnnotations PCUICPositivityCheck.
Set Default Goal Selector "!".
Definition substitution_accepted {A : Type} (result : option A) :=
  match result with Some _ => true | None => false end.

Definition substitution_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition substitution_kn : kername := (MPfile ["RecursiveSubstitution"], "I").
Definition substitution_body : one_inductive_body :=
  {| ind_name := "I";
     ind_indices := [vass substitution_name Sort.type0 (tSort Sort.type0)];
     ind_sort := Sort.type0;
     ind_type := tProd substitution_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0);
     ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition substitution_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_params := [];
     ind_bodies := [substitution_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition substitution_context := [vass substitution_name Sort.type0 (tSort Sort.type0)].
Definition substitution_self args :=
  tInd (mkInd substitution_kn 0) (abstract_ind_instance substitution_block) args.
Definition original_value := substitution_self [tRel 0].
Definition reconstructed_index :=
  tLambda substitution_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tRel 0).
Definition reconstructed_value := substitution_self [reconstructed_index].
Definition original_open_body :=
  tLetIn substitution_name Sort.type0 (tRel 0) (tSort Sort.type0)
    (tProd substitution_name Sort.type0 Sort.type0 (tRel 0) (substitution_self [tRel 0]))
    (tSort Sort.type0).
Definition reconstructed_open_body :=
  tLetIn substitution_name Sort.type1 (tRel 0) (tSort Sort.type0)
    (tProd substitution_name Sort.type1 Sort.type1 (tRel 0) (substitution_self [tRel 0]))
    reconstructed_value.

Example recursive_value_skeletons_differ :
  annotation_skeleton original_value <> annotation_skeleton reconstructed_value.
Proof. discriminate. Qed.

Example recursive_values_are_compatible :
  positive_value_replacement substitution_kn substitution_block 0 original_value reconstructed_value.
Proof. apply saturated_value_replacement; reflexivity. Qed.

Example original_nested_telescope_positive :
  positive_cstr substitution_kn substitution_block 0 substitution_context
    (subst0 [original_value] original_open_body).
Proof.
  apply pos_let.
  change (positive_cstr substitution_kn substitution_block 0 substitution_context
    (tProd substitution_name Sort.type0 Sort.type0 original_value (substitution_self [tRel 0]))).
  apply pos_ass.
  - apply pos_arg_concl with (idecl := substitution_body).
    + reflexivity.
    + constructor; [reflexivity|constructor].
    + split; reflexivity.
  - apply pos_concl. constructor; [reflexivity|constructor].
Qed.

Example reconstructed_nested_telescope_positive :
  positive_cstr substitution_kn substitution_block 0 substitution_context
    (subst0 [reconstructed_value] reconstructed_open_body).
Proof.
  assert (values : All2 (positive_value_replacement substitution_kn substitution_block 0)
    [original_value] [reconstructed_value]).
  { constructor; [exact recursive_values_are_compatible|constructor]. }
  exact (positive_constructor_replace_annotated_body substitution_kn substitution_block 0
    [original_value] [reconstructed_value] substitution_context substitution_context
    original_open_body reconstructed_open_body values eq_refl eq_refl eq_refl
    eq_refl eq_refl original_nested_telescope_positive).
Qed.

Example reconstructed_nested_telescope_checker_accepts :
  substitution_accepted (check_positive_cstr substitution_kn substitution_block 20 0 substitution_context
    (subst0 [reconstructed_value] reconstructed_open_body)) = true.
Proof. reflexivity. Qed.

Example recursive_alias_in_an_index_is_rejected :
  substitution_accepted (check_positive_cstr substitution_kn substitution_block 20 0 substitution_context
    (subst0 [reconstructed_value]
      (tProd substitution_name Sort.type0 Sort.type0 (tSort Sort.type0)
        (substitution_self [tRel 1])))) = false.
Proof. reflexivity. Qed.
