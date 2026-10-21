(* Distributed under the terms of the MIT license. *)
(** Completed elimination metadata and temporary arities are checked separately. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICIndexedSingletonTests.
From MetaRocq.SafeChecker Require Import TemplateEnvUniverses.

Section EliminationMetadata.
Context {cf : checker_flags} (Σ : global_env_ext).

Definition metadata_accepted kelim ctors cdecls s : bool :=
  match check_ind_sorts_dec Σ kelim ctors cdecls Finite s with
  | inl _ => true
  | inr _ => false
  end.

Definition empty_constructor : constructor_body :=
  {| cstr_name := "empty"; cstr_args := []; cstr_indices := [];
     cstr_type := tSort sSProp; cstr_arity := 0 |}.

Example prop_can_keep_restricted_metadata :
  metadata_accepted (Some IntoProp) [empty_constructor] [[]] sProp = true.
Proof. reflexivity. Qed.

Example prop_cannot_use_sprop_metadata :
  metadata_accepted (Some IntoSProp) [empty_constructor] [[]] sProp = false.
Proof. reflexivity. Qed.

Example prop_respects_its_elimination_upper_bound :
  metadata_accepted (Some IntoAny) [empty_constructor; empty_constructor] [[]; []] sProp = false.
Proof. reflexivity. Qed.

Example completed_empty_type_has_an_eliminator :
  metadata_accepted (Some IntoAny) [] [] Sort.type0 = true.
Proof. reflexivity. Qed.

Example completed_empty_prop_has_a_prop_eliminator :
  metadata_accepted (Some IntoProp) [] [] sProp = true.
Proof. reflexivity. Qed.

Example temporary_arity_has_no_metadata :
  metadata_accepted None [] [] Sort.type0 = true.
Proof. reflexivity. Qed.

Example constructors_require_completed_metadata :
  metadata_accepted None [empty_constructor] [[]] sSProp = false.
Proof. reflexivity. Qed.

Example type_requires_its_own_sort :
  metadata_accepted (Some IntoProp) [empty_constructor] [[]] Sort.type0 = false.
Proof. reflexivity. Qed.

Example indexed_data_metadata_is_accepted :
  metadata_accepted (Some IntoAny)
    [IndexedSingletonTests.indexed_constructor IndexedSingletonTests.two_data_fields [tRel 0; tRel 1]]
    [[Sort.type0; Sort.type0]] sSProp = true.
Proof. reflexivity. Qed.

Example accessibility_metadata_is_accepted A H :
  metadata_accepted (Some IntoAny)
    [IndexedSingletonTests.indexed_constructor (IndexedSingletonTests.accessibility_fields A H) [tRel 1]]
    [[sSProp; Sort.type0]] sSProp = true.
Proof. reflexivity. Qed.

Example unforced_data_metadata_is_rejected :
  metadata_accepted (Some IntoAny)
    [IndexedSingletonTests.indexed_constructor IndexedSingletonTests.two_data_fields []]
    [[Sort.type0; Sort.type0]] sSProp = false.
Proof. reflexivity. Qed.
End EliminationMetadata.
