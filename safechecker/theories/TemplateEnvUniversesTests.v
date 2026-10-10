(* Distributed under the terms of the MIT license. *)
(** Completed elimination metadata and temporary arities are checked separately. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateEnvUniverses.

Section EliminationMetadata.
Context {cf : checker_flags} (Σ : global_env_ext).

Definition metadata_accepted kelim cdecls s : bool :=
  match check_ind_sorts_dec Σ kelim cdecls Finite s with
  | inl _ => true
  | inr _ => false
  end.

Example prop_can_keep_restricted_metadata :
  metadata_accepted (Some IntoProp) [[]] sProp = true.
Proof. reflexivity. Qed.

Example prop_cannot_use_sprop_metadata :
  metadata_accepted (Some IntoSProp) [[]] sProp = false.
Proof. reflexivity. Qed.

Example prop_respects_its_elimination_upper_bound :
  metadata_accepted (Some IntoAny) [[]; []] sProp = false.
Proof. reflexivity. Qed.

Example completed_empty_type_has_an_eliminator :
  metadata_accepted (Some IntoAny) [] Sort.type0 = true.
Proof. reflexivity. Qed.

Example completed_empty_prop_has_a_prop_eliminator :
  metadata_accepted (Some IntoProp) [] sProp = true.
Proof. reflexivity. Qed.

Example temporary_arity_has_no_metadata :
  metadata_accepted None [] Sort.type0 = true.
Proof. reflexivity. Qed.

Example constructors_require_completed_metadata :
  metadata_accepted None [[]] sSProp = false.
Proof. reflexivity. Qed.

Example type_requires_its_own_sort :
  metadata_accepted (Some IntoProp) [[]] Sort.type0 = false.
Proof. reflexivity. Qed.
End EliminationMetadata.
