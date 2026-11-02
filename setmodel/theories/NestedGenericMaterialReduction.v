(* Distributed under the terms of the MIT license. *)
(** Follow the finite opening certificate, retaining its certified reductions.
    No reduction search, fuel, normalization or accessibility premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityBinderNormalization.
From MetaRocq.SetModel Require Import NestedGenericPositivity NestedGenericExpansion NestedPositivityExpansion.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Fixpoint material_field_term owner ui f :=
 match f with
 | nef_closed t => t
 | nef_recursive i args => tInd (mkInd owner i) ui args
 | nef_active ind u args => tInd ind u args
 | nef_product na sa sb A B => tProd na sa sb A (material_field_term owner ui B)
 | nef_open ind u args _ _ => tInd ind u args
 end.
Fixpoint material_constructor_term owner ui marker u c :=
 match c with
 | nec_result args => tInd marker u args
 | nec_field na sa sb A B => tProd na sa sb (material_field_term owner ui A)
     (material_constructor_term owner ui marker u B)
 end.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
 (owner : kername) (md : mutual_inductive_body)
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type).
Fixpoint material_field_reduction heads Γ t f
 (expanded : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct expanded} :
 nested_binder_reduction Σ Γ t (material_field_term owner (abstract_ind_instance md) f)
with material_constructor_reduction heads Γ marker u t c
 (expanded : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct expanded} :
 nested_binder_reduction Σ Γ t (material_constructor_term owner (abstract_ind_instance md) marker u c).
Proof.
 - destruct expanded; cbn.
   + apply nbr_head. constructor.
   + apply nbr_head. constructor.
   + apply nbr_head. constructor.
   + apply nbr_product; [apply nbr_head; constructor|]. eapply material_field_reduction; eassumption.
   + eapply nbr_trans; [apply nbr_head; eapply pos_red_step; [apply pos_zeta|constructor]|].
     eapply material_field_reduction; eassumption.
   + eapply nbr_trans; [apply nbr_head; eassumption|].
     eapply material_field_reduction; eassumption.
   + apply nbr_head. constructor.
 - destruct expanded; cbn.
   + apply nbr_head. constructor.
   + apply nbr_product; [eapply material_field_reduction|eapply material_constructor_reduction]; eassumption.
   + eapply nbr_trans; [apply nbr_head; eapply pos_red_step; [apply pos_zeta|constructor]|].
     eapply material_constructor_reduction; eassumption.
   + eapply nbr_trans; [apply nbr_head; eassumption|].
     eapply material_constructor_reduction; eassumption.
Defined.
End Certificates.
