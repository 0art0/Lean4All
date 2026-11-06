(* Distributed under the terms of the MIT license. *)
(** The source environment and recorded counts are the only catalog inputs:
    no per-container metadata proofs, templates or operator stages. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedEnvironmentCatalog NestedCompositionalOpening
 NestedCompositionalOpeningTests NestedSourceExtractionTests NestedRepeatedSpecializationTests
 NestedRepeatedSpecialization NestedGenericExpansion NestedGenericPositivity NestedPositivityExpansion
 NestedExpansionNumbering NestedNumberedCompilation NestedHeadTranslation NestedHeadCaptureSupport
 NestedParameterViews NestedMutualSyntaxTests NestedCatalogShape NestedCompositionalShape NestedCatalogCompilation.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Section Catalog.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nec_catalog := environment_catalog nrs_env nm_source nrs_tree_block nco_recorded.
Example nec_rose_found : isSome (nec_catalog nrs_rose [] 1) = true.
Proof. reflexivity. Qed.
Example nec_box_found : isSome (nec_catalog nrs_box [] 1) = true.
Proof. reflexivity. Qed.
Example nec_zero_not_recovered : isSome (environment_catalog nrs_env nm_source nrs_tree_block
 (fun _ => Some 0) nrs_rose [] 0) = false.
Proof. reflexivity. Qed.
Example nec_wrong_selected_count : isSome (nec_catalog nrs_rose [] 0) = false.
Proof. reflexivity. Qed.
Example nec_missing_nested_registration : isSome (environment_catalog nrs_env nm_source nrs_tree_block
 (fun ind => if ind == nrs_rose then Some 1 else None) nrs_rose [] 1) = false.
Proof. reflexivity. Qed.
Definition nec_wrong_order := (set_declarations nrs_env.1 (rev nrs_env.1.(declarations)),nrs_env.2).
Example nec_forward_dependency_not_opened : isSome
 (environment_catalog nec_wrong_order nm_source nrs_tree_block nco_recorded nrs_rose [] 1) = false.
Proof. reflexivity. Qed.
Definition nec_reopening := environment_reopening nrs_env nm_source nrs_tree_block nco_recorded.
Definition nec_pass := respecialize_field _ _ _ _ nec_reopening [] nrs_initial.
Example nec_original_pass_matches : nec_pass = nrs_pass2.
Proof. reflexivity. Qed.
Definition nec_original_source_checked : generic_field_expansion nrs_env nm_source nrs_tree_block [] []
 (tInd nrs_rose [] [nrs_tree]) nec_pass :=
 generic_respecialize_field _ _ _ _ nec_reopening _ _ _ _ nrs_initial_checked.
Definition nec_open := open_compositional_view _ nrs_env nm_source nrs_tree_block nec_catalog
 [(nrs_marker,[])] 0 (nco_rose nco_actual).
Example nec_open_matches : nec_open = nco_open.
Proof. reflexivity. Qed.
Lemma nec_tower_registered n : registered_active_view _ nrs_env nm_source nrs_tree_block nec_catalog
 [(nrs_marker,[])] (nco_tower n).
Proof. induction n; [reflexivity|exact IHn]. Qed.
Lemma nec_tower_exposed n heads shift : In (nrs_marker,[]) heads ->
 nested_active_field_exposed heads (open_compositional_view _ nrs_env nm_source nrs_tree_block nec_catalog heads shift (nco_tower n)).
Proof.
 intro member. apply (environment_catalog_view_exposed nrs_env nm_source nrs_tree_block nco_recorded
 _ [(nrs_marker,[])]); [apply nec_tower_registered|].
 intros x [same|absent]; [now subst|contradiction].
Qed.
Lemma nec_tower_nullary n heads shift : In (nrs_marker,[]) heads ->
 nullary_expanded_field (open_compositional_view _ nrs_env nm_source nrs_tree_block nec_catalog heads shift (nco_tower n)).
Proof.
 intro member. apply (environment_catalog_view_nullary nrs_env nm_source nrs_tree_block nco_recorded
 _ [(nrs_marker,[])]); [apply nec_tower_registered|].
 intros x [same|absent]; [now subst|contradiction].
Qed.
Lemma nec_open_nullary : nullary_expanded_field nec_open.
Proof. apply (nec_tower_nullary 1). now left. Qed.
Definition nec_numbered := option_map (fun p => p.π1) (nested_number_field nec_open [((nrs_marker,[]),0)] 1).
Definition nec_copies := match nec_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition nec_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nrs_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nrs_target entry.1;nht_instance:=[];nht_prefix:=[]|})) nec_copies.
Definition nec_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) nec_copies.
Definition nec_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 0 nec_calls nec_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) nec_copies.
Example nec_emission_matches : nec_emitted = nco_emitted.
Proof. reflexivity. Qed.
Lemma nec_calls_valid : nullary_call_table nec_calls.
Proof. apply nullary_copy_calls_valid. Qed.
Lemma nec_bindings_empty : empty_head_prefixes nec_bindings.
Proof. change (empty_head_prefixes (tl nec_bindings)). apply empty_copy_bindings. Qed.
Lemma nec_copies_nullary : forallb nullary_copy_shape nec_copies.
Proof.
 unfold nec_copies, nec_numbered.
 destruct (nested_number_field nec_open [((nrs_marker, []), 0)] 1) as [[numbered numbering]|]; [|reflexivity].
 cbn [option_map]. apply nullary_field_inventory.
 eapply nullary_numbering_field; [exact numbering|exact nec_open_nullary].
Qed.
Lemma nec_emitted_total : forallb isSome nec_emitted.
Proof. reflexivity. Qed.
Lemma nec_emitted_nullary : forallb (fun output => match output with Some sources => forallb nullary_constructor sources | None => false end) nec_emitted.
Proof.
 unfold nec_emitted. rw forallb_map. apply forallb_forall. intros entry inside.
 pose proof ((proj1 (forallb_forall _ _) nec_copies_nullary) entry inside) as shape.
 destruct (nested_compile_numbered_constructors nrs_target [] 0 nec_calls nec_bindings
   (nncopy_marker entry.2) (nncopy_instance entry.2) (nncopy_constructors entry.2)) as [sources|] eqn:emitted.
 - eapply nullary_compile_constructors; [exact shape|exact nec_calls_valid|exact nec_bindings_empty|exact emitted].
 - pose proof nec_emitted_total as total. unfold nec_emitted in total. rw forallb_map in total.
   pose proof ((proj1 (forallb_forall _ _) total) entry inside) as succeeds.
   rw emitted in succeeds. discriminate.
Qed.
End Catalog.
