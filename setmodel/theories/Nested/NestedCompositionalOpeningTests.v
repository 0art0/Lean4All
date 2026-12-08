(* Distributed under the terms of the MIT license. *)
(** Rose's source contains Box self. Build Box first, then Rose over that
    certified operator; the final catalog specializes structured actuals. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompositionalOpening NestedSourceExtraction NestedPolynomialOpening
 NestedParameterViews NestedParameterViewsTests NestedGenericPositivity NestedGenericExpansion
 NestedGenericActiveRefinement NestedRepeatedSpecialization NestedRepeatedSpecializationTests
 NestedPositivityExpansion NestedMutualSyntaxTests NestedExpansionNumbering NestedNumberedCompilation
 NestedHeadTranslation NestedHeadCaptureSupport NestedFreshMarkers.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition nco_field recipe := {|nsf_name:=nm_name;nsf_sort:=Sort.type0;nsf_result_sort:=Sort.type0;nsf_recipe:=recipe|}.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nco_box_catalog ind u uniform := option_map
 (fun source => polynomial_operator _ nrs_env nm_source nrs_tree_block ind u uniform
   (polynomial_of_unary _ nrs_env nm_source ind u uniform source)) (npvt_catalog ind u uniform).
Definition nco_rose_source ind u uniform (same : ind = nrs_rose) (instance : u = []) (prefix : uniform = 1) :
 compositional_parameter_source generic_reduction_abstraction nrs_env nm_source ind u uniform.
Proof.
 refine {| cps_container:=nrs_rose_block; cps_body:=nrs_rose_body;
   cps_templates := [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]] |}.
 all: subst ind u uniform.
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
 - apply (read_source_templates_certificates nrs_env npvt_recorded); reflexivity.
Defined.
Lemma nco_box_catalog_exposes ind u uniform op : nco_box_catalog ind u uniform = Some op ->
 container_operator_exposes _ nrs_env nm_source nrs_tree_block ind u uniform op.
Proof.
 unfold nco_box_catalog. destruct (npvt_catalog ind u uniform); [|discriminate].
 intro found. inversion found; subst. apply polynomial_operator_exposes.
Qed.
Definition nco_rose_entry ind u uniform : option
 (∑ op : certified_container_operator generic_reduction_abstraction nrs_env nm_source nrs_tree_block ind u uniform,
   container_operator_exposes _ nrs_env nm_source nrs_tree_block ind u uniform op).
Proof.
 destruct ((ind == nrs_rose) && (u == []) && (uniform == 1)) eqn:found.
 - assert (same : ind = nrs_rose).
   { move/andP: found=> [/andP [si su] sn]. now apply eqb_eq. }
   assert (instance : u = []).
   { move/andP: found=> [/andP [si su] sn]. now apply eqb_eq. }
   assert (prefix : uniform = 1).
   { move/andP: found=> [/andP [si su] sn]. now apply eqb_eq. }
   refine (Some (@existT _ _ (compositional_operator _ nrs_env nm_source nrs_tree_block nco_box_catalog ind u uniform
     (nco_rose_source ind u uniform same instance prefix)) _)).
   apply compositional_operator_exposes; [exact nco_box_catalog_exposes|reflexivity].
 - destruct (nco_box_catalog ind u uniform) as [op|] eqn:box; [|exact None].
   exact (Some (@existT _ _ op (nco_box_catalog_exposes _ _ _ _ box))).
Defined.
Definition nco_rose_catalog ind u uniform := option_map (fun entry => entry.π1) (nco_rose_entry ind u uniform).
Lemma nco_rose_catalog_exposes ind u uniform op : nco_rose_catalog ind u uniform = Some op ->
 container_operator_exposes _ nrs_env nm_source nrs_tree_block ind u uniform op.
Proof.
 unfold nco_rose_catalog. destruct (nco_rose_entry ind u uniform) as [[candidate complete]|]; [|discriminate].
 intro found. inversion found; subst. exact complete.
Qed.
Definition nco_recorded ind := if ind == nrs_rose then Some 1 else npvt_recorded ind.
Definition nco_reopening := compositional_view_reopening _ nrs_env nm_source nrs_tree_block nco_rose_catalog nco_recorded.
Definition nco_pass := respecialize_field _ _ _ _ nco_reopening [] nrs_initial.
Example nco_pass_matches : nco_pass = nrs_pass2.
Proof. reflexivity. Qed.
Definition nco_pass_checked : generic_field_expansion nrs_env nm_source nrs_tree_block [] []
 (tInd nrs_rose [] [nrs_tree]) nco_pass :=
 generic_respecialize_field _ _ _ _ nco_reopening _ _ _ _ nrs_initial_checked.
Definition nco_actual := npv_head nrs_marker [] [].
Definition nco_rose actual := npv_nested nrs_rose [] 1 [actual] [].
Definition nco_open := open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog [(nrs_marker,[])] 0 (nco_rose nco_actual).
Example nco_source_expansion : generic_field_expansion nrs_env nm_source nrs_tree_block [(nrs_marker,[])] []
 (tInd nrs_rose [] [nrs_head]) nco_open.
Proof. apply (open_compositional_view_checked _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 (nco_rose nco_actual) [(nrs_marker,[])] [] 0). reflexivity. Defined.
Example nco_parser_opens_rose : respecialize_field _ _ _ _ nco_reopening [(nrs_marker,[])]
 (nef_closed (tInd nrs_rose [] [nrs_head])) = nco_open.
Proof. reflexivity. Qed.
Example nco_nested_self_is_exposed : nested_active_field_exposed [(nrs_marker,[])] nco_open = true.
Proof. reflexivity. Qed.
Example nco_two_copies : nested_field_copy_count nco_open = 2.
Proof. reflexivity. Qed.
Example nco_nested_roses : nested_field_copy_count (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 [(nrs_marker,[])] 0 (nco_rose (nco_rose nco_actual))) = 4.
Proof. reflexivity. Qed.
Example nco_nested_roses_exposed : nested_active_field_exposed [(nrs_marker,[])]
 (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog [(nrs_marker,[])] 0
 (nco_rose (nco_rose nco_actual))) = true.
Proof. reflexivity. Qed.
Example nco_zero_not_recovered : open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog [(nrs_marker,[])] 0
 (npv_nested nrs_rose [] 0 [] [nrs_head]) = nef_closed (tInd nrs_rose [] [nrs_head]).
Proof. reflexivity. Qed.
Fixpoint nco_tower n := match n with 0 => nco_actual | S n => nco_rose (nco_tower n) end.
Lemma nco_tower_registered n : registered_active_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 [(nrs_marker,[])] (nco_tower n).
Proof. induction n; [reflexivity|exact IHn]. Qed.
Lemma nco_tower_exposed n heads shift : In (nrs_marker,[]) heads ->
 nested_active_field_exposed heads
 (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog heads shift (nco_tower n)).
Proof.
 intro member. apply (open_compositional_view_exposed _ nrs_env nm_source nrs_tree_block nco_rose_catalog
 nco_rose_catalog_exposes _ [(nrs_marker,[])]); [apply nco_tower_registered|].
 intros x [same|absent]; [now subst|contradiction].
Qed.
Lemma nco_tower_copies n : forall heads shift, nested_field_copy_count
 (open_compositional_view _ nrs_env nm_source nrs_tree_block nco_rose_catalog heads shift (nco_tower n)) = (2*n)%nat.
Proof.
 induction n as [|n IH]; intros heads shift.
 - apply refine_active_closed_copy_count.
 - set (more := (specialization_marker nrs_env.1 nm_source heads
     [lift0 shift (parameter_view_term (nco_tower n))] [],[])::heads).
   change (S ((nested_field_copy_count (open_compositional_view _ nrs_env nm_source nrs_tree_block
     nco_rose_catalog more shift (nco_tower n)) + 0) + ((1+0)+0)) = (2*S n)%nat).
   rw IH. lia.
Qed.
Definition nco_numbered := option_map (fun p => p.π1) (nested_number_field nco_open [((nrs_marker,[]),0)] 1).
Definition nco_copies := match nco_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition nco_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nrs_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nrs_target entry.1;nht_instance:=[];nht_prefix:=[]|})) nco_copies.
Definition nco_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) nco_copies.
Definition nco_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 0 nco_calls nco_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) nco_copies.
Example nco_numbering_reuses_existing_family : map fst nco_copies = [1;2].
Proof. reflexivity. Qed.
Example nco_matches_checked_emission : nco_emitted = nrs_emitted.
Proof. reflexivity. Qed.
End Source.
