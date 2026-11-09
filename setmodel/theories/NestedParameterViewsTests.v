(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedParameterViews NestedParameterViewOpening
 NestedRepeatedSpecialization NestedRepeatedSpecializationTests NestedGenericPositivity
 NestedGenericExpansion NestedGenericActiveRefinement NestedPositivityExpansion
 NestedMutualDeclarationsTests NestedMutualSyntaxTests NestedExpansionNumbering
 NestedNumberedCompilation.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition npvt_recorded ind := if ind == nrs_box then Some 1 else None.
Definition npvt_active := npv_head nrs_marker [] [].
Definition npvt_box v := npv_nested nrs_box [] 1 [v] [].
Example npvt_nested_substitution : parameter_view_subst [npvt_box npvt_active] 0 (npvt_box (npv_variable 0)) =
 npvt_box (npvt_box npvt_active).
Proof. reflexivity. Qed.
Example npvt_parse_keeps_nested_actual :
 parameter_view_parse npvt_recorded (tInd nrs_box [] [tInd nrs_box [] [nrs_head]]) = npvt_box (npvt_box npvt_active).
Proof. reflexivity. Qed.
Example npvt_recorded_suffix : parameter_view_specialize [] 1 [npvt_active;npv_constant (tSort Sort.type0)]
 (npv_nested nrs_box [] 1 [npv_variable 1] [tRel 0]) = npv_nested nrs_box [] 1 [npvt_active] [tRel 0].
Proof. reflexivity. Qed.
Example npvt_no_uniform_recovery : parameter_view_specialize [] 0 [npvt_active;npv_constant (tSort Sort.type0)]
 (npv_nested nrs_box [] 1 [npv_variable 1] [tRel 0]) = npv_nested nrs_box [] 1 [npv_variable 1] [tRel 0].
Proof. reflexivity. Qed.
Example npvt_lambda_capture_lift :
 parameter_view_subst [npv_nested nrs_box [] 1 [npv_head nrs_marker [] [tRel 0]] []] 0
   (npv_lambda nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (npv_variable 1)) =
 npv_lambda nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
   (npv_nested nrs_box [] 1 [npv_head nrs_marker [] [tRel 1]] []).
Proof. reflexivity. Qed.
Example npvt_constructor_field_stays_structured :
 parameter_constructor_specialize [] 1 [npvt_box npvt_active]
   (parameter_constructor_parse npvt_recorded (tProd nm_name Sort.type0 Sort.type0
     (tInd nrs_box [] [tRel 0]) (tInd nrs_marker [] []))) =
 npcv_field nm_name Sort.type0 Sort.type0 (npvt_box (npvt_box npvt_active)) (npcv_tail (tInd nrs_marker [] [])).
Proof. cbn. rw (closedu_subst_instance_level_expr [] LevelExpr.set eq_refl). reflexivity. Qed.
Example npvt_constructor_let_lifts :
 parameter_constructor_subst [npv_head nrs_marker [] [tRel 0]] 0
   (npcv_let nm_name Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
     (npcv_field nm_name Sort.type0 Sort.type0 (npv_variable 1) (npcv_tail (tInd nrs_marker [] [])))) =
 npcv_let nm_name Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
   (npcv_field nm_name Sort.type0 Sort.type0 (npv_head nrs_marker [] [tRel 1]) (npcv_tail (tInd nrs_marker [] []))).
Proof. reflexivity. Qed.

Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition npvt_box_source ind u uniform (same : ind = nrs_box) (instance : u = []) (prefix : uniform = 1) :
 unary_parameter_source generic_reduction_abstraction nrs_env nm_source ind u uniform.
Proof.
 refine {| ups_container := nmd_parameter_block; ups_body := nrs_box_body;
   ups_constructor := nmd_parameter_ctor; ups_name := nm_name; ups_sort := Sort.type0;
   ups_result_sort := Sort.type0;
   ups_abstracted := fun marker => tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] []) |}.
 all: subst ind u uniform.
 all: try reflexivity.
 - split; [right; now left|reflexivity].
 - discriminate.
 - intros marker. apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
 - intros marker actual.
   rw (nested_generic_constructor_instance_all [] [actual] nmd_parameter_block nrs_box_body _ ltac:(reflexivity)).
   unfold nested_constructor_instance.
   rw (closedu_subst_instance [] (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] [])) eq_refl).
   change (tProd nm_name Sort.type0 Sort.type0 (lift0 0 actual) (tInd marker [] []) = tProd nm_name Sort.type0 Sort.type0 actual (tInd marker [] [])).
   now rw lift0_id.
Defined.
Definition npvt_catalog ind u uniform : option (unary_parameter_source generic_reduction_abstraction nrs_env nm_source ind u uniform).
Proof.
 destruct ((ind == nrs_box) && (u == []) && (uniform == 1)) eqn:found; [|exact None].
 refine (Some (npvt_box_source ind u uniform _ _ _)).
 all: move/andP: found=> [/andP [same instance] prefix]; apply eqb_eq; assumption.
Defined.
Definition npvt_reopening := parameter_view_reopening generic_reduction_abstraction nrs_env nm_source nrs_tree_block npvt_catalog npvt_recorded.
Definition npvt_pass := respecialize_field _ _ _ _ npvt_reopening [] nrs_initial.
Definition npvt_pass_checked := generic_respecialize_field _ _ _ _ npvt_reopening _ _ _ _ nrs_initial_checked.
Example npvt_one_pass_matches_previous_two : npvt_pass = nrs_pass2.
Proof. reflexivity. Qed.
Example npvt_one_pass_exposed : nested_active_field_exposed [] npvt_pass = true.
Proof. reflexivity. Qed.
Example npvt_reuses_rose : nested_field_copy_count npvt_pass = 2.
Proof. reflexivity. Qed.
Definition npvt_many := npvt_box (npvt_box (npvt_box npvt_active)).
Definition npvt_many_open := open_parameter_view _ nrs_env nm_source npvt_catalog [(nrs_marker,[])] npvt_many.
Example npvt_three_wrappers : nested_field_copy_count npvt_many_open = 3.
Proof. reflexivity. Qed.
Example npvt_three_wrappers_exposed : nested_active_field_exposed [(nrs_marker,[])] npvt_many_open = true.
Proof. reflexivity. Qed.
Example npvt_three_wrappers_source : generic_field_expansion nrs_env nm_source nrs_tree_block [(nrs_marker,[])] []
 (parameter_view_term npvt_many) npvt_many_open.
Proof. apply open_parameter_view_checked. reflexivity. Defined.
Example npvt_recorded_zero_not_opened : open_parameter_view _ nrs_env nm_source npvt_catalog [(nrs_marker,[])]
 (npv_nested nrs_box [] 0 [] [nrs_head]) = nef_closed (tInd nrs_box [] [nrs_head]).
Proof. reflexivity. Qed.
Fixpoint npvt_tower n := match n with 0 => npvt_active | S n => npvt_box (npvt_tower n) end.
Lemma npvt_tower_exposed n : forall heads, active_headb heads nrs_marker [] = true ->
 nested_active_field_exposed heads (open_parameter_view _ nrs_env nm_source npvt_catalog heads (npvt_tower n)) = true.
Proof.
 induction n as [|n IH]; intros heads member.
 - cbn. now rw member.
 - pose (more := (parameter_view_marker nrs_env nm_source heads (parameter_view_term (npvt_tower n)),[])::heads).
   change ((nested_active_field_exposed more (open_parameter_view _ nrs_env nm_source npvt_catalog more (npvt_tower n)) && true) && true = true).
   rw !andb_true_r. apply IH. unfold more, active_headb in *. cbn. now rw member orb_true_r.
Qed.
Lemma npvt_tower_copies n : forall heads,
 nested_field_copy_count (open_parameter_view _ nrs_env nm_source npvt_catalog heads (npvt_tower n)) = n.
Proof.
 induction n as [|n IH]; intro heads.
 - apply refine_active_closed_copy_count.
 - pose (more := (parameter_view_marker nrs_env nm_source heads (parameter_view_term (npvt_tower n)),[])::heads).
   change (S ((nested_field_copy_count (open_parameter_view _ nrs_env nm_source npvt_catalog more (npvt_tower n)) + 0) + 0) = S n).
   now rw IH !Nat.add_0_r.
Qed.
Definition npvt_numbered := option_map (fun p => p.π1) (nested_number_field npvt_pass [] 0).
Definition npvt_copies := match npvt_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition npvt_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 1 nrs_calls nrs_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) npvt_copies.
Example npvt_emission_matches : npvt_emitted = nrs_emitted.
Proof. reflexivity. Qed.
Example npvt_assembled_matches :
 map (fun body => Some (map cstr_type body.(ind_ctors))) (skipn 1 nrs_mutual.(ind_bodies)) = npvt_emitted.
Proof. rw npvt_emission_matches. exact nrs_assembled_matches_emission. Qed.
End Source.
