(* Distributed under the terms of the MIT license. *)
(** A source-certified recursive list: parameter fields are specialized,
    recursive tails reuse the current copy, and nil/cons share that copy. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPolynomialOpening NestedParameterViews
 NestedGenericPositivity NestedGenericExpansion NestedGenericActiveRefinement NestedRepeatedSpecialization
 NestedRepeatedSpecializationTests NestedParameterViewsTests NestedPositivityExpansion NestedMutualSyntax NestedMutualDeclarations
 NestedMutualDeclarationsTests NestedMutualSyntaxTests NestedMutualCheckingTests
 NestedExpansionNumbering NestedNumberedCompilation NestedHeadTranslation NestedHeadCaptureSupport.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition npo_name : kername := (MPfile [],"SourceList").
Definition npo_ind := mkInd npo_name 0.
Definition npo_nil := ncv_result [tRel 0].
Definition npo_cons := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
 (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 1]) (ncv_result [tRel 2])).
Definition npo_view :=
 {| nbv_name := "list"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := [("nil",npo_nil);("cons",npo_cons)] |}.
Definition npo_block := nested_declaration_block npo_name Monomorphic_ctx [nmd_parameter] [npo_view] [].
Definition npo_body := nested_declaration_body npo_name [] 1 [nmd_parameter] 0 npo_view.
Definition npo_env := (mk_global_env ContextSet.empty [(npo_name,InductiveDecl npo_block)] Retroknowledge.empty,Monomorphic_ctx).
Definition npo_field parameter := {| pf_parameter := parameter; pf_name := nm_name; pf_sort := Sort.type0; pf_result_sort := Sort.type0 |}.
Definition npo_first := {| pf_parameter := true; pf_name := nm_name; pf_sort := Sort.type0; pf_result_sort := Sort.sort_of_product Sort.type0 Sort.type0 |}.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition npo_source ind u uniform (same : ind = npo_ind) (instance : u = []) (prefix : uniform = 1) :
 polynomial_parameter_source generic_reduction_abstraction npo_env nm_source ind u uniform.
Proof.
 refine {| pps_container := npo_block; pps_body := npo_body; pps_templates := [[];[npo_first;npo_field false]] |}.
 all: subst ind u uniform.
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
 - constructor.
   + intros marker actual. exists (tInd marker [] []). split.
     * apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
     * rw (nested_generic_constructor_instance_all [] [actual] npo_block npo_body _ ltac:(reflexivity)).
       unfold nested_constructor_instance. rw (closedu_subst_instance [] (tInd marker [] []) eq_refl). reflexivity.
   + constructor; [|constructor]. intros marker actual.
     exists (tProd nm_name Sort.type0 (Sort.sort_of_product Sort.type0 Sort.type0) (tRel 0)
       (tProd nm_name Sort.type0 Sort.type0 (tInd marker [] []) (tInd marker [] []))). split.
     * apply anc_product; [apply anc_closed; reflexivity|]. apply anc_product; apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
     * rw (nested_generic_constructor_instance_all [] [actual] npo_block npo_body _ ltac:(reflexivity)).
       unfold nested_constructor_instance.
       rw (closedu_subst_instance [] (tProd nm_name Sort.type0 (Sort.sort_of_product Sort.type0 Sort.type0) (tRel 0)
         (tProd nm_name Sort.type0 Sort.type0 (tInd marker [] []) (tInd marker [] []))) eq_refl).
       reflexivity.
Defined.
Definition npo_catalog ind u uniform : option (polynomial_parameter_source generic_reduction_abstraction npo_env nm_source ind u uniform).
Proof.
 destruct ((ind == npo_ind) && (u == []) && (uniform == 1)) eqn:found; [|exact None].
 refine (Some (npo_source ind u uniform _ _ _)).
 all: move/andP: found=> [/andP [same instance] prefix]; apply eqb_eq; assumption.
Defined.
Definition npo_recorded ind := if ind == npo_ind then Some 1 else None.
Definition npo_reopening := polynomial_view_reopening _ npo_env nm_source nmd_rose npo_catalog npo_recorded.
Definition npo_active := npv_head nrs_marker [] [].
Definition npo_list actual := npv_nested npo_ind [] 1 [actual] [].
Definition npo_open := open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0 (npo_list npo_active).
Definition npo_self := polynomial_marker npo_env nm_source [(nrs_marker,[])] nrs_head.
Example npo_recursive_expansion : npo_open = nef_open npo_ind [] [nrs_head] npo_self
 [nec_result [];nec_field nm_name Sort.type0 (Sort.sort_of_product Sort.type0 Sort.type0) (nef_active nrs_marker [] [])
   (nec_field nm_name Sort.type0 Sort.type0 (nef_active npo_self [] []) (nec_result []))].
Proof. reflexivity. Qed.
Example npo_source_expansion : generic_field_expansion npo_env nm_source nmd_rose [(nrs_marker,[])] []
 (tInd npo_ind [] [nrs_head]) npo_open.
Proof. apply (open_polynomial_view_checked _ npo_env nm_source nmd_rose npo_catalog (npo_list npo_active) [(nrs_marker,[])] [] 0). reflexivity. Defined.
Example npo_parser_opens_closed : respecialize_field _ _ _ _ npo_reopening [(nrs_marker,[])]
 (nef_closed (tInd npo_ind [] [nrs_head])) = npo_open.
Proof. reflexivity. Qed.
Example npo_reopened_source : generic_field_expansion npo_env nm_source nmd_rose [(nrs_marker,[])] []
 (tInd npo_ind [] [nrs_head])
 (respecialize_field _ _ _ _ npo_reopening [(nrs_marker,[])] (nef_closed (tInd npo_ind [] [nrs_head]))).
Proof. apply generic_respecialize_field. apply gfe_closed. reflexivity. Defined.
Example npo_tail_allocates_no_copy : nested_field_copy_count npo_open = 1.
Proof. reflexivity. Qed.
Example npo_nested_lists : nested_field_copy_count
 (open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0 (npo_list (npo_list (npo_list npo_active)))) = 3.
Proof. reflexivity. Qed.
Example npo_nested_lists_exposed : nested_active_field_exposed [(nrs_marker,[])]
 (open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0 (npo_list (npo_list (npo_list npo_active)))) = true.
Proof. reflexivity. Qed.
Example npo_parameter_after_self_lifted :
 polynomial_constructor_expand [npo_field false;npo_field true] npo_self []
 (fun depth => open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] depth
   (npv_head nrs_marker [] [tRel 0])) 0 =
 nec_field nm_name Sort.type0 Sort.type0 (nef_active npo_self [] [])
 (nec_field nm_name Sort.type0 Sort.type0 (nef_active nrs_marker [] [tRel 1]) (nec_result [])).
Proof. reflexivity. Qed.
Example npo_zero_not_recovered : open_polynomial_view _ npo_env nm_source npo_catalog [(nrs_marker,[])] 0
 (npv_nested npo_ind [] 0 [] [nrs_head]) = nef_closed (tInd npo_ind [] [nrs_head]).
Proof. reflexivity. Qed.
Fixpoint npo_tower n := match n with 0 => npo_active | S n => npo_list (npo_tower n) end.
Lemma npo_tower_bound n : polynomial_view_copies _ npo_env nm_source npo_catalog (npo_tower n) = n.
Proof.
 induction n as [|n IH]; [reflexivity|].
 change (S (1 * polynomial_view_copies _ npo_env nm_source npo_catalog (npo_tower n)) = S n).
 now rw IH Nat.mul_1_l.
Qed.
Lemma npo_tower_copies n heads shift : nested_field_copy_count
 (open_polynomial_view _ npo_env nm_source npo_catalog heads shift (npo_tower n)) = n.
Proof. rw open_polynomial_view_copies. apply npo_tower_bound. Qed.
Lemma npo_tower_exposed n : forall heads shift, active_headb heads nrs_marker [] = true ->
 nested_active_field_exposed heads
 (open_polynomial_view _ npo_env nm_source npo_catalog heads shift (npo_tower n)) = true.
Proof.
 induction n as [|n IH]; intros heads shift member.
 - cbn. now rw member.
 - set (more := (polynomial_marker npo_env nm_source heads (lift0 shift (parameter_view_term (npo_tower n))),[])::heads).
   change (true && ((nested_active_field_exposed more
     (open_polynomial_view _ npo_env nm_source npo_catalog more shift (npo_tower n)) && (true && true)) && true) = true).
   cbn. rw !andb_true_r. apply IH.
   unfold more, active_headb in *. cbn. now rw member orb_true_r.
Qed.
Definition npo_numbered := option_map (fun p => p.π1) (nested_number_field npo_open [((nrs_marker,[]),0)] 1).
Definition npo_copies := match npo_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition npo_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nm_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nm_target entry.1;nht_instance:=[];nht_prefix:=[]|})) npo_copies.
Definition npo_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) npo_copies.
Definition npo_emitted := map (fun entry => nested_compile_numbered_constructors nm_target [] 0 npo_calls npo_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) npo_copies.
Example npo_numbering_allocates_one : map fst npo_copies = [1].
Proof. reflexivity. Qed.
Example npo_matches_checked_target :
 map (fun body => Some (map cstr_type body.(ind_ctors))) (skipn 1 nmd_rose.(ind_bodies)) = npo_emitted.
Proof. reflexivity. Qed.
(** The generalized source engine also consumes the previous Box certificates. *)
Definition npo_wrapper_catalog ind u uniform := option_map
 (polynomial_of_unary _ nrs_env nm_source ind u uniform) (npvt_catalog ind u uniform).
Definition npo_wrapper_reopening := polynomial_view_reopening _ nrs_env nm_source nrs_tree_block
 npo_wrapper_catalog npvt_recorded.
Definition npo_wrapper_pass := respecialize_field _ _ _ _ npo_wrapper_reopening [] nrs_initial.
Definition npo_wrapper_pass_checked := generic_respecialize_field _ _ _ _ npo_wrapper_reopening _ _ _ _ nrs_initial_checked.
Example npo_wrapper_compatibility : npo_wrapper_pass = npvt_pass.
Proof. reflexivity. Qed.
End Source.
