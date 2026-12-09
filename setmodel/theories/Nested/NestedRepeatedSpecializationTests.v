(* Distributed under the terms of the MIT license. *)
(** Revisit the specialized constructors of Rose Tree using the declared Box
    source. The new Box copy points back to the existing Rose marker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedGenericActiveRefinement NestedPositivityExpansion NestedGenericExpansion NestedGenericPositivity NestedGenericMaterialReduction NestedUniformInstantiation
 NestedMutualSyntax NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualSyntaxTests
 NestedExpansionNumbering NestedNumberedCompilation NestedCapturePruning.
Import MetaRocq.SetModel.Nested.NestedGenericActiveRefinement.NestedRepeatedSpecialization MetaRocq.SetModel.Nested.NestedPositivityExpansion.NestedFreshMarkers MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition nrs_rose_name : kername := (MPfile [],"SourceRose").
Definition nrs_rose := mkInd nrs_rose_name 0.
Definition nrs_marker := mkInd (MPfile [],"RoseCopy") 0.
Definition nrs_box := mkInd nm_target 0.
Definition nrs_tree := tInd (mkInd nm_source 0) [] [].
Definition nrs_rose_view :=
 {| nbv_name := "Rose"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tRel 0)) (ncv_result [tRel 1]));
      ("node", ncv_argument nm_name Sort.type0 Sort.type0
       (nfv_constant (tInd nrs_box [] [tInd nrs_rose [] [tRel 0]])) (ncv_result [tRel 1]))] |}.
Definition nrs_rose_block := nested_declaration_block nrs_rose_name Monomorphic_ctx [nmd_parameter] [nrs_rose_view] [].
Definition nrs_rose_body := nested_declaration_body nrs_rose_name [] 1 [nmd_parameter] 0 nrs_rose_view.
Definition nrs_tree_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf",ncv_result []);("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd nrs_rose [] [nrs_tree])) (ncv_result []))] |}.
Definition nrs_tree_block := nested_declaration_block nm_source Monomorphic_ctx [] [nrs_tree_view] [].
Definition nrs_env := (mk_global_env ContextSet.empty
 [(nrs_rose_name,InductiveDecl nrs_rose_block);(nm_target,InductiveDecl nmd_parameter_block)]
 Retroknowledge.empty, Monomorphic_ctx).
Definition nrs_box_body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view.
Definition nrs_head := tInd nrs_marker [] [].
Definition nrs_initial := nef_open nrs_rose [] [nrs_tree] nrs_marker
 [nec_field nm_name Sort.type0 Sort.type0 (nef_recursive 0 []) (nec_result []);
  nec_field nm_name Sort.type0 Sort.type0 (nef_closed (tInd nrs_box [] [nrs_head])) (nec_result [])].
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nrs_initial_checked : generic_field_expansion nrs_env nm_source nrs_tree_block [] []
 (tInd nrs_rose [] [nrs_tree]) nrs_initial.
Proof.
 eapply gfe_open with (container := nrs_rose_block) (body := nrs_rose_body) (nrec := 1).
 - split; [now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - constructor.
 - repeat constructor.
 - constructor.
   + exists (tProd nm_name Sort.type0 Sort.type0 (tRel 0) nrs_head). split.
     * apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
     * rw (nested_generic_constructor_instance_all [] [nrs_tree] nrs_rose_block nrs_rose_body _ ltac:(reflexivity)).
       unfold nested_constructor_instance. rw (closedu_subst_instance [] (tProd nm_name Sort.type0 Sort.type0 (tRel 0) nrs_head) eq_refl).
       apply gce_field; [eapply gfe_recursive; [reflexivity|reflexivity|constructor]|apply gce_result; constructor].
   + constructor; [|constructor].
     exists (tProd nm_name Sort.type0 Sort.type0 (tInd nrs_box [] [nrs_head]) nrs_head). split.
     * apply anc_product.
       -- apply anc_inductive; [discriminate|]. constructor; [apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl])|constructor].
       -- apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
     * rw (nested_generic_constructor_instance_all [] [nrs_tree] nrs_rose_block nrs_rose_body _ ltac:(reflexivity)).
       unfold nested_constructor_instance. rw (closedu_subst_instance [] (tProd nm_name Sort.type0 Sort.type0 (tInd nrs_box [] [nrs_head]) nrs_head) eq_refl).
       apply gce_field; [apply gfe_closed; reflexivity|apply gce_result; constructor].
 - reflexivity.
Defined.

Definition nrs_box_argument t :=
 match t with
 | tInd ind [] [actual] => if ind == nrs_box then Some actual else None
 | _ => None
 end.
Lemma nrs_box_argument_source t actual : nrs_box_argument t = Some actual -> t = tInd nrs_box [] [actual].
Proof.
 destruct t; try discriminate. unfold nrs_box_argument.
 destruct ui; [|discriminate]. destruct args as [|a [|a' args]]; try discriminate.
 destruct (eqb_spec ind nrs_box); [subst|discriminate]. intro same. inversion same. reflexivity.
Qed.
Definition nrs_box_open_view heads actual :=
 let marker := specialization_marker nrs_env.1 nm_source heads [actual] [] in
 nef_open nrs_box [] [actual] marker
   [nec_field nm_name Sort.type0 Sort.type0 (nef_closed (lift0 0 actual)) (nec_result [])].
Definition nrs_open_box heads Γ actual (free : no_block_occ nm_source Γ (tInd nrs_box [] [actual])) :
 generic_field_expansion nrs_env nm_source nrs_tree_block heads Γ (tInd nrs_box [] [actual]) (nrs_box_open_view heads actual).
Proof.
 pose (marker := specialization_marker nrs_env.1 nm_source heads [actual] []).
 pose proof (specialization_marker_correct nrs_env.1 nm_source heads [actual] []) as fresh.
 change (specialization_marker_fresh nrs_env.1 nm_source heads [actual] [] marker) in fresh.
 pose proof (smf_lookup _ _ _ _ _ _ fresh) as missing.
 pose proof (smf_owner _ _ _ _ _ _ fresh) as foreign.
 pose proof (smf_index _ _ _ _ _ _ fresh) as zero.
 pose proof (smf_heads _ _ _ _ _ _ fresh) as fresh_heads.
 pose proof (smf_arguments _ _ _ _ _ _ fresh) as fresh_args.
 assert (actual_free : no_block_occ nm_source Γ actual).
 { unfold no_block_occ in *. cbn in free. move/andP: free=> [/andP [scope _] /andP [_ /andP [absent _]]].
   apply/andP. split; [exact scope|exact absent]. }
 unfold nrs_box_open_view. fold marker.
 eapply gfe_open with (container := nmd_parameter_block) (body := nrs_box_body) (nrec := 1).
 - split; [right; now left|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor.
 - unfold no_block_occ in free. exact (proj1 (andb_prop _ _ free)).
 - exact missing.
 - exact foreign.
 - exact fresh_heads.
 - exact fresh_args.
 - constructor; [|constructor].
   exists (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] [])). split.
   + apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
   + rw (nested_generic_constructor_instance_all [] [actual] nmd_parameter_block nrs_box_body _ ltac:(reflexivity)).
     unfold nested_constructor_instance. rw (closedu_subst_instance [] (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd marker [] [])) eq_refl).
     change (generic_container_expansion nrs_env nm_source nrs_tree_block ((marker,[])::heads) Γ marker []
       (tProd nm_name Sort.type0 Sort.type0 (lift0 0 actual) (tInd marker [] []))
       (nec_field nm_name Sort.type0 Sort.type0 (nef_closed (lift0 0 actual)) (nec_result []))).
     apply gce_field; [apply gfe_closed; now rw lift0_id|apply gce_result; constructor].
 - exact zero.
Defined.

Definition nrs_reopen_view heads t :=
 if active_absent heads t then refine_active_closed heads t else
 match nrs_box_argument t with
 | Some actual => nrs_box_open_view heads actual
 | None => refine_active_closed heads t
 end.
Definition nrs_reopen : generic_reopening generic_reduction_abstraction nrs_env nm_source nrs_tree_block.
Proof.
 refine {| reopening_view := nrs_reopen_view |}.
 intros heads Γ t free. unfold nrs_reopen_view. destruct (active_absent heads t) eqn:inactive.
 - now apply refine_active_closed_checked.
 - destruct (nrs_box_argument t) as [actual|] eqn:shape.
   + apply nrs_box_argument_source in shape. subst t. exact (nrs_open_box heads Γ actual free).
   + now apply refine_active_closed_checked.
Defined.
Definition nrs_pass1 := respecialize_field _ _ _ _ nrs_reopen [] nrs_initial.
Definition nrs_pass1_checked := generic_respecialize_field _ _ _ _ nrs_reopen _ _ _ _ nrs_initial_checked.
Definition nrs_pass2 := respecialize_field _ _ _ _ nrs_reopen [] nrs_pass1.
Definition nrs_pass2_checked := generic_respecialize_field _ _ _ _ nrs_reopen _ _ _ _ nrs_pass1_checked.
Example nrs_initial_hides_nesting : nested_active_field_exposed [] nrs_initial = false.
Proof. reflexivity. Qed.
Example nrs_first_pass_adds_box : nested_field_copy_count nrs_pass1 = 2.
Proof. reflexivity. Qed.
Example nrs_first_pass_still_hidden : nested_active_field_exposed [] nrs_pass1 = false.
Proof. reflexivity. Qed.
Example nrs_second_pass_exposes_all : nested_active_field_exposed [] nrs_pass2 = true.
Proof. reflexivity. Qed.
Example nrs_second_pass_reuses_rose : nested_field_copy_count nrs_pass2 = 2.
Proof. reflexivity. Qed.
Definition nrs_target : kername := (MPfile [],"ThreeFamilies").
Definition nrs_family i := tInd (mkInd nrs_target i) [] [].
Definition nrs_numbered := option_map (fun p => p.π1) (nested_number_field nrs_pass2 [] 0).
Definition nrs_copies := match nrs_numbered with
 | Some f => nested_numbered_field_copies f
 | None => []
 end.
Definition nrs_bindings : nested_head_bindings := map (fun entry =>
 ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
  {| nht_inductive := mkInd nrs_target (1 + entry.1); nht_instance := []; nht_prefix := [] |})) nrs_copies.
(** Both openings use the source's one recorded uniform parameter and occur
    in the empty context, so neither copy needs lexical captures. *)
Definition nrs_calls := map (fun entry =>
 (entry.1, {| ncall_uniform := 1; ncall_mask := [] |})) nrs_copies.
Definition nrs_emitted := map (fun entry => nested_compile_numbered_constructors
 nrs_target [] 1 nrs_calls nrs_bindings entry.2.(nncopy_marker)
 entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) nrs_copies.
Example nrs_numbering_succeeds : isSome nrs_numbered = true.
Proof. reflexivity. Qed.
Example nrs_numbering_allocates_two : map fst nrs_copies = [0;1].
Proof. reflexivity. Qed.
Example nrs_tree_calls_rose : (match nrs_numbered with Some f => nested_compile_numbered_field nrs_target [] 1 nrs_calls nrs_bindings f | None => None end) = Some (nrs_family 1).
Proof. reflexivity. Qed.
Example nrs_actual_copy_emission : nrs_emitted =
 [Some [tProd nm_name Sort.type0 Sort.type0 (nrs_family 0) (nrs_family 1);
        tProd nm_name Sort.type0 Sort.type0 (nrs_family 2) (nrs_family 1)];
  Some [tProd nm_name Sort.type0 Sort.type0 (nrs_family 1) (nrs_family 2)]].
Proof. reflexivity. Qed.
End Source.

Definition nrs_ref i := match i with
 | 0 => nfv_recursive 0 []
 | 1 => nfv_container nrs_rose [] [] [] [] 0
 | S (S copy) => nfv_container nrs_box [] [] [] [] (S copy)
 end.
Definition nrs_arg i := ncv_argument nm_name Sort.type0 Sort.type0 (nrs_ref i) (ncv_result []).
Definition nrs_view name constructors :=
 {| nbv_name := name; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := constructors |}.
Definition nrs_main_view := nrs_view "Tree" [("leaf",ncv_result []);("node",nrs_arg 1)].
Definition nrs_copy_rose_view := nrs_view "RoseTree" [("leaf",nrs_arg 0);("node",nrs_arg 2)].
Definition nrs_copy_box_view := nrs_view "BoxRoseTree" [("box",nrs_arg 1)].
Definition nrs_mutual := nested_declaration_block nrs_target Monomorphic_ctx []
 [nrs_main_view] [nrs_copy_rose_view;nrs_copy_box_view].
Example nrs_assembled_matches_emission {cf : checker_flags} {gc : GuardChecker} :
 map (fun body => Some (map cstr_type body.(ind_ctors))) (skipn 1 nrs_mutual.(ind_bodies)) = nrs_emitted.
Proof. reflexivity. Qed.
