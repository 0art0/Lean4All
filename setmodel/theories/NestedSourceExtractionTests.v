(* Distributed under the terms of the MIT license. *)
(** Constructor views and abstraction proofs come from original source
    metadata. The tests deliberately include shapes outside the reader. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedSourceExtraction NestedCompositionalOpening
 NestedCompositionalOpeningTests NestedPolynomialOpeningTests NestedPolynomialOpening
 NestedParameterViewsTests NestedRepeatedSpecializationTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedGenericHeadCapturesTests NestedGenericPositivity NestedPositivityExpansion
 NestedExpansionNumbering NestedNumberedCompilation NestedHeadTranslation NestedHeadCaptureSupport.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nse_list_fields := [
 {|nsf_name:=nm_name; nsf_sort:=Sort.type0; nsf_result_sort:=Sort.sort_of_product Sort.type0 Sort.type0; nsf_recipe:=nsr_parameter|};
 nco_field nsr_self].
Example nse_read_list : read_source_templates (fun _ => None) nm_source npo_ind npo_block npo_body npo_body.(ind_ctors) =
 Some [[];nse_list_fields].
Proof. reflexivity. Qed.
Example nse_read_rose : read_source_templates npvt_recorded nm_source nrs_rose nrs_rose_block nrs_rose_body nrs_rose_body.(ind_ctors) =
 Some [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Proof. reflexivity. Qed.
Example nse_read_box : read_source_templates (fun _ => None) nm_source nrs_box nmd_parameter_block ngh_body ngh_body.(ind_ctors) =
 Some [[nco_field nsr_parameter]].
Proof. reflexivity. Qed.
Example nse_no_nonuniform_self : read_source_recipe npvt_recorded nrs_rose 1 (tInd nrs_rose [] [tRel 0]) = None.
Proof. reflexivity. Qed.
Example nse_no_negative_field : read_source_recipe npvt_recorded nrs_rose 0
 (tProd nm_name Sort.type0 Sort.type0 (tInd nrs_rose [] [tRel 0]) (tRel 1)) = None.
Proof. reflexivity. Qed.
Example nse_no_larger_prefix : read_source_recipe (fun _ => Some 0) nrs_rose 0
 (tInd nrs_box [] [tInd nrs_rose [] [tRel 0]]) = None.
Proof. reflexivity. Qed.
Example nse_no_undeclared_nested_view : read_source_recipe (fun _ => None) nrs_rose 0
 (tInd nrs_box [] [tInd nrs_rose [] [tRel 0]]) = None.
Proof. reflexivity. Qed.
Example nse_no_unhandled_mutual_head : read_source_recipe npvt_recorded nrs_rose 0
 (tInd (mkInd nrs_rose.(inductive_mind) 1) [] [tRel 0]) = None.
Proof. reflexivity. Qed.
Example nse_no_preceding_field_as_parameter : read_source_recipe npvt_recorded nrs_rose 2 (tRel 0) = None.
Proof. reflexivity. Qed.
Example nse_no_indexed_result : read_source_constructor npvt_recorded nrs_rose 0
 (tInd nrs_rose [] [tRel 0;tRel 0]) = None.
Proof. reflexivity. Qed.
Section Sources.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nse_list_source uniform : option (compositional_parameter_source generic_reduction_abstraction npo_env nm_source npo_ind [] uniform).
Proof.
 refine (read_compositional_source npo_env (fun _ => None) nm_source npo_ind uniform npo_block npo_body _ _ _ _ _ _ _ _ _ _).
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
Defined.
Example nse_list_source_found : option_map (cps_templates _ _ _ _ _ _) (nse_list_source 1) = Some [[];nse_list_fields].
Proof. reflexivity. Qed.
Example nse_source_zero_not_recovered : nse_list_source 0 = None.
Proof. reflexivity. Qed.
Definition nse_rose_source : option (compositional_parameter_source generic_reduction_abstraction nrs_env nm_source nrs_rose [] 1).
Proof.
 refine (read_compositional_source nrs_env npvt_recorded nm_source nrs_rose 1 nrs_rose_block nrs_rose_body _ _ _ _ _ _ _ _ _ _).
 all: try reflexivity.
 - split; [now left|reflexivity].
 - discriminate.
Defined.
Example nse_rose_source_found : option_map (cps_templates _ _ _ _ _ _) nse_rose_source =
 Some [[nco_field nsr_parameter];[nco_field (nsr_apply nrs_box [] 1 nsr_self)]].
Proof. reflexivity. Qed.
Definition nse_open := option_map (fun source =>
 cco_run _ _ _ _ _ _ _ (compositional_operator _ nrs_env nm_source nrs_tree_block nco_box_catalog _ _ _ source)
   [(nrs_marker,[])] nrs_head (fun _ _ => nef_active nrs_marker [] [])) nse_rose_source.
Example nse_extracted_open_matches : nse_open = Some nco_open.
Proof. reflexivity. Qed.
Definition nse_numbered := match nse_open with
 | Some expanded => option_map (fun p => p.π1) (nested_number_field expanded [((nrs_marker,[]),0)] 1)
 | None => None end.
Definition nse_copies := match nse_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition nse_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd nrs_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd nrs_target entry.1;nht_instance:=[];nht_prefix:=[]|})) nse_copies.
Definition nse_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) nse_copies.
Definition nse_emitted := map (fun entry => nested_compile_numbered_constructors nrs_target [] 0 nse_calls nse_bindings
 entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) nse_copies.
Example nse_extracted_emission_matches : nse_emitted = nco_emitted.
Proof. reflexivity. Qed.
End Sources.
