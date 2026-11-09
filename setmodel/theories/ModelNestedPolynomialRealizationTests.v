(* Distributed under the terms of the MIT license. *)
(** More than List: arbitrary constructor counts, repeated recursive fields,
    parameter fields after recursive fields, and actual catalog emission. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedPolynomialRealization
 NestedFiniteTarget NestedFiniteTargetReading NestedFiniteTargetTests
 NestedPolynomialOpening NestedPolynomialOpeningTests NestedMutualSyntax NestedMutualDeclarations
 NestedMutualDeclarationsTests NestedMutualSyntaxTests NestedRepeatedSpecializationTests
 NestedCompositionalOpening NestedEnvironmentCatalog NestedParameterViews
 NestedExpansionNumbering NestedNumberedCompilation NestedHeadTranslation NestedHeadCaptureSupport.
Module ModelNestedPolynomialRealizationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedPolynomialRealization.ModelNestedPolynomialRealization Z C.
Import L.
Set Default Goal Selector "!".
Section Tests.
Context {cf : checker_flags}.
Definition list_templates := [[];[npo_first;npo_field false]].
Definition list_source_shape : polynomial_source_shape npo_ind npo_block npo_body list_templates.
Proof.
 refine {| pss_parameter_name := nm_name; pss_parameter_sort := Sort.type1 |}; try reflexivity.
 repeat constructor.
Defined.
Theorem list_generic_equivalence Σ (wfΣ : wf Σ) (modeled : env_model Σ)
 (target_declared : declared_minductive Σ nm_target (finite_target nm_target nft_list_families))
 (source_declared : declared_minductive Σ npo_name npo_block) v
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))) :
 finite_completed Σ nm_target v 1 ≡
 g_ind (genv_of Σ.(declarations)) npo_ind [] v [finite_completed Σ nm_target v 0].
Proof.
 eapply (completed_polynomial_equivalence Σ wfΣ modeled nm_target nft_list_families target_declared v valid
  0 1 ltac:(discriminate) _ _ eq_refl eq_refl npo_ind npo_block npo_body list_templates list_source_shape source_declared).
 reflexivity.
Qed.
Definition branching_name : kername := (MPfile [],"PolynomialBranching").
Definition branching_ind := mkInd branching_name 0.
Definition branching_flags := [[];[true];[false;false];[true;false;true;false]].
Fixpoint branching_view flags depth : nested_constructor_view := match flags with
 | [] => ncv_result [tRel depth]
 | parameter::rest => ncv_argument nm_name Sort.type0 Sort.type0
    (if parameter then nfv_constant (tRel depth) else nfv_recursive 0 [tRel depth])
    (branching_view rest (S depth))
 end.
Definition branching_labels : list ident := ["seed";"tip";"fork";"frame"].
Definition branching_body_view :=
 {| nbv_name:="branching";nbv_captures:=[];nbv_indices:=[];nbv_sort:=Sort.type0;
 nbv_elimination:=IntoAny;nbv_relevance:=Relevant;
 nbv_constructors:=combine branching_labels (map (fun fs => branching_view fs 0) branching_flags) |}.
Definition branching_block := nested_declaration_block branching_name Monomorphic_ctx [nmd_parameter] [branching_body_view] [].
Definition branching_body := nested_declaration_body branching_name [] 1 [nmd_parameter] 0 branching_body_view.
Definition branching_templates := map (map npo_field) branching_flags.
Definition branching_source_shape : polynomial_source_shape branching_ind branching_block branching_body branching_templates.
Proof.
 refine {| pss_parameter_name := nm_name; pss_parameter_sort := Sort.type1 |}; try reflexivity.
 repeat constructor.
Defined.
Definition branching_env := (mk_global_env ContextSet.empty [(branching_name,InductiveDecl branching_block)] Retroknowledge.empty,Monomorphic_ctx).
Definition branching_recorded ind := if ind == branching_ind then Some 1 else None.
Definition branching_catalog := environment_catalog branching_env nm_source nrs_tree_block branching_recorded.
Definition branching_open := open_compositional_view _ branching_env nm_source nrs_tree_block branching_catalog
 [(nrs_marker,[])] 0 (npv_nested branching_ind [] 1 [npv_head nrs_marker [] []] []).
Definition branching_numbered := option_map (fun p => p.π1)
 (nested_number_field branching_open [((nrs_marker,[]),0)] 1).
Definition branching_copies := match branching_numbered with Some f => nested_numbered_field_copies f | None => [] end.
Definition branching_target : kername := (MPfile [],"BranchingTarget").
Definition branching_bindings : nested_head_bindings :=
 ((nrs_marker,[]),{|nht_inductive:=mkInd branching_target 0;nht_instance:=[];nht_prefix:=[]|}) ::
 map (fun entry => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
 {|nht_inductive:=mkInd branching_target entry.1;nht_instance:=[];nht_prefix:=[]|})) branching_copies.
Definition branching_calls := map (fun entry => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) branching_copies.
Definition branching_emitted := map (fun entry => nested_compile_numbered_constructors branching_target [] 0
 branching_calls branching_bindings entry.2.(nncopy_marker) entry.2.(nncopy_instance) entry.2.(nncopy_constructors)) branching_copies.
Definition branching_main_output := match branching_numbered with
 | Some f => match nested_compile_numbered_field branching_target [] 0 branching_calls branching_bindings f with
   | Some t => Some [tProd nm_name Sort.type0 Sort.type0 t (tInd (mkInd branching_target 0) [] [])]
   | None => None end
 | None => None end.
Definition branching_outputs := branching_main_output :: branching_emitted.
Definition branching_output_labels := [("tree",["node"]);("branching",branching_labels)].
Definition branching_copy_family := {| ff_name:="branching";ff_constructors := combine branching_labels
 (map (polynomial_references 0 1) branching_templates) |}.
Definition branching_families := [{|ff_name:="tree";ff_constructors:=[("node",[(nm_name,1)])]|};branching_copy_family].
Example branching_read_actual_emission : read_finite_emissions branching_target branching_output_labels branching_outputs = Some branching_families.
Proof. reflexivity. Qed.
Example branching_copy_references : polynomial_copy_shape 0 1 branching_templates branching_copy_family.
Proof. reflexivity. Qed.
Theorem emitted_branching_realization univs retro rest
 (wellformed : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (source_declared : declared_minductive (mk_global_env univs rest retro) branching_name branching_block)
 (fresh : fresh_global branching_target rest) (legal : on_udecl univs Monomorphic_ctx)
 v (valid : satisfies v (global_ext_constraints (mk_global_env univs rest retro,Monomorphic_ctx))) :
 let extended := mk_global_env univs ((branching_target,InductiveDecl (finite_target branching_target branching_families))::rest) retro in
 g_ind (genv_of extended.(declarations)) (mkInd branching_target 1) [] v [] ≡
 g_ind (genv_of extended.(declarations)) branching_ind [] v
   [g_ind (genv_of extended.(declarations)) (mkInd branching_target 0) [] v []].
Proof.
 exact (read_polynomial_realization univs retro rest branching_target branching_output_labels branching_outputs
   branching_families wellformed modeled fresh legal branching_read_actual_emission
   0 1 ltac:(discriminate) _ _ eq_refl eq_refl branching_ind branching_block branching_body
   branching_templates branching_source_shape source_declared branching_copy_references v valid).
Qed.
End Tests.
End ModelNestedPolynomialRealizationTests.
