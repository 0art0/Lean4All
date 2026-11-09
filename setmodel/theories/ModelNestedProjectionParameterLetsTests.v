(* Distributed under the terms of the MIT license. *)
(** A source parameter alias is observed through its computed substitution. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICContextSubst PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedProjectionParameterLets
 ModelNestedParameterLetsTests ModelNestedConstructorParameterLetsTests
 NestedGenericMaterialCapturesTests NestedUnaryObservations NestedGenericCompilation.
Module ModelNestedProjectionParameterLetsTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedProjectionParameterLets.ModelNestedProjectionParameterLets Z C.
Import L.
Set Default Goal Selector "!".
Theorem defined_parameter_uses_substitution g v E :
 genv_ok g ->
 penv g (subst_instance_valuation [] v) ncp_block (map (interp g v E) npl_actual) 0 ≡
 interp g v E (tRel 0).
Proof.
 intro good. eapply (projected_parameter_substitution g v E [] ncp_block npl_actual npl_substitution 0).
 - exact good.
 - change (context_subst (subst_instance [] npl_params) npl_actual npl_substitution).
   exact (npl_substituted []).
 - reflexivity.
 - cbn; lia.
Qed.
Section ComputedOrigin.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition let_projection_view : unary_observation_view ngp_family_body.
Proof.
 let computed := eval vm_compute in (unary_observation_extract ngp_family_body) in
 lazymatch computed with Some ?view => exact view end.
Defined.
Theorem selected_projection_stable X Y v E :
 genv_ok (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) ->
 genv_ok (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y) ->
 nested_generic_observation_index ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin
   let_projection_view (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block X) v E ≡
 nested_generic_observation_index ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin
   let_projection_view (gAr ngp_env.1.(declarations) ngp_tree ngp_tree_block Y) v E.
Proof.
 intros goodX goodY.
 eapply (nested_generic_projection_substitution_candidates ngp_env ngp_tree ngp_tree_block
   ngp_copy ngp_origin let_projection_view _ X Y v E ngp_projection [] [tRel 1] ngp_sort 0
   [tRel 0; tInd (mkInd ngp_tree 0) [] []]).
 - reflexivity.
 - reflexivity.
 - exact goodX.
 - exact goodY.
 - change (context_subst (subst_instance [] ngp_family_block.(ind_params))
      [tInd (mkInd ngp_tree 0) [] []; tRel 0]
      (mk_ctx_subst (subst_instance [] ngp_family_block.(ind_params))
        [tInd (mkInd ngp_tree 0) [] []; tRel 0])).
   apply mk_ctx_subst_spec. reflexivity.
 - reflexivity.
 - cbn; lia.
 - reflexivity.
Qed.
End ComputedOrigin.
End ModelNestedProjectionParameterLetsTests.
