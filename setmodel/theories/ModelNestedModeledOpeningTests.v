(* Distributed under the terms of the MIT license. *)
(** The modeled declaration supplies all source typing and scope evidence.
    Parameter definitions and the nonuniform residual remain observable. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedModeledOpening
 ModelNestedConstructorParameterLetsTests NestedMutualSyntaxTests NestedGenericHeadCapturesTests
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualCheckingTests NestedMutualTypingTests NestedUniformInstantiation.
Lemma nmo_arguments {cf : checker_flags} {gc : GuardChecker} :
 ctx_inst (typing ncp_env) [nested_binder_decl nmd_parameter] [tRel 0]
   (List.rev (subst_instance [] ncp_block.(ind_params))).
Proof.
 constructor; [|constructor; constructor].
 change (typing ncp_env [nested_binder_decl nmd_parameter] (tRel 0) (tSort (subst_instance_sort [] Sort.type0))).
 rw (closedu_subst_instance_univ [] Sort.type0 eq_refl).
 destruct (nmc_parameter_field ncp_env) as [_ [s [typed [[equal relevant]]]]].
 cbn in equal. subst s. exact typed.
Qed.
Lemma nmo_application {cf : checker_flags} {gc : GuardChecker} :
 typing ncp_env [nested_binder_decl nmd_parameter]
   (tInd (mkInd nm_target 0) [] [tRel 0]) (tSort (subst_instance_sort [] Sort.type0)).
Proof.
 eapply type_Ind with (mdecl:=ncp_block) (idecl:=ncp_body).
 - rw nmc_parameter_capture. apply wf_local_c_of_wf_local, nmt_capture_context.
 - exact (proj1 ncp_declared).
 - constructor.
 - exact nmo_arguments.
Qed.
Module ModelNestedModeledOpeningTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedModeledOpening.ModelNestedModeledOpening Z NC.
Import L.
Section Checked.
Context {cf : checker_flags} (wfenv : wf ncp_env.1) (modeled : env_model ncp_env.1)
 (injectivity : DeepTypeCtorInjStatement ncp_env) (heads : DeclarativeNeutralInjectivity ncp_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ncp_env}.
Let g := genv_of ncp_env.1.(declarations).
Example nmo_nonuniform_alias v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 x ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
   [E 0] [E 0] x.
Proof.
 intros hv hE. exact (nested_modeled_generic_opening ncp_env.1 ncp_env.2 wfenv modeled injectivity heads
   nm_target ncp_block ncp_body ngh_self 0 [] [tRel 0] [] [ncp_residual]
   (proj1 ncp_declared) ltac:(left; discriminate) ltac:(constructor)
   ltac:(repeat constructor; discriminate) ltac:(repeat constructor) eq_refl
   (All2_cons ncp_abstract_residual All2_nil) v E x hv hE).
Qed.
Example nmo_uniform_alias v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 x ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 1 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 1 [tRel 0] ncp_block.(ind_params))
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 1 [tRel 0] ngh_abstracted)]
   [] [] x.
Proof.
 intros hv hE. exact (nested_modeled_generic_opening ncp_env.1 ncp_env.2 wfenv modeled injectivity heads
   nm_target ncp_block ncp_body ngh_self 1 [] [tRel 0] [] [ngh_abstracted]
   (proj1 ncp_declared) ltac:(left; discriminate) ltac:(constructor)
   ltac:(repeat constructor; discriminate) ltac:(repeat constructor) eq_refl
   (All2_cons ncp_abstract All2_nil) v E x hv hE).
Qed.
Example nmo_actual_constructor v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 x ∈ E 0 -> ctor_val ncp_body 0 [x] ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]).
Proof.
 intros hv hE member. apply (sndS (nmo_nonuniform_alias v E _ hv hE)).
 exists 0. cbn. exists [x]. split; [reflexivity|]. split.
 - exact (fstS (sndS hE)).
 - split; [exact member|]. split; reflexivity.
Qed.
Example nmo_typed_nonuniform_alias v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v E [nested_binder_decl nmd_parameter] ->
 x ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
   [E 0] [E 0] x.
Proof.
 intros hv hE. exact (nested_typed_generic_opening ncp_env.1 ncp_env.2 wfenv modeled injectivity heads
   [nested_binder_decl nmd_parameter] nm_target ncp_block ncp_body ngh_self 0 [] [tRel 0] [] [ncp_residual]
   (proj1 ncp_declared) ltac:(left; discriminate) ltac:(constructor)
   ltac:(repeat constructor; discriminate) nmo_arguments
   (All2_cons ncp_abstract_residual All2_nil) v E x hv hE).
Qed.
Example nmo_typed_application_alias v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v E [nested_binder_decl nmd_parameter] ->
 x ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
   [E 0] [E 0] x.
Proof.
 intros hv hE. exact (nested_typed_application_opening ncp_env.1 ncp_env.2 wfenv modeled injectivity heads
   [nested_binder_decl nmd_parameter] nm_target ncp_block ncp_body ngh_self 0 [] [tRel 0] [ncp_residual] (tSort (subst_instance_sort [] Sort.type0))
   (proj1 ncp_declared) ltac:(left; discriminate)
   ltac:(repeat constructor; discriminate) nmo_application
   (All2_cons ncp_abstract_residual All2_nil) v E x hv hE).
Qed.
Example nmo_typed_constructor v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v E [nested_binder_decl nmd_parameter] ->
 x ∈ E 0 -> ctor_val ncp_body 0 [x] ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]).
Proof.
 intros hv hE member. apply (sndS (nmo_typed_application_alias v E _ hv hE)).
 exists 0. cbn. exists [x]. split; [reflexivity|]. split.
 - exact (fstS (sndS hE)).
 - split; [exact member|]. split; reflexivity.
Qed.
End Checked.
End ModelNestedModeledOpeningTests.
