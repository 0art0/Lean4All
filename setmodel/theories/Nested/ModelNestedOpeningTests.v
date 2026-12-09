(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.ModelNestedJointPositivity.
Require MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests.
Require MetaRocq.SetModel.Nested.NestedRepeatedCheckingTests.
Require MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

(* ---- run 212: merged from ModelNestedRepeatedSpecializationTests.v ---- *)
Module ModelNestedRepeatedSpecializationTests.
(** Repeated source specialization closes the Box(active) covariance gap for
    the checked three-family regression. No foreign-container variance premise
    is used: the actual emitted constructor types are ordinary mutual shapes. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.ModelNestedJointPositivity MetaRocq.SetModel.Nested.NestedRepeatedSpecializationTests MetaRocq.SetModel.Nested.NestedRepeatedCheckingTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedParameterViewsTests.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Module ModelNestedRepeatedSpecializationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivity.ModelNestedJointPositivity Z C.
Import L.
Set Default Goal Selector "!".
Definition repeated_heads : list nesting_head :=
 [(mkInd nrs_target 0,[]);(mkInd nrs_target 1,[]);(mkInd nrs_target 2,[])].
Definition repeated_prefix c := negb (nrs_target == c).
Section Compiled.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition repeated_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nrs_emitted.
Lemma repeated_emitted_check : forallb (joint_constructor_check repeated_prefix repeated_heads 0) repeated_emitted_sources = true.
Proof. reflexivity. Qed.
Lemma repeated_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x,
 joint_observed_values g v E repeated_emitted_sources result x ->
 joint_observed_values g' v E repeated_emitted_sources result x.
Proof.
 intros same grow. apply (joint_checked_values_mono repeated_prefix repeated_heads g g'
   repeated_emitted_sources 0 same grow). exact repeated_emitted_check.
Qed.
(** The structured-parameter opener computes the same target in one revisit.
    Reuse the checked emission theorem rather than assume foreign covariance. *)
Definition parameter_view_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) npvt_emitted.
Lemma parameter_view_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x,
 joint_observed_values g v E parameter_view_emitted_sources result x ->
 joint_observed_values g' v E parameter_view_emitted_sources result x.
Proof.
 unfold parameter_view_emitted_sources. rw npvt_emission_matches.
 exact (repeated_emitted_covariant g g').
Qed.
End Compiled.
Lemma repeated_joint_sources j body : nth_error nrs_mutual.(ind_bodies) j = Some body ->
 All (fun cd => joint_constructor repeated_prefix repeated_heads 0
   (joint_constructor_source (mkInd nrs_target j) [] body cd)) body.(ind_ctors).
Proof.
 destruct j as [|[|[|j]]]; intro found.
 - inversion found; subst. constructor; [|constructor; [|constructor]];
   apply joint_constructor_check_sound; reflexivity.
 - inversion found; subst. constructor; [|constructor; [|constructor]];
   apply joint_constructor_check_sound; reflexivity.
 - inversion found; subst. constructor; [|constructor]; apply joint_constructor_check_sound; reflexivity.
 - destruct j; discriminate.
Qed.
Theorem repeated_block_operator_monotone g R S : vfam_le R S ->
 vfam_le (blockΨ g nrs_target nrs_mutual R) (blockΨ g nrs_target nrs_mutual S).
Proof.
 apply (joint_block_monotone g nrs_target nrs_mutual repeated_heads); [reflexivity|].
 exact repeated_joint_sources.
Qed.
End ModelNestedRepeatedSpecializationTests.
End ModelNestedRepeatedSpecializationTests.

(* ---- run 212: host file ModelNestedOpeningTests.v ---- *)
(** The modeled declaration supplies all source typing and scope evidence.
    Parameter definitions and the nonuniform residual remain observable. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedModeledOpening
 NestedGenericHeadCapturesTests NestedMutualSyntaxTests
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedCapturePruningTests NestedUniformInstantiation.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelNestedConstructorParameterLetsTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualTypingTests.
Lemma nmo_arguments {cf : checker_flags} {gc : GuardChecker} :
 ctx_inst (typing ncp_env) [nested_binder_decl nmd_parameter] [tRel 0]
   (List.rev ncp_block.(ind_params)@[[]]).
Proof.
 constructor; [|constructor; constructor].
 change (typing ncp_env [nested_binder_decl nmd_parameter] (tRel 0) (tSort (subst_instance_sort [] Sort.type0))).
 rw (closedu_subst_instance_univ [] Sort.type0 eq_refl).
 destruct (nmc_parameter_field ncp_env) as [_ [s [typed [[equal relevant]]]]].
 cbn in equal. subst s. exact typed.
Qed.
Lemma nmo_application {cf : checker_flags} {gc : GuardChecker} :
 ncp_env ⨾ [nested_binder_decl nmd_parameter] ⊢
   tInd (mkInd nm_target 0) [] [tRel 0] : tSort (subst_instance_sort [] Sort.type0).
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
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
 x ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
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
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
 x ∈ interp g v E (tInd (mkInd nm_target 0) [] [tRel 0]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 1 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 1 [tRel 0] ncp_block.(ind_params))
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 1 [tRel 0] ngh_abstracted)]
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
 sat_ctx g v (subst_env g v [tRel 0] 0 E) [nested_binder_decl nmd_parameter]@[[]] ->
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
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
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
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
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

(* ---- run 211: merged from ModelNestedRecursiveOpeningTests.v ---- *)
(** An old parameter-alias container is opened at a newly interpreted recursive
    family.  The recursive family is not assumed to be a completed inductive. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedRecursiveOpening
 NestedGenericHeadCapturesTests NestedMutualSyntaxTests NestedMutualDeclarationsTests
 NestedMutualDeclarations NestedUniformInstantiation.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelNestedConstructorParameterLetsTests.
Definition nro_stage := mk_global_env ncp_env.1.(universes)
 ((nm_source, InductiveDecl (arities_decl nmd_rose)) :: ncp_env.1.(declarations)) ncp_env.1.(retroknowledge).
Definition nro_env := (nro_stage,Monomorphic_ctx).
Definition nro_actual := tInd (mkInd nm_source 0) [] [].
Lemma nro_new_fresh : fresh_global nm_source ncp_env.1.(declarations).
Proof. repeat constructor; discriminate. Qed.
Lemma nro_marker_fresh : fresh_global ngh_self.(inductive_mind) nro_stage.(declarations).
Proof. repeat constructor; discriminate. Qed.
Lemma nro_abstraction {cf : checker_flags} :
 abstract_nested_constructor nro_env (mkInd nm_target 0) ngh_self [] 0
 [] (smash_context [] ncp_params) (nested_constructor_source nm_target ncp_block ncp_body ncp_ctor) ncp_residual.
Proof.
 change (abstract_nested_constructor nro_env (mkInd nm_target 0) ngh_self [] 0 [] (smash_context [] ncp_params) ncp_source ncp_residual).
 rw ncp_source_erases_alias. eapply anc_product.
 - apply anc_closed; reflexivity.
 - apply anc_recursive; [cbn; constructor|constructor; [constructor; reflexivity|constructor]].
Qed.
Lemma nro_arguments {cf : checker_flags} {gc : GuardChecker} :
 ctx_inst (typing nro_env) [] [nro_actual] (List.rev ncp_params@[[]]).
Proof.
 constructor; [|constructor; constructor].
 eapply type_Ind with (mdecl:=arities_decl nmd_rose)
   (idecl:=arities_body (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view)).
 - constructor.
 - split; [left; reflexivity|reflexivity].
 - constructor.
 - constructor.
Qed.
Lemma nro_application {cf : checker_flags} {gc : GuardChecker} :
 nro_env ⨾ [] ⊢ tInd (mkInd nm_target 0) [] [nro_actual] :
   tSort (subst_instance_sort [] Sort.type0).
Proof.
 eapply type_Ind with (mdecl:=ncp_block) (idecl:=ncp_body).
 - constructor.
 - split; [right; left; reflexivity|reflexivity].
 - constructor.
 - exact nro_arguments.
Qed.
Module ModelNestedRecursiveOpeningTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedRecursiveOpening.ModelNestedRecursiveOpening Z NC.
Import L.
Definition nro_family : vfam := fun _ _ _ x => x ≡ ∅.
Lemma nro_family_invariant : vfam_inv nro_family.
Proof. intros v v' _ i args x member. exact member. Qed.
Definition nro_interpretation := gAr ncp_env.1.(declarations) nm_source nmd_rose nro_family.
Example nro_recursive_value v E : ∅ ∈ interp nro_interpretation v E nro_actual.
Proof. cbn. apply ZFincomp. split; [apply empty_in_univ|reflexivity]. Qed.
Example nro_empty_family v E :
 interp (gAr ncp_env.1.(declarations) nm_source nmd_rose (fun _ _ _ _ => FalseS)) v E nro_actual ≡ ∅.
Proof.
 apply ZFext; intros x member; [apply ZFincomp in member; destruct member as [_ impossible]; destruct impossible|].
 destruct (ZFinempty _ member).
Qed.
Section Checked.
Context {cf : checker_flags} (wfbase : wf ncp_env.1) (modeled : env_model ncp_env.1)
 (wfstage : wf nro_stage) (stage_model : env_model nro_stage)
 (injectivity : DeepTypeCtorInjStatement nro_env) (heads : DeclarativeNeutralInjectivity nro_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn nro_env}.
Lemma nro_small u v j body args :
 consistent_instance_ext nro_env nmd_rose.(ind_universes) u ->
 satisfies v (global_ext_constraints nro_env) -> nth_error nmd_rose.(ind_bodies) j = Some body ->
 Sort.is_propositional body.(ind_sort) = false ->
 pars_fit nro_interpretation nmd_rose (subst_instance_valuation u v) args ->
 fib (bbnd nmd_rose (subst_instance_valuation u v)) (nro_family (subst_instance_valuation u v)) j args ∈
   𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros _ _ _ _ _. apply sub_oneS_in_univ. intros x member.
 apply ZFincomp in member. apply in_oneS. exact (sndS member).
Qed.
Example nro_old_container_realized v args :
 satisfies v (global_ext_constraints nro_env) ->
 pars_fit nro_interpretation ncp_block (subst_instance_valuation [] v) args ->
 nro_interpretation.(g_ind) (mkInd nm_target 0) [] v args ≡ ind_sem nro_interpretation ncp_block ncp_body [] v args.
Proof.
 exact (nested_recursive_container_realized ncp_env.1.(universes) ncp_env.1.(retroknowledge)
   nm_source nmd_rose ncp_env.1.(declarations) Monomorphic_ctx nro_new_fresh modeled nro_family
   nm_target ncp_block ncp_body [] (proj1 ncp_declared) ltac:(left; discriminate) ltac:(constructor) v args).
Qed.
Example nro_opening_at_recursive_family v E x :
 satisfies v (global_ext_constraints nro_env) ->
 x ∈ interp nro_interpretation v E (tInd (mkInd nm_target 0) [] [nro_actual]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment nro_interpretation nm_target ncp_block ngh_self 0 [] [nro_actual] v E)
   v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [nro_actual] ncp_params)
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 0 [nro_actual] ncp_residual)]
   [interp nro_interpretation v E nro_actual] [interp nro_interpretation v E nro_actual] x.
Proof.
 intro hv.
 exact (nested_recursive_generic_opening ncp_env.1.(universes) ncp_env.1.(retroknowledge)
   nm_source nmd_rose ncp_env.1.(declarations) Monomorphic_ctx wfbase nro_new_fresh modeled nro_family
   wfstage stage_model injectivity heads nro_family_invariant nro_small
   [] nm_target ncp_block ncp_body ngh_self 0 [] [nro_actual] [] [ncp_residual]
   (proj1 ncp_declared) ltac:(left; discriminate) ltac:(constructor) nro_marker_fresh nro_arguments
   (All2_cons nro_abstraction All2_nil) v E x hv ttS).
Qed.
Example nro_typed_application v E x :
 satisfies v (global_ext_constraints nro_env) ->
 x ∈ interp nro_interpretation v E (tInd (mkInd nm_target 0) [] [nro_actual]) ↔
 nested_generic_observed_values
   (nested_actual_marker_environment nro_interpretation nm_target ncp_block ngh_self 0 [] [nro_actual] v E)
   v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [nro_actual] ncp_params)
     ncp_body.(ind_sort)@[[]] (nested_uniform_instance [] 0 [nro_actual] ncp_residual)]
   [interp nro_interpretation v E nro_actual] [interp nro_interpretation v E nro_actual] x.
Proof.
 intro hv.
 exact (nested_recursive_application_opening ncp_env.1.(universes) ncp_env.1.(retroknowledge)
   nm_source nmd_rose ncp_env.1.(declarations) Monomorphic_ctx wfbase nro_new_fresh modeled nro_family
   wfstage stage_model injectivity heads nro_family_invariant nro_small
   [] nm_target ncp_block ncp_body ngh_self 0 [] [nro_actual] [ncp_residual] (tSort (subst_instance_sort [] Sort.type0))
   (proj1 ncp_declared) ltac:(left; discriminate) nro_marker_fresh nro_application
   (All2_cons nro_abstraction All2_nil) v E x hv ttS).
Qed.
Example nro_constructor_at_recursive_family v E :
 satisfies v (global_ext_constraints nro_env) ->
 ctor_val ncp_body 0 [∅] ∈ interp nro_interpretation v E (tInd (mkInd nm_target 0) [] [nro_actual]).
Proof.
 intro hv. apply (sndS (nro_opening_at_recursive_family v E _ hv)).
 exists 0, [∅]. split; [reflexivity|]. cbn.
 split.
 - apply sub_oneS_in_univ. intros x member. apply ZFincomp in member.
   apply in_oneS. exact (sndS member).
 - split; [apply ZFincomp; split; [apply empty_in_univ|reflexivity]|].
   split; reflexivity.
Qed.
End Checked.
End ModelNestedRecursiveOpeningTests.

(* ---- run 211: merged from ModelNestedUnitArityTests.v ---- *)
(** Source checking supplies stage soundness and constructor-shape smallness.
    No generated-body typing, candidate-family invariant or smallness premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedComparisonRecursiveOpening
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests.
Module ModelNestedUnitArityTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedComparisonRecursiveOpening.ModelNestedComparisonRecursiveOpening Z C.
Import L.
Section Source.
Context {cf : checker_flags} univs retro rest
 (wfbase : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global nm_target rest)
 (legal : on_udecl univs nmd_rose.(ind_universes)).
Let base := mk_global_env univs rest retro.
Let stage := mk_global_env univs ((nm_target,InductiveDecl (arities_decl nmd_rose))::rest) retro.
Let checked := nmc_rose_checked (base,nmd_rose.(ind_universes)).
Definition rose_stage_model : wf stage × env_model stage :=
 nested_checked_arity_stage univs retro nm_target nmd_rose rest wfbase fresh modeled legal checked.
Definition rose_unit_typing_sound φ :=
 nested_checked_unit_arity_sound univs retro nm_target nmd_rose rest
 wfbase fresh modeled legal checked φ.
Let body := nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view.
Let ctor := nested_declaration_constructor nm_target [] 1 [] 0 Sort.type0 ("node",nm_node).
Theorem rose_node_scoped :
 tclosed (fun _ => true) 0 (ptel nmd_rose) /\
 tclosed (fun _ => true) #|nmd_rose.(ind_params)| (ctel ctor) /\
 forallb (wfm (fun _ => true) (#|ctel ctor| + #|nmd_rose.(ind_params)|)) ctor.(cstr_indices).
Proof.
 exact (nested_checked_constructor_scoped univs retro nm_target nmd_rose rest
   wfbase fresh modeled legal checked 0 body 0 ctor eq_refl eq_refl).
Qed.
Theorem rose_unit_node_shapes v E :
 satisfies v (global_ext_constraints (stage,Monomorphic_ctx)) ->
 tset (gAr rest nm_target nmd_rose nested_unit_family) v (List.rev ctor.(cstr_args)) E ∈
   𝕍 (lvl v Sort.type0).
Proof.
 intros hv. refine (nested_checked_unit_constructor_small univs retro nm_target nmd_rose rest
   wfbase fresh modeled legal checked 0 body 0 ctor eq_refl eq_refl v E hv eq_refl _).
 constructor.
Qed.
End Source.
End ModelNestedUnitArityTests.

(* ---- run 211: merged from ModelNestedCompositionalOpeningTests.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory
 NestedGenericHeadCapturesTests NestedRepeatedSpecializationTests NestedRepeatedCheckingTests.
Import ModelNestedOpeningTests.ModelNestedRepeatedSpecializationTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedCompositionalOpeningTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedEnvironmentCatalogTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedSourceExtractionTests.
From Stdlib Require Import ssreflect.
Module ModelNestedCompositionalOpeningTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedRepeatedSpecializationTests.ModelNestedRepeatedSpecializationTests Z C.
Import L.
Set Default Goal Selector "!".
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition compositional_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nco_emitted.
Lemma compositional_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E compositional_emitted_sources result x ->
 joint_observed_values g' v E compositional_emitted_sources result x.
Proof.
 unfold compositional_emitted_sources. rw nco_matches_checked_emission.
 exact (repeated_emitted_covariant g g').
Qed.
Definition extracted_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nse_emitted.
Lemma extracted_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E extracted_emitted_sources result x ->
 joint_observed_values g' v E extracted_emitted_sources result x.
Proof.
 unfold extracted_emitted_sources. rw nse_extracted_emission_matches.
 exact (compositional_emitted_covariant g g').
Qed.
Definition catalog_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nec_emitted.
Lemma catalog_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E catalog_emitted_sources result x ->
 joint_observed_values g' v E catalog_emitted_sources result x.
Proof.
 unfold catalog_emitted_sources. rw nec_emission_matches.
 exact (compositional_emitted_covariant g g').
Qed.
(** The emitted constructor metadata agrees with [nrs_mutual], whose full
    checking/supportedness and actual block monotonicity are already proved. *)
End Source.
End ModelNestedCompositionalOpeningTests.

(* ---- run 211: merged from ModelNestedPolynomialOpeningTests.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointPositivityTests
 NestedGenericHeadCapturesTests NestedMutualDeclarationsTests NestedMutualSyntaxTests NestedCapturePruningTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests MetaRocq.SetModel.Nested.NestedCapturePruningTests.NestedMutualCheckingTests.
From Stdlib Require Import ssreflect.
Module ModelNestedPolynomialOpeningTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivityTests.ModelNestedJointPositivityTests Z C.
Import L.
Set Default Goal Selector "!".
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition polynomial_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) npo_emitted.
Lemma polynomial_emitted_check :
 forallb (joint_constructor_check (fun name => negb (nm_target == name)) rose_joint_heads 0) polynomial_emitted_sources.
Proof. reflexivity. Qed.
Lemma polynomial_emitted_covariant g g' :
 genv_agree (fun name => negb (nm_target == name)) g g' ->
 (forall ind u, In (ind,u) rose_joint_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E polynomial_emitted_sources result x ->
 joint_observed_values g' v E polynomial_emitted_sources result x.
Proof.
 intros same grow. apply (joint_checked_values_mono _ rose_joint_heads g g' polynomial_emitted_sources 0 same grow).
 exact polynomial_emitted_check.
Qed.
(** [npo_matches_checked_target] identifies these emitted sources with the list
    body of [nmd_rose]. Its full production checking theorem is
    [nmc_rose_checked]; [rose_block_operator_monotone] covers the actual block. *)
End Source.
End ModelNestedPolynomialOpeningTests.
