(* Distributed under the terms of the MIT license. *)
(** An old parameter-alias container is opened at a newly interpreted recursive
    family.  The recursive family is not assumed to be a completed inductive. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedRecursiveOpening
 ModelNestedConstructorParameterLetsTests NestedMutualSyntaxTests NestedMutualDeclarationsTests
 NestedMutualDeclarations NestedGenericHeadCapturesTests NestedUniformInstantiation.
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
 ctx_inst (typing nro_env) [] [nro_actual] (List.rev (subst_instance [] ncp_params)).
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
 typing nro_env [] (tInd (mkInd nm_target 0) [] [nro_actual])
   (tSort (subst_instance_sort [] Sort.type0)).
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
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 0 [nro_actual] ncp_residual)]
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
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 0 [nro_actual] ncp_residual)]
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
