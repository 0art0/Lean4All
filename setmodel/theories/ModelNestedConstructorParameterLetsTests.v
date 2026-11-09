(* Distributed under the terms of the MIT license. *)
(** Parameter aliases are checked in the source environment, expanded before
    abstraction, and absent from supplied arguments and constructor values. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCaseInstantiation.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorAbstraction
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedGenericHeadCapturesTests.
Module ParameterAliasHost.
Inductive alias (A : Set) (B := A) : Set := pack : B -> alias A.
End ParameterAliasHost.
Definition ncp_params : context :=
 [vdef nm_name Sort.type1 (tRel 0) (tSort Sort.type0); nested_binder_decl nmd_parameter].
Definition ncp_args : context := [vass nm_name Sort.type0 (tRel 0)].
Definition ncp_ctor : constructor_body :=
 {| cstr_name := "pack"; cstr_args := ncp_args; cstr_indices := []; cstr_arity := 1;
    cstr_type := it_mkProd_or_LetIn (ncp_args ++ ncp_params) Sort.type0
      (tInd (mkInd nm_target 0) [] [tRel 2]) |}.
Definition ncp_body : one_inductive_body :=
 {| ind_name := "alias"; ind_indices := []; ind_sort := Sort.type0;
    ind_type := it_mkProd_or_LetIn ncp_params (Sort.super Sort.type0) (tSort Sort.type0);
    ind_type_sort := it_sort_of_prod ncp_params (Sort.super Sort.type0);
    ind_kelim := Some IntoAny; ind_ctors := [ncp_ctor]; ind_projs := []; ind_relevance := Relevant |}.
Definition ncp_block : mutual_inductive_body :=
 {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1; ind_params := ncp_params; ind_bodies := [ncp_body];
    ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition ncp_env := (mk_global_env ContextSet.empty [(nm_target,InductiveDecl ncp_block)] Retroknowledge.empty,Monomorphic_ctx).
Definition ncp_source := nested_constructor_source nm_target ncp_block ncp_body ncp_ctor.
Example ncp_source_erases_alias : ncp_source =
 tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1]).
Proof. reflexivity. Qed.
Definition ncp_residual := tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd ngh_self [] [tRel 1]).
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition ncp_abstract : abstract_nested_constructor ncp_env (mkInd nm_target 0) ngh_self [] 1
 [tRel 0] [nested_binder_decl nmd_parameter] ncp_source ngh_abstracted.
Proof. apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]). Defined.
Definition ncp_abstract_residual : abstract_nested_constructor ncp_env (mkInd nm_target 0) ngh_self [] 0
 [] [nested_binder_decl nmd_parameter] ncp_source ncp_residual.
Proof. apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]). Defined.
Lemma ncp_declared : declared_constructor ncp_env.1 (mkInd nm_target 0,0) ncp_block ncp_body ncp_ctor.
Proof. split; [split; [now left|reflexivity]|reflexivity]. Qed.
Context {gcc : GuardCheckerCorrect} (wfenv : wf ncp_env.1).
Lemma ncp_typed : ∑ T, typing ncp_env [nested_binder_decl nmd_parameter] ncp_source T.
Proof. exact (nested_declared_constructor_source_typed (Σ:=ncp_env) (wfΣ:=wfenv) nm_target ncp_block ncp_body ncp_ctor 0 ncp_declared). Qed.
End Source.
Module ModelNestedConstructorParameterLetsTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedConstructorAbstraction.ModelNestedConstructorAbstraction Z NC.
Import L.
Section Checked.
Context {cf : checker_flags} (wfenv : wf ncp_env.1) (modeled : env_model ncp_env.1)
 (injectivity : DeepTypeCtorInjStatement ncp_env) (heads : DeclarativeNeutralInjectivity ncp_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ncp_env}.
Let g := genv_of ncp_env.1.(declarations).
Example ncp_checked_fits v E values :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 ctor_fits g (subst_instance_valuation [] v) ncp_block ncp_body [E 0] [] 0 values ↔
 nested_constructor_observation (nested_marker_env g ngh_self (mkInd nm_target 0) [] [tRel 0]
   (subst_env g v [tRel 0] 0 E)) v E (nested_constructor_instance [] [tRel 0] ngh_abstracted) values [].
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_instantiated_abstraction_fits wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2 nm_target ncp_block ncp_body 0 ncp_ctor
   ngh_self 1 [] [tRel 0] ngh_abstracted T).
 - reflexivity.
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - exact ncp_abstract.
 - exact typed.
 - apply genv_of_ok.
 - reflexivity.
 - reflexivity.
 - repeat constructor.
 - reflexivity.
Qed.
Example ncp_residual_fits v E values :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 ctor_fits g (subst_instance_valuation [] v) ncp_block ncp_body [E 0] [] 0 values ↔
 nested_constructor_observation (nested_marker_env g ngh_self (mkInd nm_target 0) [] []
   (subst_env g v [tRel 0] 0 E)) v E (nested_constructor_instance [] [tRel 0] ncp_residual) values [E 0].
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_instantiated_abstraction_fits wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2 nm_target ncp_block ncp_body 0 ncp_ctor
   ngh_self 0 [] [tRel 0] ncp_residual T).
 - reflexivity.
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - exact ncp_abstract_residual.
 - exact typed.
 - apply genv_of_ok.
 - reflexivity.
 - reflexivity.
 - repeat constructor.
 - reflexivity.
Qed.
Example ncp_checked_witness v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) -> x ∈ E 0 ->
 nested_constructor_observation (nested_marker_env g ngh_self (mkInd nm_target 0) [] [tRel 0]
   (subst_env g v [tRel 0] 0 E)) v E (nested_constructor_instance [] [tRel 0] ngh_abstracted) [x] [].
Proof. intros hv hE hx. apply (fstS (ncp_checked_fits v E [x] hv hE)).
 split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity]. Qed.
Example ncp_checked_container v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 x ∈ ind_sem g ncp_block ncp_body [] v [E 0] ↔
 nested_abstracted_constructor_values
   (nested_marker_env g ngh_self (mkInd nm_target 0) [] [tRel 0] (subst_env g v [tRel 0] 0 E)) v E ncp_body
   [nested_constructor_instance [] [tRel 0] ngh_abstracted] [] x.
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_instantiated_container_observation wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2
   nm_target ncp_block ncp_body ngh_self 1 [] [tRel 0] [ngh_abstracted]).
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - apply genv_of_ok.
 - reflexivity.
 - intros [|k] cd found; cbn in found; [|destruct k; discriminate]. inversion found; reflexivity.
 - repeat constructor.
 - reflexivity.
 - constructor; [split; [exact ncp_abstract|exists T; exact typed]|constructor].
 - reflexivity.
Qed.
End Checked.
End ModelNestedConstructorParameterLetsTests.
