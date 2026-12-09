(* Distributed under the terms of the MIT license. *)
(** Exact constructor witnesses, including defined fields and result indices.
    The abstraction regression obtains source typing from a checked box. *)
From Stdlib Require Import ssreflect Logic.StrictProp.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorAbstraction
 NestedGenericHeadCapturesTests NestedMutualSyntaxTests NestedMutualDeclarations
 NestedMutualDeclarationsTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.ModelNestedAbstractionTests.
Definition nca_let_body := tLetIn nm_name Sort.type0 (tRel 0) (tRel 1)
 (tInd (mkInd nm_target 0) [] [tRel 2]) (tSort Sort.type0).
Definition nca_with_definition := tProd nm_name Sort.type0 Sort.type0 (tRel 0) nca_let_body.
Module ModelNestedConstructorAbstractionTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedConstructorAbstraction.ModelNestedConstructorAbstraction Z NC.
Import L.
Set Default Goal Selector "!".
Example nca_defined_field_not_consumed g v A x : x ∈ A ->
 nested_constructor_observation g v (scons A (fun _ => ∅)) nca_with_definition [x] [A].
Proof. intro hx. split; [exact hx|]. split; reflexivity. Qed.
Example nca_defined_field_not_encoded g v A x y :
 nested_constructor_observation g v (scons A (fun _ => ∅)) nca_with_definition [x;y] [A] -> FalseS.
Proof.
 intros [_ [empty _]]. exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end)
   (sym (fequal (@List.length ZFSet) empty)) ttS).
Qed.
Example nca_result_parameter_retained g v A B x :
 nested_constructor_observation g v (scons A (fun _ => ∅)) nca_with_definition [x] [B] -> A ≡ B.
Proof. intros [_ [_ indices]]. exact (fequal (fun xs => nth 0 xs ∅) indices). Qed.
Example nca_zeta_observation (Σ : global_env_ext) (Γ : context) g v E values result :
 nested_constructor_observation g v E nca_let_body values result ↔
 nested_constructor_observation g v E (tInd (mkInd nm_target 0) [] [tRel 1]) values result.
Proof.
 apply (nested_observation_step Σ Γ (mkInd nm_target 0) nca_let_body
   (tInd (mkInd nm_target 0) [] [tRel 1])); repeat constructor.
Qed.
Example nca_telescope_fit g v A x : x ∈ A ->
 (#|[x]| ≡ context_assumptions [vass nm_name Sort.type0 (tRel 0); vdef nm_name Sort.type0 (tRel 0) (tRel 1)] ∧
 tsat g v [vass nm_name Sort.type0 (tRel 0); vdef nm_name Sort.type0 (tRel 0) (tRel 1)]
   (scons A (fun _ => ∅)) [x] ∧
 map (interp g v (tenv g v [vass nm_name Sort.type0 (tRel 0); vdef nm_name Sort.type0 (tRel 0) (tRel 1)]
   (scons A (fun _ => ∅)) [x])) [tRel 2] ≡ [A]).
Proof.
 intro hx. apply (fstS (nested_observation_telescope g v
   [vass nm_name Sort.type0 (tRel 0); vdef nm_name Sort.type0 (tRel 0) (tRel 1)]
   Sort.type0 (mkInd nm_target 0) [] [tRel 2] (scons A (fun _ => ∅)) [x] [A])).
 exact (nca_defined_field_not_consumed g v A x hx).
Qed.
Section Checked.
Context {cf : checker_flags} (wfenv : wf ngh_env.1) (modeled : env_model ngh_env.1)
 (injectivity : DeepTypeCtorInjStatement ngh_env) (heads : DeclarativeNeutralInjectivity ngh_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ngh_env}.
Example nca_checked_box v E values result : satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v E [nested_binder_decl nmd_parameter] ->
 nested_constructor_observation (genv_of ngh_env.1.(declarations)) v E nab_source values (E 0 :: result) ↔
 nested_constructor_observation
   (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0] E)
   v E ngh_abstracted values result.
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_modeled_constructor_abstraction ngh_env wfenv modeled injectivity heads
   (mkInd nm_target 0) ngh_self [] 1 [tRel 0] _ nab_source ngh_abstracted T).
 - repeat constructor; discriminate.
 - exact nab_abstract.
 - exact typed.
 - repeat constructor.
Qed.
Example nca_checked_box_witness v E x : satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v E [nested_binder_decl nmd_parameter] ->
 x ∈ E 0 ->
 nested_constructor_observation
   (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0] E)
   v E ngh_abstracted [x] [].
Proof.
 intros hv hE hx. apply (fstS (nca_checked_box v E [x] [] hv hE)).
 split; [exact hx|]. split; reflexivity.
Qed.
Example nca_existing_ctor_fits v A values indices :
 satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v
   (penv (genv_of ngh_env.1.(declarations)) v nmd_parameter_block [A]) nmd_parameter_block.(ind_params) ->
 ctor_fits (genv_of ngh_env.1.(declarations)) v nmd_parameter_block ngh_body [A] indices 0 values ↔
 nested_constructor_observation
   (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0]
     (penv (genv_of ngh_env.1.(declarations)) v nmd_parameter_block [A])) v
   (penv (genv_of ngh_env.1.(declarations)) v nmd_parameter_block [A]) ngh_abstracted values indices.
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_constructor_abstraction_fits (Σ:=ngh_env) wfenv injectivity heads _
   (sound_in ngh_env.1 ngh_env.2 ngh_env.1 modeled wfenv eq_refl).2
   nm_target nmd_parameter_block ngh_body 0 nab_constructor ngh_self 1 ngh_abstracted T).
 - repeat constructor.
 - reflexivity.
 - repeat constructor; discriminate.
 - exact nab_abstract.
 - exact typed.
 - reflexivity.
Qed.
Example nca_existing_residual_fits v A values indices :
 satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v
   (penv (genv_of ngh_env.1.(declarations)) v nmd_parameter_block [A]) nmd_parameter_block.(ind_params) ->
 ctor_fits (genv_of ngh_env.1.(declarations)) v nmd_parameter_block ngh_body [A] indices 0 values ↔
 nested_constructor_observation
   (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] []
     (penv (genv_of ngh_env.1.(declarations)) v nmd_parameter_block [A])) v
   (penv (genv_of ngh_env.1.(declarations)) v nmd_parameter_block [A])
   (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd ngh_self [] [tRel 1])) values (A :: indices).
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_constructor_abstraction_fits (Σ:=ngh_env) wfenv injectivity heads _
   (sound_in ngh_env.1 ngh_env.2 ngh_env.1 modeled wfenv eq_refl).2
   nm_target nmd_parameter_block ngh_body 0 nab_constructor ngh_self 0 _ T).
 - repeat constructor.
 - reflexivity.
 - repeat constructor; discriminate.
 - apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
 - exact typed.
 - reflexivity.
Qed.
Example nca_instantiated_box v E values result :
 satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v
   (subst_env (genv_of ngh_env.1.(declarations)) v [tRel 0] 0 E)
   [nested_binder_decl nmd_parameter]@[[]] ->
 nested_constructor_observation (genv_of ngh_env.1.(declarations)) v E
   (nested_constructor_instance [] [tRel 0] nab_source) values (E 0 :: result) ↔
 nested_constructor_observation
   (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0]
     (subst_env (genv_of ngh_env.1.(declarations)) v [tRel 0] 0 E)) v E
   (nested_constructor_instance [] [tRel 0] ngh_abstracted) values result.
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_declared_constructor_observation (Σ:=ngh_env) wfenv injectivity heads _
   (sound_in ngh_env.1 ngh_env.2 ngh_env.1 modeled wfenv eq_refl).2
   (mkInd nm_target 0) ngh_self 1 ltac:(repeat constructor; discriminate)
   nm_target (InductiveDecl nmd_parameter_block) [] [tRel 0]
   [nested_binder_decl nmd_parameter] nab_source ngh_abstracted T [] [tRel 0]).
 - reflexivity.
 - constructor.
 - exact nab_abstract.
 - exact typed.
 - repeat constructor.
 - repeat constructor.
Qed.
Example nca_existing_container v A x :
 satisfies (subst_instance_valuation [] v) (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) (subst_instance_valuation [] v)
   (penv (genv_of ngh_env.1.(declarations)) (subst_instance_valuation [] v) nmd_parameter_block [A]) nmd_parameter_block.(ind_params) ->
 x ∈ ind_sem (genv_of ngh_env.1.(declarations)) nmd_parameter_block ngh_body [] v [A] ↔
 nested_abstracted_constructor_values
   (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0]
     (penv (genv_of ngh_env.1.(declarations)) (subst_instance_valuation [] v) nmd_parameter_block [A]))
   (subst_instance_valuation [] v)
   (penv (genv_of ngh_env.1.(declarations)) (subst_instance_valuation [] v) nmd_parameter_block [A])
   ngh_body [ngh_abstracted] [] x.
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_abstraction_container_observation (Σ:=ngh_env) wfenv injectivity heads _
   (sound_in ngh_env.1 ngh_env.2 ngh_env.1 modeled wfenv eq_refl).2
   nm_target nmd_parameter_block ngh_body ngh_self 1 [ngh_abstracted]
   ltac:(repeat constructor) ltac:(repeat constructor; discriminate)
   ltac:(constructor; [split; [exact nab_abstract|exists T; exact typed]|constructor]) [] v [A] [] x).
 - reflexivity.
 - reflexivity.
Qed.
End Checked.
End ModelNestedConstructorAbstractionTests.
