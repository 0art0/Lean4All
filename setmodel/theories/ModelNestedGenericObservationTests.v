(* Distributed under the terms of the MIT license. *)
(** Residual indices are supplied to the generic telescope but are not encoded
    as source constructor fields. Their domain and result constraints remain. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedGenericObservation
 NestedUniformInstantiation NestedUniformInstantiationTests NestedMutualSyntaxTests
 NestedGenericHeadCapturesTests ModelNestedConstructorParameterLetsTests NestedMutualDeclarations NestedMutualDeclarationsTests.
Definition ngo_source := tProd nm_name Sort.type0 Sort.type0 (tRel 1)
 (tInd ngh_self [] [tRel 1;tRel 2]).
Definition ngo_call := it_mkProd_or_LetIn
 (nested_uniform_context [] 1 [tRel 1;tRel 0] nui_parameters) Sort.type0
 (nested_uniform_instance [] 1 [tRel 1;tRel 0] ngo_source).
Lemma ngo_shape : nested_constructor_telescope ngh_self ngo_source.
Proof. repeat constructor. Qed.
Module ModelNestedGenericObservationTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedGenericObservation.ModelNestedGenericObservation Z NC.
Import L.
Set Default Goal Selector "!".
Example ngo_residual_and_field g v A x y : x ∈ A -> y ∈ A ->
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y] [x;A].
Proof. intros hx hy. split; [exact hx|]. split; [exact hy|]. split; reflexivity. Qed.
Example ngo_residual_required g v A x y :
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y] [x;A] -> x ∈ A.
Proof. intros [hx _]. exact hx. Qed.
Example ngo_residual_result_retained g v A x y z :
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y] [z;A] -> x ≡ z.
Proof. intros [_ [_ [_ result]]]. exact (fequal (fun values => nth 0 values ∅) result). Qed.
Example ngo_erased_residual_value g v A x y : x ∈ A -> y ∈ A ->
 nested_generic_observed_values g v (scons x (scons A junk)) ngh_body [ngo_call] [x] [x;A]
 (ctor_val ngh_body 0 [y]).
Proof. intros hx hy. exists 0. exists [y]. split; [reflexivity|exact (ngo_residual_and_field g v A x y hx hy)]. Qed.
Example ngo_supplied_equation g v E values result :
 nested_constructor_observation g v E ngo_call (map (interp g v E) [tRel 0] ++ values) result ↔
 (tsat g v (List.rev (nested_uniform_context [] 1 [tRel 1;tRel 0] nui_parameters)) E
    (map (interp g v E) [tRel 0]) ∧
  nested_constructor_observation g v E (nested_constructor_instance [] [tRel 1;tRel 0] ngo_source) values result).
Proof.
 exact (nested_generic_observation_supplied g v [] 1 [tRel 1;tRel 0] nui_parameters Sort.type0 ngh_self ngo_source
   eq_refl ngo_shape E values result).
Qed.
Example ngo_no_extra_field_for_parameter g v A x y z :
 nested_constructor_observation g v (scons x (scons A junk)) ngo_call [x;y;z] [x;A] -> FalseS.
Proof. intros [_ [_ [length _]]].
 exact (transpS (fun n => match n with 0 => FalseS | S _ => TrueS end)
   (fequal (@List.length ZFSet) length) ttS).
Qed.
Section CheckedAlias.
Context {cf : checker_flags} (wfenv : wf ncp_env.1) (modeled : env_model ncp_env.1)
 (injectivity : DeepTypeCtorInjStatement ncp_env) (heads : DeclarativeNeutralInjectivity ncp_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ncp_env}.
Let g := genv_of ncp_env.1.(declarations).
Example ngo_checked_parameter_alias v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 x ∈ ind_sem g ncp_block ncp_body [] v [E 0] ↔
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
   [E 0] [E 0] x.
Proof.
 destruct (ncp_typed wfenv) as [T typed].
 apply (nested_generic_container_source wfenv injectivity heads g
   (sound_in ncp_env.1 ncp_env.2 ncp_env.1 modeled wfenv eq_refl).2
   nm_target ncp_block ncp_body ngh_self 0 [] [tRel 0] [ncp_residual]).
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - apply genv_of_ok.
 - reflexivity.
 - intros [|k] cd found; cbn in found; [|destruct k; discriminate]. inversion found; reflexivity.
 - repeat constructor.
 - reflexivity.
 - constructor; [split; [exact ncp_abstract_residual|exists T; exact typed]|constructor].
 - reflexivity.
Qed.
Example ngo_checked_generic_witness v E x :
 satisfies v (global_ext_constraints ncp_env) ->
 sat_ctx g v (subst_env g v [tRel 0] 0 E) (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 x ∈ E 0 ->
 nested_generic_observed_values
   (nested_actual_marker_environment g nm_target ncp_block ngh_self 0 [] [tRel 0] v E) v E ncp_body
   [it_mkProd_or_LetIn (nested_uniform_context [] 0 [tRel 0] ncp_block.(ind_params))
     (subst_instance [] ncp_body.(ind_sort)) (nested_uniform_instance [] 0 [tRel 0] ncp_residual)]
   [E 0] [E 0] (ctor_val ncp_body 0 [x]).
Proof.
 intros hv hE hx. apply (fstS (ngo_checked_parameter_alias v E _ hv hE)).
 change (ctor_sem ncp_block ncp_body 0 [] v ([E 0] ++ [x]) ∈ ind_sem g ncp_block ncp_body [] v ([E 0] ++ [])).
 eapply ind_sem_intro; [reflexivity|]. split; [reflexivity|]. split; [split; [exact hx|exact ttS]|reflexivity].
Qed.
End CheckedAlias.
End ModelNestedGenericObservationTests.
