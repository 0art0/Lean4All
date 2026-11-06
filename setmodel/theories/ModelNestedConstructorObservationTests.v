(* Distributed under the terms of the MIT license. *)
(** Semantic regressions for multiple constructors and result-index guards.
    The indexed metadata below exercises interpretation, not source typing. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservations
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualSyntaxTests
 NestedGenericCompilation NestedGenericMaterialCapturesTests NestedExpansionNumbering.
Module ModelNestedConstructorObservationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := ModelNestedConstructorObservations.ModelNestedConstructorObservations Z C.
Import L.
Set Default Goal Selector "!".
Definition list_body := nested_declaration_body nm_target [] 1 [] 1 nmd_list_view.
Example list_has_two_constructors : #|list_body.(ind_ctors)| = 2. Proof. reflexivity. Qed.
Theorem list_source_matches_finite_signature g v n :
 Constructors.observed_constructor_index_valid 2 n
   (constructor_observation_index g nmd_rose list_body [] v []) ->
 ind_sem g nmd_rose list_body [] v [] ≡
 Constructors.observed_constructor_family 2 n
   (constructor_observation_index g nmd_rose list_body [] v []).
Proof. intro valid. apply constructor_observation_auxiliary_realization; [reflexivity|cbn; lia|exact valid]. Qed.
Definition indexed_zero :=
 {| cstr_name := "zero"; cstr_args := []; cstr_indices := [tSort Sort.type0];
    cstr_type := tSort Sort.type0; cstr_arity := 0 |}.
Definition indexed_field := vass nm_name Sort.type1 (tSort Sort.type0).
Definition indexed_one :=
 {| cstr_name := "one"; cstr_args := [indexed_field]; cstr_indices := [tRel 0];
    cstr_type := tSort Sort.type0; cstr_arity := 1 |}.
Definition indexed_body :=
 {| ind_name := "indexed"; ind_indices := [indexed_field]; ind_sort := Sort.type0;
    ind_type := tSort Sort.type0; ind_type_sort := Sort.type1;
    ind_kelim := Some IntoAny; ind_ctors := [indexed_zero; indexed_one];
    ind_projs := []; ind_relevance := Relevant |}.
Lemma indexed_zero_observation_requires_index g v i :
 enc [] ∈ constructor_observation g nmd_rose indexed_body [] v [i] 0 ->
 i ≡ interp_sort (subst_instance_valuation [] v) Sort.type0.
Proof.
 intro member. apply (fstS (constructor_observation_values g nmd_rose indexed_body [] v [i] 0 _)) in member.
 destruct member as [bs [_ fits]]. unfold ctor_fits in fits. cbn in fits.
 destruct fits as [_ [_ indices]].
 exact (sym (fequal (fun xs : list ZFSet => hd ∅ xs) indices)).
Qed.
Lemma indexed_zero_observation_at_index g v :
 enc [] ∈ constructor_observation g nmd_rose indexed_body [] v
   [interp_sort (subst_instance_valuation [] v) Sort.type0] 0.
Proof.
 apply (sndS (constructor_observation_values g nmd_rose indexed_body [] v _ 0 _)).
 exists []. split; [reflexivity|]. unfold ctor_fits. cbn. repeat split; reflexivity.
Qed.
Section ComputedCopy.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition source_choice := generic_source_observation_of_origin
 ngp_env ngp_tree ngp_tree_block ngp_copy ngp_origin.
Example compiled_source_constructor_count : gso_constructor_count _ _ _ _ source_choice = 1.
Proof. reflexivity. Qed.
Theorem compiled_projection_source_realization g v E n :
 Constructors.observed_constructor_index_valid 1 n
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice g v E) ->
 ind_sem g ngp_family_block ngp_family_body [] v
   [interp g v E (tInd (mkInd ngp_tree 0) [] []); E 0] ≡
 Constructors.observed_constructor_family 1 n
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice g v E).
Proof.
 intro valid. exact (compiled_constructor_auxiliary_realization
   ngp_env ngp_tree ngp_tree_block ngp_copy source_choice g v E n eq_refl valid).
Qed.
Theorem compiled_projection_index_bound v E :
 env_model ngp_env.1 ->
 satisfies (subst_instance_valuation [] v) (global_ext_constraints (ngp_env.1,ngp_family_block.(ind_universes))) ->
 tsat (genv_of ngp_env.1.(declarations)) (subst_instance_valuation [] v)
   (ptel ngp_family_block) junk
   (firstn ngp_family_block.(ind_npars)
     (generic_constructor_arguments ngp_copy (genv_of ngp_env.1.(declarations)) v E)) ->
 Constructors.observed_constructor_index_valid 1
   (lvl (subst_instance_valuation [] v) ngp_family_body.(ind_sort))
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
     (genv_of ngp_env.1.(declarations)) v E).
Proof.
 intros modeled universes params.
 exact (compiled_constructor_index_bounded ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
   v E modeled universes eq_refl params).
Qed.
Theorem compiled_projection_modeled_realization {gcc : GuardCheckerCorrect} v E :
 wf ngp_env.1 -> env_model ngp_env.1 ->
 consistent_instance_ext ngp_env ngp_family_block.(ind_universes) [] ->
 satisfies v (global_ext_constraints ngp_env) ->
 pars_fit (genv_of ngp_env.1.(declarations)) ngp_family_block (subst_instance_valuation [] v)
   (generic_constructor_arguments ngp_copy (genv_of ngp_env.1.(declarations)) v E) ->
 (genv_of ngp_env.1.(declarations)).(g_ind) (nncopy_ind ngp_copy) [] v
   (generic_constructor_arguments ngp_copy (genv_of ngp_env.1.(declarations)) v E) ≡
 Constructors.observed_constructor_family 1
   (lvl (subst_instance_valuation [] v) ngp_family_body.(ind_sort))
   (compiled_constructor_index ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
     (genv_of ngp_env.1.(declarations)) v E).
Proof.
 intros wfenv modeled instance universes params.
 exact (compiled_modeled_source_realization ngp_env ngp_tree ngp_tree_block ngp_copy source_choice
   v E wfenv modeled instance universes params eq_refl ltac:(cbn;lia)).
Qed.
End ComputedCopy.
End ModelNestedConstructorObservationTests.
