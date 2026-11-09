(* Distributed under the terms of the MIT license. *)
(** Model the ordinary finite target before interpreting its source interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedMutualRealization
 NestedFiniteTarget NestedFiniteTargetReading NestedMutualDeclarations NestedMutualTyping NestedMutualChecking.
From Stdlib Require Import ssreflect.
Module ModelNestedFiniteTarget (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMutualRealization.ModelNestedMutualRealization Z C.
Import L.
Set Default Goal Selector "!".
Theorem finite_target_model {cf : checker_flags} univs retro rest target bs :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global target rest -> on_udecl univs Monomorphic_ctx -> finite_target_bounded bs ->
 wf (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro) ×
 env_model (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro).
Proof.
 intros wellformed modeled fresh legal bounded.
 apply (nested_declaration_model univs retro rest target target Monomorphic_ctx [] (map finite_family_view bs) []
   wellformed modeled fresh legal);
 [repeat constructor|constructor; constructor|constructor; constructor| |apply finite_target_supported|apply finite_target_plain].
 rw length_map app_nil_r. now apply finite_bodies_checked.
Qed.
Theorem read_finite_target_model {cf : checker_flags} univs retro rest target sources bs :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global target rest -> on_udecl univs Monomorphic_ctx ->
 read_finite_target target sources = Some bs ->
 wf (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro) ×
 env_model (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro).
Proof.
 intros wellformed modeled fresh legal read. apply finite_target_model; try assumption.
 exact (proj1 (read_finite_target_sound _ _ _ read)).
Qed.
Theorem read_finite_emissions_model {cf : checker_flags} univs retro rest target labels outputs bs :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global target rest -> on_udecl univs Monomorphic_ctx ->
 read_finite_emissions target labels outputs = Some bs ->
 wf (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro) ×
 env_model (mk_global_env univs ((target,InductiveDecl (finite_target target bs))::rest) retro).
Proof.
 intros wellformed modeled fresh legal read. apply finite_target_model; try assumption.
 exact (proj1 (read_finite_emissions_sound _ _ _ _ read)).
Qed.
(** Every completed target family is small, including empty-constructor
    families. This is obtained from the ordinary model after construction. *)
Theorem finite_completed_family_small {cf : checker_flags}
 (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 target bs (declared : declared_minductive Σ target (finite_target target bs))
 i b (found : nth_error bs i = Some b) v
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))) :
 (genv_of Σ.(declarations)).(g_ind) (mkInd target i) [] v [] ∈
 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 assert (substituted : satisfies (subst_instance_valuation [] v) (global_ext_constraints (Σ,Monomorphic_ctx))).
 { apply (instance_valuation_satisfies Σ Σ Monomorphic_ctx Monomorphic_ctx [] v wellformed eq_refl);
   [exact (em_udecl Σ modeled target (finite_target target bs) declared)|reflexivity|exact valid]. }
 set (body := nested_declaration_body target [] #|bs| [] i (finite_family_view b)).
 assert (informative : ind_informative body) by (right; discriminate).
 apply (modeled_completed_family_small Σ modeled Monomorphic_ctx (mkInd target i)
   (finite_target target bs) body [] v []);
 [split; [exact declared|now apply finite_body_lookup]|exact informative|reflexivity|reflexivity|
 exact valid|exact substituted|exact (mkAndS ttS ttS)].
Qed.
End ModelNestedFiniteTarget.
