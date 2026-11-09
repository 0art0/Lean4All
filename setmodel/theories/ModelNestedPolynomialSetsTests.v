(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFiniteTarget
 ModelNestedPolynomialSets ModelNestedPolynomialRealizationTests ModelNestedUniverseGuardTests.
Module ModelNestedPolynomialSetsTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedPolynomialSets.ModelNestedPolynomialSets Z C.
Module Fixture := ModelNestedPolynomialRealizationTests.ModelNestedPolynomialRealizationTests Z C.
Module Guard := ModelNestedUniverseGuardTests.ModelNestedUniverseGuardTests Z C.
Import L.
Set Default Goal Selector "!".
Example invalid_parameter_empty n : polynomial_set n Fixture.branching_templates (𝕍 n) ≡ ∅.
Proof.
 apply ZFext; intros x member.
 - destruct (Guard.universe_not_member_itself n
    (fstS (fstS (polynomial_set_membership n _ _ x) member))).
 - destruct (ZFinempty _ member).
Qed.
Example branching_seed n A : A ∈ 𝕍 n ->
 ⟨tag 0;enc []⟩ ∈ polynomial_set n Fixture.branching_templates A.
Proof.
 intro small. apply (sndS (polynomial_set_equation n _ A small _)).
 exists 0; cbn. exists []. split; [|reflexivity]. split; [reflexivity|].
 intros q f a found. destruct q; discriminate.
Qed.
Example branching_fourth_constructor n A a b x y : A ∈ 𝕍 n -> a ∈ A -> b ∈ A ->
 x ∈ polynomial_set n Fixture.branching_templates A ->
 y ∈ polynomial_set n Fixture.branching_templates A ->
 ⟨tag 3;enc [a;x;b;y]⟩ ∈ polynomial_set n Fixture.branching_templates A.
Proof.
 intros small ha hb hx hy. apply (sndS (polynomial_set_equation n _ A small _)).
 exists 3; cbn. exists [a;x;b;y]. split; [|reflexivity]. split; [reflexivity|].
 intros [|[|[|[|q]]]] f z found value; cbn in found,value; try discriminate;
 inversion found; inversion value; subst; try assumption.
 rw nth_error_nil in found; discriminate.
Qed.
Theorem emitted_branching_parameterized {cf : checker_flags} univs retro rest
 (wellformed : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global Fixture.branching_target rest) (legal : on_udecl univs Monomorphic_ctx)
 v (valid : satisfies v (global_ext_constraints (mk_global_env univs rest retro,Monomorphic_ctx))) :
 let extended := mk_global_env univs
  ((Fixture.branching_target,InductiveDecl (finite_target Fixture.branching_target Fixture.branching_families))::rest) retro in
 finite_completed extended Fixture.branching_target v 1 ≡
 polynomial_set (lvl (subst_instance_valuation [] v) Sort.type0) Fixture.branching_templates
  (finite_completed extended Fixture.branching_target v 0).
Proof.
 cbn zeta. destruct (read_finite_emissions_model univs retro rest Fixture.branching_target
  Fixture.branching_output_labels Fixture.branching_outputs Fixture.branching_families
  wellformed modeled fresh legal Fixture.branching_read_actual_emission) as [checked model].
 refine (completed_polynomial_set _ checked model Fixture.branching_target Fixture.branching_families
  (or_introl eq_refl) v valid 0 1 ltac:(discriminate) Fixture.branching_templates _ _
  eq_refl eq_refl Fixture.branching_copy_references).
Qed.
End ModelNestedPolynomialSetsTests.
