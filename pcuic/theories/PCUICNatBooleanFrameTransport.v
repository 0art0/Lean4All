(* Distributed under the terms of the MIT license. *)
(** Keep dependent proof maps and handlers unchanged while replacing their
    Boolean argument by a certified constructor value. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubslet PCUICSubstCongr
 PCUICAnnotatedCumulTyping PCUICNatBooleanFrame PCUICNatBoolean
 PCUICNatDependentArguments PCUICNatLiteralSyntax PCUICNatArithmetic PCUICNatChoice.

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma arithmetic_frame_boolean_arguments Γ key boolean negate positive negative
 P b bit map_yes map_no yes no :
 wf_local Σ Γ ->
 wf_local Σ (arithmetic_boolean_frame_context key boolean negate positive negative) ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
   (arithmetic_boolean_frame_context key boolean negate positive negative) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 conv_subslet (Σ := Σ) Γ [no;yes;map_no;map_yes;b;P]
   [no;yes;map_no;map_yes;arithmetic_boolean boolean bit;P]
   (arithmetic_boolean_frame_context key boolean negate positive negative).
Proof.
 intros local source arguments comparison.
 destruct (subslet_ass_inv arguments) as [arguments4 no_typed].
 destruct (subslet_ass_inv arguments4) as [arguments3 yes_typed].
 destruct (subslet_ass_inv arguments3) as [arguments2 map_no_typed].
 destruct (subslet_ass_inv arguments2) as [arguments1 map_yes_typed].
 destruct (subslet_ass_inv arguments1) as [arguments0 b_typed].
 destruct (All_local_env_tip source) as [source4 [_ [sno [no_sorted _]]]].
 destruct (All_local_env_tip source4) as [source3 [_ [syes [yes_sorted _]]]].
 destruct (All_local_env_tip source3) as [source2 [_ [smn [map_no_sorted _]]]].
 destruct (All_local_env_tip source2) as [source1 [_ [smy [map_yes_sorted _]]]].
 assert (related0 : conv_subslet (Σ := Σ) Γ [P] [P] boolean_frame_p)
   by (apply conv_subslet_refl;exact arguments0).
 assert (related1 : conv_subslet (Σ := Σ) Γ [b;P]
    [arithmetic_boolean boolean bit;P] (boolean_frame_b boolean)).
 { apply conv_subslet_ass;[exact related0|exact b_typed| |].
   - exact (conv_typing wfΣ _ _ _ _ comparison).2.
   - exact comparison. }
 pose proof (arithmetic_dependent_argument_sort wfΣ _ _ _ _ arithmetic_proof_binder sSProp smy _ _
   local map_yes_sorted related1 map_yes_typed) as related2.
 pose proof (arithmetic_dependent_argument_sort wfΣ _ _ _ _ arithmetic_proof_binder sSProp smn _ _
   local map_no_sorted related2 map_no_typed) as related3.
 pose proof (arithmetic_dependent_argument_sort wfΣ _ _ _ _ arithmetic_binder Sort.type1 syes _ _
   local yes_sorted related3 yes_typed) as related4.
 exact (arithmetic_dependent_argument_sort wfΣ _ _ _ _ arithmetic_binder Sort.type1 sno _ _
   local no_sorted related4 no_typed).
Qed.
End Transport.

From MetaRocq.PCUIC Require Import PCUICLiftSubst.
Lemma arithmetic_boolean_substitution_context boolean bit P Δ :
 subst_context [P] 0 (subst_context [arithmetic_boolean boolean bit] 0 Δ) =
 subst_context [arithmetic_boolean boolean bit;P] 0 Δ.
Proof.
 induction Δ as [|d Δ ih];[reflexivity|].
 pose proof (PCUICLiftSubst.subst_context_snoc0 [arithmetic_boolean boolean bit] Δ d) as inner.
 unfold snoc in inner. rewrite inner.
 pose proof (PCUICLiftSubst.subst_context_snoc0 [arithmetic_boolean boolean bit;P] Δ d) as outer.
 unfold snoc in outer. rewrite outer.
 pose proof (PCUICLiftSubst.subst_context_snoc0 [P]
   (subst_context [arithmetic_boolean boolean bit] 0 Δ)
   (subst_decl [arithmetic_boolean boolean bit] (length Δ) d)) as top.
 unfold snoc in top. rewrite top.
 rewrite subst_context_length.
 rewrite ih. f_equal.
 destruct d as [na [body|]ty sd];unfold subst_decl,map_decl;cbn;f_equal;
 replace [arithmetic_boolean boolean bit;P] with
   ([arithmetic_boolean boolean bit] ++ [P]) by reflexivity;
 rewrite subst_app_decomp;cbn [List.map lift0 lift arithmetic_boolean];reflexivity.
Qed.

Section BoundaryArguments.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Lemma arithmetic_frame_boundary_arguments Γ key boolean negate positive negative
 P bit map_yes map_no yes no :
 subslet Σ Γ [no;yes;map_no;map_yes;arithmetic_boolean boolean bit;P]
   (arithmetic_boolean_frame_context key boolean negate positive negative) ->
 subslet Σ Γ [no;yes;map_no;map_yes;P]
   (arithmetic_boolean_boundary_context key boolean negate positive negative bit).
Proof.
 intros arguments.
 change (subslet Σ Γ [no;yes;map_no;map_yes;arithmetic_boolean boolean bit;P]
   (boolean_frame_b boolean ,,, arithmetic_boolean_frame_tail key boolean negate positive negative))
   in arguments.
 destruct (subslet_app_inv arguments) as [base prefix].
 change (subslet Σ Γ [arithmetic_boolean boolean bit;P] (boolean_frame_b boolean)) in base.
 destruct (subslet_ass_inv base) as [base_P bool_typed].
 change (subslet Σ Γ [no;yes;map_no;map_yes]
   (subst_context [arithmetic_boolean boolean bit;P] 0
      (arithmetic_boolean_frame_tail key boolean negate positive negative))) in prefix.
 change (subslet Σ Γ ([no;yes;map_no;map_yes] ++ [P])
   (boolean_frame_p ,,, subst_context [arithmetic_boolean boolean bit] 0
      (arithmetic_boolean_frame_tail key boolean negate positive negative))).
 apply subslet_app;[|exact base_P].
 rewrite arithmetic_boolean_substitution_context. exact prefix.
Qed.
End BoundaryArguments.

Section ConvertedBoundary.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

(** The original dependent arguments suffice: no separately supplied typing
    certificate for the canonical Boolean boundary is needed. *)
Theorem arithmetic_frame_converted_boundary Γ key boolean negate positive negative
 body bit P b map_yes map_no yes no rhs :
 wf_local Σ Γ ->
 typing Σ (arithmetic_boolean_frame_context key boolean negate positive negative)
   body (literal_nat_type key) ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
   (arithmetic_boolean_frame_context key boolean negate positive negative) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 convSpec0 typing Σ (arithmetic_boolean_boundary_context key boolean negate positive negative bit)
   (arithmetic_boolean_boundary_body boolean bit body) rhs (literal_nat_type key) ->
 convSpec0 typing Σ Γ (subst0 [no;yes;map_no;map_yes;b;P] body)
   (subst0 [no;yes;map_no;map_yes;P] rhs) (literal_nat_type key).
Proof.
 intros local typed arguments comparison equation.
 pose proof (arithmetic_frame_boolean_arguments wfΣ _ _ _ _ _ _ _ _ _ _ _ _ _
   local (typing_wf_local typed) arguments comparison) as related.
 pose proof (arithmetic_frame_boundary_arguments _ _ _ _ _ _ _ _ _ _ _ _
   (conv_subslet_right related)) as boundary_arguments.
 exact (arithmetic_frame_equation_instance wfΣ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   local typed related boundary_arguments equation).
Qed.
End ConvertedBoundary.
