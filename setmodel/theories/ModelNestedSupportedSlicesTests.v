(* Distributed under the terms of the MIT license. *)
(** A checked parameterized Box supplies its own source certificate. Its actual
    global fixed point specializes without caller-supplied monotonicity or
    candidate-family bounds. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICComparisonPositivity PCUICWfUniverses PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedSupportedSlices
 ModelNestedNonrecursiveFixedPoint ModelNestedStagedUniformity NestedFixedPoint SupportedSpec SupportedDec
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualCheckingTests.
Section Certificate.
Context {cf : checker_flags} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (valid : wf Σ).
Lemma box_sorted_nonproof Γ t s (typed : typing Σ Γ t (tSort s)) :
 nested_comparison_nonproof (cumulSpec0 typing) Σ Γ t.
Proof.
 exists (tSort s), (Sort.super s). split.
 - split; apply cumul_Refl; [exact typed|].
   exact (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort (gcc:=gcc) valid typed)).
 - constructor. destruct s; discriminate.
Qed.
End Certificate.
Module ModelNestedSupportedSlicesTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedNonrecursiveFixedPoint.ModelNestedNonrecursiveFixedPoint Z C.
Import L.
Section Box.
Context {cf : checker_flags} univs retro rest
 (wfbase : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro)) (fresh : fresh_global nm_target rest)
 (legal : on_udecl univs nmd_parameter_block.(ind_universes)).
Let body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view.
Let Σ := arities_env (mk_global_env univs rest retro,Monomorphic_ctx) nm_target nmd_parameter_block.
Let checked := nmc_parameter_checked (mk_global_env univs rest retro,Monomorphic_ctx).
Lemma box_source_certificate :
 staged_uniform_source (cumulSpec0 typing) Σ (mkInd nm_target 0) [] 1 [tRel 0]
   nmd_parameter_block.(ind_params) (nested_constructor_source nm_target nmd_parameter_block body nmd_parameter_ctor).
Proof.
 destruct (nested_recursive_stage_model univs retro nm_target nmd_parameter_block rest
   wfbase fresh modeled legal checked) as [valid model].
 have body_at : nth_error nmd_parameter_block.(ind_bodies) 0 = Some body := eq_refl.
 have onbody := Alli_nth_error _ _ _ _ _ _ checked.(onInductives) body_at.
 destruct (All2_nth_error_Some 0 nmd_parameter_ctor onbody.(onConstructors) eq_refl) as [sorts [at_sort ctor]].
 destruct (staged_checked_constructor_types (mk_global_env univs rest retro,Monomorphic_ctx) nm_target nmd_parameter_block body nmd_parameter_ctor sorts valid ctor) as [s [raw typed]].
 change (typing Σ nmd_parameter_block.(ind_params)
   (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) (tSort s)) in typed.
 change (staged_uniform_source (cumulSpec0 typing) Σ (mkInd nm_target 0) [] 1 [tRel 0] nmd_parameter_block.(ind_params)
   (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1]))).
 apply sus_product.
 - exact (box_sorted_nonproof (Σ:=Σ) valid _ _ _ typed).
 - apply sus_closed. reflexivity.
 - have result := inversion_Prod_codom typed.
   apply sus_recursive.
   + exact (box_sorted_nonproof (Σ:=Σ) valid _ _ _ result).
   + have arguments := nested_ind_arguments_typed _ _ _ _ _ result.
     inversion arguments as [|? ? [A argument] tail]; subst.
     constructor; [exists A; apply cumul_Refl; exact argument|constructor].
   + repeat constructor.
Qed.
Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem checked_box_specialization w A x
 (valid : slice_lawful nmd_parameter_block (global_ext_constraints Σ) w) :
 block_lfp (block_base (genv_of rest) nm_target nmd_parameter_block) nm_target nmd_parameter_block w 0 [A] x ↔
 nested_lfp (completed_uniform_specialization univs retro nm_target nmd_parameter_block rest 1 [A])
   (w,(0,([],x))).
Proof.
 assert (supported : supported_decl nm_target nmd_parameter_block).
 { apply supported_declb_spec. reflexivity. }
 assert (plain : plain_positivity nm_target nmd_parameter_block).
 { apply (proj1 (proj1 (plain_declb_spec nm_target nmd_parameter_block) eq_refl)). }
 refine (supported_uniform_specialization_exact univs retro nm_target nmd_parameter_block rest
   wfbase fresh modeled legal checked supported plain 1 body eq_refl ltac:(cbn; lia) _
   hInj hHeads [A] w [A] x valid (eqS_refl _)).
 constructor; [exact box_source_certificate|constructor].
Qed.
Theorem checked_box_global_specialization u v A x
 (valid : slice_lawful nmd_parameter_block (global_ext_constraints Σ) (subst_instance_valuation u v)) :
 x ∈ ind_of (genv_of rest) nm_target nmd_parameter_block (mkInd nm_target 0) u v [A] ↔
 nested_lfp (completed_uniform_specialization univs retro nm_target nmd_parameter_block rest 1 [A])
   (subst_instance_valuation u v,(0,([],x))).
Proof.
 pose proof (nonrecursive_global_fixed_point univs retro nm_target nmd_parameter_block rest
   wfbase fresh modeled legal checked eq_refl (mkInd nm_target 0) u v [A] x eq_refl) as direct.
 pose proof (checked_box_specialization _ A x valid) as specialized.
 split; intro member.
 - exact (fstS specialized (fstS direct member)).
 - exact (sndS direct (sndS specialized member)).
Qed.
End Box.
End ModelNestedSupportedSlicesTests.
