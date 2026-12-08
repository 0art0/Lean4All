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
Lemma box_sorted_nonproof Γ t s (typed : Σ ⨾ Γ ⊢ t : tSort s) :
 nested_comparison_nonproof (convSpec0 typing) Σ Γ t.
Proof.
 exists (tSort s), (Sort.super s). split.
 - split; apply conv_Refl; [exact typed|].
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
 staged_uniform_source (convSpec0 typing) Σ (mkInd nm_target 0) [] 1 [tRel 0]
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
 change (staged_uniform_source (convSpec0 typing) Σ (mkInd nm_target 0) [] 1 [tRel 0] nmd_parameter_block.(ind_params)
   (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1]))).
 apply sus_product.
 - exact (box_sorted_nonproof (Σ:=Σ) valid _ _ _ typed).
 - apply sus_closed. reflexivity.
 - have result := inversion_Prod_codom typed.
   apply sus_recursive.
   + exact (box_sorted_nonproof (Σ:=Σ) valid _ _ _ result).
   + have arguments := nested_ind_arguments_typed _ _ _ _ _ result.
     inversion arguments as [|? ? [A argument] tail]; subst.
     constructor; [exists A; apply conv_Refl; exact argument|constructor].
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

(* ---- run 211: merged from ModelNestedBlockRealizationTests.v ---- *)
(** * Regression for the generic block realization (milestone M5)

    The Box container of the Tree/Rose/Box target ([nft_families]),
    realized through [completed_block_realization]: the container is only
    known to pass [SupportedNestedSpec.nested_container], no hand-written
    template is used, and the copy correspondence [blocks_corr] is checked
    by computation plus one instance-stability step. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 NestedFiniteTarget NestedFiniteTargetTests NestedRepeatedSpecializationTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedMutualDeclarations SupportedNestedSpec ModelNestedBlockRealization.
Module ModelNestedBlockRealizationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBlockRealization.ModelNestedBlockRealization Z C.
Import L.
Set Default Goal Selector "!".

Lemma box_nested_container : SupportedNestedSpec.nested_container nmd_parameter_block nmd_parameter_block.(ind_npars) = true.
Proof. reflexivity. Qed.

(** Field classification: a function field [nat -> C A] with a closed domain
    is a recursive Π field; [C A] itself is a recursive field; a closed type is
    a fixed field. *)
Example classify_pi_example :
 classify_field nm_target (fun _ => true) [] 1 0
   (tProd nm_name Sort.type0 Sort.type0 (tInd (mkInd nrs_target 0) [] [])
     (tInd (mkInd nm_target 0) [] [tRel 1])) =
 fk_pi nm_name Sort.type0 Sort.type0 (tInd (mkInd nrs_target 0) [] []) 0.
Proof. reflexivity. Qed.
Example classify_rec_example :
 classify_field nm_target (fun _ => true) [] 1 0 (tInd (mkInd nm_target 0) [] [tRel 0]) = fk_rec 0.
Proof. reflexivity. Qed.
Example classify_fixed_example :
 classify_field nm_target (fun _ => true) [] 1 0 (tInd (mkInd nrs_target 0) [] []) = fk_fixed.
Proof. reflexivity. Qed.

Section Completed.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 (declared : declared_minductive Σ nrs_target (finite_target nrs_target nft_families))
 (box_declared : declared_minductive Σ nm_target nmd_parameter_block)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let completed := finite_completed Σ nrs_target v.

Lemma box_parameters : pars_fit (genv_of Σ.(declarations)) nmd_parameter_block (subst_instance_valuation [] v) [completed 1].
Proof.
 split; [exact ttS|]. split; [|exact ttS].
 exact (finite_completed_family_small Σ wellformed modeled nrs_target nft_families declared 1 _ eq_refl v valid).
Qed.
Lemma box_instance : consistent_instance_ext (Σ,Monomorphic_ctx) nmd_parameter_block.(ind_universes) [].
Proof. reflexivity. Qed.
Lemma box_blocks_corr : blocks_corr Σ nm_target nmd_parameter_block (fun _ => true)
 nrs_target (finite_target nrs_target nft_families) (finite_copy_list [2]) v [] [] [2] [completed 1] [].
Proof.
 intros [|[|b]] j found; cbn in found; try discriminate. inversion found; subst j.
 cbn. split; [|exact ttS]. split; [|exact ttS].
 exact (sym (finite_empty_instance_stable _ _ _ _ (genv_of_ok _))).
Qed.
Theorem completed_box_block_realization :
 completed 2 ≡ block_original Σ nm_target 0 [] v [completed 1].
Proof.
 exact (completed_block_realization Σ modeled nrs_target nft_families declared Monomorphic_ctx v valid
   nm_target nmd_parameter_block box_nested_container box_declared [] box_instance [2] [completed 1]
   eq_refl box_parameters 0 2 box_blocks_corr eq_refl).
Qed.
Theorem completed_box_block_small :
 block_original Σ nm_target 0 [] v [completed 1] ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 destruct (nth_error (ind_bodies nmd_parameter_block) 0) as [body|] eqn:found; [|discriminate].
 have small := completed_block_small Σ wellformed modeled Monomorphic_ctx v valid
   nm_target nmd_parameter_block box_nested_container box_declared [] box_instance [completed 1]
   box_parameters 0 body found.
 injection found as <-. exact small.
Qed.
End Completed.
End ModelNestedBlockRealizationTests.

(* ---- run 211: merged from ModelNestedContainerRealizationTests.v ---- *)
(** Regression instances of the M5 generic results on the emitted
    Tree/Rose/Box target ([nft_families]): the Rose realization rederived
    from the N-ary decomposition [finite_family_nested_main], and the Box
    realization as an instance of [completed_container_realization]. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 NestedFiniteTarget NestedFiniteTargetTests NestedRepeatedSpecializationTests NestedMutualSyntaxTests
 NestedMutualDeclarationsTests NestedMutualDeclarations
 ModelNestedCompositionalRealizationTests ModelNestedContainerRealization.
Module ModelNestedContainerRealizationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedContainerRealization.ModelNestedContainerRealization Z C.
Module Old := ModelNestedCompositionalRealizationTests.ModelNestedCompositionalRealizationTests Z C.
Import L.
Set Default Goal Selector "!".

(** The Box container [nmd_parameter_block]: one parameter, one body, one
    constructor whose single field is the parameter. *)
Definition box_templates : list (list (list container_field)) :=
 [[[{| cfd_name := nm_name; cfd_sort := Sort.type0; cfd_ref := cr_param 0 |}]]].
Lemma box_source_shape : container_source_shape nm_target nmd_parameter_block box_templates.
Proof.
 split; [reflexivity|repeat constructor|reflexivity|reflexivity|].
 constructor; [|constructor]. split; [reflexivity|]. constructor; [|constructor]. split; reflexivity.
Qed.
(** In [nft_families], Box is copied as family 2 with its parameter sent to
    the Rose family 1. *)
Lemma box_copy_shape : container_copy_shape nft_families box_templates [1] [2].
Proof. constructor; [|constructor]. eexists. split; reflexivity. Qed.

Section Completed.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 (declared : declared_minductive Σ nrs_target (finite_target nrs_target nft_families))
 (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let completed := finite_completed Σ nrs_target v.
Definition family_rose := finite_family_main Σ nrs_target nft_families v 1 (Nat.eqb 2).
Definition family_box := finite_family_copy Σ nrs_target nft_families v 1 (Nat.eqb 2).
Lemma family_unary_code P na j k x :
 (exS (list ZFSet) (fun values => finite_field_values P [(na,j)] values ∧ x ≡ ⟨tag k;enc values⟩)) ↔
 Old.tagged_unary k (P j) x.
Proof.
 split.
 - intros [values [[length each] code]]. apply (eqS_nat_elim _ _ _ length). intro size.
   destruct values as [|a [|b rest]]; cbn in size; try discriminate.
   exists a. split; [exact (each 0 na j a eq_refl eq_refl)|exact code].
 - intros [a [member code]]. exists [a]. split; [|exact code]. split; [reflexivity|].
   intros [|q] na' j' a' found value; [|destruct q; discriminate found].
   inversion found; inversion value; subst na' j' a'. exact member.
Qed.
Lemma family_rose_step R B x : family_rose R B x ↔
 (Old.tagged_unary 0 (fun a => a ∈ completed 0) x ∨ Old.tagged_unary 1 (fun b => B (2,b)) x).
Proof.
 split.
 - intros [k step]. destruct k as [|[|k]]; cbn in step; [| |rw nth_error_nil in step; destruct step].
   + left. exact (fstS (family_unary_code _ nm_name 0 0 x) step).
   + right. exact (fstS (family_unary_code _ nm_name 2 1 x) step).
 - intros [leaf|node].
   + exists 0. exact (sndS (family_unary_code _ nm_name 0 0 x) leaf).
   + exists 1. exact (sndS (family_unary_code _ nm_name 2 1 x) node).
Qed.
Lemma family_box_fixed R x : nested_lfp (family_box R) (2,x) ↔ Old.tagged_unary 0 R x.
Proof.
 split.
 - intro member.
   apply (member (fun jb => match jb.1 with 2 => Old.tagged_unary 0 R jb.2 | _ => TrueS end)).
   intros [j b] step. destruct j as [|[|[|j]]]; [exact ttS|exact ttS| |exact ttS].
   destruct step as [k step]. destruct k as [|k]; cbn in step; [|rw nth_error_nil in step; destruct step].
   exact (fstS (family_unary_code _ nm_name 1 0 b) step).
 - intros member P closed. apply closed. exists 0.
   exact (sndS (family_unary_code _ nm_name 1 0 x) member).
Qed.
Lemma family_rose_nested_step R x : nested_operator family_rose family_box R x ↔
 Old.rose_operator (fun a => a ∈ completed 0) R x.
Proof.
 split; intro step.
 - destruct (fstS (family_rose_step _ _ x) step) as [leaf|node]; [left; exact leaf|right].
   exact (Old.tagged_unary_mono 1 _ _ (fun a => fstS (family_box_fixed R a)) x node).
 - apply (sndS (family_rose_step _ _ x)). destruct step as [leaf|node]; [left; exact leaf|right].
   exact (Old.tagged_unary_mono 1 _ _ (fun a => sndS (family_box_fixed R a)) x node).
Qed.
(** [completed_rose_realization], rederived from the N-ary decomposition
    with the single copy family 2. *)
Theorem family_rose_realization x : x ∈ completed 1 ↔ Old.realized_rose (fun a => a ∈ completed 0) x.
Proof.
 have main := finite_family_nested_main Σ modeled nrs_target nft_families declared v valid 1 (Nat.eqb 2) x.
 split.
 - intro member. have least := fstS main member.
   apply (least _). intros a step. apply (nested_lfp_closed _ (Old.rose_operator_mono _)).
   exact (fstS (family_rose_nested_step _ a) step).
 - intro member. apply (sndS main). intros P closed. apply (member P).
   intros a step. apply closed. exact (sndS (family_rose_nested_step P a) step).
Qed.
(** Regression: [Old.completed_rose_realization] reads
    [x ∈ completed_rose ↔ realized_rose (fun a => a ∈ realized_tree) x] with
    [completed_rose := finite_completed Σ nrs_target v 1] and
    [realized_tree := finite_completed Σ nrs_target v 0]; the environment
    model lives in a different (generative) functor instance, so the old
    statement is restated here with this instance's [finite_completed] and
    the same, environment-independent [Old.realized_rose]. *)
Example family_rose_regression x :
 x ∈ finite_completed Σ nrs_target v 1 ↔
 Old.realized_rose (fun a => a ∈ finite_completed Σ nrs_target v 0) x.
Proof. exact (family_rose_realization x). Qed.

(** Box at the completed Rose family is the copy family 2, from the generic
    container realization (no Box-specific observation needed). *)
Context (wellformed : wf Σ) (box_declared : declared_minductive Σ nm_target nmd_parameter_block).
Theorem completed_box_container_realization :
 completed 2 ≡ container_original Σ nm_target v 0 [completed 1].
Proof.
 exact (completed_container_realization Σ wellformed modeled nrs_target nft_families declared v valid
   nm_target nmd_parameter_block box_templates box_source_shape box_declared [1] [2]
   eq_refl eq_refl box_copy_shape eq_refl 0 2 eq_refl).
Qed.
Theorem completed_box_container_small :
 container_original Σ nm_target v 0 [completed 1] ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 exact (completed_container_small Σ wellformed modeled nrs_target nft_families declared v valid
   nm_target nmd_parameter_block box_templates box_source_shape box_declared [1] [2]
   eq_refl eq_refl box_copy_shape eq_refl 0 ltac:(cbn; lia)).
Qed.
End Completed.
End ModelNestedContainerRealizationTests.

(* ---- run 211: merged from ModelNestedFiniteTargetTests.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedFiniteTarget NestedFiniteTarget
 NestedFiniteTargetTests NestedFiniteTargetReading NestedRepeatedSpecializationTests
 NestedMutualDeclarationsTests NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect.
Module ModelNestedFiniteTargetTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFiniteTarget.ModelNestedFiniteTarget Z C.
Set Default Goal Selector "!".
(** All constructor typing/support obligations are discharged by the backend
    after reading actual catalog output, not by the earlier handwritten checks. *)
Theorem catalog_mutual_model {cf : checker_flags} univs retro rest :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global nrs_target rest -> on_udecl univs Monomorphic_ctx ->
 wf (mk_global_env univs ((nrs_target,InductiveDecl nrs_mutual)::rest) retro) ×
 env_model (mk_global_env univs ((nrs_target,InductiveDecl nrs_mutual)::rest) retro).
Proof.
 intros wellformed modeled fresh legal. rw -nft_same_metadata.
 eapply read_finite_emissions_model;
 [exact wellformed|exact modeled|exact fresh|exact legal|exact nft_read_actual_output].
Qed.
Theorem catalog_list_model {cf : checker_flags} univs retro rest :
 wf (mk_global_env univs rest retro) -> env_model (mk_global_env univs rest retro) ->
 fresh_global nm_target rest -> on_udecl univs Monomorphic_ctx ->
 wf (mk_global_env univs ((nm_target,InductiveDecl nmd_rose)::rest) retro) ×
 env_model (mk_global_env univs ((nm_target,InductiveDecl nmd_rose)::rest) retro).
Proof.
 intros wellformed modeled fresh legal. rw -nft_list_metadata.
 eapply read_finite_emissions_model;
 [exact wellformed|exact modeled|exact fresh|exact legal|exact nft_read_list_output].
Qed.
End ModelNestedFiniteTargetTests.

(* ---- run 211: merged from ModelNestedSupportedCorrTests.v ---- *)
(** Regressions for M3 ([NestedSupportedTarget]): rose/list, Box -> Tree and
    Box -> Rose -> Tree compiled targets are MVP-shaped, and the generic
    theorems give support, the copy-selection block shape and [on_inductive]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SupportedSpec NestedMutualSyntax NestedMutualSyntaxTests
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualChecking NestedMutualCheckingTests
 NestedRepeatedSpecializationTests NestedMutualBoxTests NestedRepeatedCheckingTests
 ModelNestedBlockRealization NestedSupportedTarget.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma nst_rose_mvp : nested_mvp_targetb nm_target Monomorphic_ctx [] [nmd_tree_view] [nmd_list_view] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nst_box_mvp : nested_mvp_targetb nmb_target Monomorphic_ctx [] [nmb_main] [nmb_copy] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nst_three_mvp : nested_mvp_targetb nrs_target Monomorphic_ctx []
 [nrs_main_view] [nrs_copy_rose_view; nrs_copy_box_view] = true.
Proof. vm_compute. reflexivity. Qed.

(** Copy selections: the copies are the bodies after the originals. *)
Definition nst_copies (originals : nat) (b : nat) : bool := originals <=? b.

Theorem nst_rose_shape : block_shape nm_target nmd_rose (nst_copies 1).
Proof. exact (nested_compiled_target_block_shape _ _ _ _ _ _ nst_rose_mvp (fun b h => proj1 (Nat.leb_le _ _) h)). Qed.
Theorem nst_box_shape : block_shape nmb_target nmb_block (nst_copies 1).
Proof. exact (nested_compiled_target_block_shape _ _ _ _ _ _ nst_box_mvp (fun b h => proj1 (Nat.leb_le _ _) h)). Qed.
Theorem nst_three_shape : block_shape nrs_target nrs_mutual (nst_copies 1).
Proof. exact (nested_compiled_target_block_shape _ _ _ _ _ _ nst_three_mvp (fun b h => proj1 (Nat.leb_le _ _) h)). Qed.

Section Checked.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Theorem nst_rose_supported : supported_decl nm_target nmd_rose /\ plain_decl nm_target nmd_rose.
Proof.
 exact (nested_compiled_target_checked_supported nm_source nm_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) (nmc_rose_bodies Σ) nst_rose_mvp).
Qed.
Theorem nst_box_supported : supported_decl nmb_target nmb_block /\ plain_decl nmb_target nmb_block.
Proof.
 exact (nested_compiled_target_checked_supported nm_source nmb_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) (nmb_bodies_checked Σ) nst_box_mvp).
Qed.
Theorem nst_three_supported : supported_decl nrs_target nrs_mutual /\ plain_decl nrs_target nrs_mutual.
Proof.
 exact (nested_compiled_target_checked_supported nm_source nrs_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) (nrs_bodies_checked Σ) nst_three_mvp).
Qed.
Theorem nst_three_on_inductive : on_inductive (lift_typing typing) Σ nrs_target nrs_mutual.
Proof.
 exact (nested_compiled_target_on_inductive nm_source nrs_target Monomorphic_ctx [] _ _ Σ
   ltac:(constructor) ltac:(constructor; constructor) ltac:(constructor; constructor) (nrs_bodies_checked Σ)).
Qed.
End Checked.

(* ---- run 211: merged from ModelNestedSupportedCorrTests.v ---- *)
(** Regressions for the copy correspondence: rose/list, Box -> Tree and the
    Box copy of Box -> Rose -> Tree.  The specialization certificates are
    decided by computation and the realization theorems instantiate the
    generic [nested_compiled_block_realization]. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests NestedRepeatedSpecializationTests NestedSupportedTarget ModelNestedBlockRealization ModelNestedSupportedCorr.
Set Default Goal Selector "!".

(** The list container [list (A : Type) := nil | cons (a : A) (l : list A)]. *)
Definition nsc_list_cons := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
 (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_recursive 0 [tRel 1]) (ncv_result [tRel 2])).
Definition nsc_list_view :=
 {| nbv_name := "list"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("nil",ncv_result [tRel 0]);("cons",nsc_list_cons)] |}.
Definition nsc_list_block := nested_declaration_block nm_list.(inductive_mind) Monomorphic_ctx [nmd_parameter] [nsc_list_view] [].
Lemma nsc_list_container : nested_container nsc_list_block nsc_list_block.(ind_npars) = true.
Proof. reflexivity. Qed.
Lemma nsc_box_container : nested_container nmd_parameter_block nmd_parameter_block.(ind_npars) = true.
Proof. reflexivity. Qed.

Module ModelNestedSupportedCorrTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSupportedCorr.ModelNestedSupportedCorr Z C.

(** Rose: the list copy (body 1 of [nmd_rose]) specializes [list] at [Tree]. *)
Definition nsc_rose_args := [tInd (mkInd nm_target 0) [] []].
Theorem nsc_rose_cert : nested_copy_certb nm_list.(inductive_mind) nsc_list_block (fun _ => true)
 nm_target nmd_rose (nst_copies 1) [1] nsc_rose_args [] = true.
Proof. vm_compute. reflexivity. Qed.
(** Box -> Tree: the Box copy (body 1 of [nmb_block]) specializes [Box] at [TreeM]. *)
Definition nsc_box_args := [nmb_family 0].
Theorem nsc_box_cert : nested_copy_certb nm_target nmd_parameter_block (fun _ => true)
 nmb_target nmb_block (nst_copies 1) [1] nsc_box_args [] = true.
Proof. vm_compute. reflexivity. Qed.
(** Box -> Rose -> Tree: the Box copy (body 2) specializes [Box] at the Rose
    copy (body 1), which is read by its fixed semantics. *)
Definition nsc_three_sel j := Nat.eqb j 2.
Definition nsc_three_args := [nrs_family 1].
Theorem nsc_three_cert : nested_copy_certb nm_target nmd_parameter_block (fun _ => true)
 nrs_target nrs_mutual nsc_three_sel [2] nsc_three_args [] = true.
Proof. vm_compute. reflexivity. Qed.
Theorem nsc_three_shape : block_shape nrs_target nrs_mutual nsc_three_sel.
Proof. apply (nested_compiled_target_block_shape _ _ _ _ _ _ nst_three_mvp). intros b h. apply Nat.eqb_eq in h. subst b. cbn. lia. Qed.


Section Realization.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Let w := subst_instance_valuation [] v.
Lemma nsc_instance md : md.(ind_universes) = Monomorphic_ctx -> consistent_instance_ext (Σ,Monomorphic_ctx) md.(ind_universes) [].
Proof. intros ->. reflexivity. Qed.

(** A family of a parameter-free compiled target as a container parameter. *)
Lemma nsc_target_parameter kt mt j body (declared_t : declared_minductive Σ kt mt) :
 mt.(ind_universes) = Monomorphic_ctx -> nth_error mt.(ind_bodies) j = Some body ->
 ind_informative body -> body.(ind_sort) = Sort.type0 -> mt.(ind_npars) = 0 -> mt.(ind_params) = [] ->
 pars_fit g nmd_parameter_block w (map (interp g w (penv g w mt [])) [tInd (mkInd kt j) [] []]).
Proof.
 intros mono found inform sort npars params.
 have small := block_family_small Σ modeled kt mt declared_t Monomorphic_ctx []
   (nsc_instance mt mono) v valid wellformed [] j body found inform
   ltac:(rw sort; reflexivity) ltac:(split; [rw npars; exact ttS|unfold ptel; rw params; exact ttS]).
 rw sort in small.
 split; [exact ttS|]. split; [|exact ttS]. cbn.
 refine (transpS (fun X => X ∈ _) _ small).
 unfold block_original. cbn.
 exact (sym (abstract_ind_stable _ _ Monomorphic_ctx [] v [] (genv_of_ok _) eq_refl)).
Qed.
(** Box -> Tree: the Box copy denotes [Box] at [TreeM]. *)
Theorem nsc_box_realization
 (declared_c : declared_minductive Σ nm_target nmd_parameter_block)
 (declared_t : declared_minductive Σ nmb_target nmb_block) :
 block_original Σ nmb_target 1 [] v [] ≡
 block_original Σ nm_target 0 [] v (map (interp g w (penv g w nmb_block [])) nsc_box_args).
Proof.
 have found : nth_error nmb_block.(ind_bodies) 0 = Some nmb_tree_body by reflexivity.
 have inform : ind_informative nmb_tree_body by (left; discriminate).
 have pars := nsc_target_parameter nmb_target nmb_block 0 nmb_tree_body declared_t eq_refl found
   inform eq_refl eq_refl eq_refl.
 have hp := nested_copy_parameters_of_args Σ nmd_parameter_block nmb_block [] [] v nsc_box_args []
   (is_assumption_context nmd_parameter_block.(ind_params) eq_refl) eq_refl eq_refl.
 have shc := nested_container_block_shape nm_target nmd_parameter_block (fun _ => true) nsc_box_container.
 have r := nested_compiled_block_realization Σ modeled nm_target nmd_parameter_block (fun _ => true)
   shc declared_c nmb_target nmb_block (nst_copies 1) nst_box_shape declared_t Monomorphic_ctx v valid []
   (nsc_instance nmd_parameter_block eq_refl) [] (nsc_instance nmb_block eq_refl) eq_refl [1] nsc_box_args _ [] eq_refl
   (hp cf) 0 1 nsc_box_cert.
 exact (r eq_refl pars eq_refl ltac:(split; exact ttS) eq_refl).
Qed.
(** Rose/list: the list copy denotes [list] at [Tree]. *)
Theorem nsc_rose_realization
 (declared_c : declared_minductive Σ nm_list.(inductive_mind) nsc_list_block)
 (declared_t : declared_minductive Σ nm_target nmd_rose) :
 block_original Σ nm_target 1 [] v [] ≡
 block_original Σ nm_list.(inductive_mind) 0 [] v (map (interp g w (penv g w nmd_rose [])) nsc_rose_args).
Proof.
 have found : nth_error nmd_rose.(ind_bodies) 0 = Some (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view) by reflexivity.
 have inform : ind_informative (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view) by (left; discriminate).
 have pars := nsc_target_parameter nm_target nmd_rose 0 (nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view) declared_t eq_refl found
   inform eq_refl eq_refl eq_refl.
 have hp := nested_copy_parameters_of_args Σ nsc_list_block nmd_rose [] [] v nsc_rose_args []
   (is_assumption_context nsc_list_block.(ind_params) eq_refl) eq_refl eq_refl.
 have shc := nested_container_block_shape nm_list.(inductive_mind) nsc_list_block (fun _ => true) nsc_list_container.
 have r := nested_compiled_block_realization Σ modeled nm_list.(inductive_mind) nsc_list_block (fun _ => true)
   shc declared_c nm_target nmd_rose (nst_copies 1) nst_rose_shape declared_t Monomorphic_ctx v valid []
   (nsc_instance nsc_list_block eq_refl) [] (nsc_instance nmd_rose eq_refl) eq_refl [1] nsc_rose_args _ [] eq_refl
   (hp cf) 0 1 nsc_rose_cert.
 exact (r eq_refl pars eq_refl ltac:(split; exact ttS) eq_refl).
Qed.
(** Box -> Rose -> Tree: the Box copy denotes [Box] at the Rose copy. *)
Theorem nsc_three_box_realization
 (declared_c : declared_minductive Σ nm_target nmd_parameter_block)
 (declared_t : declared_minductive Σ nrs_target nrs_mutual) :
 block_original Σ nrs_target 2 [] v [] ≡
 block_original Σ nm_target 0 [] v (map (interp g w (penv g w nrs_mutual [])) nsc_three_args).
Proof.
 have found : nth_error nrs_mutual.(ind_bodies) 1 = Some (nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view) by reflexivity.
 have inform : ind_informative (nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view) by (left; discriminate).
 have pars := nsc_target_parameter nrs_target nrs_mutual 1 (nested_declaration_body nrs_target [] 1 [] 1 nrs_copy_rose_view) declared_t eq_refl found
   inform eq_refl eq_refl eq_refl.
 have hp := nested_copy_parameters_of_args Σ nmd_parameter_block nrs_mutual [] [] v nsc_three_args []
   (is_assumption_context nmd_parameter_block.(ind_params) eq_refl) eq_refl eq_refl.
 have shc := nested_container_block_shape nm_target nmd_parameter_block (fun _ => true) nsc_box_container.
 have r := nested_compiled_block_realization Σ modeled nm_target nmd_parameter_block (fun _ => true)
   shc declared_c nrs_target nrs_mutual nsc_three_sel nsc_three_shape declared_t Monomorphic_ctx v valid []
   (nsc_instance nmd_parameter_block eq_refl) [] (nsc_instance nrs_mutual eq_refl) eq_refl [2] nsc_three_args _ [] eq_refl
   (hp cf) 0 2 nsc_three_cert.
 exact (r eq_refl pars eq_refl ltac:(split; exact ttS) eq_refl).
Qed.
End Realization.
End ModelNestedSupportedCorrTests.

(* ---- run 211: merged from ModelNestedPolynomialSetsTests.v ---- *)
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

(* ---- run 211: merged from ModelNestedLawfulSlicesTests.v ---- *)
(** A dependency outside the slice is harmless only below the modeled family.
    Exercise the invariant-family theorem, including valuation/prefix guards. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedLawfulSlices.
Module ModelNestedLawfulSlicesTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedLawfulSlices.ModelNestedLawfulSlices Z C.
Import L.
Set Default Goal Selector "!".
Definition test_step (R : vfam) : vfam := fun w j args x =>
 match j with 0 => TrueS | 1 | 2 => R w 2 args x | _ => FalseS end.
Lemma test_step_mono R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (test_step R) (test_step S).
Proof. intros _ _ incl w j args x h. destruct j as [|[|[|j]]]; cbn in *; [exact h|exact (incl _ _ _ _ h)|exact (incl _ _ _ _ h)|exact h]. Qed.
Definition zero_family : vfam := fun _ j _ _ => j ≡ 0.
Lemma zero_family_inv : vfam_inv zero_family.
Proof. intros w w' same j args x h. exact h. Qed.
Lemma test_lfp_zero w j args x : I.invariant_family_lfp test_step w j args x -> j ≡ 0.
Proof.
 intro member. apply (member zero_family zero_family_inv).
 intros v k ps y h. destruct k as [|[|[|k]]]; cbn [test_step zero_family] in *; [reflexivity|inversion h|inversion h|destruct h].
Qed.
Definition test_region md constraints n prefix : vfam :=
 fun w j args x => slice_region md constraints n prefix w j args x ∧ (j ≡ 0 ∨ j ≡ 1).
Lemma test_region_inv md constraints n prefix : vfam_inv (test_region md constraints n prefix).
Proof.
 intros w w' same j args x [valid index]. split; [exact (slice_region_inv _ _ _ _ _ _ same _ _ _ valid)|exact index].
Qed.
Lemma test_bounded_locality md constraints n prefix R : vfam_inv R ->
 vfam_le R (I.invariant_family_lfp test_step) -> forall w j args x,
 test_region md constraints n prefix w j args x -> test_step R w j args x ->
 test_step (fun v k ps y => test_region md constraints n prefix v k ps y ∧ R v k ps y) w j args x.
Proof.
 intros inv below w j args x region step. destruct j as [|[|[|j]]]; cbn in *.
 - exact step.
 - have impossible := test_lfp_zero _ _ _ _ (below _ _ _ _ step). inversion impossible.
 - have impossible := test_lfp_zero _ _ _ _ (below _ _ _ _ step). inversion impossible.
 - destruct step.
Qed.
Example bounded_slice_exact md constraints n prefix w j args x :
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w j args x ↔
 test_region md constraints n prefix w j args x ∧ I.invariant_family_lfp test_step w j args x.
Proof. apply (I.invariant_slice_exact test_step test_step_mono _ (test_region_inv _ _ _ _) (test_bounded_locality _ _ _ _)). Qed.
Example invalid_valuation_excluded md constraints n prefix w j args x :
 (slice_lawful md constraints w -> FalseS) ->
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w j args x -> FalseS.
Proof.
 intros invalid member. destruct (fstS (bounded_slice_exact _ _ _ _ _ _ _ _) member) as [[[valid chosen] index] original]. exact (invalid valid).
Qed.
Example wrong_prefix_excluded md constraints n prefix w j args x :
 (firstn n args ≡ prefix -> FalseS) ->
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w j args x -> FalseS.
Proof.
 intros wrong member. destruct (fstS (bounded_slice_exact _ _ _ _ _ _ _ _) member) as [[[valid chosen] index] original]. exact (wrong chosen).
Qed.
Example lawful_zero_retained md constraints n prefix w args x
 (valid : slice_lawful md constraints w) (chosen : firstn n args ≡ prefix) :
 I.invariant_sliced_lfp test_step (test_region md constraints n prefix) w 0 args x.
Proof.
 apply (sndS (bounded_slice_exact _ _ _ _ _ _ _ _)). split.
 - split; [exists valid; exact chosen|left; reflexivity].
 - apply (I.invariant_family_lfp_closed test_step test_step_mono). exact ttS.
Qed.
Example arbitrary_candidates_not_local md constraints n prefix w args x :
 test_step (fun _ _ _ _ => TrueS) w 1 args x ∧
 (test_step (fun v j ps y => test_region md constraints n prefix v j ps y ∧ TrueS) w 1 args x -> FalseS).
Proof.
 split; [exact ttS|]. intros [[valid index] _]. destruct index as [bad|bad]; inversion bad.
Qed.
End ModelNestedLawfulSlicesTests.
