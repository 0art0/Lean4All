(* Distributed under the terms of the MIT license. *)
(** Realize Rose(A) = A + Box(Rose(A)) by eliminating Box from the completed
    emitted mutual model. This is not the old guarded nested interpretation. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 ModelNestedPolynomialRealization NestedFiniteTarget NestedGenericHeadCapturesTests
 NestedRepeatedSpecializationTests NestedMutualSyntaxTests NestedMutualDeclarationsTests
 NestedUnaryObservations NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.ModelNestedPolynomialRealization.ModelNestedFinitePair.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedFiniteTargetTests.
Definition ncr_box_observation : unary_observation_view nrs_box_body.
Proof. let result := eval vm_compute in (unary_observation_extract nrs_box_body) in
 lazymatch result with Some ?view => exact view end. Defined.
Module ModelNestedCompositionalRealizationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFinitePair.ModelNestedFinitePair Z C.
Import L.
Set Default Goal Selector "!".
Definition tagged_unary k (P : nested_pred ZFSet) x := exS ZFSet (fun a => P a ∧ x ≡ ⟨tag k;enc [a]⟩).
Lemma tagged_unary_mono k : nested_mono (tagged_unary k).
Proof. intros P Q grow x [a [member code]]. exists a. split; [apply grow,member|exact code]. Qed.
Lemma finite_unary_code P na j k x :
 (exS (list ZFSet) (fun values => finite_field_values P [(na,j)] values ∧ x ≡ ⟨tag k;enc values⟩)) ↔
 tagged_unary k (P j) x.
Proof.
 split.
 - intros [values [[length each] code]]. apply (eqS_nat_elim _ _ _ length). intro size.
   destruct values as [|a [|b rest]]; cbn in size; try discriminate.
   exists a. split; [exact (each 0 na j a eq_refl eq_refl)|exact code].
 - intros [a [member code]]. exists [a]. split; [|exact code]. split; [reflexivity|].
   intros [|q] na' j' a' found value; [|destruct q; discriminate found].
   inversion found; inversion value; subst na' j' a'. exact member.
Qed.
Definition rose_operator (A R : nested_pred ZFSet) x :=
 tagged_unary 0 A x ∨ tagged_unary 1 (tagged_unary 0 R) x.
Lemma rose_operator_mono A : nested_mono (rose_operator A).
Proof. intros P Q grow x [leaf|node]; [left; exact leaf|right].
 exact (tagged_unary_mono 1 _ _ (tagged_unary_mono 0 _ _ grow) x node). Qed.
Definition realized_rose A := nested_lfp (rose_operator A).
Section Completed.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 (declared : declared_minductive Σ nrs_target (finite_target nrs_target nft_families))
 (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Definition realized_tree := finite_completed Σ nrs_target v 0.
Definition completed_rose := finite_completed Σ nrs_target v 1.
Definition completed_rose_box := finite_completed Σ nrs_target v 2.
Definition rose_pair := finite_pair_main Σ nrs_target nft_families v 1 2.
Definition box_pair := finite_pair_copy Σ nrs_target nft_families v 1 2.
Lemma rose_pair_step R B x : rose_pair R B x ↔
 (tagged_unary 0 (fun a => a ∈ realized_tree) x ∨ tagged_unary 1 B x).
Proof.
 split.
 - intros [k step]. destruct k as [|[|k]]; cbn in step; [| |rw nth_error_nil in step; destruct step].
   + left. exact (fstS (finite_unary_code _ nm_name 0 0 x) step).
   + right. exact (fstS (finite_unary_code _ nm_name 2 1 x) step).
 - intros [leaf|node].
   + exists 0. exact (sndS (finite_unary_code _ nm_name 0 0 x) leaf).
   + exists 1. exact (sndS (finite_unary_code _ nm_name 2 1 x) node).
Qed.
Lemma box_pair_step R B x : box_pair R B x ↔ tagged_unary 0 R x.
Proof.
 split.
 - intros [k step]. destruct k as [|k]; cbn in step; [|rw nth_error_nil in step; destruct step].
   exact (fstS (finite_unary_code _ nm_name 1 0 x) step).
 - intro member. exists 0. exact (sndS (finite_unary_code _ nm_name 1 0 x) member).
Qed.
Lemma box_pair_fixed R x : nested_lfp (box_pair R) x ↔ tagged_unary 0 R x.
Proof.
 split.
 - intro member. apply (member _). intros a step. exact (fstS (box_pair_step _ _ a) step).
 - intros member P closed. apply closed. exact (sndS (box_pair_step _ _ x) member).
Qed.
Lemma rose_nested_step R x : nested_operator rose_pair box_pair R x ↔
 rose_operator (fun a => a ∈ realized_tree) R x.
Proof.
 split; intro step.
 - destruct (fstS (rose_pair_step _ _ x) step) as [leaf|node]; [left; exact leaf|right].
   exact (tagged_unary_mono 1 _ _ (fun a => fstS (box_pair_fixed R a)) x node).
 - apply (sndS (rose_pair_step _ _ x)). destruct step as [leaf|node]; [left; exact leaf|right].
   exact (tagged_unary_mono 1 _ _ (fun a => sndS (box_pair_fixed R a)) x node).
Qed.
Theorem completed_rose_realization x : x ∈ completed_rose ↔
 realized_rose (fun a => a ∈ realized_tree) x.
Proof.
 have main := finite_pair_nested_main Σ modeled nrs_target nft_families declared v valid 1 2 x.
 split.
 - intro member. have least := fstS main member.
   apply (least _). intros a step. apply (nested_lfp_closed _ (rose_operator_mono _)).
   exact (fstS (rose_nested_step _ a) step).
 - intro member. apply (sndS main). intros P closed. apply (member P).
   intros a step. apply closed. exact (sndS (rose_nested_step P a) step).
Qed.
Theorem completed_rose_box_values x : x ∈ completed_rose_box ↔
 tagged_unary 0 (fun a => a ∈ completed_rose) x.
Proof.
 have copy := finite_pair_at_completed Σ modeled nrs_target nft_families declared v valid 1 2 ltac:(discriminate) x.
 split; intro member.
 - exact (fstS (box_pair_fixed _ x) (fstS copy member)).
 - exact (sndS copy (sndS (box_pair_fixed _ x) member)).
Qed.
Lemma realized_rose_leaf a : a ∈ realized_tree -> ⟨tag 0;enc [a]⟩ ∈ completed_rose.
Proof. intro inside. apply (sndS (completed_rose_realization _)). apply (nested_lfp_closed _ (rose_operator_mono _)).
 left. exists a. split; [exact inside|reflexivity]. Qed.
Lemma realized_rose_node b : b ∈ completed_rose_box -> ⟨tag 1;enc [b]⟩ ∈ completed_rose.
Proof.
 intro inside. apply (sndS (completed_rose_realization _)). apply (nested_lfp_closed _ (rose_operator_mono _)). right.
 exists b. split; [|reflexivity]. destruct (fstS (completed_rose_box_values b) inside) as [r [member code]].
 exists r. split; [exact (fstS (completed_rose_realization r) member)|exact code].
Qed.
Theorem realized_rose_induction (P : nested_pred ZFSet)
 (leaf : forall a, a ∈ realized_tree -> P ⟨tag 0;enc [a]⟩)
 (node : forall r, P r -> P ⟨tag 1;enc [⟨tag 0;enc [r]⟩]⟩) :
 forall r, r ∈ completed_rose -> P r.
Proof.
 intros r member. have least := fstS (completed_rose_realization r) member.
 apply (least P). intros x [[a [inside code]]|[b [[y [recursive wrap]] code]]].
 - exact (transpS P (sym code) (leaf a inside)).
 - have same := trans code (fequal (fun b => ⟨tag 1;enc [b]⟩) wrap).
   exact (transpS P (sym same) (node y recursive)).
Qed.
Definition rose_payloads (P : nested_pred ZFSet) := realized_rose (fun a => a ∈ realized_tree ∧ P a).
Theorem realized_tree_nested_induction (P : nested_pred ZFSet)
 (leaf : P ⟨tag 0;enc []⟩)
 (node : forall r, rose_payloads P r -> P ⟨tag 1;enc [r]⟩) :
 forall x, x ∈ realized_tree -> P x.
Proof.
 pose (pred := fun j x => match j with 0 => P x | 1 => rose_payloads P x
   | 2 => tagged_unary 0 (rose_payloads P) x | _ => TrueS end).
 assert (step : forall j x, finite_algebra nft_families
   (fun i a => a ∈ finite_completed Σ nrs_target v i ∧ pred i a) j x -> pred j x).
 { intros [|[|[|j]]] x source; [| | |destruct j; destruct source].
   - destruct source as [k ctor]. destruct k as [|[|k]]; cbn in ctor; [| |rw nth_error_nil in ctor; destruct ctor].
     + destruct ctor as [values [[size each] code]]. destruct values as [|a rest];
       [exact (transpS P (sym code) leaf)|destruct (eqS_S_0 _ size)].
     + destruct (fstS (finite_unary_code _ nm_name 1 1 x) ctor) as [r [[member recursive] code]].
       exact (transpS P (sym code) (node r recursive)).
   - destruct source as [k ctor]. destruct k as [|[|k]]; cbn in ctor; [| |rw nth_error_nil in ctor; destruct ctor].
     + destruct (fstS (finite_unary_code _ nm_name 0 0 x) ctor) as [a [[member recursive] code]].
       change (rose_payloads P x). apply (nested_lfp_closed _ (rose_operator_mono _)). left.
       exists a. split; [exact (mkAndS member recursive)|exact code].
     + destruct (fstS (finite_unary_code _ nm_name 2 1 x) ctor) as [b [[member recursive] code]].
       change (rose_payloads P x). apply (nested_lfp_closed _ (rose_operator_mono _)). right.
       exists b. split; [exact recursive|exact code].
   - destruct source as [k ctor]. destruct k as [|k]; cbn in ctor; [|rw nth_error_nil in ctor; destruct ctor].
     destruct (fstS (finite_unary_code _ nm_name 1 0 x) ctor) as [r [[member recursive] code]].
     exists r. split; [exact recursive|exact code]. }
 intros x member. exact (finite_completed_induction_strong Σ modeled nrs_target nft_families declared v valid pred step 0 x member).
Qed.
Let g := genv_of Σ.(declarations).
Let rose_body := nested_declaration_body nrs_target [] 3 [] 1
 (finite_family_view (nth 1 nft_families {|ff_name:="";ff_constructors:=[]|})).
Definition realized_rose_constructor k a := g.(g_ctor) (mkInd nrs_target 1) k [] v [a].
Lemma realized_rose_constructor_code k a : realized_rose_constructor k a ≡ ⟨tag k;enc [a]⟩.
Proof.
 destruct (em_ctor Σ modeled (mkInd nrs_target 1) k (finite_target nrs_target nft_families) rose_body [] v [a]
  (conj declared eq_refl)) as [code]. exact code.
Qed.
Theorem realized_rose_constructor_beta k a : k < 2 ->
 g.(g_branch) (mkInd nrs_target 1) k [] v [] (realized_rose_constructor k a) ≡ [a].
Proof.
 intro bound. destruct (em_branch Σ modeled (mkInd nrs_target 1) k (finite_target nrs_target nft_families) rose_body [] v []
  (realized_rose_constructor k a) (conj declared eq_refl)) as [branch].
 assert (decoded : forall i, [dnth 0 (psnd (realized_rose_constructor i a))] ≡ [a]).
 { intro i. refine (trans (fequal (fun value => [dnth 0 (psnd value)]) (realized_rose_constructor_code i a)) _).
   apply (fequal (fun a => [a])). refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
   exact (dnth_enc 0 [a] ltac:(constructor)). }
 refine (trans branch _). destruct k as [|[|k]]; [exact (decoded 0)|exact (decoded 1)|lia].
Qed.
Context (wellformed : wf Σ).
Lemma completed_rose_small : completed_rose ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof. exact (finite_completed_family_small Σ wellformed modeled nrs_target nft_families declared 1 _ eq_refl v valid). Qed.
Theorem completed_rose_original_box g0 : completed_rose_box ≡
 ind_of g0 nm_target nmd_parameter_block nrs_box [] v [completed_rose].
Proof.
 apply (unary_realizations_equal _ _ completed_rose); [exact completed_rose_box_values|]. intro x.
 apply (nonrecursive_unary_values g0 nm_target nmd_parameter_block nrs_box nrs_box_body
  ncr_box_observation [] v [completed_rose] x); try reflexivity.
 exact (mkAndS ttS (mkAndS completed_rose_small ttS)).
Qed.
Theorem realized_rose_source_node g0 b :
 b ∈ ind_of g0 nm_target nmd_parameter_block nrs_box [] v [completed_rose] ->
 realized_rose_constructor 1 b ∈ completed_rose.
Proof.
 intro member. apply (transpS (fun x => x ∈ completed_rose) (sym (realized_rose_constructor_code 1 b))).
 apply realized_rose_node. exact (transpS (fun A => b ∈ A) (sym (completed_rose_original_box g0)) member).
Qed.
End Completed.
Theorem emitted_rose_realization {cf : checker_flags} univs retro rest
 (wellformed : wf (mk_global_env univs rest retro)) (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global nrs_target rest) (legal : on_udecl univs Monomorphic_ctx)
 v (valid : satisfies v (global_ext_constraints (mk_global_env univs rest retro,Monomorphic_ctx))) x :
 let extended := mk_global_env univs ((nrs_target,InductiveDecl (finite_target nrs_target nft_families))::rest) retro in
 x ∈ finite_completed extended nrs_target v 1 ↔
 realized_rose (fun a => a ∈ finite_completed extended nrs_target v 0) x.
Proof.
 cbn zeta. destruct (read_finite_emissions_model univs retro rest nrs_target nft_labels nft_outputs nft_families
  wellformed modeled fresh legal nft_read_actual_output) as [checked model].
 exact (completed_rose_realization _ model (or_introl eq_refl) v valid x).
Qed.
End ModelNestedCompositionalRealizationTests.
