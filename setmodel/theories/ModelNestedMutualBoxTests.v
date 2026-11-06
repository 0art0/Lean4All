(* Distributed under the terms of the MIT license. *)
(** Appendix E in the set model: model TreeM/BoxTreeM first, then identify
    BoxTreeM with the original Box instantiated at the completed TreeM. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedMutualRealization
 NestedMutualBoxTests NestedRepeatedSpecializationTests NestedMutualDeclarationsTests
 NestedMutualSyntaxTests NestedUnaryObservations.
Definition nmb_copy_observation : unary_observation_view nmb_box_body.
Proof. let result := eval vm_compute in (unary_observation_extract nmb_box_body) in
 lazymatch result with Some ?view => exact view end. Defined.
Definition nmb_source_observation : unary_observation_view nrs_box_body.
Proof. let result := eval vm_compute in (unary_observation_extract nrs_box_body) in
 lazymatch result with Some ?view => exact view end. Defined.
Module ModelNestedMutualBoxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMutualRealization.ModelNestedMutualRealization Z C.
Import L.
Set Default Goal Selector "!".
Lemma empty_instance_stable g ind v args : genv_ok g ->
 g.(g_ind) ind [] (subst_instance_valuation [] v) args ≡ g.(g_ind) ind [] v args.
Proof.
 intros [_ [same _]]. apply same. split; [intro level; reflexivity|].
 intro i. destruct i; reflexivity.
Qed.
Section Build.
Context {cf : checker_flags} univs retro rest
 (wellformed : wf (mk_global_env univs rest retro))
 (modeled : env_model (mk_global_env univs rest retro))
 (fresh : fresh_global nmb_target rest) (legal : on_udecl univs Monomorphic_ctx).
Theorem mutual_box_model :
 wf (mk_global_env univs ((nmb_target,InductiveDecl nmb_block)::rest) retro) ×
 env_model (mk_global_env univs ((nmb_target,InductiveDecl nmb_block)::rest) retro).
Proof.
 apply (nested_declaration_model univs retro rest nm_source nmb_target Monomorphic_ctx [] [nmb_main] [nmb_copy]
   wellformed modeled fresh legal);
 [repeat constructor|constructor; constructor|constructor; constructor|apply nmb_bodies_checked|reflexivity|reflexivity].
Qed.
End Build.
Section Completed.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 (declared : declared_minductive Σ nmb_target nmb_block) (v : valuation)
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Definition completed_tree := g.(g_ind) (mkInd nmb_target 0) [] v [].
Definition completed_copy := g.(g_ind) (mkInd nmb_target 1) [] v [].
Definition completed_source_box g0 := ind_of g0 nm_target nmd_parameter_block nrs_box [] v [completed_tree].
Lemma mutual_empty_instance : consistent_instance_ext (Σ,Monomorphic_ctx) Monomorphic_ctx [].
Proof. reflexivity. Qed.
Lemma mutual_substituted_valid : satisfies (subst_instance_valuation [] v) (global_ext_constraints (Σ,Monomorphic_ctx)).
Proof.
 apply (instance_valuation_satisfies Σ Σ Monomorphic_ctx Monomorphic_ctx [] v wellformed eq_refl);
 [exact (em_udecl Σ modeled nmb_target nmb_block declared)|exact mutual_empty_instance|exact valid].
Qed.
Lemma completed_tree_small : completed_tree ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 have small := modeled_unary_payload_small Σ modeled (mkInd nmb_target 1) nmb_block nmb_box_body
   (conj declared eq_refl) nmb_copy_observation [] v [] mutual_substituted_valid eq_refl ttS.
 change (g.(g_ind) (mkInd nmb_target 0) [] (subst_instance_valuation [] v) [] ∈
   𝕍 (lvl (subst_instance_valuation [] v) Sort.type0)) in small.
 exact (transpS (fun A => A ∈ _) (empty_instance_stable g _ v [] (genv_of_ok _)) small).
Qed.
Lemma completed_tree_small_general : completed_tree ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof.
 apply (modeled_completed_family_small Σ modeled Monomorphic_ctx
   (mkInd nmb_target 0) nmb_block nmb_tree_body [] v []);
 [exact (conj declared eq_refl)|left; discriminate|reflexivity|exact mutual_empty_instance|
 exact valid|exact mutual_substituted_valid|exact (mkAndS ttS ttS)].
Qed.
Lemma completed_copy_values x : x ∈ completed_copy ↔
 (∃ a ∈ completed_tree, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 have values := modeled_unary_values Σ modeled (mkInd nmb_target 1) nmb_block nmb_box_body
   (conj declared eq_refl) nmb_copy_observation Monomorphic_ctx [] v [] x mutual_empty_instance valid
   (mkAndS ttS ttS) eq_refl.
 change (x ∈ completed_copy ↔ (∃ a ∈ g.(g_ind) (mkInd nmb_target 0) [] (subst_instance_valuation [] v) [],
   x ≡ ⟨tag 0;enc [a]⟩)) in values.
 have same := empty_instance_stable g (mkInd nmb_target 0) v [] (genv_of_ok _).
 split; intro member.
 - destruct (fstS values member) as [a [inside code]]. exists a. split; [|exact code].
   exact (transpS (fun A => a ∈ A) same inside).
 - apply (sndS values). destruct member as [a [inside code]]. exists a. split; [|exact code].
   exact (transpS (fun A => a ∈ A) (sym same) inside).
Qed.
Lemma completed_source_values g0 x : x ∈ completed_source_box g0 ↔
 (∃ a ∈ completed_tree, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 apply (nonrecursive_unary_values g0 nm_target nmd_parameter_block nrs_box nrs_box_body
   nmb_source_observation [] v [completed_tree] x); try reflexivity.
 change (TrueS ∧ (completed_tree ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0) ∧ TrueS)).
 split; [constructor|]. split; [exact completed_tree_small|constructor].
Qed.
Theorem completed_box_equivalence g0 : completed_copy ≡ completed_source_box g0.
Proof. apply (unary_realizations_equal _ _ completed_tree); [exact completed_copy_values|exact (completed_source_values g0)]. Qed.
Lemma completed_wrap a : a ∈ completed_tree -> ⟨tag 0;enc [a]⟩ ∈ completed_copy.
Proof. intro member. apply (sndS (completed_copy_values _)). exists a. split; [exact member|reflexivity]. Qed.
Lemma completed_tree_constructor k bs :
 ctor_fits g (subst_instance_valuation [] v) nmb_block nmb_tree_body [] [] k bs ->
 ctor_val nmb_tree_body k bs ∈ completed_tree.
Proof.
 intro fits.
 have informative : ind_informative nmb_tree_body by (left; discriminate).
 destruct (em_ind Σ modeled Monomorphic_ctx (mkInd nmb_target 0) nmb_block nmb_tree_body [] v []
   (conj declared eq_refl) informative mutual_empty_instance valid (mkAndS ttS ttS)) as [same].
 apply (transpS (fun A => ctor_val nmb_tree_body k bs ∈ A) (sym same)).
 have member := ind_sem_intro g nmb_block nmb_tree_body k [] v [] [] bs eq_refl fits.
 exact member.
Qed.
Definition realized_leaf := g.(g_ctor) (mkInd nmb_target 0) 0 [] v [].
Definition realized_node b := g.(g_ctor) (mkInd nmb_target 0) 1 [] v [unary_to_copy b].
Lemma realized_leaf_code : realized_leaf ≡ ⟨tag 0;enc []⟩.
Proof. destruct (em_ctor Σ modeled (mkInd nmb_target 0) 0 nmb_block nmb_tree_body [] v [] (conj declared eq_refl)) as [same]. exact same. Qed.
Lemma realized_node_code b : realized_node b ≡ ⟨tag 1;enc [b]⟩.
Proof. destruct (em_ctor Σ modeled (mkInd nmb_target 0) 1 nmb_block nmb_tree_body [] v [b] (conj declared eq_refl)) as [same]. exact same. Qed.
Lemma realized_leaf_member : realized_leaf ∈ completed_tree.
Proof.
 apply (transpS (fun x => x ∈ completed_tree) (sym realized_leaf_code)).
 apply (completed_tree_constructor 0 []).
 change (0 ≡ 0 ∧ TrueS ∧ (nil : list ZFSet) ≡ []). repeat split; try reflexivity; constructor.
Qed.
Lemma realized_node_member g0 b : b ∈ completed_source_box g0 -> realized_node b ∈ completed_tree.
Proof.
 intro member. apply (transpS (fun x => x ∈ completed_tree) (sym (realized_node_code b))).
 apply (completed_tree_constructor 1 [b]).
 change (1 ≡ 1 ∧ (b ∈ g.(g_ind) (mkInd nmb_target 1) [] (subst_instance_valuation [] v) [] ∧ TrueS) ∧
   (nil : list ZFSet) ≡ []).
 split; [reflexivity|]. split; [|reflexivity]. split; [|constructor].
 apply (transpS (fun A => b ∈ A) (sym (empty_instance_stable g _ v [] (genv_of_ok _)))).
 exact (transpS (fun A => b ∈ A) (sym (completed_box_equivalence g0)) member).
Qed.
Theorem realized_node_wrap_leaf (g0 : genv) : realized_node ⟨tag 0;enc [realized_leaf]⟩ ∈ completed_tree.
Proof.
 apply (realized_node_member g0). apply (sndS (completed_source_values g0 _)).
 exists realized_leaf. split; [exact realized_leaf_member|reflexivity].
Qed.
Lemma realized_node_beta b :
 g.(g_branch) (mkInd nmb_target 0) 1 [] v [] (realized_node b) ≡ [b].
Proof.
 destruct (em_branch Σ modeled (mkInd nmb_target 0) 1 nmb_block nmb_tree_body [] v [] (realized_node b)
   (conj declared eq_refl)) as [same].
 refine (trans same _).
 refine (trans (fequal (branch_sem g nmb_block nmb_tree_body 1 [] v []) (realized_node_code b)) _).
 change ([dnth 0 (psnd ⟨tag 1;enc [b]⟩)] ≡ [b]).
 apply (fequal (fun x => [x])). refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
 exact (dnth_enc 0 [b] ltac:(constructor)).
Qed.
Lemma realized_wrap_beta a :
 g.(g_branch) (mkInd nmb_target 1) 0 [] v [] ⟨tag 0;enc [a]⟩ ≡ [a].
Proof.
 destruct (em_branch Σ modeled (mkInd nmb_target 1) 0 nmb_block nmb_box_body [] v [] ⟨tag 0;enc [a]⟩
   (conj declared eq_refl)) as [same].
 exact (trans same (unary_branch_beta g nmb_block nmb_box_body nmb_copy_observation [] v [] a)).
Qed.
(** The nested interface inherits induction from the mutual target. *)
Definition tree_box_predicate (P Q : ZFSet -> SProp) j (_ : list ZFSet) x :=
 match j with 0 => P x | 1 => Q x | _ => TrueS end.
Lemma realized_mutual_induction (P Q : ZFSet -> SProp) :
 P ⟨tag 0;enc []⟩ ->
 (forall b, b ∈ completed_copy -> Q b -> P ⟨tag 1;enc [b]⟩) ->
 (forall a, a ∈ completed_tree -> P a -> Q ⟨tag 0;enc [a]⟩) ->
 (forall a, a ∈ completed_tree -> P a) ∧ (forall b, b ∈ completed_copy -> Q b).
Proof.
 intros leaf node wrap.
 assert (step : rec_step g nmb_target nmb_block [] v (tree_box_predicate P Q)).
 { intros j body k cd pv iv bs found constructor_found count params fits ih.
   destruct pv; [|discriminate count].
   destruct j as [|[|j]]; cbn in found; [| |rw nth_error_nil in found; discriminate].
   - inversion found; subst body. destruct k as [|[|k]]; cbn in constructor_found;
       [| |rw nth_error_nil in constructor_found; discriminate].
     + inversion constructor_found; subst cd. destruct bs as [|a bs].
       * exact leaf.
       * destruct (eqS_S_0 _ (fstS fits)).
     + inversion constructor_found; subst cd.
       destruct bs as [|b [|a rest]].
       * destruct (eqS_S_0 _ (sym (fstS fits))).
       * assert (member : b ∈ completed_copy).
         { apply (transpS (fun A => b ∈ A) (empty_instance_stable g _ v [] (genv_of_ok _))).
           exact (fstS (fstS (sndS fits))). }
         apply node; [exact member|].
         exact (ih 0 (vass nm_name Sort.type0 (nmb_family 1)) [] (mkInd nmb_target 1) [] [] sProp
           eq_refl eq_refl eq_refl eq_refl ∅ empty_in_oneS member).
       * destruct (eqS_S_0 _ (fequal Nat.pred (fstS fits))).
   - inversion found; subst body. destruct k as [|k]; cbn in constructor_found;
       [|rw nth_error_nil in constructor_found; discriminate].
     inversion constructor_found; subst cd.
     destruct bs as [|a [|b rest]].
     + destruct (eqS_S_0 _ (sym (fstS fits))).
     + assert (member : a ∈ completed_tree).
       { apply (transpS (fun A => a ∈ A) (empty_instance_stable g _ v [] (genv_of_ok _))).
         exact (fstS (fstS (sndS fits))). }
       apply wrap; [exact member|].
       exact (ih 0 (vass nm_name Sort.type0 (nmb_family 0)) [] (mkInd nmb_target 0) [] [] sProp
         eq_refl eq_refl eq_refl eq_refl ∅ empty_in_oneS member).
     + destruct (eqS_S_0 _ (fequal Nat.pred (fstS fits))). }
 split; intros value member.
 - destruct (em_rec Σ modeled nmb_target nmb_block [] v (tree_box_predicate P Q) declared eq_refl step
     0 [] value member) as [result]. exact result.
 - destruct (em_rec Σ modeled nmb_target nmb_block [] v (tree_box_predicate P Q) declared eq_refl step
     1 [] value member) as [result]. exact result.
Qed.
Theorem realized_nested_induction (P : ZFSet -> SProp) :
 P ⟨tag 0;enc []⟩ ->
 (forall a, a ∈ completed_tree -> P a -> P ⟨tag 1;enc [⟨tag 0;enc [a]⟩]⟩) ->
 forall x, x ∈ completed_tree -> P x.
Proof.
 intros leaf node.
 refine (fstS (realized_mutual_induction P
   (fun b => ∃ a ∈ completed_tree, P a ∧ b ≡ ⟨tag 0;enc [a]⟩) leaf _ _)).
 - intros b member [a [inside [hypothesis code]]].
   exact (transpS (fun b => P ⟨tag 1;enc [b]⟩) (sym code) (node a inside hypothesis)).
 - intros a inside hypothesis. exists a. split; [exact inside|]. split; [exact hypothesis|reflexivity].
Qed.
End Completed.
End ModelNestedMutualBoxTests.
