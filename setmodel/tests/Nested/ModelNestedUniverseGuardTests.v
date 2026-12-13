(* Distributed under the terms of the MIT license. *)
(** A bounded candidate is not necessarily a small parameter. The actual
    global Box lookup is not covariant on all subsets of its parameter
    universe: its parameter guard rejects the entire universe. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedExtractedFixedPoint
 NestedRepeatedSpecializationTests NestedMutualDeclarationsTests NestedMutualSyntaxTests
 NestedMutualDeclarations NestedMutualSyntax SupportedDec SupportedNestedSpec SupportedNestedDec.
From Stdlib Require Import ssreflect.
Module GuardKernelExample.
Inductive GuardBox (A : Type) := wrap : A -> GuardBox A.
Inductive GuardTree := leaf : GuardTree | node : GuardBox GuardTree -> GuardTree.
Definition inhabited_node : GuardTree := node (wrap GuardTree leaf).
End GuardKernelExample.
Definition guard_tree_view :=
 {| nbv_name := "GuardTree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf",ncv_result []);("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd nrs_box [] [nrs_tree])) (ncv_result []))] |}.
Definition guard_tree_block := nested_declaration_block nm_source Monomorphic_ctx [] [guard_tree_view] [].
Definition guard_tree_body := nested_declaration_body nm_source [] 1 [] 0 guard_tree_view.
Example guard_tree_outside_supported_fragment : plain_declb nm_source guard_tree_block = false.
Proof. reflexivity. Qed.
(** It is, however, inside the nested MVP fragment, restrictions R2 (faithful
    annotations) and R3 (rigid sources) included: the non-monotonicity
    below is caused by the parameter-size guard of the container's
    semantics ([pars_fit]), not by syntax.  So no decidable syntactic
    restriction of [nested_supported] excludes it, and the direct
    least-fixed-point route for M6 is closed (see the handoff). *)
Example guard_tree_nested_supported :
 nested_supportedb [(nm_target, InductiveDecl nmd_parameter_block)] nm_source guard_tree_block = true.
Proof. reflexivity. Qed.
Example guard_tree_rigid :
 nested_rigid_sources [(nm_target, InductiveDecl nmd_parameter_block)] nm_source guard_tree_block = true.
Proof. reflexivity. Qed.
Module ModelNestedUniverseGuardTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedExtractedFixedPoint.ModelNestedExtractedFixedPoint Z C.
Import L.
Set Default Goal Selector "!".
Lemma universe_not_member_itself n : 𝕍 n ∈ 𝕍 n -> FalseS.
Proof.
 intro inside. pose (D := { x ϵ 𝕍 n ∣ x ∈ x -> FalseS }).
 assert (small : D ∈ 𝕍 n) by (apply setComp_sorting; exact inside).
 assert (absent : D ∈ D -> FalseS).
 { intro member. pose proof (fstS (ZFincomp _ _ _) member) as specification. exact (sndS specification member). }
 apply absent. apply ZFincomp. split; assumption.
Qed.
Definition box_parameter_universe v := 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Definition actual_box g v A := ind_of g nm_target nmd_parameter_block nrs_box [] v [A].
Lemma actual_box_parameter_guard g v A x : x ∈ actual_box g v A -> A ∈ box_parameter_universe v.
Proof.
 unfold actual_box, ind_of. cbn [inductive_mind]. rw eqb_refl.
 change (x ∈ { y ϵ ind_sem g nmd_parameter_block nrs_box_body [] v [A] ∣
   pars_fit g nmd_parameter_block (subst_instance_valuation [] v) [A] ∧ projs_ok nrs_box_body y } -> A ∈ box_parameter_universe v).
 intro member. apply ZFincomp in member. destruct member as [_ [fit _]].
 change (TrueS ∧ (A ∈ box_parameter_universe v ∧ TrueS)) in fit.
 exact (fstS (sndS fit)).
Qed.
Lemma actual_box_large_empty g v x : x ∈ actual_box g v (box_parameter_universe v) -> FalseS.
Proof. intro member. exact (universe_not_member_itself _ (actual_box_parameter_guard g v _ x member)). Qed.
Lemma actual_box_intro g v A a : A ∈ box_parameter_universe v -> a ∈ A ->
 ctor_val nrs_box_body 0 [a] ∈ actual_box g v A.
Proof.
 intros small member. unfold actual_box, ind_of. cbn [inductive_mind]. rw eqb_refl.
 change (ctor_val nrs_box_body 0 [a] ∈
 { y ϵ ind_sem g nmd_parameter_block nrs_box_body [] v [A] ∣
   pars_fit g nmd_parameter_block (subst_instance_valuation [] v) [A] ∧ projs_ok nrs_box_body y }).
 apply ZFincomp. split.
 - change (ctor_val nrs_box_body 0 [a] ∈ ind_sem_v g nmd_parameter_block nrs_box_body (subst_instance_valuation [] v) [A]).
   apply (sndS (in_ind_sem_v _ _ _ _ _ _)). exists 0, [a]. split; [reflexivity|].
   change (#|[a]| ≡ 1 ∧ (a ∈ A ∧ TrueS) ∧ (nil : list ZFSet) ≡ []).
   repeat split; try reflexivity; try constructor; exact member.
 - split.
   + change (TrueS ∧ (A ∈ box_parameter_universe v ∧ TrueS)).
     repeat split; try constructor; exact small.
   + unfold projs_ok. cbn. intros i p found. rw nth_error_nil in found. discriminate.
Qed.
Theorem actual_box_not_covariant_on_bounded_candidates g v :
 (forall A B, A ⊂ box_parameter_universe v -> B ⊂ box_parameter_universe v ->
   A ⊂ B -> actual_box g v A ⊂ actual_box g v B) -> FalseS.
Proof.
 intro covariance. pose (A := setSingl ∅).
 assert (small : A ∈ box_parameter_universe v) by (apply setSingl_sorting, empty_in_univ).
 assert (bounded : A ⊂ box_parameter_universe v).
 { intros a member. exact (ZFuniv_trans _ _ _ member small). }
 assert (inhabited : ctor_val nrs_box_body 0 [∅] ∈ actual_box g v A).
 { apply actual_box_intro; [exact small|apply inSetSingl; reflexivity]. }
 apply (actual_box_large_empty g v (ctor_val nrs_box_body 0 [∅])).
 exact (covariance A (box_parameter_universe v) bounded (fun _ member => member) bounded _ inhabited).
Qed.
Definition guard_base := block_base (genv_of [(nm_target,InductiveDecl nmd_parameter_block)]) nm_source guard_tree_block.
Definition guard_small : vfam := fun _ _ _ x => x ∈ setSingl ∅.
Definition guard_large : vfam := fun _ _ _ _ => TrueS.
Lemma guard_candidates_grow : vfam_le guard_small guard_large.
Proof. intros w j args x member. exact ttS. Qed.
Lemma guard_small_invariant : vfam_inv guard_small.
Proof. intros w w' same j args x member. exact member. Qed.
Lemma guard_large_invariant : vfam_inv guard_large.
Proof. intros w w' same j args x member. exact member. Qed.
Lemma guard_small_fibre w :
 fib (bbnd guard_tree_block w) (guard_small w) 0 [] ≡ setSingl ∅.
Proof.
 apply ZFext; intros x member.
 - apply ZFincomp in member. exact (sndS member).
 - apply ZFincomp. split; [|exact member].
   change (x ∈ 𝕍 (lvl w Sort.type0)).
   exact (ZFuniv_trans _ _ _ member (setSingl_sorting (empty_in_univ _))).
Qed.
Lemma guard_large_fibre w :
 fib (bbnd guard_tree_block w) (guard_large w) 0 [] ≡ 𝕍 (lvl w Sort.type0).
Proof.
 apply ZFext; intros x member.
 - apply ZFincomp in member. exact (fstS member).
 - apply ZFincomp. split; [exact member|exact ttS].
Qed.
Definition guard_box_value := ctor_val nrs_box_body 0 [∅].
Definition guard_node_value := ctor_val guard_tree_body 1 [guard_box_value].
Lemma guard_small_node w : blockΨ guard_base nm_source guard_tree_block guard_small w 0 [] guard_node_value.
Proof.
 unfold blockΨ. change (TrueS ∧ TrueS ∧
 guard_node_value ∈ ind_sem_v (gV guard_base nm_source guard_tree_block guard_small)
   guard_tree_block guard_tree_body w [] ∧ projs_ok guard_tree_body guard_node_value).
 split; [exact ttS|]. split; [exact ttS|]. split.
 - apply (sndS (in_ind_sem_v _ _ _ _ _ _)). exists 1, [guard_box_value]. split; [reflexivity|].
   change (1 ≡ 1 ∧ (guard_box_value ∈ actual_box (genv_of []) w
     (fib (bbnd guard_tree_block (subst_instance_valuation [] w))
       (guard_small (subst_instance_valuation [] w)) 0 []) ∧ TrueS) ∧ (nil : list ZFSet) ≡ []).
   split; [reflexivity|]. split; [|reflexivity]. split; [|exact ttS].
   apply (transpS (fun A => guard_box_value ∈ actual_box (genv_of []) w A) (sym (guard_small_fibre _))).
   apply actual_box_intro; [apply setSingl_sorting, empty_in_univ|apply inSetSingl; reflexivity].
 - unfold projs_ok. cbn. intros i p found. rw nth_error_nil in found. discriminate.
Qed.
Lemma guard_large_node_absent w : blockΨ guard_base nm_source guard_tree_block guard_large w 0 [] guard_node_value -> FalseS.
Proof.
 intro step. destruct step as [_ [_ [member _]]].
 apply (fstS (in_ind_sem_v _ _ _ _ _ _)) in member.
 destruct member as [k [fields [value fits]]].
 destruct k as [|[|k]].
 - change (⟨tag 1; enc [guard_box_value]⟩ ≡ ⟨tag 0; enc fields⟩) in value.
   destruct (pair_inj _ _ _ _ value) as [tags _]. apply (eqS_nat_elim _ _ _ (tag_inj _ _ tags)). intro impossible. discriminate.
 - change (#|fields| ≡ 1 ∧
   (hd ∅ fields ∈ actual_box (genv_of []) w
     (fib (bbnd guard_tree_block (subst_instance_valuation [] w))
       (guard_large (subst_instance_valuation [] w)) 0 []) ∧ TrueS) ∧ (nil : list ZFSet) ≡ []) in fits.
   destruct fits as [_ [[field _] _]].
   apply (actual_box_large_empty (genv_of []) w (hd ∅ fields)).
   exact (transpS (fun A => hd ∅ fields ∈ actual_box (genv_of []) w A) (guard_large_fibre _) field).
 - unfold ctor_fits in fits. cbn in fits. rw nth_error_nil in fits. exact fits.
Qed.
Theorem actual_nested_block_not_monotone (w : valuation) :
 (forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
   vfam_le (blockΨ guard_base nm_source guard_tree_block R)
           (blockΨ guard_base nm_source guard_tree_block S)) -> FalseS.
Proof.
 intro monotone. apply (guard_large_node_absent w).
 exact (monotone guard_small guard_large guard_small_invariant guard_large_invariant
   guard_candidates_grow w 0 [] guard_node_value (guard_small_node w)).
Qed.
(** Run 246: the unbounded least fixed point of the block operator (the
    [block_lfp] before design note R245).  The classical counterexample below
    is about it; the bounded [block_lfp] keeps the node (end of file). *)
Definition guard_unbounded_lfp : vfam := fun w j args x =>
 forall R, vfam_inv R -> vfam_le (blockΨ guard_base nm_source guard_tree_block R) R -> R w j args x.
(** The stronger failure below uses classical membership, as in IZFU_EM.
    This is an explicit hypothesis, not a new axiom of the model. *)
Section ClassicalCounterexample.
Context (membership_em : forall x A : ZFSet, x ∈ A ∨ (x ∈ A -> FalseS)).
Definition guard_leaf_value := ctor_val guard_tree_body 0 [].
Definition guard_inhabited_node := ctor_val guard_tree_body 1 [ctor_val nrs_box_body 0 [guard_leaf_value]].
Definition guard_excluding : vfam := fun _ _ _ x => x ≡ guard_inhabited_node -> FalseS.
Lemma guard_inhabited_node_small n : guard_inhabited_node ∈ 𝕍 n.
Proof.
 change (⟨tag 1; enc [⟨tag 0; enc [⟨tag 0; enc []⟩]⟩]⟩ ∈ 𝕍 n).
 apply setMkPair_sorting; [apply tag_in_univ|apply enc_in_univ].
 split; [|exact ttS]. apply setMkPair_sorting; [apply tag_in_univ|apply enc_in_univ].
 split; [|exact ttS]. apply setMkPair_sorting; [apply tag_in_univ|apply enc_in_univ; exact ttS].
Qed.
Lemma guard_excluding_invariant : vfam_inv guard_excluding.
Proof. intros w w' same j args x member. exact member. Qed.
Lemma guard_excluding_not_small w :
 fib (bbnd guard_tree_block w) (guard_excluding w) 0 [] ∈ 𝕍 (lvl w Sort.type0) -> FalseS.
Proof.
 intro small. pose (A := fib (bbnd guard_tree_block w) (guard_excluding w) 0 []).
 assert (cover : A ∪ setSingl guard_inhabited_node ≡ 𝕍 (lvl w Sort.type0)).
 { apply ZFext; intros x member.
   - apply inSetUnion in member. destruct member as [left|right].
     + apply ZFincomp in left. exact (fstS left).
     + apply inSetSingl in right. exact (transpS (fun a => a ∈ 𝕍 (lvl w Sort.type0)) (sym right) (guard_inhabited_node_small _)).
   - apply inSetUnion. destruct (membership_em x (setSingl guard_inhabited_node)) as [equal|different].
     + right. exact equal.
     + left. apply ZFincomp. split; [exact member|]. intro equal. apply different. apply inSetSingl. exact equal. }
 apply (universe_not_member_itself (lvl w Sort.type0)).
 apply (transpS (fun B => B ∈ 𝕍 (lvl w Sort.type0)) cover).
 apply setUnion_typing; [exact small|apply setSingl_sorting, guard_inhabited_node_small].
Qed.
Lemma guard_excluding_closed :
 vfam_le (blockΨ guard_base nm_source guard_tree_block guard_excluding) guard_excluding.
Proof.
 intros w j args x step. destruct j as [|j].
 - destruct step as [_ [_ [member _]]].
   apply (fstS (in_ind_sem_v _ _ _ _ _ _)) in member.
   destruct member as [k [fields [value fits]]].
   destruct k as [|[|k]].
   + intro excluded. pose proof (trans (sym value) excluded) as values.
     change (⟨tag 0; enc fields⟩ ≡ ⟨tag 1; enc [ctor_val nrs_box_body 0 [guard_leaf_value]]⟩) in values.
     destruct (pair_inj _ _ _ _ values) as [tags _].
     apply (eqS_nat_elim _ _ _ (tag_inj _ _ tags)). intro impossible. discriminate.
   + change (#|fields| ≡ 1 ∧
      (hd ∅ fields ∈ actual_box (genv_of []) w
       (fib (bbnd guard_tree_block (subst_instance_valuation [] w))
        (guard_excluding (subst_instance_valuation [] w)) 0 []) ∧ TrueS) ∧
      (nil : list ZFSet) ≡ skipn 0 args) in fits.
     destruct fits as [_ [[field _] _]].
     destruct (guard_excluding_not_small _ (actual_box_parameter_guard _ _ _ _ field)).
   + unfold ctor_fits in fits. cbn in fits. rw nth_error_nil in fits. destruct fits.
 - unfold blockΨ in step. cbn in step. rw nth_error_nil in step. destruct step.
Qed.
Theorem actual_nested_lfp_loses_inhabited_node w :
 guard_unbounded_lfp w 0 [] guard_inhabited_node -> FalseS.
Proof.
 intro member. apply (member guard_excluding guard_excluding_invariant guard_excluding_closed). reflexivity.
Qed.
End ClassicalCounterexample.
(** Run 246: the bounded [block_lfp] (design note R245) keeps the inhabited
    node, without classical membership: below any bound the constructors
    grow, and the singleton of the leaf is a small family below it. *)
Lemma guard_leaf_value_small n : guard_leaf_value ∈ 𝕍 n.
Proof. change (⟨tag 0; enc []⟩ ∈ 𝕍 n). apply setMkPair_sorting; [apply tag_in_univ|apply enc_in_univ; exact ttS]. Qed.
Lemma guard_leaf_step R w : blockΨ guard_base nm_source guard_tree_block R w 0 [] guard_leaf_value.
Proof.
 unfold blockΨ. change (TrueS ∧ TrueS ∧
 guard_leaf_value ∈ ind_sem_v (gV guard_base nm_source guard_tree_block R)
   guard_tree_block guard_tree_body w [] ∧ projs_ok guard_tree_body guard_leaf_value).
 split; [exact ttS|]. split; [exact ttS|]. split.
 - apply (sndS (in_ind_sem_v _ _ _ _ _ _)). exists 0, []. split; [reflexivity|].
   cbn. repeat split; try reflexivity; exact ttS.
 - unfold projs_ok. cbn. intros i p found. rw nth_error_nil in found. discriminate.
Qed.
(** Run 259: the fixed point is empty where the block is positive on no
    closed set of valuations (design note R259); where it is, the node is
    kept. *)
Theorem actual_nested_lfp_keeps_inhabited_node w :
 lfp_wit guard_base nm_source guard_tree_block w ->
 block_lfp guard_base nm_source guard_tree_block w 0 [] guard_inhabited_node.
Proof.
 intros wit. split; [exact wit|]. intros G closedG here R invariant closed below.
 assert (leaf : forall w', G w' -> R w' 0 [] guard_leaf_value)
   by (intros w' gw; exact (closed w' 0 [] _ gw (guard_leaf_step R w'))).
 pose (R0 := fun (w' : valuation) (j : nat) (args : list ZFSet) (x : ZFSet) => x ≡ guard_leaf_value ∧ R w' j args x).
 assert (le0 : vfam_le_on G R0 R) by (intros w' j args x _ h; exact (sndS h)).
 assert (fibre0 : forall w', G w' -> fib (bbnd guard_tree_block w') (R0 w') 0 [] ≡ setSingl guard_leaf_value).
 { intros w' gw. apply ZFext; intros x member.
   - apply ZFincomp in member. apply inSetSingl. exact (fstS (sndS member)).
   - apply inSetSingl in member. apply ZFincomp. split.
     + change (x ∈ 𝕍 (lvl w' Sort.type0)).
       exact (transpS (fun a => a ∈ 𝕍 (lvl w' Sort.type0)) (sym member) (guard_leaf_value_small _)).
     + split; [exact member|]. exact (transpS (fun a => R w' 0 [] a) (sym member) (leaf w' gw)). }
 apply (closed w 0 [] _ here). unfold blockΨ. change (TrueS ∧ TrueS ∧
 guard_inhabited_node ∈ ind_sem_v (gV guard_base nm_source guard_tree_block R)
   guard_tree_block guard_tree_body w [] ∧ projs_ok guard_tree_body guard_inhabited_node).
 split; [exact ttS|]. split; [exact ttS|]. split.
 - apply (sndS (in_ind_sem_v _ _ _ _ _ _)). exists 1, [ctor_val nrs_box_body 0 [guard_leaf_value]]. split; [reflexivity|].
   refine (below R0 R w 0 guard_tree_body [] [] 1 _ here le0 (fun _ _ _ _ _ h => h) eq_refl eq_refl _ _).
   + cbn. exact ttS.
   + change (1 ≡ 1 ∧ (ctor_val nrs_box_body 0 [guard_leaf_value] ∈ actual_box (genv_of []) w
       (fib (bbnd guard_tree_block (subst_instance_valuation [] w))
         (R0 (subst_instance_valuation [] w)) 0 []) ∧ TrueS) ∧ (nil : list ZFSet) ≡ []).
     split; [reflexivity|]. split; [|reflexivity]. split; [|exact ttS].
     apply (transpS (fun A => ctor_val nrs_box_body 0 [guard_leaf_value] ∈ actual_box (genv_of []) w A) (sym (fibre0 _ (proj2 closedG [] w here)))).
     apply actual_box_intro; [apply setSingl_sorting, guard_leaf_value_small|apply inSetSingl; reflexivity].
 - unfold projs_ok. cbn. intros i p found. rw nth_error_nil in found. discriminate.
Qed.
Theorem actual_nested_global_keeps_inhabited_node w :
 lfp_wit guard_base nm_source guard_tree_block (subst_instance_valuation [] w) ->
 guard_inhabited_node ∈ ind_of (genv_of [(nm_target,InductiveDecl nmd_parameter_block)])
 nm_source guard_tree_block (mkInd nm_source 0) [] w [].
Proof.
 intros wit. unfold ind_of. cbn [inductive_mind]. rw eqb_refl.
 change (guard_inhabited_node ∈ fib (bbnd guard_tree_block (subst_instance_valuation [] w))
  (block_lfp guard_base nm_source guard_tree_block (subst_instance_valuation [] w)) 0 []).
 apply ZFincomp. split.
 - change (guard_inhabited_node ∈ 𝕍 (lvl (subst_instance_valuation [] w) Sort.type0)).
   apply guard_inhabited_node_small.
 - exact (actual_nested_lfp_keeps_inhabited_node _ wit).
Qed.
End ModelNestedUniverseGuardTests.
