(* Distributed under the terms of the MIT license. *)
(** Semantic telescope regressions, not a claim of whole-declaration checking. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 ModelNestedTelescopeReconstruction
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedGenericPositivity.
Module ModelNestedTelescopeReconstructionTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedTelescopeReconstruction.ModelNestedTelescopeReconstruction Z NC.

Import L.
Set Default Goal Selector "!".
(* Keep the fixture in this interpreter instance. *)
Module E.
Definition nts_fields c : list context_decl := match c with
 | 0 => []
 | S _ => [vass nm_name Sort.type0 (tRel 0);
           vass nm_name Sort.type0 (tInd (mkInd nm_target 0) [] [tRel 1])]
 end.
Definition nts_base : genv := {|g_const := fun _ _ _ => ∅;
 g_ind := fun _ _ _ _ => oneS; g_ctor := fun _ _ _ _ _ => ∅;
 g_branch := fun _ _ _ _ _ _ => []|}.
Definition nts_env i k := match k with 0 => pfst i | S _ => ∅ end.
Definition nts_encode (_ : nat) (args : list ZFSet) := enc args.
Definition nts_valid n i := pfst i ∈ 𝕍 n.
Definition nts_matches (_ : ZFSet) (_ : nat) := TrueS.
Lemma nts_shapes c : c < 2 -> ptypes nm_target 1 [] (nts_fields c).
Proof.
 intro hc. destruct c; unfold ptypes; cbn [nts_fields]; [constructor|].
 constructor; [intros _ impossible; discriminate|].
 constructor; [intros _ _; reflexivity|constructor].
Qed.
Lemma nts_local_typing v n i c : nts_valid n i -> c < 2 -> nts_matches i c ->
 tallD nts_base v (QTf nm_target nts_base v n 1 [] (fun j args => nts_valid n (nts_encode j args)))
 (nts_fields c) (nts_env i).
Proof.
 intros hi hc _. destruct c; cbn [nts_fields tallD]; [exact ttS|]. split.
 - unfold QTf, QT. cbn [interp nts_env]. split.
   + split; [exact hi|intros impossible; discriminate].
   + intros impossible; discriminate.
 - intros a ha. cbn [tallD]. split.
   + unfold QTf, QT. cbn [interp nts_base g_ind]. split.
     * split; [apply oneS_in_univ|]. intros _. split; [apply empty_in_oneS|exact ttS].
     * intros _ e he. change (pfst ⟨pfst i;∅⟩ ∈ 𝕍 n).
       exact (transpS (fun X => X ∈ 𝕍 n) (sym (pfst_pair _ _)) hi).
   + intros tail ht. exact ttS.
Qed.
End E.
Definition ntr_valuation : valuation := {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}.
Definition ntr_recursive : vfam := fun _ j _ x => j ≡ 0 ∧ x ∈ 𝕍 0.
Definition ntr_actual := gV E.nts_base nm_target nmd_parameter_block ntr_recursive.
Definition ntr_encode j args := ⟨tag j;enc args⟩.
Definition ntr_children : nested_pred (ZFSet * ZFSet) := fun ix => pfst ix.1 ≡ tag 0 ∧ ix.2 ∈ 𝕍 0.
Definition ntr_valid n i := E.nts_valid n (psnd i).
Definition ntr_env i := E.nts_env (psnd i).
Lemma ntr_agreement : genv_agree (fun name => negb (nm_target == name)) ntr_actual E.nts_base.
Proof.
 split; [intros; reflexivity|]. split; [|split; intros; reflexivity].
 intros ind u v args outside. apply negb_true_iff in outside.
 unfold ntr_actual, gV. cbn [g_ind]. destruct (inductive_mind ind == nm_target) eqn:same; [|reflexivity].
 apply eqb_eq in same. rw same eqb_refl in outside. discriminate.
Qed.
Lemma ntr_independent c : rec_args_strong nm_target nmd_parameter_block [] (E.nts_fields c).
Proof. destruct c; reflexivity. Qed.
Lemma ntr_ready i c : tallD ntr_actual ntr_valuation
 (fun ty env => no_ind_occ nm_target ty = false -> recursive_rebuild_ready ntr_actual ntr_valuation ty env)
 (E.nts_fields c) (ntr_env i).
Proof.
 destruct c; cbn [E.nts_fields tallD]; [exact ttS|]. split; [intros impossible; discriminate|].
 intros a ha. split; [intros _; exact ttS|intros; exact ttS].
Qed.
Lemma ntr_child_member j args a : ntr_children (ntr_encode j args,a) ->
 rebuilt_child nmd_parameter_block ntr_valuation ntr_recursive j args a.
Proof.
 intros [family small].
 assert (same : j ≡ 0) by exact (tag_inj _ _ (trans (sym (pfst_pair _ _)) family)).
 apply (eqS_nat_elim _ _ _ same). intros ->.
 change (a ∈ ZFcomp (𝕍 0) (fun a => 0 ≡ 0 ∧ a ∈ 𝕍 0)).
 apply ZFincomp. split; [exact small|split; [reflexivity|exact small]].
Qed.
Lemma ntr_local_typing n i c : ntr_valid n i -> c < 2 -> E.nts_matches i c ->
 tallD E.nts_base ntr_valuation
  (QTf nm_target E.nts_base ntr_valuation n 1 [] (fun j args => ntr_valid n (ntr_encode j args)))
  (E.nts_fields c) (ntr_env i).
Proof.
 intros valid bound matches.
 refine (tallD_impl _ _ _ _ _ _ _ (E.nts_local_typing ntr_valuation n (psnd i) c valid bound matches)).
 intros t env [qt fit]. split; [exact qt|]. intros shape e he.
 exact (transpS (E.nts_valid n) (sym (psnd_pair _ _)) (fit shape e he)).
Qed.
Example ntr_exact_operator result_ok i x : ntr_valid 0 i ->
 telescope_source_operator nm_target 2 E.nts_fields (fun _ => ntr_valuation) ntr_env
   E.nts_matches (fun c => c) result_ok nmd_parameter_block E.nts_base ntr_recursive (i,x) ↔
 telescope_selected_operator nm_target 2 E.nts_fields (fun _ => E.nts_base) (fun _ => ntr_valuation)
   ntr_env ntr_encode E.nts_matches (fun c => c) result_ok ntr_children (i,x).
Proof.
 intro valid. apply (telescope_source_selected_equation nm_target 1 2 E.nts_fields (fun _ => E.nts_base)
   (fun _ => ntr_valuation) ntr_env [] ntr_encode E.nts_matches (fun c => c) result_ok nmd_parameter_block
   E.nts_base ntr_recursive ntr_valid ntr_local_typing ntr_children 0 i).
 - reflexivity.
 - exact valid.
 - intros; reflexivity.
 - exact ntr_agreement.
 - intros c _ _. exact (ntr_independent c).
 - intros c _ _. destruct c; repeat constructor.
 - intros c _ _. exact (ntr_ready i c).
 - intros j args a [family small]. split; [exact (trans (pfst_pair _ _) (fequal tag family))|exact small].
 - exact ntr_child_member.
Qed.
(** The same operator equation follows from source generic positivity. *)
Example ntr_generic_operator {cf : checker_flags} {gc : GuardChecker} result_ok i x :
 ntr_valid 0 i ->
 telescope_source_operator nm_target 2 E.nts_fields (fun _ => ntr_valuation) ntr_env
   E.nts_matches (fun c => c) result_ok nmd_parameter_block E.nts_base ntr_recursive (i,x) ↔
 telescope_selected_operator nm_target 2 E.nts_fields (fun _ => E.nts_base) (fun _ => ntr_valuation)
   ntr_env ntr_encode E.nts_matches (fun c => c) result_ok ntr_children (i,x).
Proof.
 intro valid.
 eapply (telescope_generic_source_selected_equation nm_target 1 2 E.nts_fields (fun _ => E.nts_base)
   (fun _ => ntr_valuation) ntr_env [] ntr_encode E.nts_matches (fun c => c) result_ok nmd_parameter_block
   E.nts_base ntr_recursive ntr_valid ntr_local_typing generic_reduction_abstraction
   (empty_global_env, Monomorphic_ctx)
   (fun _ _ => [vass nm_name Sort.type0 (tSort Sort.type0); vass nm_name Sort.type0 (tSort Sort.type0)])
   ntr_children 0 i).
 - reflexivity.
 - exact valid.
 - intros; reflexivity.
 - exact ntr_agreement.
 - intros c _ _. destruct c; reflexivity.
 - intros c bound matches q d found assumption recursive.
   destruct c as [|[|c]]; [destruct q; discriminate| |lia].
   destruct q as [|[|q]]; cbn [E.nts_fields] in found; try discriminate.
   + inversion found; subst. cbn in recursive. discriminate.
   + inversion found; subst. split; [reflexivity|].
     eapply gpa_recursive with
       (body := nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view);
       [reflexivity|constructor; [reflexivity|constructor]|split; reflexivity].
   + destruct q; discriminate.
 - intros c _ _. destruct c; repeat constructor.
 - intros c _ _. exact (ntr_ready i c).
 - intros j args a [family small]. split; [exact (trans (pfst_pair _ _) (fequal tag family))|exact small].
 - exact ntr_child_member.
Qed.
Example ntr_selected_reconstructs_cons A x tail : x ∈ A -> tail ∈ 𝕍 0 ->
 tsat ntr_actual ntr_valuation (E.nts_fields 1) (fun i => match i with 0 => A | S _ => ∅ end) [x;tail].
Proof.
 intros hx ht. cbn [E.nts_fields tsat]. split; [exact hx|]. split; [|exact ttS].
 change (tail ∈ ZFcomp (𝕍 0) (fun a => 0 ≡ 0 ∧ a ∈ 𝕍 0)).
 apply ZFincomp. split; [exact ht|split; [reflexivity|exact ht]].
Qed.
Definition ntr_function := tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] []).
Example ntr_function_reconstruction A :
 lam A (fun _ => ∅) ∈ interp E.nts_base ntr_valuation (fun _ => A) ntr_function.
Proof.
 change (cur E.nts_base ntr_valuation ntr_function (fun _ => A) (fun _ => ∅) ∈
   interp E.nts_base ntr_valuation (fun _ => A) ntr_function).
 apply recursive_cur_membership.
 - split; [intros a ha x hx; exact (ZFuniv_trans _ _ _ hx (oneS_in_univ _))|intros; exact ttS].
 - intros e he. apply empty_in_oneS.
Qed.
Example ntr_function_bounded_fibre A :
 lam A (fun _ => ∅) ∈ interp ntr_actual ntr_valuation (fun _ => A) ntr_function.
Proof.
 change (cur ntr_actual ntr_valuation ntr_function (fun _ => A) (fun _ => ∅) ∈
   interp ntr_actual ntr_valuation (fun _ => A) ntr_function).
 apply recursive_cur_membership.
 - split; [|intros; exact ttS]. intros a ha x hx.
   change (x ∈ ZFcomp (𝕍 0) (fun y => 0 ≡ 0 ∧ y ∈ 𝕍 0)) in hx.
   apply ZFincomp in hx. exact (fstS hx).
 - intros e he. change (∅ ∈ ZFcomp (𝕍 0) (fun y => 0 ≡ 0 ∧ y ∈ 𝕍 0)).
   apply ZFincomp. split; [apply empty_in_univ|split; [reflexivity|apply empty_in_univ]].
Qed.
Definition ntr_empty : genv := {|g_const := fun _ _ _ => ∅; g_ind := fun _ _ _ _ => ∅;
 g_ctor := fun _ _ _ _ _ => ∅; g_branch := fun _ _ _ _ _ _ => []|}.
Example ntr_propositional_annotation_requires_inhabitation :
 recursive_rebuild_ready ntr_empty ntr_valuation
   (tProd nm_name Sort.type0 Sort.sProp (tRel 0) (tInd (mkInd nm_target 0) [] [])) (fun _ => oneS) -> FalseS.
Proof. intro ready. exact (ZFinempty _ (ready ∅ empty_in_oneS)). Qed.
Example ntr_empty_domain_does_not_supply_proof_children :
 (forall e, e ∈ dset ntr_empty ntr_valuation
   (tProd nm_name Sort.type0 Sort.sProp (tRel 0) (tInd (mkInd nm_target 0) [] [])) (fun _ => oneS) -> FalseS).
Proof. intros e he. exact (ZFinempty _ he). Qed.
(** The child relation recovers exactly the original bounded family at its
    canonical administrative index, with no correspondence premise. *)
Example ntr_canonical_children md w R j args a :
 telescope_encoded_children md w R (telescope_child_index j args, a) ↔
 telescope_bounded_candidate md R (wabs md w) j args a.
Proof.
 split; [|apply telescope_encoded_children_forward].
 intro child. pose proof (telescope_encoded_children_backward md w R j args a child) as bounded.
 unfold rebuilt_child in bounded. apply ZFincomp in bounded as [_ member]. exact member.
Qed.

End ModelNestedTelescopeReconstructionTests.
