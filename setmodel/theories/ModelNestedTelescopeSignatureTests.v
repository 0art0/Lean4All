(* Distributed under the terms of the MIT license. *)
(** A captured-type list telescope exercises dependent environments, recursive
    placeholders, recovered child parameters, and erased constructor values.
    The field-interpretation obligations are discharged explicitly. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 ModelNestedTelescopeSignature NestedMutualSyntaxTests.
Module ModelNestedTelescopeSignatureTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedTelescopeSignature.ModelNestedTelescopeSignature Z NC.
Import L.
Set Default Goal Selector "!".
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
Lemma nts_bottom i v E ind instance args x : inductive_mind ind = nm_target ->
 x ∈ interp ((fun _ : ZFSet => nts_base) i) v E (tInd ind instance args) -> x ≡ ∅.
Proof. intros _ hx. apply in_oneS. exact hx. Qed.
Lemma nts_tags i c c' : c < 2 -> c' < 2 -> nts_matches i c -> nts_matches i c' -> c ≡ c' -> c ≡ c'.
Proof. intros _ _ _ _ equal. exact equal. Qed.
Definition nts_data v := telescope_data nts_fields (fun _ => nts_base) (fun _ => v) nts_env nts_matches.
Definition nts_domain v := telescope_domain nm_target nts_fields (fun _ => nts_base) (fun _ => v) nts_env.
Definition nts_child v := telescope_child nm_target nts_fields (fun _ => nts_base) (fun _ => v) nts_env nts_encode.
Definition nts_value v := telescope_value nm_target nts_fields (fun _ => nts_base) (fun _ => v) nts_env (fun c => c).
Example nts_computed_position_bound : telescope_positions 2 nts_fields = 2.
Proof. reflexivity. Qed.
Example nts_cons_data v A x : x ∈ A -> enc [x;∅] ∈ nts_data v (enc [A]) 1.
Proof.
 intro hx. apply ZFincomp. split; [|exact ttS]. apply in_tset.
 exists [x;∅]. split; [reflexivity|]. split; [reflexivity|]. cbn [tsat nts_fields].
 split; [change (x ∈ pfst ⟨A;∅⟩); exact (transpS (fun X => x ∈ X) (sym (pfst_pair _ _)) hx)|].
 split; [apply empty_in_oneS|exact ttS].
Qed.
Example nts_data_small_from_fields v n i c : nts_valid n i -> c < 2 -> nts_data v i c ∈ 𝕍 n.
Proof.
 exact (telescope_data_small nm_target 1 2 nts_fields (fun _ => nts_base) (fun _ => v) nts_env []
 nts_encode nts_matches nts_valid (nts_local_typing v) n i c).
Qed.
Example nts_recursive_child_parameters v A x :
 nts_child v (enc [A]) 1 1 (enc [x;∅]) ∅ ≡ enc [A].
Proof.
 unfold nts_child, telescope_child, telescope_fields.
 cbn [nts_fields context_assumptions].
 refine (trans (fequal (fun bs => nts_encode (cbw (nts_fields 1) 0 1)
  (cargw nm_target nts_base v (nts_fields 1) (nts_env (enc [A])) bs 0 1 ∅)) (dec_enc [x;∅])) _).
 cbn [cargw nts_fields nts_env nts_encode interp scons dargs denv decompose_prod_assum].
 exact (fequal (fun a => enc [a]) (pfst_pair _ _)).
Qed.
Example nts_erased_cons_value v i x tail :
 nts_value v i 1 (enc [x;∅]) (fun _ _ => tail) ≡ ⟨tag 1;enc [x;tail]⟩.
Proof.
 unfold nts_value, telescope_value, telescope_fields. cbn [nts_fields context_assumptions].
 refine (trans (fequal (fun bs => ⟨tag 1;enc (merge nm_target nts_base v (nts_fields 1) (nts_env i) bs (fun _ _ => tail) 0)⟩)
  (dec_enc [x;∅])) _). reflexivity.
Qed.
Example nts_inadmissible_data_empty v i :
 telescope_data nts_fields (fun _ => nts_base) (fun _ => v) nts_env (fun _ _ => FalseS) i 1 ≡ ∅.
Proof.
 apply ZFext; intros x hx; [apply ZFincomp in hx; destruct (sndS hx)|destruct (ZFinempty _ hx)].
Qed.
Example nts_inadmissible_large_telescope_small n A : ZFcomp A (fun _ => FalseS) ∈ 𝕍 n.
Proof. apply nested_guarded_small. intros impossible. destruct impossible. Qed.
Record nts_index (n : nat) : Set := {
 nts_carrier : ZFSet;
 nts_key : ZFSet;
 nts_carrier_small : nts_carrier ∈ 𝕍 n
}.
Definition nts_code n (i : nts_index n) := ⟨nts_carrier n i; nts_key n i⟩.
Lemma nts_code_valid n (i : nts_index n) : nts_valid n (nts_code n i).
Proof.
 exact (transpS (fun X => X ∈ 𝕍 n) (sym (pfst_pair _ _)) (nts_carrier_small n i)).
Qed.
Definition nts_main v n result_ok := telescope_selected_main nm_target 2 nts_fields
 (fun _ => nts_base) (fun _ => v) nts_env nts_encode nts_matches (fun c => c)
 result_ok (nts_code n) (nts_code n).
Definition nts_container v n result_ok := telescope_selected_container nm_target 2 nts_fields
 (fun _ => nts_base) (fun _ => v) nts_env nts_encode nts_matches (fun c => c)
 result_ok (nts_code n) (nts_code n).
Example nts_captured_list_set_model v n result_ok :
 exS (nts_index n -> ZFSet) (fun Main => exS (nts_index n -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 n) ∧ (forall i, Container i ∈ 𝕍 n) ∧
 (forall i x, x ∈ Main i ↔ nested_main (nts_main v n result_ok) (nts_container v n result_ok) (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container (nts_container v n result_ok)
   (fun ix => ix.2 ∈ Main ix.1) (i,x)))).
Proof.
 exact (telescope_selected_nested_set_model nm_target 1 2 nts_fields (fun _ => nts_base) (fun _ => v)
 nts_env [] nts_encode nts_matches (fun c => c) nts_valid nts_shapes (nts_local_typing v) nts_bottom nts_tags
 result_ok (nts_code n) (nts_code n) (fun _ => n) (fun _ => n) (nts_code_valid n) (nts_code_valid n)).
Qed.
Example nts_unfiltered_nil v i :
 F.nested_fibre_operator 2 (telescope_positions 2 nts_fields) (nts_data v) (nts_domain v)
   (nts_child v) (nts_value v) (fun _ => TrueS) (fun _ => FalseS) (i,⟨tag 0;enc []⟩).
Proof.
 split; [exact ttS|]. exists 0. split; [apply lt_ltS; lia|]. exists (enc []). split.
 - apply ZFincomp. split; [|exact ttS]. apply in_tset. exists []. split; [reflexivity|]. split; [reflexivity|exact ttS].
 - exists (fun _ _ => ∅). split; [intros p d hp hd; destruct (ZFinempty _ hd)|reflexivity].
Qed.
Example nts_result_constraint_not_forgotten v Q i x :
 telescope_selected_operator nm_target 2 nts_fields (fun _ => nts_base) (fun _ => v) nts_env
 nts_encode nts_matches (fun c => c) (fun _ _ _ => FalseS) Q (i,x) -> FalseS.
Proof. intros [c [hc [nr [hnr [h [children [impossible value]]]]]]]. exact impossible. Qed.
End ModelNestedTelescopeSignatureTests.
