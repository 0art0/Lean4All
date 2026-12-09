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

(* ---- run 211: merged from ModelNestedUniformTelescopeTests.v ---- *)
(** Dependent field/result substitution, including a local definition. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCaseInstantiation PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedUniformTelescope NestedMutualSyntaxTests.
Import MetaRocq.SetModel.Nested.ModelNestedUniformTelescope.NestedUniformTelescope.
From Stdlib Require Import ssreflect.
Definition nut_parameters : context :=
 [vass nm_name Sort.type1 (tSort Sort.type0); vass nm_name Sort.type1 (tSort Sort.type0)].
Definition nut_fields : context :=
 [vdef nm_name Sort.type0 (tRel 0) (tRel 2);
  vass nm_name Sort.type0 (tRel 1); vass nm_name Sort.type0 (tRel 1)].
Definition nut_actual := [tRel 1;tRel 0].
Definition nut_indices := [tRel 2;tRel 1;tRel 0;tRel 3;tRel 4].
Example nut_partial_fields :
 map decl_type (nested_uniform_fields [] 1 nut_actual nut_fields) = [tRel 2;tRel 1;tRel 2].
Proof. reflexivity. Qed.
Example nut_partial_indices :
 map (nested_uniform_result [] 1 nut_actual 3) nut_indices =
 [tRel 2;tRel 1;tRel 0;tRel 3;tRel 5].
Proof. reflexivity. Qed.
Example nut_definition_not_argument : context_assumptions nut_fields = 2.
Proof. reflexivity. Qed.
Lemma nut_parameter_substitution : context_subst nut_parameters nut_actual (List.rev nut_actual).
Proof. apply context_subst_assumption_context; [repeat constructor|reflexivity]. Qed.

Definition nut_constructor : constructor_body :=
 {| cstr_name := "indexed"; cstr_args := nut_fields; cstr_indices := nut_indices; cstr_arity := 2;
    cstr_type := it_mkProd_or_LetIn (nut_fields ++ nut_parameters) Sort.type0
       (tInd (mkInd nm_target 0) [] ([tRel 4;tRel 3] ++ nut_indices)) |}.
Module ModelNestedUniformTelescopeTests (Import Z : IZFU).
Include ModelNestedUniformTelescope.ModelNestedUniformTelescope Z.
Import L.
Set Default Goal Selector "!".
Example nut_generic_fields_fit g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_fits g v [] 1 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [x;y;y;B;A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_source_fields_fit g v A B x y : x ∈ A -> y ∈ B ->
 nested_bound_fits g v [] nut_fields nut_indices
   (tenv g v (List.rev nut_parameters) (scons B (scons A (fun _ => ∅)))
     (map (interp g v (scons B (scons A (fun _ => ∅)))) nut_actual)) [x;y] [x;y;y;B;A].
Proof.
 intros hx hy. apply (sndS (nested_uniform_source_constructor_fits g v [] 1
   nut_parameters nut_actual nut_fields nut_indices (scons B (scons A (fun _ => ∅)))
   [x;y] [x;y;y;B;A] nut_parameter_substitution)).
 exact (nut_generic_fields_fit g v A B x y hx hy).
Qed.
Example nut_wrong_result_rejected g v A B x y z :
 nested_generic_fits g v [] 1 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [z;y;y;B;A] -> x ≡ z.
Proof.
 intros [_ [_ equal]]. exact (fequal (fun values => nth 0 values ∅) equal).
Qed.
Example nut_residual_value_changes g v A B B' x y : x ∈ A -> y ∈ B' ->
 nested_generic_fits g v [] 1 [tRel 2;tRel 0] nut_fields nut_indices
   (scons B' (scons B (scons A (fun _ => ∅)))) [x;y] [x;y;y;B';A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_nullary_fits g v E : nested_generic_fits g v [] 0 [] [] [] E [] [].
Proof. split; [reflexivity|]. split; [exact ttS|reflexivity]. Qed.
Example nut_constructor_value_preserved g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_constructor g v [] 1 nut_actual [nut_constructor]
   (scons B (scons A (fun _ => ∅))) [x;y;y;B;A] (fun k bs => ⟨tag k;enc bs⟩) ⟨tag 0;enc [x;y]⟩.
Proof.
 intros hx hy. apply (fstS (nested_uniform_constructor_operator g v [] 1 nut_parameters nut_actual
   [nut_constructor] (scons B (scons A (fun _ => ∅))) [x;y;y;B;A] (fun k bs => ⟨tag k;enc bs⟩)
   ⟨tag 0;enc [x;y]⟩ nut_parameter_substitution)).
 exists 0, [x;y]. split; [exact (nut_source_fields_fit g v A B x y hx hy)|reflexivity].
Qed.
Example nut_all_parameters_generic g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_fits g v [] 0 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [x;y;y;B;A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_no_residual_parameters g v A B x y : x ∈ A -> y ∈ B ->
 nested_generic_fits g v [] 2 nut_actual nut_fields nut_indices
   (scons B (scons A (fun _ => ∅))) [x;y] [x;y;y;B;A].
Proof. intros hx hy. split; [reflexivity|]. split; [split; [exact hx|split; [exact hy|exact ttS]]|reflexivity]. Qed.
Example nut_existing_model_membership g v md body A B x y :
 genv_ok g -> md.(ind_params) = nut_parameters -> md.(ind_npars) = 2 ->
 body.(ind_ctors) = [nut_constructor] -> x ∈ A -> y ∈ B ->
 ctor_val body 0 [x;y] ∈ ind_sem g md body [] v ([A;B] ++ [x;y;y;B;A]).
Proof.
 intros good params count constructors hx hy.
 set (E := scons B (scons A (fun _ => ∅))).
 assert (substituted : context_subst (subst_instance [] md.(ind_params)) nut_actual (List.rev nut_actual)).
 { rw params. apply context_subst_assumption_context; [repeat constructor|reflexivity]. }
 assert (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params))) by (rw params; reflexivity).
 assert (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args))).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. reflexivity. }
 assert (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
 { intros [|k] cd found; rw constructors in found; cbn in found; [|destruct k; discriminate].
   inversion found; subst cd. rw params. repeat constructor. }
 change (ctor_val body 0 [x;y] ∈ ind_sem g md body [] v
   (map (interp g v E) nut_actual ++ [x;y;y;B;A])).
 apply (sndS (nested_uniform_container_membership g v [] 1 md body nut_actual E good substituted
   params_scoped fields_scoped indices_scoped [x;y;y;B;A] (ctor_val body 0 [x;y]) ltac:(rw count; reflexivity))).
 exists 0. rw constructors. exists [x;y]. split; [exact (nut_generic_fields_fit g v A B x y hx hy)|reflexivity].
Qed.
End ModelNestedUniformTelescopeTests.

(* ---- run 211: merged from ModelNestedStratifiedTests.v ---- *)
(** Two mutually recursive families have distinct declared value universes.
    Their captured type is small, while an additional changing index is
    unrestricted. This is a semantic signature, not a PCUIC typing proof. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedStratified.
Module ModelNestedStratifiedTests (Import Z : IZFU).
Include ModelNestedStratified.ModelNestedStratified Z.
Import L.
Set Default Goal Selector "!".
Record nst_index n := {
 nst_carrier : ZFSet;
 nst_key : ZFSet;
 nst_carrier_small : nst_carrier ∈ 𝕍 n
}.
Definition nst_code n side (i : nst_index n) := ⟨tag side;⟨nst_carrier n i;nst_key n i⟩⟩.
Definition nst_valid n i := pfst (psnd i) ∈ 𝕍 n.
Definition nst_data i (_ : nat) := pfst (psnd i).
Definition nst_domain (_ : ZFSet) c (_ : nat) (_ : ZFSet) := if c =? 0 then ∅ else setSingl ∅.
Definition nst_child i (_ _ : nat) (_ _ : ZFSet) :=
 ⟨tsel 2 (pfst i) (fun side => tag (1-side));⟨pfst (psnd i);𝒫 (psnd (psnd i))⟩⟩.
Definition nst_value (_ : ZFSet) c nr (h : nat -> ZFSet -> ZFSet) :=
 ⟨tag c;⟨nr;if c =? 0 then ∅ else h 0 ∅⟩⟩.
Lemma nst_child_valid n i c p nr d : nst_valid n i -> c < 2 -> p < 1 -> nr ∈ nst_data i c ->
 d ∈ nst_domain i c p nr -> nst_valid n (nst_child i c p nr d).
Proof.
 intros hi _ _ _ _.
 assert (same : pfst (psnd (nst_child i c p nr d)) ≡ pfst (psnd i)).
 { unfold nst_child. refine (trans (b:=pfst ⟨pfst (psnd i);𝒫 (psnd (psnd i))⟩) _ _); [apply fequal, psnd_pair|apply pfst_pair]. }
 exact (transpS (fun X => X ∈ 𝕍 n) (sym same) hi).
Qed.
Lemma nst_data_small n i c : nst_valid n i -> c < 2 -> nst_data i c ∈ 𝕍 n.
Proof. intros hi _. exact hi. Qed.
Lemma nst_domain_small n i c p nr : nst_valid n i -> c < 2 -> p < 1 -> nr ∈ nst_data i c ->
 nst_domain i c p nr ∈ 𝕍 n.
Proof. intros. unfold nst_domain. destruct (c =? 0); [apply empty_in_univ|apply setSingl_sorting, empty_in_univ]. Qed.
Lemma nst_value_ext n i c nr h h' : nst_valid n i -> c < 2 -> nr ∈ nst_data i c ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ≡ h' p d) ->
 nst_value i c nr h ≡ nst_value i c nr h'.
Proof.
 intros _ _ _ _ same. unfold nst_value. apply (fequal (fun x => ⟨tag c;⟨nr;x⟩⟩)).
 destruct (c =? 0) eqn:zero; [reflexivity|]. apply same; [lia|].
 unfold nst_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nst_value_small n i c nr h : nst_valid n i -> c < 2 -> nr ∈ nst_data i c ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ∈ 𝕍 n) -> nst_value i c nr h ∈ 𝕍 n.
Proof.
 intros valid _ nr_in children. unfold nst_value.
 apply setMkPair_sorting; [apply tag_in_univ|]. apply setMkPair_sorting.
 - exact (ZFuniv_trans _ _ _ nr_in valid).
 - destruct (c =? 0) eqn:zero; [apply empty_in_univ|]. apply children; [lia|].
   unfold nst_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nst_value_inj n i c c' nr nr' h h' : nst_valid n i -> c < 2 -> c' < 2 ->
 nr ∈ nst_data i c -> nr' ∈ nst_data i c' ->
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nst_domain i c' p nr' -> h' p d ∈ 𝕍 n) ->
 nst_value i c nr h ≡ nst_value i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
 (forall p d, p < 1 -> d ∈ nst_domain i c p nr -> h p d ≡ h' p d).
Proof.
 intros _ _ _ _ _ _ _ equal. destruct (pair_inj _ _ _ _ equal) as [tags fields].
 have constructors := tag_inj _ _ tags. destruct constructors.
 destruct (pair_inj _ _ _ _ fields) as [datum values]. split; [reflexivity|]. split; [exact datum|].
 intros p d hp hd. assert (p = 0) by lia. subst p.
 unfold nst_domain in hd. destruct (c =? 0) eqn:zero.
 - destruct (ZFinempty _ hd).
 - apply inSetSingl in hd. destruct hd. exact values.
Qed.
Lemma nst_code_data n side (i : nst_index n) : pfst (psnd (nst_code n side i)) ≡ nst_carrier n i.
Proof.
 unfold nst_code. refine (trans (b:=pfst ⟨nst_carrier n i;nst_key n i⟩) _ _); [apply fequal, psnd_pair|apply pfst_pair].
Qed.
Lemma nst_code_valid n side (i : nst_index n) : nst_valid n (nst_code n side i).
Proof. exact (transpS (fun X => X ∈ 𝕍 n) (sym (nst_code_data n side i)) (nst_carrier_small n i)). Qed.
Lemma nst_main_valid n (i : nst_index n) : nst_valid (S n) (nst_code n 0 i).
Proof.
 exact (transpS (fun X => X ∈ 𝕍 (S n)) (sym (nst_code_data n 0 i))
   (univ_le_incl (n:=n) (m:=S n) ltac:(lia) _ (nst_carrier_small n i))).
Qed.
Definition nst_main n := stratified_main_operator 2 1 nst_data nst_domain nst_child nst_value (nst_code n 0) (nst_code n 1).
Definition nst_container n := stratified_container_operator 2 1 nst_data nst_domain nst_child nst_value (nst_code n 0) (nst_code n 1).
Example nst_nested_different_universes n :
 exS (nst_index n -> ZFSet) (fun Main => exS (nst_index n -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 (S n)) ∧ (forall i, Container i ∈ 𝕍 n) ∧
 (forall i x, x ∈ Main i ↔ nested_main (nst_main n) (nst_container n) (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container (nst_container n) (fun ix => ix.2 ∈ Main ix.1) (i,x)))).
Proof.
 exact (stratified_nested_set_model 2 1 nst_data nst_domain nst_child nst_value nst_valid
 nst_child_valid nst_data_small nst_domain_small nst_value_ext nst_value_small nst_value_inj
 (nst_code n 0) (nst_code n 1) (fun _ => S n) (fun _ => n) (nst_main_valid n) (nst_code_valid n 1)).
Qed.
Definition nst_next n (i : nst_index n) : nst_index n :=
 {| nst_carrier := nst_carrier n i; nst_key := 𝒫 (nst_key n i); nst_carrier_small := nst_carrier_small n i |}.
Example nst_recursive_change n side (i : nst_index n) c p nr d : side < 2 ->
 nst_child (nst_code n side i) c p nr d ≡ nst_code n (1-side) (nst_next n i).
Proof.
 intro bound. unfold nst_child, nst_code, nst_next.
 refine (trans (b:=⟨tsel 2 (tag side) (fun side => tag (1-side));⟨nst_carrier n i;𝒫 (nst_key n i)⟩⟩) _ _).
 - apply fequal2; [apply (fequal (fun x => tsel 2 x (fun side => tag (1-side)))); apply pfst_pair|].
   apply fequal2; [refine (trans (b:=pfst ⟨nst_carrier n i;nst_key n i⟩) _ _); [apply fequal, psnd_pair|apply pfst_pair]|].
   apply fequal. refine (trans (b:=psnd ⟨nst_carrier n i;nst_key n i⟩) _ _); [apply fequal, psnd_pair|apply psnd_pair].
 - apply (fequal2 (fun a b => ⟨a;b⟩)); [exact (tsel_tag 2 side (fun side => tag (1-side)) bound)|reflexivity].
Qed.
Example nst_unbounded_key n A : A ∈ 𝕍 n ->
 exS (nst_index n) (fun i => nst_key n i ≡ 𝕍 (S n) ∧ nst_valid n (nst_code n 1 i)).
Proof.
 intro small. exists {|nst_carrier := A;nst_key := 𝕍 (S n);nst_carrier_small := small|}.
 split; [reflexivity|apply nst_code_valid].
Qed.
Lemma nst_main_monotone n X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (nst_main n X Y) (nst_main n X' Y').
Proof. apply stratified_main_mono. Qed.
Lemma nst_container_monotone n X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (nst_container n X Y) (nst_container n X' Y').
Proof. apply stratified_container_mono. Qed.
Example nst_main_leaf n (i : nst_index n) nr : nr ∈ nst_carrier n i ->
 nested_main (nst_main n) (nst_container n) (i,⟨tag 0;⟨nr;∅⟩⟩).
Proof.
 intro datum. apply (nested_lfp_closed _ (nested_operator_mono _ _ (nst_main_monotone n) (nst_container_monotone n))).
 split; [exact ttS|]. exists 0. split; [apply lt_ltS; lia|]. exists nr. split.
 - exact (transpS (fun A => nr ∈ A) (sym (nst_code_data n 0 i)) datum).
 - exists (fun _ _ => ∅). split; [intros p d hp hd; destruct (ZFinempty _ hd)|reflexivity].
Qed.
Example nst_main_calls_container n (i : nst_index n) nr x : nr ∈ nst_carrier n i ->
 specialized_container (nst_main n) (nst_container n) (nst_next n i,x) ->
 nested_main (nst_main n) (nst_container n) (i,⟨tag 1;⟨nr;x⟩⟩).
Proof.
 intros datum member. apply (nested_lfp_closed _ (nested_operator_mono _ _ (nst_main_monotone n) (nst_container_monotone n))).
 split; [exact ttS|]. exists 1. split; [apply lt_ltS; lia|]. exists nr. split.
 - exact (transpS (fun A => nr ∈ A) (sym (nst_code_data n 0 i)) datum).
 - exists (fun _ _ => x). split; [|reflexivity]. intros p d hp hd.
   right. exists (nst_next n i). split; [exact (nst_recursive_change n 0 i 1 p nr d ltac:(lia))|exact member].
Qed.
Example nst_container_calls_main n (i : nst_index n) nr x : nr ∈ nst_carrier n i ->
 nested_main (nst_main n) (nst_container n) (nst_next n i,x) ->
 specialized_container (nst_main n) (nst_container n) (i,⟨tag 1;⟨nr;x⟩⟩).
Proof.
 intros datum member.
 apply (nested_lfp_closed _ (fun Y Y' le => nst_container_monotone n _ _ Y Y' (fun _ h => h) le)).
 split; [exact ttS|]. exists 1. split; [apply lt_ltS; lia|]. exists nr. split.
 - exact (transpS (fun A => nr ∈ A) (sym (nst_code_data n 1 i)) datum).
 - exists (fun _ _ => x). split; [|reflexivity]. intros p d hp hd.
   left. exists (nst_next n i). split; [exact (nst_recursive_change n 1 i 1 p nr d ltac:(lia))|exact member].
Qed.
End ModelNestedStratifiedTests.

(* ---- run 211: merged from ModelNestedFibresTests.v ---- *)
(** A recursive family changes a potentially large administrative index at
    every edge. Its values still inhabit the fixed small universe. These are
    semantic signature regressions, not PCUIC typing certificates. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelNestedFibres.
Module ModelNestedFibresTests (Import Z : IZFU).
Include ModelNestedFibres.ModelNestedFibres Z.
Import L.
Set Default Goal Selector "!".
Definition nfp_data (_ : ZFSet) (_ : nat) := setSingl ∅.
Definition nfp_domain (_ : ZFSet) c (_ : nat) (_ : ZFSet) := if c =? 0 then ∅ else setSingl ∅.
Definition nfp_child i (_ _ : nat) (_ _ : ZFSet) := 𝒫 i.
Definition nfp_value (_ : ZFSet) c (_ : ZFSet) (h : nat -> ZFSet -> ZFSet) :=
 ⟨tag c; if c =? 0 then ∅ else h 0 ∅⟩.
Definition nfp_valid (_ : ZFSet) := TrueS.
Lemma nfp_child_valid i c p nr d : nfp_valid i -> c < 2 -> p < 1 -> nr ∈ nfp_data i c ->
 d ∈ nfp_domain i c p nr -> nfp_valid (nfp_child i c p nr d).
Proof. intros; exact ttS. Qed.
Lemma nfp_data_small n i c : nfp_valid i -> c < 2 -> nfp_data i c ∈ 𝕍 n.
Proof. intros; apply setSingl_sorting, empty_in_univ. Qed.
Lemma nfp_domain_small n i c p nr : nfp_valid i -> c < 2 -> p < 1 ->
 nr ∈ nfp_data i c -> nfp_domain i c p nr ∈ 𝕍 n.
Proof. intros. unfold nfp_domain. destruct (c =? 0); [apply empty_in_univ|apply setSingl_sorting, empty_in_univ]. Qed.
Lemma nfp_value_ext n i c nr h h' : nfp_valid i -> c < 2 -> nr ∈ nfp_data i c ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ≡ h' p d) ->
 nfp_value i c nr h ≡ nfp_value i c nr h'.
Proof.
 intros _ _ _ _ equal. unfold nfp_value. apply (fequal (fun x => ⟨tag c;x⟩)).
 destruct (c =? 0) eqn:zero; [reflexivity|]. apply equal; [lia|].
 unfold nfp_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nfp_value_small n i c nr h : nfp_valid i -> c < 2 -> nr ∈ nfp_data i c ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ∈ 𝕍 n) -> nfp_value i c nr h ∈ 𝕍 n.
Proof.
 intros _ _ _ small. unfold nfp_value. apply setMkPair_sorting; [apply tag_in_univ|].
 destruct (c =? 0) eqn:zero; [apply empty_in_univ|]. apply small; [lia|].
 unfold nfp_domain. rw zero. apply inSetSingl; reflexivity.
Qed.
Lemma nfp_value_inj n i c c' nr nr' h h' : nfp_valid i -> c < 2 -> c' < 2 ->
 nr ∈ nfp_data i c -> nr' ∈ nfp_data i c' ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < 1 -> d ∈ nfp_domain i c' p nr' -> h' p d ∈ 𝕍 n) ->
 nfp_value i c nr h ≡ nfp_value i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
 (forall p d, p < 1 -> d ∈ nfp_domain i c p nr -> h p d ≡ h' p d).
Proof.
 intros _ _ _ nr_in nr_in' _ _ equal.
 destruct (pair_inj _ _ _ _ equal) as [tags values].
 have ctors := tag_inj _ _ tags. destruct ctors. split; [reflexivity|].
 apply inSetSingl in nr_in. apply inSetSingl in nr_in'. split; [exact (trans nr_in (sym nr_in'))|].
 intros p d hp hd. assert (p = 0) by lia. subst p.
 unfold nfp_domain in hd. destruct (c =? 0) eqn:zero.
 - destruct (ZFinempty _ hd).
 - apply inSetSingl in hd. destruct hd. cbn in values. exact values.
Qed.
Definition nfp_family n := nested_fibre_set 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n.
Example nfp_each_fibre_small n i : nfp_family n i ∈ 𝕍 n.
Proof.
 exact (nested_fibre_set_small 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n
  nfp_child_valid (nfp_data_small n) (nfp_domain_small n) (nfp_value_ext n)
  (nfp_value_small n) (nfp_value_inj n) i ttS).
Qed.
Example nfp_large_index_small_values n : nfp_family n (𝕍 (S n)) ∈ 𝕍 n.
Proof. apply nfp_each_fibre_small. Qed.
Example nfp_index_changes k root path c nr p d : c < 2 -> p < 1 ->
 nested_path_index 2 1 nfp_child root (S k) (nested_path_step path c nr p d) ≡
 𝒫 (nested_path_index 2 1 nfp_child root k path).
Proof. apply nested_path_index_step. Qed.
Example nfp_leaf n i : ⟨tag 0;∅⟩ ∈ nfp_family n i.
Proof.
 apply (sndS (nested_fibre_set_equation 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n
   (nfp_value_small n) i ⟨tag 0;∅⟩)).
 split; [exact ttS|]. exists 0. split; [apply lt_ltS; lia|]. exists ∅.
 split; [apply inSetSingl; reflexivity|]. exists (fun _ _ => ∅). split; [|reflexivity].
 intros p d _ impossible. destruct (ZFinempty _ impossible).
Qed.
Example nfp_branch n i x : x ∈ nfp_family n (𝒫 i) -> ⟨tag 1;x⟩ ∈ nfp_family n i.
Proof.
 intro hx. apply (sndS (nested_fibre_set_equation 2 1 nfp_data nfp_domain nfp_child nfp_value nfp_valid n
   (nfp_value_small n) i ⟨tag 1;x⟩)).
 split; [exact ttS|]. exists 1. split; [apply lt_ltS; lia|]. exists ∅.
 split; [apply inSetSingl; reflexivity|]. exists (fun _ _ => x). split; [intros; exact hx|reflexivity].
Qed.
Example nfp_two_steps n i : ⟨tag 1;⟨tag 1;⟨tag 0;∅⟩⟩⟩ ∈ nfp_family n i.
Proof. apply nfp_branch, nfp_branch, nfp_leaf. Qed.

(** Captured types range over the whole universe, but each box fibre only
    needs the elements of its own captured type as constructor data. *)
Definition nfb_data (A : ZFSet) (_ : nat) := A.
Definition nfb_domain (_ : ZFSet) (_ _ : nat) (_ : ZFSet) := ∅.
Definition nfb_value (_ : ZFSet) (_ : nat) x (_ : nat -> ZFSet -> ZFSet) := ⟨tag 0;enc [x]⟩.
Lemma nfb_value_small n A c nr h : A ∈ 𝕍 n -> c < 1 -> nr ∈ nfb_data A c ->
 (forall p d, p < 0 -> d ∈ nfb_domain A c p nr -> h p d ∈ 𝕍 n) -> nfb_value A c nr h ∈ 𝕍 n.
Proof.
 intros small _ present _. apply setMkPair_sorting; [apply tag_in_univ|].
 apply enc_in_univ. split; [exact (ZFuniv_trans _ _ _ present small)|exact ttS].
Qed.
Definition nfb_family n := nested_fibre_set 1 0 nfb_data nfb_domain nfp_child nfb_value (fun A => A ∈ 𝕍 n) n.
Example nfb_all_captured_types n A : A ∈ 𝕍 n -> nfb_family n A ∈ 𝕍 n.
Proof.
 intro valid. unfold nfb_family. refine (nested_fibre_set_small 1 0 nfb_data nfb_domain nfp_child nfb_value
   (fun A => A ∈ 𝕍 n) n _ _ _ _ (nfb_value_small n) _ A valid).
 - intros i c p nr d hi hc hp. lia.
 - intros i c hi hc. exact hi.
 - intros i c p nr hi hc hp. lia.
 - intros; reflexivity.
 - intros i c c' nr nr' h h' hi hc hc' hn hn' hh hh' equal.
   assert (c = c') by lia. subst c'. split; [reflexivity|].
   have tuple := enc_inj [nr] [nr'] eq_refl (sndS (pair_inj _ _ _ _ equal)).
   split; [exact (fequal (fun l => nth 0 l ∅) tuple)|]. intros p d hp. lia.
Qed.
Example nfb_exact_values n A x : x ∈ nfb_family n A ↔
 A ∈ 𝕍 n ∧ (∃ a ∈ A, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 split; intro present.
 - apply (fstS (nested_fibre_set_equation 1 0 nfb_data nfb_domain nfp_child nfb_value (fun A => A ∈ 𝕍 n) n
     (nfb_value_small n) A x)) in present.
   destruct present as [valid [c [hc [a [ha [h [children value]]]]]]].
   split; [exact valid|]. exists a. split; [exact ha|exact value].
 - apply (sndS (nested_fibre_set_equation 1 0 nfb_data nfb_domain nfp_child nfb_value (fun A => A ∈ 𝕍 n) n
     (nfb_value_small n) A x)).
   destruct present as [valid [a [ha value]]]. split; [exact valid|].
   exists 0. split; [apply lt_ltS; lia|]. exists a. split; [exact ha|].
   exists (fun _ _ => ∅). split; [intros p d hp; lia|exact value].
Qed.
Example nfb_unrestricted_source n A x : A ∈ 𝕍 n ->
 nested_lfp (nested_fibre_operator 1 0 nfb_data nfb_domain nfp_child nfb_value (fun _ => TrueS)) (A,x) ->
 x ∈ nfb_family n A.
Proof.
 intros valid present. apply (sndS (nested_fibre_membership 1 0 nfb_data nfb_domain nfp_child nfb_value
   (fun A => A ∈ 𝕍 n) n (nfb_value_small n) A x)).
 apply (sndS (nested_fibre_guard_irrelevant 1 0 nfb_data nfb_domain nfp_child nfb_value
   (fun A => A ∈ 𝕍 n) ltac:(intros i c p nr d hi hc hp; lia) A x valid)). exact present.
Qed.
End ModelNestedFibresTests.
