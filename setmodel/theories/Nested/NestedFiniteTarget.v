(* Distributed under the terms of the MIT license. *)
(** Ordinary mutual targets for the nullary catalog fragment. Family numbers
    are retained verbatim; original/copy provenance is external to this backend.
    No parameter, capture, index or non-nullary field is silently erased. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations
 NestedMutualChecking SupportedSpec SupportedDec.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition finite_field := (aname * nat)%type.
Record finite_family := { ff_name : ident; ff_constructors : list (ident * list finite_field) }.
Fixpoint finite_constructor_view (fields : list finite_field) :=
 match fields with [] => ncv_result []
 | (na,i)::rest => ncv_argument na Sort.type0 Sort.type0 (nfv_recursive i []) (finite_constructor_view rest)
 end.
Definition finite_family_view b : nested_body_view :=
 {| nbv_name := b.(ff_name); nbv_captures := []; nbv_indices := [];
    nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := map (fun c => (c.1,finite_constructor_view c.2)) b.(ff_constructors) |}.
Definition finite_target target bs :=
 nested_declaration_block target Monomorphic_ctx [] (map finite_family_view bs) [].
Definition finite_fields_bounded n (fields : list finite_field) := forallb (fun field => (binder_relevance field.1 == Relevant) && (field.2 <? n)) fields.
Definition finite_target_bounded bs :=
 forallb (fun b => forallb (fun c => finite_fields_bounded #|bs| c.2) b.(ff_constructors)) bs.
Lemma finite_constructor_result fields : nested_constructor_result (finite_constructor_view fields) = [].
Proof. induction fields as [|[na i] rest IH]; cbn; auto. Qed.
Lemma finite_body_lookup target bs i b : nth_error bs i = Some b ->
 nth_error (finite_target target bs).(ind_bodies) i =
 Some (nested_declaration_body target [] #|bs| [] i (finite_family_view b)).
Proof.
 intro found. unfold finite_target, nested_declaration_block. cbn [ind_bodies].
 rw length_map app_nil_r nth_error_mapi nth_error_map found. reflexivity.
Qed.
Lemma finite_body_count target bs : #|(finite_target target bs).(ind_bodies)| = #|bs|.
Proof. unfold finite_target, nested_declaration_block; cbn. now rw mapi_length length_app length_map Nat.add_0_r. Qed.
Section Target.
Context (source target : kername) (bs : list finite_family).
Let md := finite_target target bs.
Lemma finite_ref_valid Γ i : i < #|bs| -> nested_field_valid source target md #|bs| Γ (nfv_recursive i []).
Proof.
 intro bound. destruct (nth_error bs i) as [b|] eqn:found.
 - apply nfv_valid_recursive with (body := nested_declaration_body target [] #|bs| [] i (finite_family_view b));
   [exact bound|now apply finite_body_lookup|reflexivity|constructor].
 - apply nth_error_None in found. lia.
Qed.
Lemma finite_constructor_valid Γ fields : finite_fields_bounded #|bs| fields ->
 nested_constructor_valid source target md #|bs| Γ (finite_constructor_view fields).
Proof.
 induction fields as [|[na i] rest IH] in Γ |- *; cbn; [intro; constructor; constructor|].
 move=> /andP [/andP [relevant first] others]. apply ncv_valid_argument;
 [apply finite_ref_valid; now apply Nat.ltb_lt|now apply IH].
Qed.
Section Checking.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Let staged := arities_env Σ target md.
Lemma finite_family_typed Γ i : i < #|bs| -> wf_local staged Γ ->
 staged ⨾ Γ ⊢ tInd (mkInd target i) [] [] : tSort Sort.type0.
Proof.
 intros bound local. destruct (nth_error bs i) as [b|] eqn:found; [|apply nth_error_None in found; lia].
 replace Sort.type0 with (subst_instance_sort [] Sort.type0) by
   (apply closedu_subst_instance_univ; reflexivity).
 eapply type_Ind with (mdecl := arities_decl md)
   (idecl := arities_body (nested_declaration_body target [] #|bs| [] i (finite_family_view b)));
 [exact local| |reflexivity|constructor].
 split; [left; reflexivity|]. cbn [arities_decl ind_bodies].
 rw nth_error_map. unfold md. rw (finite_body_lookup _ _ _ _ found). reflexivity.
Qed.
Lemma finite_field_typed Γ (na : aname) i : binder_relevance na = Relevant -> i < #|bs| -> wf_local staged Γ ->
 lift_typing typing staged Γ (j_vass_s na (tInd (mkInd target i) [] []) Sort.type0).
Proof. intros relevant bound local. split; [exact tt|]. exists Sort.type0. split; [now apply finite_family_typed|constructor; split; [reflexivity|now rw relevant]]. Qed.
Lemma finite_constructor_typed Γ fields result : finite_fields_bounded #|bs| fields -> result < #|bs| ->
 wf_local staged Γ -> nested_constructor_typed staged target [] #|bs| result Sort.type0 Γ (finite_constructor_view fields).
Proof.
 induction fields as [|[na i] rest IH] in Γ |- *; cbn.
 - intros bounded result_bound local. apply nct_result. now apply finite_family_typed.
 - move=> /andP [/andP [relevant first] others] result_bound local. apply Nat.ltb_lt in first. apply eqb_eq in relevant.
   apply nct_argument; [now apply finite_field_typed|].
   apply IH; [exact others|exact result_bound|].
   apply localenv_cons_abs; [exact local|now apply finite_field_typed].
Qed.
Lemma finite_constructor_small fields :
 Forall (fun s => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) s Sort.type0) (nested_constructor_universes (finite_constructor_view fields)).
Proof.
 induction fields as [|[na i] rest IH]; cbn; [constructor|].
 apply List.Forall_app. split; [exact IH|]. constructor; [right; reflexivity|constructor].
Qed.
Lemma finite_body_checked result b : result < #|bs| ->
 forallb (fun c => finite_fields_bounded #|bs| c.2) b.(ff_constructors) ->
 nested_body_check Σ source target md #|bs| [] result (finite_family_view b).
Proof.
 intros result_bound bounded. constructor.
 - apply type_Sort; [constructor|apply wf_sort_type0].
 - cbn [finite_family_view nbv_constructors]. apply All_map. apply forall_nth_error_All.
   intros k [name fields] found. have fields_bound : finite_fields_bounded #|bs| fields.
   { apply (proj1 (forallb_forall _ _) bounded (name,fields)). now apply nth_error_In in found. }
   constructor.
   + now apply finite_constructor_valid.
   + unfold nested_constructor_parameters. cbn. now rw finite_constructor_result.
   + apply finite_constructor_typed; [exact fields_bound|exact result_bound|constructor].
   + cbn. rw finite_constructor_result. constructor.
 - split; [constructor; left; reflexivity|constructor]. unfold check_constructors_smaller. cbn.
   repeat apply Forall_map. apply Forall_forall. intros [name fields] member. apply finite_constructor_small.
 - reflexivity.
Qed.
Theorem finite_bodies_checked : finite_target_bounded bs ->
 Alli (nested_body_check Σ source target md #|bs| []) 0 (map finite_family_view bs).
Proof.
 intro bounded. apply forall_nth_error_Alli. intros i view found. cbn.
 rw nth_error_map in found. destruct (nth_error bs i) as [b|] eqn:body; [|discriminate].
 inversion found; subst view. apply finite_body_checked.
 - apply nth_error_Some. rw body. discriminate.
 - apply (proj1 (forallb_forall _ _) bounded b). now apply nth_error_In in body.
Qed.
Theorem finite_target_checked : finite_target_bounded bs ->
 on_inductive (lift_typing typing) Σ target md.
Proof.
 intro bounded. unfold md, finite_target.
 apply (nested_declaration_block_checked Σ source target Monomorphic_ctx [] (map finite_family_view bs) []);
 [repeat constructor|constructor; constructor|constructor; constructor|].
 rw length_map app_nil_r. now apply finite_bodies_checked.
Qed.
End Checking.
End Target.

Definition finite_context target (fields : list finite_field) :=
 map (fun field => vass field.1 Sort.type0 (tInd (mkInd target field.2) [] [])) fields.
Lemma finite_constructor_fields target n fields :
 nested_constructor_fields target [] n (finite_constructor_view fields) = finite_context target fields.
Proof. induction fields as [|[na i] rest IH]; cbn; [reflexivity|now rw IH]. Qed.
Lemma finite_context_recursive target fields recs : rec_args_ok target recs (finite_context target fields).
Proof.
 induction fields as [|[na i] rest IH] in recs |- *; cbn; [reflexivity|].
 have all_true : forallb (fun _ : nat => true) recs = true.
 { apply forallb_forall. reflexivity. }
 rw all_true. apply IH.
Qed.
Lemma finite_context_plain target fields : plain_telb target (List.rev (finite_context target fields)).
Proof.
 unfold plain_telb. rw forallb_rev forallb_map. apply forallb_forall.
 intros [na i] member. cbn. now rw eqb_refl.
Qed.
Lemma finite_context_lets target fields :
 forallb (fun d => option_default (no_ind_occ target) d.(decl_body) true) (List.rev (finite_context target fields)).
Proof. rw forallb_rev forallb_map. apply forallb_forall. intros [na i] member. reflexivity. Qed.
Lemma finite_bodies_forallb target bs (P : one_inductive_body -> bool) :
 (forall i b, P (nested_declaration_body target [] #|bs| [] i (finite_family_view b))) ->
 forallb P (finite_target target bs).(ind_bodies).
Proof.
 intro each. unfold finite_target, nested_declaration_block. cbn [ind_bodies]. rw length_map app_nil_r.
 apply forallb_forall. intros body member. apply In_nth_error in member. destruct member as [i found].
 rw nth_error_mapi nth_error_map in found.
 destruct (nth_error bs i) as [b|]; [|discriminate]. inversion found; subst. apply each.
Qed.
Theorem finite_target_supported target bs : supported_declb target (finite_target target bs).
Proof.
 unfold supported_declb. apply orb_true_intro. right. unfold rel_blockb. apply finite_bodies_forallb.
 intros i b. cbn. rw !forallb_map. apply forallb_forall. intros [name fields] member. cbn.
 rw finite_constructor_fields List.rev_involutive.
 change (forallb (fun d => option_default (no_ind_occ target) d.(decl_body) true)
   (List.rev (finite_context target fields)) && rec_args_ok target [] (finite_context target fields) = true).
 now rw finite_context_lets finite_context_recursive.
Qed.
Theorem finite_target_plain target bs : plain_declb target (finite_target target bs).
Proof.
 unfold plain_declb. apply andb_true_intro. split.
 - unfold plain_positivityb. cbn [finite_target nested_declaration_block ind_params nested_binders_context].
   apply finite_bodies_forallb. intros i b. cbn. rw !forallb_map.
   apply forallb_forall. intros [name fields] member. cbn. rw finite_constructor_fields.
   apply finite_context_plain.
 - unfold sprop_elim_proofsb. apply finite_bodies_forallb. reflexivity.
Qed.
