(** * Option (A′), layer A4 (run 135): the leading fields of a compiled
    original constructor, syntactically

    For a source constructor whose reversed arguments start with a prefix
    [A] before the first occurrence ([#|A| <= mvp_first_occ]), the compiled
    original constructor ([mvp_original_constructor]) starts with the
    fields of [A], renamed and read as constant views
    ([mvp_original_fields_lead]); its result indices are the renamed source
    indices ([mvp_original_result_indices]).  These are the syntactic
    inputs of the capture hypotheses [cap_shape], [capix_val] and
    [Cap_fixed] of the [_np] source realization (ModelNestedTauCapNp.v),
    with [A] the reversed parameters moved to the indices by
    [mvp_np_md].  Not read by the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpNonUniform.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section NpCapSyn.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** The renamed constant reading of a context. *)
Definition mvp_lead_fields (tg : kername) (u : Instance.t) (o : nat) (A : context) : context :=
  map (fun d => vass d.(decl_name) d.(decl_sort)
         (nested_field_target tg u o (mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))))) A.

Lemma mvp_fields_fields_app tg u o f q A B res :
  nested_constructor_fields tg u o (mvp_fields f q (A ++ B) res) =
  mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort) (nested_field_target tg u o (f i d.(decl_type)))) A q ++
  nested_constructor_fields tg u o (mvp_fields f (q + #|A|) B res).
Proof.
  induction A as [|d A IH] in q |- *; cbn; [now rewrite Nat.add_0_r|].
  rewrite IH. f_equal. rewrite (_ : S q + #|A| = q + S #|A|) //; lia.
Qed.

Lemma mvp_fields_result f q T res : nested_constructor_result (mvp_fields f q T res) = res (q + #|T|).
Proof. induction T as [|d T IH] in q |- *; cbn; [now rewrite Nat.add_0_r|]. rewrite IH. f_equal. lia. Qed.

Lemma mvp_fields_length f q T res tg u o : #|nested_constructor_fields tg u o (mvp_fields f q T res)| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma mvp_orig_sorts_lead0 g q (A : context) : q + #|A| <= g -> mvp_orig_sorts Σ kn target md g q A = A.
Proof.
  induction A as [|d A IH] in q |- *; intros hle; cbn; [reflexivity|]. rewrite IH; [cbn in hle; lia|]. f_equal.
  rewrite /mvp_orig_sort. destruct (mvp_occurrence Σ kn target md g q d.(decl_type)) as [[ind k]|] eqn:ho; [|apply mvp_set_sort_id].
  exfalso. have [_ h] := mvp_occurrence_some _ _ _ _ _ _ _ ho. cbn in hle. lia.
Qed.

Lemma mvp_original_field_lead g q t : q < g ->
  mvp_original_field Σ kn target md g q t = mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) t).
Proof.
  intros hq. rewrite /mvp_original_field.
  destruct (mvp_occurrence Σ kn target md g q t) as [[ind k]|] eqn:ho; [|reflexivity].
  exfalso. have [_ h] := mvp_occurrence_some _ _ _ _ _ _ _ ho. lia.
Qed.

Lemma mvp_lead_mapi_rec tg u o g (A : context) q : q + #|A| <= g ->
  mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)
    (nested_field_target tg u o (mvp_original_field Σ kn target md g i d.(decl_type)))) A q = mvp_lead_fields tg u o A.
Proof.
  induction A as [|d A IH] in q |- *; intros hle; cbn; [reflexivity|]. cbn in hle.
  rewrite IH; [lia|]. rewrite mvp_original_field_lead //. lia.
Qed.

(** The leading fields of a compiled original constructor. *)
Lemma mvp_original_fields_lead tg u o (c : constructor_body) A B :
  List.rev c.(cstr_args) = A ++ B -> #|A| <= mvp_first_occ Σ kn (List.rev c.(cstr_args)) ->
  exists F, nested_constructor_fields tg u o (mvp_original_constructor Σ kn target md c).2 = mvp_lead_fields tg u o A ++ F /\
    #|F| = #|B|.
Proof.
  intros e hle. rewrite /mvp_original_constructor /=.
  set g := mvp_first_occ Σ kn (List.rev c.(cstr_args)) in hle |- *. clearbody g.
  rewrite e mvp_orig_sorts_app (mvp_orig_sorts_lead0 g 0 A) // mvp_fields_fields_app mvp_lead_mapi_rec //.
  eexists; split; [reflexivity|]. by rewrite mvp_fields_length mvp_orig_sorts_length.
Qed.

(** The result indices of a compiled original constructor. *)
Lemma mvp_original_result_indices tg u o params res s (c : constructor_body) : #|params| = mvp_npars md ->
  (nested_declaration_constructor tg u o params res s
     (mvp_original_constructor Σ kn target md c)).(cstr_indices) =
  map (nested_map_names (mvp_rename kn target)) c.(cstr_indices).
Proof.
  intros hp. rewrite /nested_declaration_constructor /mvp_original_constructor /= mvp_fields_result.
  rewrite skipn_app mvp_params_at_length hp Nat.sub_diag skipn_0. match goal with |- context [skipn _ (mvp_params_at ?n ?d)] => rewrite -{1}(mvp_params_at_length n d) skipn_all // end.
Qed.

(** ** At the constructors of [mvp_np_md]: the moved parameters [gs] *)

Lemma mvp_reln_vass_map (f : context_decl -> context_decl) l p (Γ : context) :
  (forall d, (f d).(decl_body) = None) -> forallb is_assumption Γ -> reln l p (map f Γ) = reln l p Γ.
Proof.
  intros hf. induction Γ as [|d Γ IH] in l, p |- *; cbn; [reflexivity|].
  move/andP=> [hd hΓ]. destruct (f d) as [na' b' ty' sd'] eqn:efd. have hb := hf d. rewrite efd /= in hb. subst b'.
  destruct d as [na [b|] ty sd]; cbn in hd |- *; [discriminate|]. now apply IH.
Qed.

Lemma mvp_rename_reln rn l p (Γ : context) :
  map (nested_map_names rn) (reln l p Γ) = reln (map (nested_map_names rn) l) p Γ.
Proof.
  induction Γ as [|d Γ IH] in l, p |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty sd]; cbn; now rewrite IH.
Qed.

Lemma mvp_lead_fields_rev tg u o A : List.rev (mvp_lead_fields tg u o A) = mvp_lead_fields tg u o (List.rev A).
Proof. by rewrite /mvp_lead_fields map_rev. Qed.

Lemma mvp_lead_fields_length tg u o A : #|mvp_lead_fields tg u o A| = #|A|.
Proof. by rewrite /mvp_lead_fields length_map. Qed.

Section Np.
Context (gs : context) (hgs : forallb is_assumption gs).
Context (tg : kername) (u : Instance.t) (o : nat) (params : list nested_binder) (res : nat) (s : sort).
Context (hp : #|params| = mvp_npars md).

Definition mvp_np_cap : context := mvp_lead_fields tg u o (List.rev gs).

(** The target constructor compiled from the [np] constructor of [c]. *)
Definition mvp_np_tctor (c : constructor_body) : constructor_body :=
  nested_declaration_constructor tg u o params res s (mvp_original_constructor Σ kn target md (mvp_np_ctor gs c)).

Lemma mvp_np_cap_none : Forall (fun d => d.(decl_body) = None) mvp_np_cap.
Proof. rewrite /mvp_np_cap /mvp_lead_fields. apply Forall_map, Forall_forall. reflexivity. Qed.

Lemma mvp_np_cap_length : #|mvp_np_cap| = #|gs|.
Proof. by rewrite /mvp_np_cap mvp_lead_fields_length List.length_rev. Qed.

(** The capture fields do not mention the target when the renamed moved
    parameters do not. *)
Lemma mvp_np_cap_noocc :
  (forall d, In d gs -> no_ind_occ target (nested_map_names (mvp_rename kn target) d.(decl_type))) ->
  forall q d, nth_error mvp_np_cap q = Some d -> no_ind_occ target d.(decl_type).
Proof.
  intros h q d hd. rewrite /mvp_np_cap /mvp_lead_fields nth_error_map in hd.
  destruct (nth_error (List.rev gs) q) as [d0|] eqn:e; [|discriminate]. cbn in hd. injection hd as <-. cbn.
  have hin : In d0 gs by apply in_rev; exact (nth_error_In _ _ e).
  rewrite mvp_view_of_term_constant; [exact (h _ hin)|]. exact (h _ hin).
Qed.

Context (c : constructor_body) (hocc : #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs))).

Lemma mvp_np_tctor_args : exists F, List.rev (mvp_np_tctor c).(cstr_args) = mvp_np_cap ++ F /\ #|F| = #|c.(cstr_args)|.
Proof.
  have e : List.rev (mvp_np_ctor gs c).(cstr_args) = List.rev gs ++ List.rev c.(cstr_args) by rewrite /= List.rev_app_distr.
  destruct (mvp_original_fields_lead tg u o (mvp_np_ctor gs c) _ _ e) as [F [eF hF]]; [by rewrite List.length_rev|].
  exists F. rewrite /mvp_np_tctor /nested_declaration_constructor /= List.rev_involutive eF. split; [reflexivity|].
  by rewrite hF List.length_rev.
Qed.

Lemma mvp_np_cap_shape : firstn #|gs| (List.rev (mvp_np_tctor c).(cstr_args)) = mvp_np_cap.
Proof.
  destruct mvp_np_tctor_args as [F [e _]].
  have hl : #|gs| = #|mvp_np_cap| by rewrite /mvp_np_cap mvp_lead_fields_length List.length_rev.
  rewrite e hl firstn_app Nat.sub_diag firstn_O firstn_all. apply app_nil_r.
Qed.

Lemma mvp_np_tctor_args_length : #|(mvp_np_tctor c).(cstr_args)| = #|gs| + #|c.(cstr_args)|.
Proof.
  destruct mvp_np_tctor_args as [F [e hF]]. rewrite -List.length_rev e length_app hF.
  by rewrite /mvp_np_cap mvp_lead_fields_length List.length_rev.
Qed.

Lemma mvp_reln_length_asm l p (Γ : context) : forallb is_assumption Γ -> #|reln l p Γ| = #|l| + #|Γ|.
Proof.
  induction Γ as [|d Γ IH] in l, p |- *; cbn; [lia|]. move/andP=> [hd hΓ].
  destruct d as [na [b|] ty sd]; cbn in hd |- *; [discriminate|]. rewrite IH //=.
Qed.

Lemma mvp_np_capix : firstn #|gs| (mvp_np_tctor c).(cstr_indices) =
  to_extended_list_k (List.rev mvp_np_cap) (#|(mvp_np_tctor c).(cstr_args)| - #|gs|).
Proof.
  rewrite mvp_np_tctor_args_length.
  have -> : #|gs| + #|c.(cstr_args)| - #|gs| = #|c.(cstr_args)| by lia.
  rewrite /mvp_np_tctor mvp_original_result_indices // /= map_app.
  rewrite {1}/to_extended_list_k mvp_rename_reln /= -/(to_extended_list_k gs _).
  have hl : #|gs| = #|to_extended_list_k gs #|c.(cstr_args)| | by rewrite /to_extended_list_k mvp_reln_length_asm.
  rewrite {1}hl firstn_app Nat.sub_diag firstn_O app_nil_r firstn_all.
  rewrite /mvp_np_cap mvp_lead_fields_rev List.rev_involutive.
  rewrite /to_extended_list_k /mvp_lead_fields mvp_reln_vass_map //.
Qed.

End Np.

End NpCapSyn.
