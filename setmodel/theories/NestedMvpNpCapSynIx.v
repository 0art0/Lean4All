(* Distributed under the terms of the MIT license. *)
(** * Run 141 (L6c): the leading fields of a born original constructor
    The born analogue of [NestedMvpNpCapSyn]: for a source constructor
    whose reversed arguments start with a prefix [A] mentioning no [kn],
    the born original constructor ([mvp_original_constructor_sh_ix]) starts
    with the fields of [A], renamed and read as constant views; its result
    indices are the renamed source indices.  At the constructors of
    [mvp_np_md] this gives the capture shape [cap_shape] / [capix] of the
    [_np] source realization for the born block.  Not read by the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpNonUniform NestedMvpNpCapSyn.
From MetaRocq.SetModel Require Import NestedMvpShare NestedMvpIContainerIx NestedMvpCompileIx NestedMvpShareIx.
From Stdlib Require Import ssreflect ssrbool Lia.

Set Default Goal Selector "!".

Section NpCapSynIx.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (tbl : mvp_ctab).

Lemma mvp_first_occ_ix_from_ge q T : q <= mvp_first_occ_ix_from Σ kn q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn; [lia|].
  destruct (_ && _); [lia|]. have := IH (S q). lia.
Qed.

Lemma mvp_first_occ_ix_noocc_app q (A T : context) :
  (forall d, In d A -> no_ind_occ kn d.(decl_type)) -> q + #|A| <= mvp_first_occ_ix_from Σ kn q (A ++ T).
Proof.
  induction A as [|d A IH] in q |- *; intros h; cbn.
  - rewrite Nat.add_0_r. apply mvp_first_occ_ix_from_ge.
  - rewrite (h d (or_introl eq_refl)) andb_false_r /=.
    have := IH (S q) (fun d' hd => h d' (or_intror hd)). lia.
Qed.

Lemma mvp_occurrence_k_ix_lead g q t : q < g -> mvp_occurrence_k_ix Σ kn target md ik g q t = None.
Proof.
  intros hq. rewrite /mvp_occurrence_k_ix.
  have -> : (g <=? q) = false by apply Nat.leb_gt.
  by rewrite andb_false_r.
Qed.

Lemma mvp_orig_sorts_sh_ix_app g q T1 T2 :
  mvp_orig_sorts_sh_ix Σ kn target md ik tbl g q (T1 ++ T2) =
  mvp_orig_sorts_sh_ix Σ kn target md ik tbl g q T1 ++ mvp_orig_sorts_sh_ix Σ kn target md ik tbl g (q + #|T1|) T2.
Proof.
  induction T1 as [|d T1 IH] in q |- *; cbn; [now rewrite Nat.add_0_r|]. now rewrite IH -Nat.add_succ_comm.
Qed.

Lemma mvp_orig_sorts_sh_ix_length g q T : #|mvp_orig_sorts_sh_ix Σ kn target md ik tbl g q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma mvp_orig_sorts_sh_ix_lead0 g q (A : context) : q + #|A| <= g -> mvp_orig_sorts_sh_ix Σ kn target md ik tbl g q A = A.
Proof.
  induction A as [|d A IH] in q |- *; intros hle; cbn; [reflexivity|]. cbn in hle. rewrite IH; [lia|]. f_equal.
  rewrite /mvp_orig_sort_sh_ix mvp_occurrence_k_ix_lead; [lia|]. apply mvp_set_sort_id.
Qed.

Lemma mvp_original_field_sh_ix_lead g q t : q < g ->
  mvp_original_field_sh_ix Σ kn target md ik keys g q t =
  mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) t).
Proof. intros hq. by rewrite /mvp_original_field_sh_ix mvp_occurrence_k_ix_lead. Qed.

Lemma mvp_lead_mapi_rec_ix tg u o g (A : context) q : q + #|A| <= g ->
  mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)
    (nested_field_target tg u o (mvp_original_field_sh_ix Σ kn target md ik keys g i d.(decl_type)))) A q =
  mvp_lead_fields kn target md tg u o A.
Proof.
  induction A as [|d A IH] in q |- *; intros hle; cbn; [reflexivity|]. cbn in hle.
  rewrite IH; [lia|]. rewrite mvp_original_field_sh_ix_lead //. lia.
Qed.

(** The leading fields of a born original constructor. *)
Lemma mvp_original_fields_lead_ix tg u o (c : constructor_body) A B :
  List.rev c.(cstr_args) = A ++ B -> (forall d, In d A -> no_ind_occ kn d.(decl_type)) ->
  exists F, nested_constructor_fields tg u o (mvp_original_constructor_sh_ix Σ kn target md ik keys tbl c).2 =
    mvp_lead_fields kn target md tg u o A ++ F /\ #|F| = #|B|.
Proof.
  intros e hA. rewrite /mvp_original_constructor_sh_ix /=.
  have hle := mvp_first_occ_ix_noocc_app 0 A B hA. rewrite -e /= in hle.
  rewrite /mvp_first_occ_ix. set g := mvp_first_occ_ix_from Σ kn 0 (List.rev c.(cstr_args)) in hle |- *. clearbody g.
  rewrite e mvp_orig_sorts_sh_ix_app (mvp_orig_sorts_sh_ix_lead0 g 0 A) // mvp_fields_fields_app mvp_lead_mapi_rec_ix //.
  eexists; split; [reflexivity|]. by rewrite mvp_fields_length mvp_orig_sorts_sh_ix_length.
Qed.

(** The result indices of a born original constructor. *)
Lemma mvp_original_result_indices_ix tg u o params res s (c : constructor_body) : #|params| = mvp_npars md ->
  (nested_declaration_constructor tg u o params res s
     (mvp_original_constructor_sh_ix Σ kn target md ik keys tbl c)).(cstr_indices) =
  map (nested_map_names (mvp_rename kn target)) c.(cstr_indices).
Proof.
  intros hp. rewrite /nested_declaration_constructor /mvp_original_constructor_sh_ix /= mvp_fields_result.
  rewrite skipn_app mvp_params_at_length hp Nat.sub_diag skipn_0. match goal with |- context [skipn _ (mvp_params_at ?n ?d)] => rewrite -{1}(mvp_params_at_length n d) skipn_all // end.
Qed.

Lemma mvp_reln_len_asm_ix l p (Γ : context) : forallb is_assumption Γ -> #|reln l p Γ| = #|l| + #|Γ|.
Proof.
  induction Γ as [|d Γ IH] in l, p |- *; cbn; [lia|]. move/andP=> [hd hΓ].
  destruct d as [na [b|] ty sd]; cbn in hd |- *; [discriminate|]. rewrite IH //=.
Qed.

(** ** At the constructors of [mvp_np_md] *)
Section NpIx.
Context (gs : context) (hgs : forallb is_assumption gs) (gnoc : forall d, In d gs -> no_ind_occ kn d.(decl_type)).
Context (tg : kername) (u : Instance.t) (o : nat) (params : list nested_binder) (res : nat) (s : sort).
Context (hp : #|params| = mvp_npars md).

Definition mvp_np_tctor_ix (c : constructor_body) : constructor_body :=
  nested_declaration_constructor tg u o params res s (mvp_original_constructor_sh_ix Σ kn target md ik keys tbl (mvp_np_ctor gs c)).

Context (c : constructor_body).

Lemma mvp_np_tctor_ix_args : exists F, List.rev (mvp_np_tctor_ix c).(cstr_args) = mvp_np_cap kn target md gs tg u o ++ F /\
  #|F| = #|c.(cstr_args)|.
Proof.
  have e : List.rev (mvp_np_ctor gs c).(cstr_args) = List.rev gs ++ List.rev c.(cstr_args) by rewrite /= List.rev_app_distr.
  destruct (mvp_original_fields_lead_ix tg u o (mvp_np_ctor gs c) _ _ e) as [F [eF hF]].
  { intros d hd. apply gnoc. apply in_rev. exact hd. }
  exists F. rewrite /mvp_np_tctor_ix /nested_declaration_constructor /= List.rev_involutive eF. split; [reflexivity|].
  by rewrite hF List.length_rev.
Qed.

Lemma mvp_np_ix_cap_shape : firstn #|gs| (List.rev (mvp_np_tctor_ix c).(cstr_args)) = mvp_np_cap kn target md gs tg u o.
Proof.
  destruct mvp_np_tctor_ix_args as [F [e _]].
  rewrite e -(mvp_np_cap_length kn target md gs tg u o) firstn_app Nat.sub_diag firstn_O firstn_all. apply app_nil_r.
Qed.

Lemma mvp_np_tctor_ix_args_length : #|(mvp_np_tctor_ix c).(cstr_args)| = #|gs| + #|c.(cstr_args)|.
Proof.
  destruct mvp_np_tctor_ix_args as [F [e hF]]. rewrite -List.length_rev e length_app hF.
  by rewrite mvp_np_cap_length.
Qed.

Lemma mvp_np_ix_capix : firstn #|gs| (mvp_np_tctor_ix c).(cstr_indices) =
  to_extended_list_k (List.rev (mvp_np_cap kn target md gs tg u o)) (#|(mvp_np_tctor_ix c).(cstr_args)| - #|gs|).
Proof.
  rewrite mvp_np_tctor_ix_args_length.
  have -> : #|gs| + #|c.(cstr_args)| - #|gs| = #|c.(cstr_args)| by lia.
  rewrite /mvp_np_tctor_ix mvp_original_result_indices_ix // /= map_app.
  rewrite {1}/to_extended_list_k mvp_rename_reln /= -/(to_extended_list_k gs _).
  have hl : #|gs| = #|to_extended_list_k gs #|c.(cstr_args)| | by rewrite /to_extended_list_k mvp_reln_len_asm_ix.
  rewrite {1}hl firstn_app Nat.sub_diag firstn_O app_nil_r firstn_all.
  rewrite /mvp_np_cap mvp_lead_fields_rev List.rev_involutive.
  rewrite /to_extended_list_k /mvp_lead_fields mvp_reln_vass_map //.
Qed.

Lemma mvp_np_tctor_ix_assum : forallb is_assumption (List.rev (mvp_np_tctor_ix c).(cstr_args)).
Proof.
  rewrite /mvp_np_tctor_ix /nested_declaration_constructor /mvp_original_constructor_sh_ix /= List.rev_involutive.
  apply mvp_fields_assumption_ctx.
Qed.

End NpIx.
End NpCapSynIx.
