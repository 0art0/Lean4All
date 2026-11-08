(* Distributed under the terms of the MIT license. *)
(** * Route (b1): the MVP compiler output is an MVP target

    [mvp_compile_targetb]: for a source satisfying the decidable
    restriction [mvp_source_okb] (non-propositional bodies, no constructor
    indices, non-dependent constructor fields), the output of
    [NestedMvpCompile.mvp_compile] satisfies [nested_mvp_targetb]
    ([NestedSupportedTarget.v]).  The container side is not a premise: every
    container reached by an occurrence passes [nested_container]
    ([mvp_keys_container]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICInductiveRenamingFacts PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization.
Set Default Goal Selector "!".

(** ** [noccur_between] under renaming, lifting and substitution *)

Lemma nested_map_names_context_noccur f n (Γ : context)
 (ready : onctx (fun t => forall k, noccur_between k n (nested_map_names f t) = noccur_between k n t) Γ) k :
 test_context_k (fun k => noccur_between k n) k (map (map_decl (nested_map_names f)) Γ) =
 test_context_k (fun k => noccur_between k n) k Γ.
Proof.
 induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn in *; [reflexivity| |];
 destruct ready as [ht hb]; cbn in ht, hb;
 unfold map_decl, test_decl; cbn; rewrite length_map;
 unfold map_decl in ih; rewrite ih hb; [now rewrite ht|reflexivity].
Qed.

Lemma forallb_All_eq {A} (P Q : A -> bool) (R : A -> Type) l :
  All R l -> (forall x, R x -> P x = Q x) -> forallb P l = forallb Q l.
Proof. induction 1; intros h; cbn; [reflexivity|]. now rewrite h // IHX. Qed.

Lemma noccur_between_nested_map_names f t k n :
  noccur_between k n (nested_map_names f t) = noccur_between k n t.
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_k, test_branch_k in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat match goal with |- andb _ _ = andb _ _ => f_equal end;
 first [ match goal with h : onctx _ ?Γ |- test_context_k _ _ (map _ ?Γ) = _ =>
           exact (nested_map_names_context_noccur f n _ h _) end
       | eapply forallb_All_eq; [eassumption|]; intros ? [hctx hbody];
         repeat match goal with |- andb _ _ = andb _ _ => f_equal end;
         [exact (nested_map_names_context_noccur f n _ hctx _)|rewrite length_map; apply hbody]
       | eapply forallb_All_eq; [eassumption|]; intros ? h; apply h
       | match goal with h : forall k, noccur_between k n (nested_map_names f ?t) = _
           |- noccur_between _ _ (nested_map_names f ?t) = _ => apply h end
       | reflexivity ].
Qed.

Lemma closedn_noccur_between t : forall k n, closedn k t -> noccur_between k n t.
Proof.
  induction t using term_forall_list_ind; intros k0 n0; simpl in *;
    unfold test_def, test_predicate_k, test_branch_k in *; intros; rtoProp; solve_all.
  all: try (apply/orP; left; assumption).
Qed.

Lemma noccur_between_lift_closed v : forall m j n, closedn m v -> noccur_between j n (lift n j v).
Proof.
  induction v using term_forall_list_ind; intros m0 j n0; simpl in *;
    unfold test_def, test_predicate_k, test_branch_k, map_predicate_k, map_branch_k in *; intros; rtoProp;
    cbn; solve_all.
  all: try (eapply closedn_noccur_between; eassumption).
  destruct (Nat.leb_spec j n); apply/orP; [right; apply/Nat.leb_le|left; apply/Nat.ltb_lt]; lia.
Qed.

Lemma noccur_between_subst_closed t : forall k n s, noccur_between k n t ->
  All (fun v => exists m, closedn m v) s -> noccur_between k n (subst s (k + n) t).
Proof.
  induction t using term_forall_list_ind; intros k0 n0 s0 h hs; simpl in *;
    unfold test_def, test_predicate_k, test_branch_k, map_predicate_k, map_branch_k in *; rtoProp;
    cbn; solve_all.
  destruct (Nat.leb_spec (k0 + n0) n).
  - destruct nth_error eqn:e.
    + eapply nth_error_all in e; [|exact hs]. destruct e as [m hm].
      eapply (noccur_between_sub _ 0 (k0 + n0)); [eapply noccur_between_lift_closed; eauto|lia|lia].
    + cbn. apply nth_error_None in e. apply/orP; right; apply/Nat.leb_le; lia.
  - cbn. now rewrite orb_false_r in h; rewrite h.
Qed.

(** ** Constructor views produced by [mvp_fields] *)

Lemma mvp_fields_result field q T result :
  nested_constructor_result (mvp_fields field q T result) = result (q + #|T|).
Proof.
  induction T as [|d T IH] in q |- *; cbn; [now rewrite Nat.add_0_r|]. rewrite IH. f_equal. lia.
Qed.

Lemma mvp_params_at_length n d : #|mvp_params_at n d| = n.
Proof. by rewrite /mvp_params_at length_map length_seq. Qed.

Lemma mvp_params_at_noccur np d k n : k + n <= d -> forallb (noccur_between k n) (mvp_params_at np d).
Proof.
  intros le. rewrite /mvp_params_at forallb_map. apply forallb_forall. intros p _. cbn.
  apply/orP; right. apply/Nat.leb_le. lia.
Qed.

(** Non-dependency is transported field by field, for any field compiler
    preserving it (under a side condition [E] on the source field). *)
Lemma mvp_fields_nondep target u o (field : nat -> term -> nested_field_view) (E : nat -> term -> Prop)
  (hfield : forall n t, noccur_between 0 n t -> E n t ->
     noccur_between 0 n (nested_field_target target u o (field n t))) T q result :
  nondep_fields q T ->
  (forall i d, nth_error T i = Some d -> E (q + i) d.(decl_type)) ->
  nondep_fields q (nested_constructor_fields target u o (mvp_fields field q T result)).
Proof.
  induction T as [|d T IH] in q |- *; [reflexivity|]. cbn [nondep_fields].
  destruct (decl_body d); [discriminate|]. move/andP=> [hd hT] hE.
  cbn [mvp_fields nested_constructor_fields nondep_fields decl_body decl_type vass].
  rewrite hfield //.
  - have := hE 0 d eq_refl. now rewrite Nat.add_0_r.
  - apply IH; [exact hT|]. intros i d' hi. have := hE (S i) d' hi. now rewrite -plus_n_Sm.
Qed.

(** ** The decidable source restriction *)

Fixpoint mvp_fields_closedb (m q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => closedn (q + m) d.(decl_type) && mvp_fields_closedb m (S q) T
  end.

Lemma mvp_fields_closedb_nth m q T : mvp_fields_closedb m q T ->
  forall i d, nth_error T i = Some d -> closedn (q + i + m) d.(decl_type).
Proof.
  induction T as [|d T IH] in q |- *; intros h [|i] d' hi; cbn in hi; try discriminate.
  - injection hi as <-. move/andP: h => [h _]. now rewrite Nat.add_0_r.
  - move/andP: h => [_ h]. rewrite -plus_n_Sm. exact (IH (S q) h i d' hi).
Qed.

(** MVP restriction on the source block: bodies are not propositions,
    constructors have no indices, constructor fields are non-dependent
    assumptions, and fields are closed in the parameter context (the last
    conjunct is a consequence of typing, [closedn_ctx] of the declared
    constructor arguments). *)
Definition mvp_source_okb (md : mutual_inductive_body) : bool :=
  forallb (fun b => negb (Sort.is_propositional b.(ind_sort)) &&
    forallb (fun c => is_nil c.(cstr_indices) && nondep_fields 0 (List.rev c.(cstr_args)) &&
       mvp_fields_closedb #|md.(ind_params)| 0 (List.rev c.(cstr_args))) b.(ind_ctors)) md.(ind_bodies).

(** ** Field compilers preserve non-dependency *)

Section Fields.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Let u := mvp_instance md.
Let o := #|mvp_originals Σ kn target md|.

Lemma mvp_original_field_nondep n t : noccur_between 0 n t ->
  noccur_between 0 n (nested_field_target target u o (mvp_original_field Σ kn target md n t)).
Proof.
  intros h. unfold mvp_original_field. destruct (mvp_occurrence Σ kn target n t) as [[ind k]|].
  { cbn. rewrite app_nil_r. apply mvp_params_at_noccur. lia. }
  rewrite mvp_view_of_term_target noccur_between_nested_map_names. exact h.
Qed.

Lemma mvp_classify_pi_shape C uv np d t na s1 s2 X b : mvp_classify C uv np d t = mk_pi na s1 s2 X b ->
  exists B, t = tProd na s1 s2 X B.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec C uv np d t); [discriminate|].
  destruct t; try discriminate. destruct (Sort.is_propositional _); [discriminate|].
  destruct (mvp_uniform_rec _ _ _ _ _); [|discriminate]. intros [= -> -> -> -> _]. eexists; reflexivity.
Qed.

Lemma mvp_copy_field_nondep C cmd k n t : All (fun v => exists m, closedn m v) (List.rev k.2) ->
  noccur_between 0 n t ->
  noccur_between 0 n (nested_field_target target u o (mvp_copy_field Σ kn target md C cmd k n t)).
Proof.
  intros hs h. unfold mvp_copy_field.
  destruct (mvp_classify C _ _ n t) eqn:ec.
  - cbn. rewrite app_nil_r. apply mvp_params_at_noccur. lia.
  - destruct (mvp_classify_pi_shape _ _ _ _ _ _ _ _ _ _ ec) as [B ->]. cbn in h |- *.
    move/andP: h => [hX _]. rewrite (noccur_between_subst_closed X 0 n) //=.
    rewrite app_nil_r. apply mvp_params_at_noccur. lia.
  - rewrite mvp_view_of_term_target. exact (noccur_between_subst_closed t 0 n _ h hs).
Qed.
End Fields.

(** ** Occurrence keys *)

Section Keys.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_key_ok (k : mvp_key) : Prop :=
  (exists cmd, mvp_container Σ k = Some cmd /\ nested_container cmd #|k.2|) /\
  Forall (fun v => exists m, closedn m v) k.2.

Lemma mvp_occurrence_ok m q t ind k : closedn (q + m) t ->
  mvp_occurrence Σ kn target q t = Some (ind, k) -> mvp_key_ok k.
Proof.
  intros hcl. unfold mvp_occurrence. destruct (nested_occ Σ kn t) eqn:ho; [|discriminate].
  destruct t; try discriminate. intros [= <- <-]. cbn in ho |- *. move/andP: ho => [_ ho].
  split.
  - rewrite /mvp_container. cbn. destruct lookup_global as [[|cmd]|]; try discriminate.
    destruct nth_error; [|discriminate]. move/andP: ho => [hc _]. exists cmd. now rewrite length_map.
  - cbn in hcl. apply Forall_map, Forall_forall. intros a ha.
    have H : closedn (q + m) a by move/forallb_forall: hcl; apply.
    exists (S m). rewrite nested_map_names_closed /mvp_lower.
    replace (S m) with (S m + 0) by lia. apply closedn_subst.
    + apply forallb_forall. intros x hx. apply repeat_spec in hx. subst. reflexivity.
    + rewrite repeat_length. eapply closed_upwards; [exact H|lia].
Qed.

Lemma mvp_field_keys_ok m q T : mvp_fields_closedb m q T -> forall k, In k (mvp_field_keys Σ kn target q T) -> mvp_key_ok k.
Proof.
  induction T as [|d T IH] in q |- *; [intros _ _ []|]. cbn. move/andP=> [hd hT] k.
  destruct (mvp_occurrence Σ kn target q (decl_type d)) as [[ind k']|] eqn:e.
  - intros [<-|hin]; [exact (mvp_occurrence_ok m q _ ind k' hd e)|exact (IH _ hT k hin)].
  - exact (IH _ hT k).
Qed.

Lemma mvp_dedup_incl l k : In k (mvp_dedup l) -> In k l.
Proof.
  induction l as [|k' l IH]; [intros []|]. cbn. intros [->|h]; [now left|right].
  apply filter_In in h as [h _]. exact (IH h).
Qed.

Lemma mvp_keys_ok : mvp_source_okb md -> forall k, In k (mvp_keys Σ kn target md) -> mvp_key_ok k.
Proof.
  intros hs k hk. apply mvp_dedup_incl in hk.
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [b [<- hb]].
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [c [<- hc]].
  move: hs => /forallb_forall /(_ b hb) /andP [_ /forallb_forall /(_ c hc) /andP [_ hcl]].
  exact (mvp_field_keys_ok _ 0 _ hcl k hk).
Qed.
End Keys.

(** ** The compiled block satisfies the MVP target restriction *)

Lemma nondep_fields_nth q T : nondep_fields q T -> forall i d, nth_error T i = Some d -> noccur_between 0 (q + i) d.(decl_type).
Proof.
  induction T as [|d T IH] in q |- *; intros h [|i] d' hi; cbn in hi, h; try discriminate;
    destruct (decl_body d); try discriminate; move/andP: h => [h1 h2].
  - injection hi as <-. now rewrite Nat.add_0_r.
  - rewrite -plus_n_Sm. exact (IH _ h2 i d' hi).
Qed.

Theorem mvp_compile_targetb Σ kn target md : mvp_source_okb md ->
  nested_mvp_targetb target md.(ind_universes) (mvp_params md) (mvp_originals Σ kn target md) (mvp_copies Σ kn target md).
Proof.
  intros hs. have hpl : #|mvp_params md| = mvp_npars md by rewrite /mvp_params List.length_rev length_map.
  unfold nested_mvp_targetb. rewrite forallb_app. apply/andP; split.
  - rewrite /mvp_originals forallb_map. apply forallb_forall. intros b hb.
    move: hs => /forallb_forall /(_ b hb) /andP [hsort hcs].
    rewrite /nested_mvp_bodyb /mvp_original_body /=. rewrite hsort /= forallb_map.
    apply forallb_forall. intros c hc. move: hcs => /forallb_forall /(_ c hc) /andP [/andP [hi hnd] _].
    rewrite /nested_mvp_constructorb /mvp_original_constructor /=. apply/andP; split.
    + eapply (mvp_fields_nondep target _ _ _ (fun _ _ => True)); [|exact hnd|done].
      intros n t h _. exact (mvp_original_field_nondep Σ kn target md n t h).
    + rewrite mvp_fields_result hpl skipn_app mvp_params_at_length Nat.sub_diag skipn_all2;
        [now rewrite mvp_params_at_length|]. cbn. destruct (cstr_indices c); [reflexivity|discriminate].
  - apply forallb_forall. intros bv hbv. rewrite /mvp_copies in hbv.
    apply in_concat in hbv as [l [hl hbv]]. apply in_map_iff in hl as [k [<- hk]].
    destruct (mvp_keys_ok Σ kn target md hs k hk) as [[cmd [hc hnc]] hcl].
    rewrite /mvp_copies_of hc in hbv. apply in_map_iff in hbv as [b [<- hb]].
    move: hnc. rewrite /nested_container => /andP [_ /forallb_forall /(_ b hb) /andP [/andP [_ hsort] hcs]].
    rewrite /nested_mvp_bodyb /mvp_copy_body /=. rewrite hsort /= forallb_map.
    apply forallb_forall. intros c hc'. move: hcs => /forallb_forall /(_ c hc') /andP [_ hnd].
    rewrite /nested_mvp_constructorb /mvp_copy_constructor /=. apply/andP; split.
    + eapply (mvp_fields_nondep target _ _ _ (fun _ _ => True)); [|exact hnd|done].
      intros n t h _. apply mvp_copy_field_nondep; [|exact h]. apply All_rev, Forall_All, hcl.
    + rewrite mvp_fields_result hpl skipn_all2; [now rewrite mvp_params_at_length|reflexivity].
Qed.
