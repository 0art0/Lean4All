(* Distributed under the terms of the MIT license. *)
(** * Route (b1): the MVP compiler output is an MVP target

    For a source satisfying the decidable restriction [mvp_source_okb]
    (non-propositional bodies, no constructor indices, non-dependent
    constructor fields), the output of [NestedMvpCompile.mvp_compile]
    satisfies [nested_mvp_targetb] ([NestedSupportedTarget.v]).  Every
    container reached by an occurrence passes [mvp_icontainer] (indexed
    containers are allowed). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICInductiveRenamingFacts PCUICInductiveRenaming.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
 NestedSupportedTarget NestedMvpCompile ModelNestedBlockRealization NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpInferX NestedMvpXOracle NestedMvpBetaChain.
Import MetaRocq.SetModel.Nested.NestedMvpBetaChain.NestedMvpCapSort.
Set Default Goal Selector "!".

(** ** [noccur_between] under renaming, lifting and substitution *)

Lemma nested_map_names_context_noccur f n (Γ : context)
 (ready : onctx (fun t => forall k, noccur_between k n (nested_map_names f t) = noccur_between k n t) Γ) k :
 test_context_k (fun k => noccur_between k n) k (map (map_decl (nested_map_names f)) Γ) =
 test_context_k (fun k => noccur_between k n) k Γ.
Proof.
 induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn in *; [reflexivity| |];
 destruct ready as [ht hb]; cbn in ht, hb;
 unfold map_decl, test_decl; cbn; rw length_map;
 unfold map_decl in ih; rw ih hb; [now rw ht|reflexivity].
Qed.

Lemma forallb_All_eq {A} (P Q : A -> bool) (R : A -> Type) l :
  All R l -> (forall x, R x -> P x = Q x) -> forallb P l = forallb Q l.
Proof. induction 1; intros h; cbn; [reflexivity|]. now rw h // IHX. Qed.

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
         [exact (nested_map_names_context_noccur f n _ hctx _)|rw length_map; apply hbody]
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
  - cbn. now rw orb_false_r in h; rw h.
Qed.

(** G6: β-reducing a lambda key occurrence preserves non-occurrence. *)
Lemma noccur_between_lift_gen x : forall k n j m, m <= k -> noccur_between k n x -> noccur_between (k + j) n (lift j m x).
Proof.
  induction x using term_forall_list_ind; intros k0 n0 j0 m0 hm h; simpl in *;
    unfold test_def, test_predicate_k, test_branch_k, map_predicate_k, map_branch_k in *; rtoProp;
    cbn; solve_all.
  all: try (rw -?Nat.add_succ_l; apply IHx2; [lia|assumption]).
  all: try (rw -?Nat.add_succ_l; apply IHx3; [lia|assumption]).
  all: try (rw -?Nat.add_assoc ?(Nat.add_comm j0) ?Nat.add_assoc; eauto with arith; fail).
  destruct (Nat.leb_spec m0 n); move/orP: h => [/Nat.ltb_lt h|/Nat.leb_le h]; apply/orP;
    first [left; apply/Nat.ltb_lt; lia|right; apply/Nat.leb_le; lia].
Qed.

Ltac noccur_ihs k0 d0 := repeat match goal with |- context [id ?x] => change (id x) with x end; match goal with |- is_true (noccur_between ?K _ (subst _ ?D ?t)) =>
     let hK := fresh "hK" in
     assert (hK : K = D + (k0 - d0)) by lia; rw hK;
     match goal with H : _ |- _ => apply H; [lia | rw -hK -Nat.add_succ_r; assumption | replace (D + (k0 - d0) - D) with (k0 - d0) by lia; assumption] end end.

Section WithOrc1.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Lemma noccur_between_subst1_gen b : forall k n d x, d <= k -> noccur_between (S k) n b ->
  noccur_between (k - d) n x -> noccur_between k n (subst [x] d b).
Proof.
  induction b using term_forall_list_ind; intros k0 n0 d0 x0 hd h hx; simpl in *;
    unfold test_def, test_predicate_k, test_branch_k, map_predicate_k, map_branch_k in *; rtoProp;
    cbn; solve_all.
  2-5: noccur_ihs k0 d0.
  destruct (Nat.leb_spec d0 n) as [hn|hn].
  - destruct (n - d0) eqn:e; cbn.
    + have := noccur_between_lift_gen x0 (k0 - d0) n0 d0 0 ltac:(lia) hx.
      by replace (k0 - d0 + d0) with k0 by lia.
    + rw nth_error_nil /=. destruct n as [|n]; [lia|].
      move/orP: h => [/Nat.ltb_lt h|/Nat.leb_le h]; apply/orP;
      first [left; apply/Nat.ltb_lt; lia|right; apply/Nat.leb_le; lia].
  - cbn. apply/orP; left; apply/Nat.ltb_lt; lia.
Qed.

(** G7c-3: the list version, and the spine facts for [mvp_beta]. *)
Lemma noccur_between_subst_list s : forall b k n d, d <= k -> noccur_between (k + #|s|) n b ->
  forallb (noccur_between (k - d) n) s -> noccur_between k n (subst s d b).
Proof.
  induction s as [|x s IH]; intros b k n d hd hb hs.
  - rw subst_empty. move: hb. cbn. by rw Nat.add_0_r.
  - move: hs. cbn [forallb]. move=> /andP [hx hs].
    change (x :: s) with ([x] ++ s). rw (subst_app_simpl [x] s d b). cbn [length Nat.add].
    apply noccur_between_subst1_gen; [exact hd| |exact hx].
    apply IH; [lia| |match goal with |- is_true (forallb (noccur_between ?a _) _) => replace a with (k - d) by lia end; exact hs]. move: hb. cbn [length]. by replace (k + S #|s|) with (S k + #|s|) by lia.
Qed.

Lemma noccur_between_tApp k n na sA sB A B f x :
  noccur_between k n (tApp na sA sB A B f x) -> noccur_between k n f /\ noccur_between k n x.
Proof. cbn. intros h. rtoProp. split; assumption. Qed.

Lemma mvp_lam_body_noccur m : forall l b k n, mvp_lam_body m l = Some b ->
  noccur_between k n l -> noccur_between (k + m) n b.
Proof.
  induction m as [|m IH]; intros l b k n e h.
  - cbn in e. injection e as <-. by rw Nat.add_0_r.
  - destruct l; try discriminate. cbn in e. cbn in h. rtoProp.
    replace (k + S m) with (S k + m) by lia. eapply IH; [exact e|assumption].
Qed.

(** The body of a lifted telescope, and its lifts. *)
Lemma mvp_lam_body_lift m : forall a b n0 k0, mvp_lam_body m a = Some b ->
  mvp_lam_body m (lift n0 k0 a) = Some (lift n0 (m + k0) b).
Proof.
  induction m as [|m IH]; intros a b n0 k0; cbn [mvp_lam_body].
  - intros [= ->]. reflexivity.
  - destruct a; try discriminate. cbn [lift mvp_lam_body]. intros h. rw (IH _ _ n0 (S k0) h).
    f_equal. f_equal. lia.
Qed.

Lemma mvp_lam_body_lift_inv m : forall a bdy n0 k0, mvp_lam_body m (lift n0 k0 a) = Some bdy ->
  exists b, mvp_lam_body m a = Some b /\ bdy = lift n0 (m + k0) b.
Proof.
  induction m as [|m IH]; intros a bdy n0 k0; cbn [mvp_lam_body].
  - intros [= <-]. by exists a.
  - destruct a; cbn [lift mvp_lam_body]; try discriminate. intros h.
    destruct (IH _ _ _ _ h) as (b & e & ->). exists b. split; [exact e|]. f_equal. lia.
Qed.

Lemma mvp_up_src_lift n k b : mvp_up_src (lift n k b) = mvp_up_src b.
Proof. induction b; cbn [lift mvp_up_src]; try reflexivity. by rw IHb. Qed.

Lemma mvp_strip_up_noccur k n b : noccur_between k n b -> noccur_between k n (mvp_strip_up b).
Proof. induction b; cbn; try exact id. exact IHb. Qed.

Lemma mvp_beta_noccur target t : forall k n t', noccur_between k n t -> mvp_beta target t = Some t' ->
  noccur_between k n t'.
Proof.
  induction t; intros k0 n0 t' h e; cbn in e; try discriminate.
  - destruct (mvp_beta target t2) eqn:e2; cbn in e; [|discriminate]. case: e => <-. cbn in h |- *.
    move/andP: h => [h1 h2]. rw h1 /=. exact (IHt2 _ _ _ h2 eq_refl).
  - clear IHt1 IHt2 IHt3 IHt4. destruct (mvp_beta_leaf_inv _ _ _ e) as (bdy & ind & u & pars & hb & hs & _ & ->).
    have [hh ha] := mvp_app_spine_all (noccur_between k0 n0) _ (noccur_between_tApp k0 n0) h.
    apply noccur_between_subst_list; [lia| |].
    + rw mvp_args_subst_length -hs. apply mvp_strip_up_noccur. exact (mvp_lam_body_noccur _ _ _ _ _ hb hh).
    + rw Nat.sub_0_r /mvp_args_subst forallb_rev forallb_map. exact ha.
Qed.

(** ** Constructor views produced by [mvp_fields] *)

Lemma mvp_fields_result field q T result :
  nested_constructor_result (mvp_fields field q T result) = result (q + #|T|).
Proof.
  induction T as [|d T IH] in q |- *; cbn; [now rw Nat.add_0_r|]. rw IH. f_equal. lia.
Qed.

Lemma mvp_params_at_length n d : #|mvp_params_at n d| = n.
Proof. by rw /mvp_params_at length_map length_seq. Qed.

Lemma mvp_params_at_noccur np d k n : k + n <= d -> forallb (noccur_between k n) (mvp_params_at np d).
Proof.
  intros le. rw /mvp_params_at forallb_map. apply forallb_forall. intros p _. cbn.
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
  rw hfield //.
  - have := hE 0 d eq_refl. now rw Nat.add_0_r.
  - apply IH; [exact hT|]. intros i d' hi. have := hE (S i) d' hi. now rw -plus_n_Sm.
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
  - injection hi as <-. move/andP: h => [h _]. now rw Nat.add_0_r.
  - move/andP: h => [_ h]. rw -plus_n_Sm. exact (IH (S q) h i d' hi).
Qed.

(** MVP restriction on the source block: bodies are not propositions,
    constructor fields are assumptions (G4: constructor indices are
    allowed, restricted by [mvp_indexed_okb] below) (G3:
    their dependencies are restricted by [mvp_deps_okb] below), and fields are closed in the parameter context (the last
    conjunct is a consequence of typing, [closedn_ctx] of the declared
    constructor arguments). *)
Definition mvp_source_okb (md : mutual_inductive_body) : bool :=
  forallb (fun b => negb (Sort.is_propositional b.(ind_sort)) &&
    forallb (fun c => forallb is_assumption (List.rev c.(cstr_args)) &&
       mvp_fields_closedb #|md.(ind_params)| 0 (List.rev c.(cstr_args))) b.(ind_ctors)) md.(ind_bodies).

(** The checked part of [mvp_source_okb]: its closedness conjunct follows
    from the typing of the block ([mvp_fields_closed_typed],
    [ModelTypedOccurrences.v]) and is not checked by [mvp_nested_okb]. *)
Definition mvp_source_shapeb (md : mutual_inductive_body) : bool :=
  forallb (fun b => negb (Sort.is_propositional b.(ind_sort)) &&
    forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) b.(ind_ctors))
    md.(ind_bodies).

(** The pre-G4 block restriction: no indices at all. *)
Definition mvp_block_nil_indicesb (md : mutual_inductive_body) : bool :=
  forallb (fun b => is_nil b.(ind_indices)) md.(ind_bodies).

(** ** G4 phase 1: indexed source bodies

    An indexed body's index declarations are assumptions, and none of its
    constructors has a genuine nested occurrence ([mvp_first_occ] reaches
    the end of the fields).  So the compiled fields of such a constructor
    are the renamed source fields, and the result and its indices are typed
    by renaming the source constructor typing.  Index-free bodies are
    unrestricted. *)
Definition mvp_cindices_retainedb (kn target : kername) (np : nat) (c : constructor_body) : bool :=
  forallb (fun t => closedn (np + #|c.(cstr_args)|) t && no_ind_occ kn t && no_ind_occ target t) c.(cstr_indices).

(** Only monomorphic references are accepted (a universe-polymorphic source
    block cannot be referenced at its abstract instance by a late field):
    comparing [universes_decl]s with [==] would make the soundness proof
    depend on proof irrelevance (constraint sets). *)
Definition mvp_src_oki (md : mutual_inductive_body) (ud : universes_decl) (u : Instance.t) : bool :=
  mvp_mono_inst ud u.

(** G7a (G4 phase 2a): a constructor of an indexed body may have a genuine
    occurrence, provided its result indices mention the leading fields only
    (the fields before the first genuine occurrence [g]): they are the lift
    of their lowering by [#|args| - g], and the lowerings instantiate the
    index telescope of the body, as checked by [mvp_inst_check] in the
    arities environment of the source block, in the context
    [params ,,, leading fields]. *)
Definition mvp_res_instb (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body)
  (b : one_inductive_body) (c : constructor_body) : bool :=
  let T := List.rev c.(cstr_args) in
  let g := mvp_first_occ Σ kn T in
  forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices) &&
  mvp_inst_check (mvp_ext_lookup Σ kn md) (mvp_src_oki md) (md.(ind_params) ,,, List.rev (firstn g T))
    (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (List.rev (lift_context g 0 b.(ind_indices))).

Definition mvp_indexed_okb (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb is_assumption b.(ind_indices) &&
    forallb (mvp_cindices_retainedb kn target #|md.(ind_params)|) b.(ind_ctors) &&
    (is_nil b.(ind_indices) ||
     forallb (fun c => (#|c.(cstr_args)| <=? mvp_first_occ Σ kn (List.rev c.(cstr_args))) || mvp_res_instb Σ kn md b c)
       b.(ind_ctors)))
    md.(ind_bodies).

(** The pre-G7a check: no constructor of an indexed body has a genuine
    occurrence.  It implies the new one ([mvp_indexed_okb_of_old]). *)
Definition mvp_indexed_old_okb (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb is_assumption b.(ind_indices) &&
    forallb (mvp_cindices_retainedb kn target #|md.(ind_params)|) b.(ind_ctors) &&
    (is_nil b.(ind_indices) ||
     forallb (fun c => #|c.(cstr_args)| <=? mvp_first_occ Σ kn (List.rev c.(cstr_args))) b.(ind_ctors)))
    md.(ind_bodies).

Lemma mvp_indexed_okb_of_old Σ kn target md : mvp_indexed_old_okb Σ kn target md -> mvp_indexed_okb Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /andP [-> /orP [->|hn]] //=.
  apply/orP; right. move: hn. apply forallb_impl => c _ ->. reflexivity.
Qed.

Lemma mvp_indexed_okb_spec Σ kn target md : mvp_indexed_okb Σ kn target md -> forall b, In b md.(ind_bodies) ->
  (forall d, In d b.(ind_indices) -> d.(decl_body) = None) /\
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) ->
     closedn (#|md.(ind_params)| + #|c.(cstr_args)|) t /\ no_ind_occ kn t /\ no_ind_occ target t) /\
  (b.(ind_indices) = [] \/
   forall c, In c b.(ind_ctors) -> #|c.(cstr_args)| <= mvp_first_occ Σ kn (List.rev c.(cstr_args)) \/
     mvp_res_instb Σ kn md b c).
Proof.
  move=> /forallb_forall h b hb. move: (h b hb) => /andP [/andP [/forallb_forall ha /forallb_forall hr] hn].
  split; [|split].
  - intros d hd. move: (ha d hd). rw /is_assumption. now destruct (decl_body d).
  - intros c t hc ht. move: (hr c hc) => /forallb_forall /(_ t ht) /andP [/andP [h1 h2] h3]. easy.
  - move/orP: hn => [hn|/forallb_forall hc]; [left; now destruct (ind_indices b)|right].
    intros c hc'. move: (hc c hc') => /orP [hle|hr']; [left; now apply Nat.leb_le|right; exact hr'].
Qed.

Lemma mvp_indexed_okb_assumptions Σ kn target md : mvp_indexed_okb Σ kn target md -> forall b, In b md.(ind_bodies) ->
  forallb is_assumption b.(ind_indices).
Proof. move=> /forallb_forall h b hb. by move: (h b hb) => /andP [/andP [-> _] _]. Qed.

(** The old restriction implies the new one (constructor indices are then
    empty too, see [mvp_source_nil_indicesb]). *)
Definition mvp_source_nil_indicesb (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => is_nil c.(cstr_indices)) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_indexed_okb_of_nil Σ kn target md : mvp_block_nil_indicesb md -> mvp_source_nil_indicesb md ->
  mvp_indexed_okb Σ kn target md.
Proof.
  move=> /forallb_forall h /forallb_forall h'. apply/forallb_forall => b hb. move: (h b hb) (h' b hb).
  destruct (ind_indices b); [|discriminate]. move=> _ /forallb_forall hc /=. rw andb_true_r.
  apply/forallb_forall => c hc'. move: (hc c hc'). rw /mvp_cindices_retainedb. by destruct (cstr_indices c).
Qed.

(** ** G7d: applied and polymorphic result indices (capture mode)

    [mvp_res_inst_appb] is [mvp_res_instb] over the application-aware
    inference [mvp_infer_app] and the oracle [mvp_poly_inst]: the result
    indices of a constructor with a genuine occurrence may be annotated
    applications and may mention constraint-free polymorphic declarations.
    [mvp_indexed_capb] is [mvp_indexed_okb] with that check; the closed
    gate keeps [mvp_indexed_okb], which implies it
    ([mvp_indexed_capb_of_okb]). *)
Definition mvp_res_inst_appb (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body)
  (b : one_inductive_body) (c : constructor_body) : bool :=
  let T := List.rev c.(cstr_args) in
  let g := mvp_first_occ Σ kn T in
  forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices) &&
  mvp_inst_check_app (mvp_ext_lookup Σ kn md) mvp_poly_inst (md.(ind_params) ,,, List.rev (firstn g T))
    (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (List.rev (lift_context g 0 b.(ind_indices))).

Lemma mvp_res_inst_appb_of Σ kn md b c : mvp_res_instb Σ kn md b c -> mvp_res_inst_appb Σ kn md b c.
Proof.
  rw /mvp_res_instb /mvp_res_inst_appb. move=> /andP [-> h] /=.
  exact (mvp_inst_check_app_of _ _ _ (fun ud u h => mvp_poly_inst_of_mono ud u h) _ _ _ h).
Qed.

(** E1, smallest instance (conversion certificates at result indices).
    [mvp_res_inst_cvb] is [mvp_res_inst_appb] where the comparison of the
    inferred type of a result index with the expected index type may also
    be a checked head-delta conversion ([mvp_inst_check_cv] with the oracle
    [mvp_cv_delta]: the trace is computed from the declaration list by the
    untrusted [mvp_delta_gen] and checked by [mvp_conv_trb]).  It accepts
    everything [mvp_res_inst_appb] accepts ([mvp_res_inst_cvb_of_app]).
    [mvp_indexed_i6_capb] is the literal check before E1 and
    [mvp_indexed_capb] the check of the capture gate
    ([mvp_indexed_capb_of_i6]). *)
Definition mvp_res_inst_cvb (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body)
  (b : one_inductive_body) (c : constructor_body) : bool :=
  let T := List.rev c.(cstr_args) in
  let g := mvp_first_occ Σ kn T in
  forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices) &&
  mvp_inst_check_cv (mvp_ext_lookup Σ kn md) mvp_poly_inst (mvp_cv_delta (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ)
    (md.(ind_params) ,,, List.rev (firstn g T))
    (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (List.rev (lift_context g 0 b.(ind_indices))).

Lemma mvp_res_inst_cvb_of_app Σ kn md b c : mvp_res_inst_appb Σ kn md b c -> mvp_res_inst_cvb Σ kn md b c.
Proof.
  rw /mvp_res_inst_appb /mvp_res_inst_cvb. move=> /andP [-> h] /=.
  exact (mvp_inst_check_cv_of_app _ _ _ _ _ _ h).
Qed.

Definition mvp_indexed_i6_capb (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb is_assumption b.(ind_indices) &&
    forallb (mvp_cindices_retainedb kn target #|md.(ind_params)|) b.(ind_ctors) &&
    (is_nil b.(ind_indices) ||
     forallb (fun c => (#|c.(cstr_args)| <=? mvp_first_occ Σ kn (List.rev c.(cstr_args))) || mvp_res_inst_appb Σ kn md b c)
       b.(ind_ctors)))
    md.(ind_bodies).

(** E1 step 1 (conversion inside the inference).  [mvp_indexed_e1a_capb] is
    the literal check of the smallest instance (the oracle at the top
    comparison of a result index only).  [mvp_res_inst_cvib] reads the
    result indices by [mvp_inst_check_cvi]: the oracle is also used at the
    comparison sites inside the inference ([mvp_infer_cv]).  The checks are
    stated over an arbitrary oracle [cv] and are monotone in it; the capture
    gate takes [mvp_gate_cv].  Nothing accepted is rejected
    ([mvp_indexed_capb_of_e1a], [mvp_indexed_capb_of_i6]). *)
Definition mvp_indexed_e1a_capb (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb is_assumption b.(ind_indices) &&
    forallb (mvp_cindices_retainedb kn target #|md.(ind_params)|) b.(ind_ctors) &&
    (is_nil b.(ind_indices) ||
     forallb (fun c => (#|c.(cstr_args)| <=? mvp_first_occ Σ kn (List.rev c.(cstr_args))) || mvp_res_inst_cvb Σ kn md b c)
       b.(ind_ctors)))
    md.(ind_bodies).

Lemma mvp_indexed_e1a_capb_of_i6 Σ kn target md : mvp_indexed_i6_capb Σ kn target md -> mvp_indexed_e1a_capb Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /andP [-> /orP [->|hn]] //=.
  apply/orP; right. move: hn. apply forallb_impl => c _ /orP [->|hr] //.
  by rw (mvp_res_inst_cvb_of_app _ _ _ _ _ hr) orb_true_r.
Qed.

Definition mvp_res_inst_cvib (cv : context -> Sort.t -> term -> term -> bool)
  (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body)
  (b : one_inductive_body) (c : constructor_body) : bool :=
  let T := List.rev c.(cstr_args) in
  let g := mvp_first_occ Σ kn T in
  forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices) &&
  mvp_inst_check_cvi (mvp_ext_lookup Σ kn md) mvp_poly_inst cv
    (md.(ind_params) ,,, List.rev (firstn g T))
    (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (List.rev (lift_context g 0 b.(ind_indices))).

Lemma mvp_res_inst_cvib_of_cv Σ kn md b c : mvp_res_inst_cvb Σ kn md b c ->
  mvp_res_inst_cvib (mvp_cv_delta (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ) Σ kn md b c.
Proof.
  rw /mvp_res_inst_cvb /mvp_res_inst_cvib. move=> /andP [-> h] /=.
  exact (mvp_inst_check_cvi_of_cv _ _ _ _ _ _ h).
Qed.

Lemma mvp_res_inst_cvib_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn md b c :
  mvp_res_inst_cvib cv1 Σ kn md b c -> mvp_res_inst_cvib cv2 Σ kn md b c.
Proof.
  rw /mvp_res_inst_cvib. move=> /andP [-> h] /=.
  exact (mvp_inst_check_cvi_mono _ _ cv1 cv2 hcv _ _ _ h).
Qed.

Definition mvp_indexed_cvb (cv : context -> Sort.t -> term -> term -> bool)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb is_assumption b.(ind_indices) &&
    forallb (mvp_cindices_retainedb kn target #|md.(ind_params)|) b.(ind_ctors) &&
    (is_nil b.(ind_indices) ||
     forallb (fun c => (#|c.(cstr_args)| <=? mvp_first_occ Σ kn (List.rev c.(cstr_args))) || mvp_res_inst_cvib cv Σ kn md b c)
       b.(ind_ctors)))
    md.(ind_bodies).

Lemma mvp_indexed_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn target md :
  mvp_indexed_cvb cv1 Σ kn target md -> mvp_indexed_cvb cv2 Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /andP [-> /orP [->|hn]] //=.
  apply/orP; right. move: hn. apply forallb_impl => c _ /orP [->|hr] //.
  by rw (mvp_res_inst_cvib_mono cv1 cv2 hcv _ _ _ _ _ hr) orb_true_r.
Qed.

Lemma mvp_indexed_cvb_of_e1a Σ kn target md : mvp_indexed_e1a_capb Σ kn target md ->
  mvp_indexed_cvb (mvp_cv_delta (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ) Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /andP [-> /orP [->|hn]] //=.
  apply/orP; right. move: hn. apply forallb_impl => c _ /orP [->|hr] //.
  by rw (mvp_res_inst_cvib_of_cv _ _ _ _ _ hr) orb_true_r.
Qed.

(** E1 step 2: the check as it was with the head-δ oracle (the gate oracle
    before the congruence steps). *)
Definition mvp_indexed_e1b_capb (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  mvp_indexed_cvb (mvp_cv_delta (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ) Σ kn target md.

Lemma mvp_indexed_e1b_capb_of_e1a Σ kn target md :
  mvp_indexed_e1a_capb Σ kn target md -> mvp_indexed_e1b_capb Σ kn target md.
Proof. apply mvp_indexed_cvb_of_e1a. Qed.

(** The oracle of the conversion-aware late check: [mvp_gate_cv] extended
    by the entries of [NestedMvpConvD.v] ([mvp_cv_d2]: n-ary delta-beta of
    an applied constant, lifts through an inductive argument in both
    directions, stacked lifts on either side).  Read only behind [mvp_dx]. *)
Definition mvp_late_cv (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body)
  : context -> Sort.t -> term -> term -> bool := mvp_cv_d2 (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ.

Lemma mvp_gate_cv_late Σ kn md Γ s T B : mvp_gate_cv Σ kn md Γ s T B -> mvp_late_cv Σ kn md Γ s T B.
Proof. rw /mvp_late_cv /mvp_cv_d2 /mvp_gate_cv. by move=> ->. Qed.

(** Run 46: the late oracle behind the sixteenth switch [ex] (an explicit
    argument: the flag record is read once, in [mvp_order_capb]).  When
    [mvp_late_cv] refuses and [ex] is on, the entry [mvp_cv_d2u] of
    NestedMvpConvD.v is tried: the outer lifts of the inferred type are
    lowered ([type_Lower]) and [mvp_cv_d2] compares the inside (a variable
    of type [tUp s s' c], [c] a constant with body, used where the unfolded
    body is expected: rows [type_Proj] of the native block). *)
Definition mvp_late_cve (ex : bool) (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body)
  : context -> Sort.t -> term -> term -> bool :=
  fun Γ s T B =>
    if mvp_late_cv Σ kn md Γ s T B then true
    else if ex then mvp_cv_d2u (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ Γ s T B else false.

Lemma mvp_late_cv_e ex Σ kn md Γ s T B : mvp_late_cv Σ kn md Γ s T B -> mvp_late_cve ex Σ kn md Γ s T B.
Proof. rw /mvp_late_cve. by move=> ->. Qed.

Lemma mvp_late_cve_off Σ kn md Γ s T B : mvp_late_cve false Σ kn md Γ s T B -> mvp_late_cv Σ kn md Γ s T B.
Proof. rw /mvp_late_cve. destruct (mvp_late_cv Σ kn md Γ s T B); [reflexivity|discriminate]. Qed.

Lemma mvp_late_cve_on Σ kn md Γ s T B : mvp_late_cve false Σ kn md Γ s T B -> mvp_late_cve true Σ kn md Γ s T B.
Proof. intros h. exact (mvp_late_cv_e true _ _ _ _ _ _ _ (mvp_late_cve_off _ _ _ _ _ _ _ h)). Qed.

Lemma mvp_gate_cv_late_e ex Σ kn md Γ s T B : mvp_gate_cv Σ kn md Γ s T B -> mvp_late_cve ex Σ kn md Γ s T B.
Proof. intros h. exact (mvp_late_cv_e ex _ _ _ _ _ _ _ (mvp_gate_cv_late _ _ _ _ _ _ _ h)). Qed.

(** Run 47: the result-index check with the oracle chosen by a switch
    [rx] (an explicit argument: the flag record is read once, in
    [mvp_indexed_capb]): [cvl] at [rx], [cv] otherwise.  When [cv] is
    included in [cvl] the switch only adds successes ([mvp_indexed_dvb_on]),
    and exactly one of the two checks is evaluated. *)
Definition mvp_indexed_dvb (rx : bool) (cvl cv : context -> Sort.t -> term -> term -> bool)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  if rx then mvp_indexed_cvb cvl Σ kn target md else mvp_indexed_cvb cv Σ kn target md.

Lemma mvp_indexed_dvb_of_cvb rx (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_indexed_cvb cv Σ kn target md -> mvp_indexed_dvb rx cvl cv Σ kn target md.
Proof. rw /mvp_indexed_dvb. destruct rx; [exact (mvp_indexed_cvb_mono cv cvl hcv _ _ _ _)|exact id]. Qed.

Lemma mvp_indexed_dvb_on (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_indexed_dvb false cvl cv Σ kn target md -> mvp_indexed_dvb true cvl cv Σ kn target md.
Proof. exact (mvp_indexed_dvb_of_cvb true cvl cv hcv _ _ _ _). Qed.

Lemma mvp_indexed_dvb_cvl rx (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_indexed_dvb rx cvl cv Σ kn target md -> mvp_indexed_cvb cvl Σ kn target md.
Proof. rw /mvp_indexed_dvb. destruct rx; [exact id|exact (mvp_indexed_cvb_mono cv cvl hcv _ _ _ _)]. Qed.

Lemma mvp_indexed_dvb_mono rx (cvl1 cvl2 cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cvl1 Γ s T B -> cvl2 Γ s T B) Σ kn target md :
  mvp_indexed_dvb rx cvl1 cv Σ kn target md -> mvp_indexed_dvb rx cvl2 cv Σ kn target md.
Proof. rw /mvp_indexed_dvb. destruct rx; [exact (mvp_indexed_cvb_mono cvl1 cvl2 hcv _ _ _ _)|exact id]. Qed.

(** The result-index check of the capture gate.  Run 47: at the
    seventeenth switch [mvp_rx] the instance check of the result indices
    reads the late oracle [mvp_late_cve] (at the sixteenth switch [mvp_ex])
    instead of the gate oracle; with the switch off the check is the run 46
    one ([mvp_indexed_capb_r46_eq]), and the switch only adds successes. *)
Definition mvp_indexed_capb (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  mvp_indexed_dvb mvp_rx (mvp_late_cve mvp_ex Σ kn md) (mvp_gate_cv Σ kn md) Σ kn target md.

Lemma mvp_indexed_capb_r46_eq Σ kn target md : mvp_rx = false ->
  mvp_indexed_capb Σ kn target md = mvp_indexed_cvb (mvp_gate_cv Σ kn md) Σ kn target md.
Proof. rw /mvp_indexed_capb /mvp_indexed_dvb. intros ->. reflexivity. Qed.

Lemma mvp_indexed_capb_of_cvb Σ kn target md : mvp_indexed_cvb (mvp_gate_cv Σ kn md) Σ kn target md -> mvp_indexed_capb Σ kn target md.
Proof. exact (mvp_indexed_dvb_of_cvb _ _ _ (mvp_gate_cv_late_e _ Σ kn md) _ _ _ _). Qed.

Lemma mvp_indexed_capb_late Σ kn target md : mvp_indexed_capb Σ kn target md ->
  mvp_indexed_cvb (mvp_late_cve mvp_ex Σ kn md) Σ kn target md.
Proof. exact (mvp_indexed_dvb_cvl _ _ _ (mvp_gate_cv_late_e _ Σ kn md) _ _ _ _). Qed.

Lemma mvp_indexed_capb_of_e1b Σ kn target md : mvp_indexed_e1b_capb Σ kn target md -> mvp_indexed_capb Σ kn target md.
Proof. intros h. exact (mvp_indexed_capb_of_cvb _ _ _ _ (mvp_indexed_cvb_mono _ _ (mvp_gate_cv_of_delta Σ kn md) _ _ _ _ h)). Qed.

Lemma mvp_indexed_capb_of_e1a Σ kn target md : mvp_indexed_e1a_capb Σ kn target md -> mvp_indexed_capb Σ kn target md.
Proof.
  intros h. exact (mvp_indexed_capb_of_cvb _ _ _ _ (mvp_indexed_cvb_mono _ _ (mvp_gate_cv_of_delta Σ kn md) _ _ _ _ (mvp_indexed_cvb_of_e1a _ _ _ _ h))).
Qed.

Lemma mvp_indexed_capb_of_i6 Σ kn target md : mvp_indexed_i6_capb Σ kn target md -> mvp_indexed_capb Σ kn target md.
Proof. intros h. exact (mvp_indexed_capb_of_e1a _ _ _ _ (mvp_indexed_e1a_capb_of_i6 _ _ _ _ h)). Qed.

Lemma mvp_indexed_i6_capb_of_okb Σ kn target md : mvp_indexed_okb Σ kn target md -> mvp_indexed_i6_capb Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /andP [-> /orP [->|hn]] //=.
  apply/orP; right. move: hn. apply forallb_impl => c _ /orP [->|hr] //.
  by rw (mvp_res_inst_appb_of _ _ _ _ _ hr) orb_true_r.
Qed.

Lemma mvp_indexed_capb_of_okb Σ kn target md : mvp_indexed_okb Σ kn target md -> mvp_indexed_capb Σ kn target md.
Proof. intros h. exact (mvp_indexed_capb_of_i6 _ _ _ _ (mvp_indexed_i6_capb_of_okb _ _ _ _ h)). Qed.

Lemma mvp_indexed_capb_spec Σ kn target md : mvp_indexed_capb Σ kn target md -> forall b, In b md.(ind_bodies) ->
  (forall d, In d b.(ind_indices) -> d.(decl_body) = None) /\
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) ->
     closedn (#|md.(ind_params)| + #|c.(cstr_args)|) t /\ no_ind_occ kn t /\ no_ind_occ target t) /\
  (b.(ind_indices) = [] \/
   forall c, In c b.(ind_ctors) -> #|c.(cstr_args)| <= mvp_first_occ Σ kn (List.rev c.(cstr_args)) \/
     mvp_res_inst_cvib (mvp_late_cve mvp_ex Σ kn md) Σ kn md b c).
Proof.
  move=> /mvp_indexed_capb_late /forallb_forall h b hb. move: (h b hb) => /andP [/andP [/forallb_forall ha /forallb_forall hr] hn].
  split; [|split].
  - intros d hd. move: (ha d hd). rw /is_assumption. now destruct (decl_body d).
  - intros c t hc ht. move: (hr c hc) => /forallb_forall /(_ t ht) /andP [/andP [h1 h2] h3]. easy.
  - move/orP: hn => [hn|/forallb_forall hc]; [left; now destruct (ind_indices b)|right].
    intros c hc'. move: (hc c hc') => /orP [hle|hr']; [left; now apply Nat.leb_le|right; exact hr'].
Qed.

Lemma mvp_indexed_capb_assumptions Σ kn target md : mvp_indexed_capb Σ kn target md -> forall b, In b md.(ind_bodies) ->
  forallb is_assumption b.(ind_indices).
Proof. move=> /mvp_indexed_capb_late /forallb_forall h b hb. by move: (h b hb) => /andP [/andP [-> _] _]. Qed.


Definition mvp_source_closedb (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => mvp_fields_closedb #|md.(ind_params)| 0 (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_source_okb_of_shape md : mvp_source_shapeb md -> mvp_source_closedb md -> mvp_source_okb md.
Proof.
  rw /mvp_source_shapeb /mvp_source_closedb /mvp_source_okb.
  move=> /forallb_forall h1 /forallb_forall h2. apply/forallb_forall => b hb.
  move: (h1 b hb) (h2 b hb) => /andP [-> /forallb_forall h3] /forallb_forall h4 /=.
  apply/forallb_forall => c hc. by rw (h3 c hc) (h4 c hc).
Qed.

Lemma mvp_fields_closedb_app m q A B :
  mvp_fields_closedb m q (A ++ B) = mvp_fields_closedb m q A && mvp_fields_closedb m (q + #|A|) B.
Proof.
  induction A as [|d A IH] in q |- *; cbn; [now rw Nat.add_0_r|].
  rw IH andb_assoc. by rw Nat.add_succ_comm.
Qed.

(** ** Field compilers preserve non-dependency *)

Section Fields.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Let u := mvp_instance md.
Let o := #|mvp_originals Σ kn target md|.

Lemma mvp_original_field_nondep g n t : noccur_between 0 n t ->
  noccur_between 0 n (nested_field_target target u o (mvp_original_field Σ kn target md g n t)).
Proof.
  intros h. unfold mvp_original_field. destruct (mvp_occurrence Σ kn target md g n t) as [[ind k]|].
  { cbn. rw forallb_app mvp_params_at_noccur /=; [lia|]. rw /mvp_occ_indices.
    destruct t; try reflexivity. cbn in h.
    rw (mvp_occ_captures_nil _ _ _ _ _ (mvp_forallb_firstn _ _ _ h)) /=. rw forallb_map. apply forallb_skipn.
    move: h. apply forallb_impl => a _. by rw noccur_between_nested_map_names. }
  rw mvp_view_of_term_target noccur_between_nested_map_names. exact h.
Qed.

Lemma mvp_classify_pi_shape C uv np ics d t na s1 s2 X b idx : mvp_classify C uv np ics d t = mk_pi na s1 s2 X b idx ->
  exists B, t = tProd na s1 s2 X B.
Proof.
  intros h. destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ h) as [-> _]. eexists; reflexivity.
Qed.

Lemma noccur_between_subst_instance k n t ui :
  noccur_between k n t@[ui] = noccur_between k n t.
Proof.
  revert k.
  induction t in |- * using term_forall_list_ind; intros;
    simpl in *; rewrite -> ?andb_and in *;
    autorewrite with map; len;
    unfold test_predicate_k, test_branch_k in *; solve_all.
  all: first
    [ (cbn [map_predicate pparams pindices pcontext preturn map_branch bcontext bbody id]; len;
       rw IHt b; repeat (f_equal; solve_all); fail)
    | (unfold test_def, map_def_su; cbn; do 2 (f_equal; intuition eauto); fail)
    | (f_equal; try exact (IHt k); solve_all) ].
Qed.

Lemma mvp_copy_field_nondep C cmd k n t : mvp_ftl = [] -> All (fun v => exists m, closedn m v) (List.rev k.2) ->
  noccur_between 0 n t ->
  noccur_between 0 n (nested_field_target target u o (mvp_copy_field Σ kn target md C cmd k n t)).
Proof.
  intros hft hs h. unfold mvp_copy_field, mvp_copy_field_m. generalize #|mvp_key_caps Σ kn target md k| => m.
  destruct (mvp_classify C _ _ _ n t) eqn:ec.
  - destruct (mvp_classify_rec _ _ _ _ _ _ _ _ ec) as [-> _]. cbn in h |- *.
    rw forallb_app mvp_params_at_noccur /=; [lia|]. rw forallb_app mvp_cap_args_noccur /=; [lia|].
    rw forallb_map.
    rw forallb_app in h. move/andP: h => [_ h]. move: h. apply forallb_impl => a _ ha.
    apply (noccur_between_subst_closed _ 0 n _); [|exact hs]. by rw noccur_between_subst_instance.
  - destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ ec) as [-> _]. cbn in h |- *.
    move/andP: h => [hX hB]. rw (noccur_between_subst_closed (subst_instance k.1.2 X) 0 n) //=.
    + by rw noccur_between_subst_instance.
    + rw forallb_app mvp_params_at_noccur /=; [lia|]. rw forallb_app mvp_cap_args_noccur /=; [lia|].
      rw forallb_map.
      rw forallb_app in hB. move/andP: hB => [_ hB]. move: hB. apply forallb_impl => a _ ha.
      apply (noccur_between_subst_closed _ 1 n _); [|exact hs]. by rw noccur_between_subst_instance.
  - rw mvp_view_c_target_o mvp_view_of_term_target.
    have h' : noccur_between 0 n (subst (List.rev k.2) n t@[k.1.2]).
    { apply (noccur_between_subst_closed _ 0 n _); [|exact hs]. by rw noccur_between_subst_instance. }
    rw mvp_fix_red_b_noentry ?/mvp_ftcert ?hft // /mvp_beta_or_b.
    have hor : noccur_between 0 n (mvp_beta_or target (subst (List.rev k.2) n t@[k.1.2])).
    { rw /mvp_beta_or. destruct mvp_beta eqn:eb; [|exact h']. exact (mvp_beta_noccur _ _ _ _ _ h' eb). }
    destruct mvp_ssw; [|exact hor]. destruct (mvp_up_ref _ _); [|exact hor]. exact (mvp_strip_up_noccur _ _ _ h').
Qed.
End Fields.

(** ** Occurrence keys *)

Section Keys.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_key_ok (k : mvp_key) : Prop :=
  (exists cmd, mvp_container Σ k = Some cmd /\ mvp_icontainer cmd /\ cmd.(ind_npars) = #|k.2| /\
     lookup_global Σ k.1.1 = Some (InductiveDecl cmd)) /\
  Forall (fun v => exists m, closedn m v) k.2.

Lemma mvp_dedup_incl l k : In k (mvp_dedup l) -> In k l.
Proof.
  induction l as [|k' l IH]; [intros []|]. cbn. intros [->|h]; [now left|right].
  apply filter_In in h as [h _]. exact (IH h).
Qed.

Lemma mvp_occurrence0_ok m g q t ind k : closedn (q + m) t ->
  mvp_occurrence0 Σ kn target g q t = Some (ind, k) -> mvp_key_ok k.
Proof.
  intros hcl. unfold mvp_occurrence0. destruct (mvp_iocc Σ kn t) eqn:ho; [|discriminate].
  destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  intros [= <- <-]. cbn in ho |- *. move/andP: ho => [_ ho].
  rw /mvp_ind_npars.
  destruct lookup_global as [[|cmd]|] eqn:hl; try discriminate.
  destruct nth_error; [|discriminate]. move/andP: ho => [/andP [/andP [hc /Nat.eqb_spec hn] _] _].
  split.
  - exists cmd. rw length_map length_firstn.
    split; [apply mvp_container_lookup; [exact hl|exact (mvp_icontainer_noletb _ hc)]|].
    split; [exact hc|split; [lia|exact hl]].
  - cbn in hcl. apply Forall_map, Forall_forall. intros a ha.
    have {}ha : In a args by rw -(firstn_skipn (ind_npars cmd) args); apply in_or_app; left.
    have H : closedn (q + m) a by move/forallb_forall: hcl; apply.
    eexists. rw nested_map_names_closed. apply mvp_abstract_closed. exact H.
Qed.

Lemma mvp_params_at_closed n d : forallb (closedn (d + n)) (mvp_params_at n d).
Proof.
  rw /mvp_params_at forallb_map. apply forallb_forall. intros p hp. apply in_seq in hp. cbn.
  apply Nat.ltb_lt. lia.
Qed.

Lemma mvp_rewrap_closed n a r M : closedn M a -> (forall M', M <= M' -> closedn M' r) -> closedn M (mvp_rewrap n a r).
Proof.
  induction n as [|n IH] in a, M |- *; intros ha hr.
  { induction a; try exact (hr M (le_n _)). cbn [mvp_rewrap]. cbn. cbn in ha. exact (IHa ha). }
  destruct a; try exact (hr M (le_n _)). cbn [mvp_rewrap]. move: ha. cbn.
  move=> /andP [/andP [h1 h2] h3]. rw h1 h2 /=. apply IH; [exact h3|]. intros M' hM. apply hr. lia.
Qed.

(** Run 41: replacing the innermost lift source keeps closedness. *)
Lemma mvp_resrc_closed c x M : closedn M (mvp_resrc c x) = closedn M x.
Proof.
  induction x in M |- *; try reflexivity. cbn [mvp_resrc].
  match goal with |- context [mvp_noup ?b] => destruct (mvp_noup b) end; cbn; [reflexivity|]. auto.
Qed.

Lemma mvp_lcs_closed gl lc m t x M : closedn M (mvp_lcs Σ kn target md gl lc m t x) = closedn M x.
Proof.
  rw /mvp_lcs. destruct lc; [|reflexivity]. destruct mvp_lc_sort; [exact (mvp_resrc_closed _ _ _)|].
  destruct gl; [|reflexivity]. rw /mvp_lcl. destruct x; try reflexivity.
  match goal with |- context [mvp_noup ?b] => destruct (mvp_noup b) end; [reflexivity|].
  destruct mvp_lg_sort; [|reflexivity]. cbn. by rw mvp_resrc_closed.
Qed.

Lemma mvp_strip_up_closed M a : closedn M a -> closedn M (mvp_strip_up a).
Proof. induction a; try (intros hc; exact hc). exact IHa. Qed.

Lemma mvp_arg_c_closed m g q cs a : closedn (q + m) a -> exists m', closedn m' (mvp_arg_c Σ kn target md g q cs a).
Proof.
  intros H. have hold : exists m', closedn m' (mvp_arg_old kn target cs q a).
  { eexists. rw /mvp_arg_old nested_map_names_closed. apply mvp_abstract_closed. exact H. }
  rw /mvp_arg_c. destruct (mvp_inner_view Σ kn q a) as [[n t]|]; [|exact hold].
  destruct (mvp_occ_k Σ kn target md (mvp_inner_keys Σ kn target md) g (n + q) t) as [[ind' k']|]; [|exact hold].
  destruct hold as [m0 hm0]. exists (m0 + S (n + #|cs| + mvp_npars md)). rw mvp_lcs_closed.
  apply mvp_rewrap_closed; [eapply closed_upwards; [exact hm0|lia]|].
  intros M' hM. cbn. rw forallb_app (mvp_ref_idx_closed _ _ _ M'); [lia|]. rw andb_true_r.
  apply forallb_forall. intros x hx.
  eapply closed_upwards; [exact (proj1 (forallb_forall _ _) (mvp_params_at_closed (mvp_npars md) (n + #|cs|)) x hx)|lia].
Qed.

Lemma mvp_occurrence_ok m g q t ind k : closedn (q + m) t ->
  mvp_occurrence Σ kn target md g q t = Some (ind, k) -> mvp_key_ok k.
Proof.
  intros hcl. unfold mvp_occurrence. destruct (mvp_iocc Σ kn t) eqn:ho; [|discriminate].
  destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  intros [= <- <-]. cbn in ho |- *. move/andP: ho => [_ ho].
  rw /mvp_ind_npars.
  destruct lookup_global as [[|cmd]|] eqn:hl; try discriminate.
  destruct nth_error; [|discriminate]. move/andP: ho => [/andP [/andP [hc /Nat.eqb_spec hn] _] _].
  split.
  - exists cmd. rw length_map length_firstn.
    split; [apply mvp_container_lookup; [exact hl|exact (mvp_icontainer_noletb _ hc)]|].
    split; [exact hc|split; [lia|exact hl]].
  - cbn in hcl. apply Forall_map, Forall_forall. intros a ha.
    have {}ha : In a args by rw -(firstn_skipn (ind_npars cmd) args); apply in_or_app; left.
    have H : closedn (q + m) a by move/forallb_forall: hcl; apply.
    exact (mvp_arg_c_closed m _ _ _ _ H).
Qed.

(** Run 9: an inner key is the key of the inner occurrence of a key
    argument of a field (stage 3: possibly under one lambda, hence one
    binder deeper). *)
Lemma mvp_inner_view_closed q a n t m : mvp_inner_view Σ kn q a = Some (n, t) -> closedn (q + m) a ->
  closedn (n + q + m) t.
Proof.
  intros h. destruct (mvp_inner_view_inv _ _ _ _ _ _ h) as [(-> & -> & _)|[(-> & _ & _ & na & sA & sS & A & B & ->)|[(-> & -> & _)|(-> & _ & _ & na & sA & sS & A & B & b & -> & ->)]]].
  - by [].
  - cbn. by move=> /andP [_ ->].
  - cbn [Nat.add]. clear h. induction a; try (intros hc; exact hc). exact IHa.
  - cbn. move=> /andP [_ hb]. exact (mvp_strip_up_closed _ _ hb).
Qed.

Lemma mvp_occ_inner_inv g q t k : In k (mvp_occ_inner Σ kn target g q t) ->
  exists ind' u' args' a n t' ind, t = tInd ind' u' args' /\ In a args' /\ mvp_inner_view Σ kn q a = Some (n, t') /\
    mvp_occurrence0 Σ kn target g (n + q) t' = Some (ind, k).
Proof.
  rw /mvp_occ_inner. destruct t as [| | | | | | | | | | ind' u' args'| | | | | | | | | ]; try (intros []).
  destruct (_ && _); [|intros []]. intros h. apply in_concat in h as [l [hl hk]].
  apply in_map_iff in hl as [a [<- ha]]. move: hk. rw /mvp_inner_key.
  destruct (mvp_inner_view Σ kn q a) as [[n t']|] eqn:ei; [|intros []].
  destruct (mvp_occurrence0 Σ kn target g (n + q) t') as [[ind k']|] eqn:eo; [|intros []]. intros [<-|[]].
  exists ind', u', args', a, n, t', ind. repeat split; try assumption; try reflexivity.
  rw -(firstn_skipn (mvp_ind_npars Σ ind' args') args'). apply in_or_app. now left.
Qed.

Lemma mvp_field_inner_inv g q T k : In k (mvp_field_inner Σ kn target g q T) ->
  exists Ξ1 d Ξ2 ind' u' args' a n t' ind, T = Ξ1 ++ d :: Ξ2 /\ d.(decl_type) = tInd ind' u' args' /\ In a args' /\
    mvp_inner_view Σ kn (q + #|Ξ1|) a = Some (n, t') /\
    mvp_occurrence0 Σ kn target g (n + (q + #|Ξ1|)) t' = Some (ind, k).
Proof.
  induction T as [|d T IH] in q |- *; [intros []|]. cbn [mvp_field_inner]. intros h. apply in_app_or in h as [h|h].
  - destruct (mvp_occ_inner_inv _ _ _ _ h) as (ind' & u' & args' & a & n & t' & ind & e & ha & hi & ho).
    exists [], d, T, ind', u', args', a, n, t', ind. rw Nat.add_0_r. now repeat split.
  - destruct (IH _ h) as (Ξ1 & d' & Ξ2 & ind' & u' & args' & a & n & t' & ind & -> & e & ha & hi & ho).
    exists (d :: Ξ1), d', Ξ2, ind', u', args', a, n, t', ind. cbn [length]. rw Nat.add_succ_r. now repeat split.
Qed.

Lemma mvp_inner_keys_s3_inv k : In k (mvp_inner_keys_s3 Σ kn target md) ->
  exists b c Ξ1 d Ξ2 ind' u' args' a n t' ind g, In b md.(ind_bodies) /\ In c b.(ind_ctors) /\
    List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 /\ d.(decl_type) = tInd ind' u' args' /\ In a args' /\
    mvp_inner_view Σ kn #|Ξ1| a = Some (n, t') /\ mvp_occurrence0 Σ kn target g (n + #|Ξ1|) t' = Some (ind, k).
Proof.
  intros hk. apply mvp_dedup_incl in hk.
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [b [<- hb]].
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [c [<- hc]].
  destruct (mvp_field_inner_inv _ _ _ _ hk) as (Ξ1 & d & Ξ2 & ind' & u' & args' & a & n & t' & ind & h).
  exists b, c, Ξ1, d, Ξ2, ind', u', args', a, n, t', ind. eexists. split; [exact hb|split; [exact hc|exact h]].
Qed.

Lemma mvp_field_keys_ok m g q T : mvp_fields_closedb m q T -> forall k, In k (mvp_field_keys Σ kn target md g q T) -> mvp_key_ok k.
Proof.
  induction T as [|d T IH] in q |- *; [intros _ _ []|]. cbn. move/andP=> [hd hT] k.
  destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k']|] eqn:e.
  - intros [<-|hin]; [exact (mvp_occurrence_ok m g q _ ind k' hd e)|exact (IH _ hT k hin)].
  - exact (IH _ hT k).
Qed.

Lemma mvp_fields_closedb_mid m q Ξ1 d Ξ2 : mvp_fields_closedb m q (Ξ1 ++ d :: Ξ2) -> closedn (q + #|Ξ1| + m) d.(decl_type).
Proof.
  induction Ξ1 as [|d' Ξ1 IH] in q |- *; cbn; move/andP=> [hd hT].
  - by rw Nat.add_0_r.
  - have := IH _ hT. by replace (S q + #|Ξ1| + m) with (q + S #|Ξ1| + m) by lia.
Qed.

(** Stage 4 (D1): closedness along the traversal, and the inner keys. *)
Lemma mvp_step_closed g q t q1 t1 m : mvp_step Σ kn g q t q1 t1 -> closedn (q + m) t -> closedn (q1 + m) t1.
Proof.
  intros (ind & u & args & a & n & -> & _ & ha & ev & ->) hcl.
  apply (mvp_inner_view_closed q a n t1 m ev). cbn in hcl.
  exact (proj1 (forallb_forall _ _) hcl a (mvp_in_firstn _ _ _ ha)).
Qed.

Lemma mvp_reach_closed g q t q2 t2 m : mvp_reach Σ kn g q t q2 t2 -> closedn (q + m) t -> closedn (q2 + m) t2.
Proof.
  induction 1 as [|q0 t0 q1 t1 q3 t3 hs hr IH]; [done|]. intros h. apply IH.
  exact (mvp_step_closed _ _ _ _ _ m hs h).
Qed.

Lemma mvp_inner_keys_ok : mvp_source_okb md -> forall k, In k (mvp_inner_keys Σ kn target md) -> mvp_key_ok k.
Proof.
  intros hs k hk.
  destruct (mvp_inner_keys_inv0 Σ kn target md k hk) as (b & c & i & d & q1 & t1 & q2 & t2 & ind & hb & hc & hi & hst & hr & ho).
  move: hs => /forallb_forall /(_ b hb) /andP [_ /forallb_forall /(_ c hc) /andP [_ hcl]].
  have hd := mvp_fields_closedb_nth _ _ _ hcl _ _ hi. cbn [Nat.add] in hd.
  have h2 := mvp_reach_closed _ _ _ _ _ _ hr (mvp_step_closed _ _ _ _ _ _ hst hd).
  rw -mvp_occurrence_k in ho. exact (mvp_occurrence_ok _ _ _ _ _ _ h2 ho).
Qed.

Lemma mvp_keys_ok : mvp_source_okb md -> forall k, In k (mvp_keys Σ kn target md) -> mvp_key_ok k.
Proof.
  intros hs k hk. apply mvp_dedup_incl in hk. apply in_app_or in hk as [hk|hk].
  { exact (mvp_inner_keys_ok hs k hk). }
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [b [<- hb]].
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [c [<- hc]].
  move: hs => /forallb_forall /(_ b hb) /andP [_ /forallb_forall /(_ c hc) /andP [_ hcl]].
  exact (mvp_field_keys_ok _ _ 0 _ hcl k hk).
Qed.

(** Run 195 (A1): a key container is the raw declaration (keys pass the
    let-free [mvp_icontainer] test, so the zeta image is never taken). *)
Lemma mvp_keys_lookup : mvp_source_okb md -> forall k cmd, In k (mvp_keys Σ kn target md) ->
  mvp_container Σ k = Some cmd -> lookup_global Σ k.1.1 = Some (InductiveDecl cmd).
Proof.
  intros hs k cmd hk hcm. destruct (mvp_keys_ok hs k hk) as [[cmd' [e [_ [_ hl]]]] _].
  rw hcm in e. injection e as <-. exact hl.
Qed.

(** G2: a key is read off a field whose type is literally the container
    occurrence at the key's universe instance. *)
Lemma mvp_occurrence_inv g q t ind k : mvp_occurrence Σ kn target md g q t = Some (ind, k) ->
  exists args, t = tInd ind k.1.2 args /\ ind.(inductive_mind) = k.1.1 /\ k.1.1 <> kn.
Proof.
  unfold mvp_occurrence. destruct (mvp_iocc Σ kn t) eqn:ho; [|discriminate].
  destruct (g <=? q); [|discriminate].
  destruct t; try discriminate. intros [= <- <-]. exists args. cbn. split; [reflexivity|split; [reflexivity|]].
  cbn in ho. move/andP: ho => [hne _]. intros e. subst. by rw eqb_refl in hne.
Qed.

Lemma mvp_occurrence0_inv g q t ind k : mvp_occurrence0 Σ kn target g q t = Some (ind, k) ->
  exists args, t = tInd ind k.1.2 args /\ ind.(inductive_mind) = k.1.1 /\ k.1.1 <> kn.
Proof.
  unfold mvp_occurrence0. destruct (mvp_iocc Σ kn t) eqn:ho; [|discriminate].
  destruct (g <=? q); [|discriminate].
  destruct t; try discriminate. intros [= <- <-]. exists args. cbn. split; [reflexivity|split; [reflexivity|]].
  cbn in ho. move/andP: ho => [hne _]. intros e. subst. by rw eqb_refl in hne.
Qed.

Lemma mvp_field_keys_inv g q T k : In k (mvp_field_keys Σ kn target md g q T) ->
  exists Ξ1 d Ξ2 ind args, T = Ξ1 ++ d :: Ξ2 /\ d.(decl_type) = tInd ind k.1.2 args /\
    ind.(inductive_mind) = k.1.1 /\ k.1.1 <> kn.
Proof.
  induction T as [|d T IH] in q |- *; [intros []|]. cbn.
  destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k']|] eqn:e.
  - intros [<-|hin].
    + destruct (mvp_occurrence_inv _ _ _ _ _ e) as (args & h1 & h2 & h3). now exists [], d, T, ind, args.
    + destruct (IH _ hin) as (Ξ1 & d' & Ξ2 & ind' & args & -> & h). now exists (d :: Ξ1), d', Ξ2, ind', args.
  - intros hin. destruct (IH _ hin) as (Ξ1 & d' & Ξ2 & ind' & args & -> & h). now exists (d :: Ξ1), d', Ξ2, ind', args.
Qed.

Lemma mvp_field_keys_inv_occ g q T k : In k (mvp_field_keys Σ kn target md g q T) ->
  exists Ξ1 d Ξ2 ind, T = Ξ1 ++ d :: Ξ2 /\ mvp_occurrence Σ kn target md g (q + #|Ξ1|) d.(decl_type) = Some (ind, k).
Proof.
  induction T as [|d T IH] in q |- *; [intros []|]. cbn.
  destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k']|] eqn:e.
  - intros [<-|hin].
    + exists [], d, T, ind. rw Nat.add_0_r. by split.
    + destruct (IH _ hin) as (Ξ1 & d' & Ξ2 & ind' & -> & h). exists (d :: Ξ1), d', Ξ2, ind'.
      cbn. rw -plus_n_Sm. by split.
  - intros hin. destruct (IH _ hin) as (Ξ1 & d' & Ξ2 & ind' & -> & h). exists (d :: Ξ1), d', Ξ2, ind'.
    cbn. rw -plus_n_Sm. by split.
Qed.

(** Run 9: a key is read off a field whose type is the occurrence, or (an
    inner key) off a key argument of a field whose type is an occurrence. *)
(** Run 9 stage 4 (D1): every key is the compiled key of an occurrence
    reachable from a source field (general depth). *)
Lemma mvp_keys_inv_reach k : In k (mvp_keys Σ kn target md) ->
  exists b c Ξ1 d Ξ2 q t ind args, In b md.(ind_bodies) /\ In c b.(ind_ctors) /\
    List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 /\
    mvp_reach Σ kn (mvp_first_occ Σ kn (List.rev c.(cstr_args))) #|Ξ1| d.(decl_type) q t /\
    mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) q t = Some (ind, k) /\
    t = tInd ind k.1.2 args /\ ind.(inductive_mind) = k.1.1 /\ k.1.1 <> kn.
Proof.
  intros hk. apply mvp_dedup_incl in hk. apply in_app_or in hk as [hk|hk].
  { destruct (mvp_inner_keys_inv0 Σ kn target md k hk) as (b & c & i & d & q1 & t1 & q2 & t2 & ind0 & hb & hc & hi & hst & hr & ho).
    rw -mvp_occurrence_k in ho.
    destruct (mvp_occurrence_inv _ _ _ _ _ ho) as (args & ea & hm & hne).
    edestruct nth_error_split as (Ξ1 & Ξ2 & e & hl); [exact hi|]. subst i.
    exists b, c, Ξ1, d, Ξ2, q2, t2, ind0, args. repeat split; try assumption.
    econstructor; eassumption. }
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [b [<- hb]].
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [c [<- hc]].
  rw /mvp_ctor_keys in hk.
  destruct (mvp_field_keys_inv_occ _ _ _ _ hk) as (Ξ1 & d & Ξ2 & ind & e & ho).
  destruct (mvp_occurrence_inv _ _ _ _ _ ho) as (args & ea & hm & hne).
  exists b, c, Ξ1, d, Ξ2, #|Ξ1|, d.(decl_type), ind, args. repeat split; try assumption.
  constructor.
Qed.
End Keys.

(** ** The compiled block satisfies the MVP target restriction *)

Lemma nondep_fields_nth q T : nondep_fields q T -> forall i d, nth_error T i = Some d -> noccur_between 0 (q + i) d.(decl_type).
Proof.
  induction T as [|d T IH] in q |- *; intros h [|i] d' hi; cbn in hi, h; try discriminate;
    destruct (decl_body d); try discriminate; move/andP: h => [h1 h2].
  - injection hi as <-. now rw Nat.add_0_r.
  - rw -plus_n_Sm. exact (IH _ h2 i d' hi).
Qed.

Lemma is_propositional_subst_instance_sort u s :
  Sort.is_propositional (subst_instance_sort u s) = Sort.is_propositional s.
Proof. now destruct s. Qed.

Lemma nondep_fields_inst_sorts q u T : nondep_fields q (mvp_inst_sorts u T) = nondep_fields q T.
Proof. induction T as [|d T IH] in q |- *; [reflexivity|]. cbn. destruct (decl_body d); [reflexivity|]. now rw IH. Qed.

Lemma mvp_inst_sorts_rev' u T : List.rev (mvp_inst_sorts u T) = mvp_inst_sorts u (List.rev T).
Proof. exact (eq_sym (map_rev _ _)). Qed.

(** ** Locating the copies of an occurrence *)

Lemma mvp_copies_of_length Σ kn target md k : #|mvp_copies_of Σ kn target md k| = mvp_width Σ k.
Proof. rw /mvp_copies_of mvp_width_container. destruct (mvp_container Σ k); [apply length_map|reflexivity]. Qed.

Lemma mvp_copies_nth_in Σ kn target md keys k b :
  In k keys -> b < mvp_width Σ k ->
  nth_error (concat (map (mvp_copies_of Σ kn target md) keys)) (mvp_base_in Σ keys k + b) =
  nth_error (mvp_copies_of Σ kn target md k) b.
Proof.
  induction keys as [|k' keys IH]; [intros []|]. intros hin hb. cbn [map concat mvp_base_in].
  destruct (eqb_spec k k') as [<-|ne].
  - rw nth_error_app_lt //. now rw mvp_copies_of_length.
  - destruct hin as [->|hin]; [congruence|].
    rw nth_error_app_ge; rw mvp_copies_of_length; [lia|].
    rw -(IH hin hb). f_equal. lia.
Qed.

Lemma mvp_copies_nth Σ kn target md k cmd b bc :
  In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_copies Σ kn target md) (mvp_base Σ kn target md k + b) = Some (mvp_copy_body Σ kn target md k.1.1 cmd k bc).
Proof.
  intros hin hc hb. rw /mvp_copies /mvp_base mvp_copies_nth_in //.
  - rw mvp_width_container hc. apply nth_error_Some_length in hb. exact hb.
  - rw /mvp_copies_of hc nth_error_map hb. reflexivity.
Qed.

Lemma mvp_compile_body Σ kn target md k cmd b bc :
  In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_compile Σ kn target md).(ind_bodies) (#|md.(ind_bodies)| + (mvp_base Σ kn target md k + b)) =
  Some (nested_declaration_body target (mvp_instance md) #|mvp_originals Σ kn target md| (mvp_params md)
     (#|md.(ind_bodies)| + (mvp_base Σ kn target md k + b)) (mvp_copy_body Σ kn target md k.1.1 cmd k bc)).
Proof.
  intros hin hc hb. cbn [mvp_compile nested_declaration_block ind_bodies].
  rw nth_error_mapi.
  have lo : #|mvp_originals Σ kn target md| = #|md.(ind_bodies)| by rw /mvp_originals length_map.
  rw nth_error_app_ge; [lia|]. rw lo.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base Σ kn target md k + b) by lia.
  rw (mvp_copies_nth Σ kn target md k cmd b bc) //; cbn; now rw ?lo.
Qed.

(** ** (b2) Uniform parameters ([ncc_uniform]) *)

Lemma mvp_params_at_S n p : mvp_params_at (S n) p = mvp_params_at n (S p) ++ [tRel p].
Proof.
  rw /mvp_params_at seq_S map_app /=. f_equal.
  - apply map_ext_in. intros q hq%in_seq. f_equal. lia.
  - do 2 f_equal. lia.
Qed.

Lemma reln_vass l p (Γ : context) : forallb is_assumption Γ ->
  reln l p Γ = mvp_params_at #|Γ| p ++ l.
Proof.
  induction Γ as [|d Γ IH] in l, p |- *; [reflexivity|]. cbn [forallb]. move/andP=> [hd hΓ].
  destruct d as [na [b|] ty s]; [discriminate|]. cbn [reln length]. rw IH //.
  rw mvp_params_at_S -app_assoc Nat.add_1_r. reflexivity.
Qed.

Lemma nested_binders_context_assumptions bs : forallb is_assumption (nested_binders_context bs).
Proof. rw /nested_binders_context forallb_rev forallb_map. now apply forallb_forall. Qed.

Lemma nested_binders_extended bs k :
  to_extended_list_k (nested_binders_context bs) k = mvp_params_at #|bs| k.
Proof.
  rw /to_extended_list_k reln_vass ?nested_binders_context_assumptions // app_nil_r.
  by rw /nested_binders_context List.length_rev length_map.
Qed.

Lemma mvp_fields_parameters target u o params field T r extra :
  (forall q, r q = mvp_params_at #|params| q ++ extra q) ->
  nested_constructor_parameters target u o params (mvp_fields field 0 T r).
Proof.
  intros hr. rw /nested_constructor_parameters mvp_fields_result nested_binders_extended hr.
  have -> : #|nested_constructor_fields target u o (mvp_fields field 0 T r)| = #|T|.
  { generalize 0. induction T as [|d T IH]; intros q; [reflexivity|]. cbn. now rw IH. }
  rw skipn_app mvp_params_at_length Nat.sub_diag skipn_all2 ?mvp_params_at_length //.
Qed.

(** G6b: a copy constructor with a prepended capture telescope. *)
Lemma nested_parameters_prepend_result bs view :
  nested_constructor_result (nested_parameters_prepend bs view) = nested_constructor_result view.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|exact IH]. Qed.

Lemma nested_parameters_prepend_fields_length target u o bs view :
  #|nested_constructor_fields target u o (nested_parameters_prepend bs view)| =
  #|bs| + #|nested_constructor_fields target u o view|.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|now rw IH]. Qed.

Lemma mvp_fields_parameters_prepend target u o params bs field T r extra :
  (forall q, r q = mvp_params_at #|params| (#|bs| + q) ++ extra q) ->
  nested_constructor_parameters target u o params (nested_parameters_prepend bs (mvp_fields field 0 T r)).
Proof.
  intros hr. rw /nested_constructor_parameters nested_parameters_prepend_result
    nested_parameters_prepend_fields_length mvp_fields_result nested_binders_extended hr.
  have -> : #|nested_constructor_fields target u o (mvp_fields field 0 T r)| = #|T|.
  { generalize 0. induction T as [|d T IH]; intros q; [reflexivity|]. cbn. now rw IH. }
  rw skipn_app mvp_params_at_length Nat.sub_diag skipn_all2 ?mvp_params_at_length //.
Qed.

Lemma All_of_In {A} (P : A -> Type) l : (forall x, In x l -> P x) -> All P l.
Proof. induction l as [|x l IH]; intros h; constructor; [apply h; now left|apply IH; intros y hy; apply h; now right]. Qed.

(** Every constructor of [mvp_compile] has uniform parameters. *)
Theorem mvp_compile_parameters Σ kn target md :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md)
      #|mvp_originals Σ kn target md| (mvp_params md) ctor.2) view.(nbv_constructors))
    (mvp_originals Σ kn target md ++ mvp_copies Σ kn target md).
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rw /mvp_params List.length_rev length_map.
  apply All_app_inv.
  - rw /mvp_originals. apply All_map, All_of_In. intros b _.
    cbn. apply All_map, All_of_In. intros c _. cbn. apply (mvp_fields_parameters _ _ _ _ _ _ _ (fun _ => map (nested_map_names (mvp_rename kn target)) (cstr_indices c))). intros q. now rw hpl.
  - rw /mvp_copies. induction (mvp_keys Σ kn target md) as [|k ks IH]; cbn [map concat]; [constructor|].
    apply All_app_inv; [|exact IH]. rw /mvp_copies_of. destruct mvp_container as [cmd|]; [|constructor].
    apply All_map, All_of_In. intros b _. cbn. apply All_map, All_of_In. intros c _. cbn.
    apply (mvp_fields_parameters_prepend _ _ _ _ _ _ _ _
      (fun q => mvp_cap_args #|mvp_key_caps Σ kn target md k| q ++ mvp_copy_cindices k c q)).
    intros q. now rw hpl.
Qed.

(** ** Block occurrences under renaming *)

Lemma all_ind_occ_rename P f t :
  all_ind_occ P (nested_map_names f t) = all_ind_occ (fun y => P (f y)) t.
Proof.
  induction t using term_forall_list_ind; cbn; rw ?forallb_map; try solve [f_equal; solve_all].
  all: unfold test_def, map_def; cbn.
  all: repeat match goal with |- andb _ _ = andb _ _ => f_equal end; try reflexivity; try solve_all.
Qed.

Lemma no_ind_occ_all x t : no_ind_occ x t = all_ind_occ (fun y => negb (x == y)) t.
Proof.
  induction t using term_forall_list_ind; cbn; try solve [f_equal; solve_all].
  all: unfold test_def; cbn.
  all: repeat match goal with |- andb _ _ = andb _ _ => f_equal end; try reflexivity; try solve_all.
Qed.

Lemma all_ind_occ_impl2 (P Q R : kername -> bool) t : (forall y, P y -> Q y -> R y) ->
  all_ind_occ P t -> all_ind_occ Q t -> all_ind_occ R t.
Proof.
  intros h. induction t using term_forall_list_ind; cbn; intros hp hq; rtoProp;
    unfold test_def in *; try solve [solve_all].
  all: repeat split; try solve [eauto]; try solve_all.
Qed.

(** The MVP renaming [kn ↦ target] (with [target <> kn]) removes [kn], and
    introduces [target] only where [kn] or [target] occurred. *)
Lemma all_ind_occ_true t : all_ind_occ (fun _ => true) t.
Proof.
  induction t using term_forall_list_ind; cbn; rtoProp; unfold test_def in *; try solve [solve_all].
  all: repeat split; try solve_all.
Qed.

Lemma no_ind_occ_mvp_rename_source kn target t : kn <> target ->
  no_ind_occ kn (nested_map_names (mvp_rename kn target) t).
Proof.
  intros ne. rw no_ind_occ_all all_ind_occ_rename.
  apply (all_ind_occ_impl2 (fun _ => true) (fun _ => true)); [|apply all_ind_occ_true|apply all_ind_occ_true].
  intros y _ _. rw /mvp_rename. destruct (eqb_spec y kn) as [->|ny].
  - destruct (eqb_spec kn target); [contradiction|reflexivity].
  - destruct (eqb_spec kn y); [subst; contradiction|reflexivity].
Qed.

Lemma no_ind_occ_mvp_rename_target kn target t : no_ind_occ kn t -> no_ind_occ target t ->
  no_ind_occ target (nested_map_names (mvp_rename kn target) t).
Proof.
  rw !no_ind_occ_all all_ind_occ_rename. apply all_ind_occ_impl2.
  intros y hk ht. rw /mvp_rename. destruct (eqb_spec y kn) as [->|ny]; [|exact ht].
  rw eqb_refl in hk. discriminate.
Qed.

Lemma mvp_view_of_term_constant target u t : no_ind_occ target t -> mvp_view_of_term target u t = nfv_constant t.
Proof.
  induction t; cbn; try reflexivity.
  - move/andP=> [hA hB]. rw hA IHt2 //.
  - move/andP=> [h _]. destruct (eqb_spec (inductive_mind ind) target) as [e|]; [|reflexivity].
    rw e eqb_refl in h. discriminate.
Qed.


(** ** (b2) Validity of the originals ([ncc_valid]) *)

(** A direct recursive field: products with block-free domains ending in a
    body of the block at the block's own instance, fully applied to
    block-free arguments.  [ars] lists the number of arguments of each body
    (G4: [np] parameters followed by the indices of the body,
    [mvp_arities]). *)
Fixpoint mvp_rec_shapeb (kn : kername) (u : Instance.t) (ars : list nat) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && mvp_rec_shapeb kn u ars B
  | tInd ind ui args => (ind.(inductive_mind) == kn) && (ui == u) &&
      (nth_error ars ind.(inductive_ind) == Some #|args|) && forallb (no_ind_occ kn) args
  | _ => false
  end.

Definition mvp_arities (np : nat) (bodies : list one_inductive_body) : list nat :=
  map (fun b => np + #|b.(ind_indices)|) bodies.

(** Field shapes of an MVP source, and freshness of the target name. *)
Definition mvp_field_okb Σ kn target md (t : term) : bool :=
  no_ind_occ target t &&
  (mvp_iocc Σ kn t || no_ind_occ kn t || mvp_rec_shapeb kn (mvp_instance md) (mvp_arities (mvp_npars md) md.(ind_bodies)) t).

Definition mvp_fields_okb Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => forallb (fun d => mvp_field_okb Σ kn target md d.(decl_type)) c.(cstr_args))
    b.(ind_ctors)) md.(ind_bodies).

(** G7c-3 invariance: [mvp_field_okb1] is the field check before G7c-3
    (recogniser [mvp_iocc1]).  On a field it accepts, the two recognisers
    agree; so on a block accepted before G7c-3 every call of [mvp_iocc] made by
    the compiler (it is only applied to source field types) returns what
    [mvp_iocc1] returned, and the collected keys are the same. *)
Definition mvp_field_okb1 Σ kn target md (t : term) : bool :=
  no_ind_occ target t &&
  (mvp_iocc1 Σ kn t || no_ind_occ kn t || mvp_rec_shapeb kn (mvp_instance md) (mvp_arities (mvp_npars md) md.(ind_bodies)) t).

Definition mvp_fields_okb1 Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => forallb (fun d => mvp_field_okb1 Σ kn target md d.(decl_type)) c.(cstr_args))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_field_okb1_iocc Σ kn target md t : mvp_field_okb1 Σ kn target md t = true ->
  mvp_iocc Σ kn t = mvp_iocc1 Σ kn t.
Proof.
  rw /mvp_field_okb1. move=> /andP [_ h].
  destruct (mvp_iocc1 Σ kn t) eqn:e1; [exact (mvp_iocc_of1 Σ kn t e1)|].
  destruct (mvp_iocc Σ kn t) eqn:e; [|reflexivity].
  destruct (mvp_iocc_not1 Σ kn t e e1) as [hocc (ind & u & args & -> & hk)].
  rw hocc /= hk in h. discriminate.
Qed.

Lemma mvp_field_okb_of1 Σ kn target md t : mvp_field_okb1 Σ kn target md t = true ->
  mvp_field_okb Σ kn target md t = true.
Proof.
  intros h. rw /mvp_field_okb (mvp_field_okb1_iocc _ _ _ _ _ h). exact h.
Qed.

Lemma mvp_fields_okb1_spec Σ kn target md : mvp_fields_okb1 Σ kn target md = true ->
  mvp_fields_okb Σ kn target md = true /\
  forall b c d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
    mvp_iocc Σ kn d.(decl_type) = mvp_iocc1 Σ kn d.(decl_type).
Proof.
  intros h. split.
  - apply forallb_forall. intros b hb. apply forallb_forall. intros c hc. apply forallb_forall. intros d hd.
    apply mvp_field_okb_of1.
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h b hb) c hc) d hd).
  - intros b c d hb hc hd. apply (mvp_field_okb1_iocc Σ kn target md).
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h b hb) c hc) d hd).
Qed.

(** A field newly recognised by [mvp_iocc] was refused by the old field check. *)
Lemma mvp_field_okb1_new Σ kn target md t : mvp_iocc Σ kn t = true -> mvp_iocc1 Σ kn t = false ->
  mvp_field_okb1 Σ kn target md t = false.
Proof.
  intros e e1. destruct (mvp_field_okb1 Σ kn target md t) eqn:h; [|reflexivity].
  rw (mvp_field_okb1_iocc _ _ _ _ _ h) e1 in e. discriminate.
Qed.

(** E2 stage 3 (K1) invariance: [mvp_field_okb_s2] is the field check before
    stage 3 (recogniser [mvp_iocc_s2], which refuses a lambda key whose body is
    under a lift).  On a field it accepts the two recognisers agree. *)
Definition mvp_field_okb_s2 Σ kn target md (t : term) : bool :=
  no_ind_occ target t &&
  (mvp_iocc_s2 Σ kn t || no_ind_occ kn t || mvp_rec_shapeb kn (mvp_instance md) (mvp_arities (mvp_npars md) md.(ind_bodies)) t).

Definition mvp_fields_okb_s2 Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => forallb (fun d => mvp_field_okb_s2 Σ kn target md d.(decl_type)) c.(cstr_args))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_field_okb_s2_iocc Σ kn target md t : mvp_field_okb_s2 Σ kn target md t = true ->
  mvp_iocc Σ kn t = mvp_iocc_s2 Σ kn t.
Proof.
  rw /mvp_field_okb_s2. move=> /andP [_ h].
  destruct (mvp_iocc_s2 Σ kn t) eqn:e1; [exact (mvp_iocc_of_s2 Σ kn t e1)|].
  destruct (mvp_iocc Σ kn t) eqn:e; [|reflexivity].
  destruct (mvp_iocc_not_s2 Σ kn t e e1) as [hocc (ind & u & args & -> & hk)].
  rw hocc /= hk in h. discriminate.
Qed.

Lemma mvp_field_okb_of_s2 Σ kn target md t : mvp_field_okb_s2 Σ kn target md t = true ->
  mvp_field_okb Σ kn target md t = true.
Proof.
  intros h. rw /mvp_field_okb (mvp_field_okb_s2_iocc _ _ _ _ _ h). exact h.
Qed.

Lemma mvp_fields_okb_s2_spec Σ kn target md : mvp_fields_okb_s2 Σ kn target md = true ->
  mvp_fields_okb Σ kn target md = true /\ mvp_src_iocc_eq Σ kn md.
Proof.
  intros h. split.
  - apply forallb_forall. intros b hb. apply forallb_forall. intros c hc. apply forallb_forall. intros d hd.
    apply mvp_field_okb_of_s2.
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h b hb) c hc) d hd).
  - intros b c d hb hc hd. apply (mvp_field_okb_s2_iocc Σ kn target md).
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h b hb) c hc) d hd).
Qed.

(** A field newly recognised at stage 3 was refused by the previous field check. *)
Lemma mvp_field_okb_s2_new Σ kn target md t : mvp_iocc Σ kn t = true -> mvp_iocc_s2 Σ kn t = false ->
  mvp_field_okb_s2 Σ kn target md t = false.
Proof.
  intros e e1. destruct (mvp_field_okb_s2 Σ kn target md t) eqn:h; [|reflexivity].
  rw (mvp_field_okb_s2_iocc _ _ _ _ _ h) e1 in e. discriminate.
Qed.

Lemma mvp_occurrence_some Σ kn target {md} g q t ik : mvp_occurrence Σ kn target md g q t = Some ik ->
  mvp_iocc Σ kn t = true /\ g <= q.
Proof.
  rw /mvp_occurrence. destruct (mvp_iocc Σ kn t); [|discriminate].
  destruct (Nat.leb_spec g q); [|discriminate]. now split.
Qed.

(** Run 195 (mechanism A1): an occurrence's container is the raw lookup
    (the recogniser only accepts let-free containers). *)
Lemma mvp_occurrence_container Σ kn target md g q t ind k cmd :
  mvp_occurrence Σ kn target md g q t = Some (ind, k) ->
  lookup_global Σ k.1.1 = Some (InductiveDecl cmd) -> mvp_container Σ k = Some cmd.
Proof.
  intros ho hlk. have [args [et [em _]]] := mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho.
  have [hio _] := mvp_occurrence_some _ _ _ _ _ _ _ ho. rw et in hio.
  have [cd [id [hl [_ [hic _]]]]] := mvp_iocc_split _ _ _ _ _ hio.
  rw em hlk in hl. injection hl as <-.
  apply mvp_container_lookup; [exact hlk|exact (mvp_icontainer_noletb _ hic)].
Qed.

(** Run 196 (A1r): the container of an occurrence key is its raw declaration. *)
Lemma mvp_occurrence_lookup Σ kn target md g q t ind k cmd :
  mvp_occurrence Σ kn target md g q t = Some (ind, k) ->
  mvp_container Σ k = Some cmd -> lookup_global Σ k.1.1 = Some (InductiveDecl cmd).
Proof.
  intros ho hcm. have [args [et [em _]]] := mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho.
  have [hio _] := mvp_occurrence_some _ _ _ _ _ _ _ ho. rw et in hio.
  have [cd [id [hl [_ [hic _]]]]] := mvp_iocc_split _ _ _ _ _ hio.
  rw em in hl. rw (mvp_container_lookup _ _ _ hl (mvp_icontainer_noletb _ hic)) in hcm.
  injection hcm as <-. exact hl.
Qed.

(** Run 196 (A1r): a key's container is its raw declaration, without the
    source closedness hypothesis of [mvp_keys_lookup] (every key comes from
    an occurrence, whose recogniser tests the raw let-free declaration). *)
Lemma mvp_field_keys_lookup Σ kn target md g q T k cmd : In k (mvp_field_keys Σ kn target md g q T) ->
  mvp_container Σ k = Some cmd -> lookup_global Σ k.1.1 = Some (InductiveDecl cmd).
Proof.
  induction T as [|d T IH] in q |- *; [intros []|]. cbn.
  destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k']|] eqn:e.
  - intros [<-|hin]; [exact (mvp_occurrence_lookup _ _ _ _ _ _ _ _ _ _ e)|exact (IH _ hin)].
  - exact (IH _).
Qed.

Lemma mvp_keys_lookup0 Σ kn target md k cmd : In k (mvp_keys Σ kn target md) ->
  mvp_container Σ k = Some cmd -> lookup_global Σ k.1.1 = Some (InductiveDecl cmd).
Proof.
  intros hk. apply mvp_dedup_incl in hk. apply in_app_or in hk as [hk|hk].
  { destruct (mvp_inner_keys_inv0 Σ kn target md k hk) as (b & c & i & d & q1 & t1 & q2 & t2 & ind & _ & _ & _ & _ & _ & ho).
    rw -mvp_occurrence_k in ho. exact (mvp_occurrence_lookup _ _ _ _ _ _ _ _ _ _ ho). }
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [b [<- hb]].
  apply in_concat in hk as [l [hl hk]]. apply in_map_iff in hl as [c [<- hc]].
  exact (mvp_field_keys_lookup _ _ _ _ _ _ _ _ _ hk).
Qed.

(** ** G3: dependent fields

    A source field is _fixed_ when it does not mention the block and is not a
    container occurrence; it is then compiled in place, with the same
    (renamed) type.  [mvp_depsb] allows a fixed field to mention the earlier
    fixed fields only, and forbids every other field (recursive fields,
    container occurrences) to mention any earlier field.  [nf] lists the
    de Bruijn indices of the earlier non-fixed fields, [q] counts the earlier
    fields.  Keys stay closed: an occurrence mentions no field. *)
Definition mvp_fixedb Σ kn target md g q (t : term) : bool :=
  no_ind_occ kn t && negb (isSome (mvp_occurrence Σ kn target md g q t)).

(** G5: a container occurrence: its key (parameter) arguments mention no
    earlier field; its index arguments mention no earlier non-fixed field
    (which ones they may mention is checked by [mvp_orig_lead_okb]). *)
(** G6b: a key argument may be a bare earlier field [tRel i] (a capture),
    provided that field is fixed (not in [nf]). *)
Definition mvp_cap_depb (nf : list nat) (q : nat) (a : term) : bool :=
  match a with tRel i => (i <? q) && negb (existsb (Nat.eqb i) nf) | _ => false end.

(** G7b-2 (B9): the check comes in two strengths, selected by [w].  The
    strict one ([w = false]: [mvp_occ_depsb], [mvp_depsb], [mvp_deps_okb]) is
    the pre-G7b-2 check, kept by the closed-mode gate and its semantic
    layers.  The weak one ([w = true]: [mvp_deps_capb], capture mode and the
    shared typing layer) also lets a key argument be any term mentioning
    earlier _fixed_ fields only (no field of [nf]): these fields are all
    captured ([mvp_occ_captures_spec]).  The check has the form
    [old || (w && new)], so the strict check implies the weak one
    ([mvp_depsgb_of_strict]). *)
Definition mvp_occ_depsgb (w : bool) Σ (nf : list nat) (q : nat) (t : term) : bool :=
  match t with
  | tInd ind u args =>
    forallb (fun a => noccur_between 0 q a || mvp_cap_depb nf q a ||
                      (w && forallb (fun i => noccur_between i 1 a) nf)) (firstn (mvp_ind_npars Σ ind args) args) &&
    forallb (fun a => forallb (fun i => noccur_between i 1 a) nf) (skipn (mvp_ind_npars Σ ind args) args)
  | _ => false
  end.

End WithOrc1.
Abbreviation mvp_occ_depsb := (mvp_occ_depsgb false).

(* Run 21: [mvp_fixedb] / [mvp_occurrence] read the switch [mvp_hxf]
   (through [mvp_iocc]); the dependency check is stated at any switch. *)
Section DepsX.
Context {hxf : mvp_hxf}.
Fixpoint mvp_depsgb (w : bool) Σ kn target md g (nf : list nat) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    is_assumption d &&
    (if mvp_fixedb Σ kn target md g q d.(decl_type)
     then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if q <? g then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) then mvp_occ_depsgb w Σ nf q d.(decl_type)
     else noccur_between 0 q d.(decl_type) || forallb (fun i => noccur_between i 1 d.(decl_type)) nf) &&
    mvp_depsgb w Σ kn target md g (if mvp_fixedb Σ kn target md g q d.(decl_type) then map S nf else 0 :: map S nf)
      (S q) T
  end.

Definition mvp_deps_gokb (w : bool) Σ kn target md : bool :=
  forallb (fun b => forallb (fun c =>
    mvp_depsgb w Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) [] 0 (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).
End DepsX.
Abbreviation mvp_depsb := (mvp_depsgb false).
(** The strict (closed-mode, pre-G7b-2) and the weak (capture-mode) checks. *)
Abbreviation mvp_deps_okb := (mvp_deps_gokb false).
Abbreviation mvp_deps_capb := (mvp_deps_gokb true).
Section WithOrc2.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.


Lemma mvp_depsgb_of_strict w Σ kn target {md} g nf q T : mvp_depsb Σ kn target md g nf q T -> mvp_depsgb w Σ kn target md g nf q T.
Proof.
  induction T as [|d T IH] in nf, q |- *; [reflexivity|]. cbn [mvp_depsgb].
  move=> /andP [/andP [-> h] /IH ->]. rw andb_true_r /=.
  move: h. destruct (mvp_fixedb _ _ _ _ _ _ _) => //. destruct (q <? g) => //.
  destruct (isSome _) => //. destruct (decl_type d) => //=. move/andP => [h ->]. rw andb_true_r.
  refine (forallb_impl _ _ _ _ h). intros a _. cbn [andb]. rw orb_false_r. by move=> ->.
Qed.

Lemma mvp_deps_capb_of_okb Σ kn target md : mvp_deps_okb Σ kn target md -> mvp_deps_capb Σ kn target md.
Proof.
  rw /mvp_deps_gokb. move=> /forallb_forall h. apply forallb_forall. intros b hb.
  move: (h b hb) => /forallb_forall h'. apply forallb_forall. intros c hc. exact (mvp_depsgb_of_strict _ _ _ _ _ _ _ _ (h' c hc)).
Qed.

(** The dependency check as it was before G7a (a later recursive field
    mentions no earlier field at all), kept to state that G7a only widens
    it. *)
Fixpoint mvp_deps_oldb Σ kn target md g (nf : list nat) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    is_assumption d &&
    (if mvp_fixedb Σ kn target md g q d.(decl_type)
     then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if q <? g then forallb (fun i => noccur_between i 1 d.(decl_type)) nf
     else if isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) then mvp_occ_depsb Σ nf q d.(decl_type)
     else noccur_between 0 q d.(decl_type)) &&
    mvp_deps_oldb Σ kn target md g (if mvp_fixedb Σ kn target md g q d.(decl_type) then map S nf else 0 :: map S nf)
      (S q) T
  end.

Definition mvp_deps_old_okb Σ kn target md : bool :=
  forallb (fun b => forallb (fun c =>
    mvp_deps_oldb Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) [] 0 (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_depsb_of_old Σ kn target {md} g nf q T : mvp_deps_oldb Σ kn target md g nf q T -> mvp_depsb Σ kn target md g nf q T.
Proof.
  induction T as [|d T IH] in nf, q |- *; [reflexivity|]. cbn [mvp_deps_oldb mvp_depsgb].
  move=> /andP [/andP [-> h] /IH ->]. rw andb_true_r /=.
  move: h. destruct (mvp_fixedb _ _ _ _ _ _ _) => //. destruct (q <? g) => //.
  destruct (isSome _) => //. by move=> ->.
Qed.

Lemma mvp_deps_okb_of_old Σ kn target md : mvp_deps_old_okb Σ kn target md -> mvp_deps_okb Σ kn target md.
Proof.
  rw /mvp_deps_old_okb /mvp_deps_gokb. move=> /forallb_forall h. apply forallb_forall. intros b hb.
  move: (h b hb) => /forallb_forall h'. apply forallb_forall. intros c hc. exact (mvp_depsb_of_old _ _ _ _ _ _ _ (h' c hc)).
Qed.

Lemma mvp_depsb_assumptions {w} Σ kn target {md} g nf q T : mvp_depsgb w Σ kn target md g nf q T -> forallb is_assumption T.
Proof.
  induction T as [|d T IH] in nf, q |- *; cbn; [done|]. move=> /andP [/andP [-> _] h]. exact (IH _ _ h).
Qed.

(** G7a: a non-fixed field that is not a container occurrence (a direct
    recursive field) mentions no earlier non-fixed field, wherever it is. *)
Lemma mvp_depsb_direct {w} Σ kn target {md} g nf q T : mvp_depsgb w Σ kn target md g nf q T ->
  (forall j, In j nf -> j < q) ->
  forall i d, nth_error T i = Some d -> mvp_fixedb Σ kn target md g (q + i) d.(decl_type) = false ->
  mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = None ->
  forall j, In j nf -> noccur_between (i + j) 1 d.(decl_type).
Proof.
  induction T as [|d T IH] in nf, q |- *; intros h hnf [|i] d' hi; cbn in hi; try discriminate; cbn in h;
    move/andP: h => [/andP [_ h1] h2].
  - injection hi as <-. rw Nat.add_0_r => hf ho. rw hf ho in h1. intros j hj.
    move: h1. case: (q <? g) => /= h1; [exact (proj1 (forallb_forall _ _) h1 j hj)|].
    move/orP: h1 => [h1|h1]; [|exact (proj1 (forallb_forall _ _) h1 j hj)].
    have := hnf j hj. intros lt. exact (noccur_between_sub _ 0 q j 1 h1 ltac:(lia) ltac:(lia)).
  - rw -plus_n_Sm => hf ho j hj. have e : S i + j = i + S j by lia. rw e.
    apply (IH _ _ h2) with (i := i) (d := d'); [|exact hi|exact hf|exact ho|].
    + intros j' hj'. destruct (mvp_fixedb _ _ _ _ _ _ _).
      * apply in_map_iff in hj' as [j0 [<- hj0]]. have := hnf j0 hj0. lia.
      * destruct hj' as [<-|hj']; [lia|]. apply in_map_iff in hj' as [j0 [<- hj0]]. have := hnf j0 hj0. lia.
    + destruct (mvp_fixedb _ _ _ _ _ _ _); [|right]; apply in_map_iff; now exists j.
Qed.

(** Spec: a leading non-fixed field mentions no earlier non-fixed field. *)
Lemma mvp_depsb_leading {w} Σ kn target {md} g nf q T : mvp_depsgb w Σ kn target md g nf q T ->
  forall i d, nth_error T i = Some d -> mvp_fixedb Σ kn target md g (q + i) d.(decl_type) = false ->
  q + i < g -> forall j, In j nf -> noccur_between (i + j) 1 d.(decl_type).
Proof.
  induction T as [|d T IH] in nf, q |- *; intros h [|i] d' hi; cbn in hi; try discriminate; cbn in h;
    move/andP: h => [/andP [_ h1] h2].
  - injection hi as <-. rw Nat.add_0_r => hf hg. rw hf in h1.
    have e : (q <? g) = true by apply Nat.ltb_lt. rw e in h1.
    intros j hj. exact (proj1 (forallb_forall _ _) h1 j hj).
  - rw -plus_n_Sm => hf hg j hj. have e : S i + j = i + S j by lia. rw e.
    apply (IH _ _ h2 i d' hi hf hg).
    destruct (mvp_fixedb _ _ _ _ _ _ _); [|right]; apply in_map_iff; now exists j.
Qed.

(** Spec (G5, relaxed in G6b): the key arguments of a container occurrence
    mention no earlier field, except for bare captured fields [tRel j]. *)
Lemma mvp_depsb_occurrence Σ kn target {md} g nf q T : mvp_depsb Σ kn target md g nf q T ->
  forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  exists ind u args, d.(decl_type) = tInd ind u args /\
    forallb (mvp_key_dep_okb (q + i)) (firstn (mvp_ind_npars Σ ind args) args).
Proof.
  induction T as [|d T IH] in nf, q |- *; intros h [|i] d' ik hi; cbn in hi; try discriminate; cbn in h;
    move/andP: h => [/andP [_ h1] h2].
  - injection hi as <-. rw Nat.add_0_r => ho.
    have hf : mvp_fixedb Σ kn target md g q d.(decl_type) = false by rw /mvp_fixedb ho andb_false_r.
    have hg := proj2 (mvp_occurrence_some _ _ _ _ _ _ _ ho).
    have e : (q <? g) = false by apply Nat.ltb_ge.
    rw hf e ho /= in h1. destruct (decl_type d) as [| | | | | | | | | | ind u args| | | | | | | | literal_family literal_payload | ]; cbn in h1; try discriminate.
    exists ind, u, args. split; [reflexivity|]. refine (forallb_impl _ _ _ _ (proj1 (andb_prop _ _ h1))).
    intros a _ h'. rw /mvp_key_dep_okb. cbn [andb] in h'. rw orb_false_r in h'.
    move/orP: h' => [h|h]; [by rw h|].
    destruct a; cbn in h; try discriminate. move/andP: h => [h _]. by rw h orb_true_r.
  - rw -plus_n_Sm. exact (IH _ _ h2 i d' ik hi).
Qed.

(** G7b-2: the strict check makes every occurrence simple, so the (c')
    capture collection coincides with the pre-G7b-2 one on every block
    passing it ([mvp_occ_captures_simpleb]): this is the invariance of the
    compiled target on the blocks accepted before G7b-2. *)
Lemma mvp_depsb_simple Σ kn target {md} g nf q T : mvp_depsb Σ kn target md g nf q T -> mvp_fields_simpleb Σ kn target md g q T.
Proof.
  induction T as [|d T IH] in nf, q |- *; [reflexivity|]. cbn [mvp_depsgb mvp_fields_simpleb].
  move=> /andP [/andP [_ h1] h2]. rw (IH _ _ h2) andb_true_r.
  case ho: (mvp_occurrence Σ kn target md g q d.(decl_type)) => [ik|]; [|reflexivity]. cbn [isSome].
  have hf : mvp_fixedb Σ kn target md g q d.(decl_type) = false by rw /mvp_fixedb ho andb_false_r.
  have hg := proj2 (mvp_occurrence_some _ _ _ _ _ _ _ ho).
  have e : (q <? g) = false by apply Nat.ltb_ge.
  rw hf e ho /= in h1. destruct (decl_type d) as [| | | | | | | | | | ind u args| | | | | | | | | ]; cbn in h1; try discriminate.
  cbn [mvp_occ_simpleb]. refine (forallb_impl _ _ _ _ (proj1 (andb_prop _ _ h1))).
  intros a _ h'. rw /mvp_key_dep_okb. cbn [andb] in h'. rw orb_false_r in h'.
  move/orP: h' => [h|h]; [by rw h|].
  destruct a; cbn in h; try discriminate. move/andP: h => [h _]. by rw h orb_true_r.
Qed.

Lemma mvp_deps_okb_simple Σ kn target md : mvp_deps_okb Σ kn target md -> mvp_keys_simpleb Σ kn target md.
Proof.
  rw /mvp_deps_gokb /mvp_keys_simpleb. move=> /forallb_forall h. apply forallb_forall. intros b hb.
  move: (h b hb) => /forallb_forall h'. apply forallb_forall. intros c hc. exact (mvp_depsb_simple _ _ _ _ _ _ _ (h' c hc)).
Qed.

(** G7b-2, INVARIANCE of the capture collection: under the strict dependency
    check (part of both gates before G7b-2, hence true on every block accepted
    before it), the captures of every occurrence are the pre-G7b-2 ones
    ([mvp_occ_captures_old]: the bare field variables among the key arguments,
    in first-use order).  The capture collection is the only compiler
    definition G7b-2 changes, and [mvp_compile] uses it at occurrences only
    ([mvp_occurrence], [mvp_fields_caps], [mvp_original_field]), so the
    compiled target of those blocks is unchanged. *)
Lemma mvp_deps_okb_captures_old Σ kn target md b c i d ik : mvp_deps_okb Σ kn target md ->
  In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = Some ik ->
  mvp_occ_captures Σ i d.(decl_type) = mvp_occ_captures_old Σ i d.(decl_type).
Proof.
  intros hdeps hb hc hi ho. apply mvp_occ_captures_simpleb.
  exact (mvp_keys_simpleb_spec _ _ _ _ b c i d ik (mvp_deps_okb_simple _ _ _ _ hdeps) hb hc hi ho).
Qed.

(** Without captures, the key arguments mention no earlier field at all. *)
Lemma mvp_depsb_occurrence_capfree Σ kn target {md} g nf q T : mvp_depsb Σ kn target md g nf q T ->
  forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  mvp_occ_captures Σ (q + i) d.(decl_type) = [] ->
  exists ind u args, d.(decl_type) = tInd ind u args /\
    forallb (noccur_between 0 (q + i)) (firstn (mvp_ind_npars Σ ind args) args).
Proof.
  intros h i d ik hi ho hc. destruct (mvp_depsb_occurrence _ _ _ _ _ _ _ h i d ik hi ho) as (ind & u & args & et & hk).
  exists ind, u, args. split; [exact et|]. rw et in hc. apply forallb_forall. intros a ha.
  move: (proj1 (forallb_forall _ _) hk a ha). rw /mvp_key_dep_okb. move/orP => [h'|h']; [exact h'|].
  destruct a; try discriminate. exfalso. apply Nat.ltb_lt in h'.
  have := mvp_occ_captures_complete Σ (q + i) ind u args n ha h'. by rw hc.
Qed.

(** An index-free occurrence (no index arguments) mentions no earlier field. *)
Lemma mvp_depsb_occurrence_free Σ kn target {md} g nf q T : mvp_depsb Σ kn target md g nf q T ->
  forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  mvp_occ_captures Σ (q + i) d.(decl_type) = [] ->
  mvp_occ_indices Σ kn target d.(decl_type) = [] -> noccur_between 0 (q + i) d.(decl_type).
Proof.
  intros h i d ik hi ho hc he.
  destruct (mvp_depsb_occurrence_capfree _ _ _ _ _ _ _ h i d ik hi ho hc) as (ind & u & args & et & hk).
  rw et in he |- *. rw /mvp_occ_indices in he. apply map_eq_nil in he.
  cbn. rw -(firstn_skipn (mvp_ind_npars Σ ind args) args) forallb_app he /= andb_true_r. exact hk.
Qed.

(** G7b-2: under the key clause of the check (either strength) a captured
    field is an earlier field which is not in [nf]. *)
Lemma mvp_occ_depsgb_capture w Σ nf q ind u args c :
  forallb (fun a => noccur_between 0 q a || mvp_cap_depb nf q a ||
                    (w && forallb (fun i => noccur_between i 1 a) nf)) (firstn (mvp_ind_npars Σ ind args) args) ->
  In c (mvp_occ_captures Σ q (tInd ind u args)) -> c < q /\ ~ In c nf.
Proof.
  intros hk hc. destruct (proj1 (mvp_occ_captures_spec _ _ _ _ _ _) hc) as [hlt (a & hin & hocc)].
  split; [exact hlt|]. intros hin'.
  move: (proj1 (forallb_forall _ _) hk _ hin).
  move/orP => [/orP [hn|hd]|/andP [_ hn]].
  - have := noccur_between_sub _ 0 q c 1 hn ltac:(lia) ltac:(lia). by rw hocc.
  - destruct a; try discriminate. cbn [mvp_cap_depb] in hd. cbn [noccur_between] in hocc.
    move/andP: hd => [_ /negP hne]. apply hne.
    apply existsb_exists. exists c. split; [exact hin'|]. apply Nat.eqb_eq.
    apply orb_false_elim in hocc as [h1' h2']. apply Nat.ltb_ge in h1'. apply Nat.leb_gt in h2'. lia.
  - have := proj1 (forallb_forall _ _) hn c hin'. by rw hocc.
Qed.

(** G6b: a captured field is an earlier _fixed_ field. *)
Lemma mvp_depsb_capture {w} Σ kn target {md} g nf q T : mvp_depsgb w Σ kn target md g nf q T ->
  forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  forall j, In j (mvp_occ_captures Σ (q + i) d.(decl_type)) ->
  j < q + i /\
  (j < i -> exists d', nth_error T (i - S j) = Some d' /\ mvp_fixedb Σ kn target md g (q + i - S j) d'.(decl_type)) /\
  (i <= j -> ~ In (j - i) nf).
Proof.
  induction T as [|d T IH] in nf, q |- *; intros h [|i] d' ik hi; cbn in hi; try discriminate; cbn in h;
    move/andP: h => [/andP [_ h1] h2].
  - injection hi as <-. rw Nat.add_0_r => ho j hj.
    have hf : mvp_fixedb Σ kn target md g q d.(decl_type) = false by rw /mvp_fixedb ho andb_false_r.
    have hg := proj2 (mvp_occurrence_some _ _ _ _ _ _ _ ho).
    have e : (q <? g) = false by apply Nat.ltb_ge.
    rw hf e ho /= in h1. destruct (decl_type d) as [| | | | | | | | | | ind u args| | | | | | | | | ]; cbn in h1; try discriminate.
    destruct (proj1 (mvp_occ_captures_spec _ _ _ _ _ _) hj) as [hlt (a & hin & hocc)].
    split; [exact hlt|split; [lia|]]. intros _. rw Nat.sub_0_r. intros hin'.
    move: (proj1 (forallb_forall _ _) (proj1 (andb_prop _ _ h1)) _ hin).
    move/orP => [/orP [hn|hc]|/andP [_ hn]].
    + have := noccur_between_sub _ 0 q j 1 hn ltac:(lia) ltac:(lia). by rw hocc.
    + destruct a; try discriminate. cbn [mvp_cap_depb] in hc. cbn [noccur_between] in hocc.
      move/andP: hc => [_ /negP hne]. apply hne.
      apply existsb_exists. exists j. split; [exact hin'|]. apply Nat.eqb_eq.
      apply orb_false_elim in hocc as [h1' h2']. apply Nat.ltb_ge in h1'. apply Nat.leb_gt in h2'. lia.
    + have := proj1 (forallb_forall _ _) hn j hin'. by rw hocc.
  - rw -plus_n_Sm => ho j hj.
    destruct (IH _ _ h2 i d' ik hi ho j hj) as (hlt & hfx & hnf). split; [exact hlt|split].
    + intros hji. destruct (Nat.eq_dec j i) as [->|hne].
      * rw Nat.sub_diag. exists d. split; [reflexivity|].
        have -> : S (q + i) - S i = q by lia.
        destruct (mvp_fixedb Σ kn target md g q d.(decl_type)) eqn:ef; [reflexivity|].
        exfalso. apply (hnf (Nat.le_refl _)). rw Nat.sub_diag. now left.
      * destruct (hfx ltac:(lia)) as (d'' & hd'' & hf''). exists d''.
        have -> : S i - S j = S (i - S j) by lia. split; [exact hd''|].
        exact hf''.
    + intros hij hin. apply (hnf ltac:(lia)).
      have -> : j - i = S (j - S i) by lia.
      destruct (mvp_fixedb _ _ _ _ _ _ _); [|right]; apply in_map_iff; now exists (j - S i).
Qed.

(** Spec: a fixed field mentions no earlier non-fixed field. *)
Lemma mvp_depsb_fixed {w} Σ kn target {md} g nf q T : mvp_depsgb w Σ kn target md g nf q T ->
  forall i d, nth_error T i = Some d -> mvp_fixedb Σ kn target md g (q + i) d.(decl_type) = true ->
  (forall j, In j nf -> noccur_between (i + j) 1 d.(decl_type)) /\
  (forall j d', j < i -> nth_error T j = Some d' -> mvp_fixedb Σ kn target md g (q + j) d'.(decl_type) = false ->
     noccur_between (i - S j) 1 d.(decl_type)).
Proof.
  induction T as [|d T IH] in nf, q |- *; intros h [|i] d' hi; cbn in hi; try discriminate; cbn in h;
    move/andP: h => [/andP [_ h1] h2].
  - injection hi as <-. rw Nat.add_0_r => hf. rw hf in h1. split; [|intros; lia].
    intros j hj. exact (proj1 (forallb_forall _ _) h1 j hj).
  - rw -plus_n_Sm => hf. destruct (IH _ _ h2 i d' hi hf) as [ha hb]. split.
    + intros j hj. have e : S i + j = i + S j by lia. rw e. apply ha.
      destruct (mvp_fixedb _ _ _ _ _ _ _); [|right]; apply in_map_iff; now exists j.
    + intros [|j] d'' hj hj' hf'.
      * cbn in hj'. injection hj' as <-. rw Nat.add_0_r in hf'. rw hf' in ha.
        replace (S i - 1) with (i + 0) by lia. apply ha. now left.
      * cbn in hj'. rw -plus_n_Sm in hf'. replace (S i - S (S j)) with (i - S j) by lia.
        exact (hb j d'' ltac:(lia) hj' hf').
Qed.

(** The old non-dependency check implies the new one. *)
Lemma mvp_depsb_of_nondep Σ kn target {md} g T : forall nf q, nondep_fields q T ->
  forallb (fun i => i <? q) nf -> mvp_depsb Σ kn target md g nf q T.
Proof.
  induction T as [|d T IH]; intros nf q nd hnf; [reflexivity|].
  destruct d as [na [bd|] ty sd]; cbn in nd; [discriminate|]. cbn [mvp_depsgb decl_type]. move/andP: nd => [fresh rest].
  have hsub : forall i, i < q -> noccur_between i 1 ty.
  { intros i hi. exact (noccur_between_sub _ 0 q i 1 fresh ltac:(lia) ltac:(lia)). }
  match goal with |- context [is_assumption ?d] => change (is_assumption d) with true end. rw andb_true_l. apply/andP; split.
  - have hnf' : forallb (fun i => noccur_between i 1 ty) nf.
    { apply forallb_forall. intros i hi. apply hsub. apply Nat.ltb_lt. exact (proj1 (forallb_forall _ _) hnf i hi). }
    destruct (mvp_fixedb _ _ _ _ _ _ _); [exact hnf'|]. destruct (q <? g); [exact hnf'|].
    destruct (isSome _) eqn:hs; [|by rw fresh].
    destruct ty as [| | | | | | | | | | ind u args| | | | | | | | literal_family literal_payload | ]; cbn [mvp_occ_depsgb];
      try solve [exfalso; move: hs; rw /mvp_occurrence; case: (_ && _) => //].
    cbn in fresh. move: fresh. rw -{1}(firstn_skipn (mvp_ind_npars Σ ind args) args) forallb_app => /andP [h1 h2].
    apply/andP; split; [refine (forallb_impl _ _ _ _ h1); intros a _ ->; reflexivity|].
    apply forallb_forall. intros a ha. apply forallb_forall. intros i hi.
    have hia := proj1 (forallb_forall _ _) h2 a ha.
    move: (proj1 (forallb_forall _ _) hnf i hi) => /Nat.ltb_lt hq.
    exact (noccur_between_sub _ 0 q i 1 hia ltac:(lia) ltac:(lia)).
  - apply IH; [exact rest|].
    have hm : forallb (fun i => i <? S q) (map S nf).
    { rw forallb_map. apply forallb_forall. intros i hi.
      move: (proj1 (forallb_forall _ _) hnf i hi) => /Nat.ltb_lt ?. apply Nat.ltb_lt. lia. }
    destruct (mvp_fixedb _ _ _ _ _ _ _); [exact hm|]. cbn. rw hm andb_true_r. apply Nat.ltb_lt. lia.
Qed.

Lemma mvp_field_keys_complete Σ kn target {md} g q T i d ind k :
  nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some (ind, k) ->
  In k (mvp_field_keys Σ kn target md g q T).
Proof.
  induction T as [|d' T IH] in q, i |- *; [destruct i; discriminate|].
  destruct i as [|i]; cbn [nth_error mvp_field_keys].
  - intros [= ->]. rw Nat.add_0_r => ->. now left.
  - intros hi ho. have hin := IH (S q) i hi ltac:(now rw -plus_n_Sm in ho).
    destruct (mvp_occurrence Σ kn target md g q (decl_type d')) as [[]|]; [now right|exact hin].
Qed.

Lemma mvp_dedup_complete l k : In k l -> In k (mvp_dedup l).
Proof.
  induction l as [|k' l IH]; [intros []|]. cbn. intros [->|h]; [now left|].
  destruct (eqb_spec k' k) as [->|ne]; [now left|right].
  apply filter_In. split; [exact (IH h)|]. destruct (eqb_spec k' k); [contradiction|reflexivity].
Qed.

Lemma mvp_keys_complete Σ kn target md b c i d ind k :
  In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  In k (mvp_keys Σ kn target md).
Proof.
  intros hb hc hi ho. apply mvp_dedup_complete, in_or_app; right. apply in_concat.
  eexists; split; [apply in_map_iff; exists b; split; [reflexivity|exact hb]|].
  apply in_concat. eexists; split; [apply in_map_iff; exists c; split; [reflexivity|exact hc]|].
  exact (mvp_field_keys_complete Σ kn target _ 0 _ i d ind k hi ho).
Qed.

(** Run 9, stage 2: the key of an inner occurrence of a field is an inner key. *)
Lemma mvp_field_inner_nth Σ kn target g q T i d k : nth_error T i = Some d ->
  In k (mvp_occ_inner Σ kn target g (q + i) d.(decl_type)) -> In k (mvp_field_inner Σ kn target g q T).
Proof.
  induction T as [|d' T IH] in q, i |- *; destruct i as [|i]; cbn; try discriminate.
  - intros [= ->]. rw Nat.add_0_r. intros h. apply in_or_app. now left.
  - intros hn hin. apply in_or_app; right. apply (IH (S q) i hn).
    by replace (S q + i) with (q + S i) by lia.
Qed.

Lemma mvp_inner_keys_complete Σ kn target md b c i d ind k ind0 u args a n t' ind' k' :
  In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  d.(decl_type) = tInd ind0 u args ->
  In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
  mvp_inner_view Σ kn i a = Some (n, t') ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) (n + i) t' = Some (ind', k') ->
  In k' (mvp_inner_keys Σ kn target md).
Proof.
  intros hb hc hi hocc hd ha einn ho.
  have [hio hle] : mvp_iocc Σ kn (tInd ind0 u args) = true /\ (mvp_first_occ Σ kn (List.rev c.(cstr_args)) <=? i) = true.
  { move: hocc. rw hd /mvp_occurrence. destruct (mvp_iocc Σ kn (tInd ind0 u args)); [|discriminate].
    destruct (_ <=? i); [split; reflexivity|discriminate]. }
  rw mvp_occurrence_k in ho.
  apply (mvp_inner_keys_complete0 Σ kn target md b c i d (n + i) t' (n + i) t' ind' k' hb hc hi); [|constructor|exact ho].
  exists ind0, u, args, a, n. rw hd. split; [reflexivity|split; [by rw hio hle|split; [exact ha|split; [exact einn|reflexivity]]]].
Qed.

(** Fields before the first genuine occurrence are not genuine. *)
Lemma mvp_first_occ_before Σ kn T i d : nth_error T i = Some d -> i < mvp_first_occ Σ kn T ->
  mvp_genuine Σ kn d.(decl_type) = false.
Proof.
  induction T as [|d' T IH] in i |- *; [destruct i; discriminate|]. cbn.
  destruct (mvp_genuine Σ kn (decl_type d')) eqn:e; [lia|].
  destruct i as [|i]; cbn; [now intros [= <-]|]. intros hi hl. apply (IH i hi). lia.
Qed.



Lemma mvp_occurrence_none Σ kn target {md} g q t : mvp_occurrence Σ kn target md g q t = None ->
  mvp_iocc Σ kn t = false \/ q < g.
Proof.
  rw /mvp_occurrence. destruct (mvp_iocc Σ kn t) eqn:e; [|now left].
  destruct (Nat.leb_spec g q); cbn; [|now right]. destruct t; cbn in e |- *; discriminate.
Qed.

Lemma mvp_fields_valid source target mt o field Γ q T r :
  (forall i d Γ', nth_error T i = Some d -> #|Γ'| = #|Γ| + i ->
     nested_field_valid source target mt o Γ' (field (q + i) d.(decl_type))) ->
  (forall Γ', #|Γ'| = #|Γ| + #|T| -> All (nested_retained source target Γ') (r (q + #|T|))) ->
  nested_constructor_valid source target mt o Γ (mvp_fields field q T r).
Proof.
  induction T as [|d T IH] in q, Γ |- *; intros hf hr; cbn [mvp_fields].
  - constructor. have := hr Γ ltac:(cbn; lia). now rw Nat.add_0_r.
  - constructor.
    + have := hf 0 d Γ eq_refl ltac:(lia). now rw Nat.add_0_r.
    + apply IH.
      * intros i d' Γ' hi hl. have := hf (S i) d' Γ' hi ltac:(cbn in hl |- *; lia). now rw -plus_n_Sm.
      * intros Γ' hl. have := hr Γ' ltac:(cbn in hl |- *; lia). now rw -plus_n_Sm.
Qed.

Section Valid.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ne : kn <> target).
Let rn := nested_map_names (mvp_rename kn target).
Let mt := mvp_compile Σ kn target md.
Let o := #|mvp_originals Σ kn target md|.
Let u := mvp_instance md.
Let np := mvp_npars md.

Lemma mvp_params_length : #|mvp_params md| = np.
Proof. by rw /mvp_params List.length_rev length_map. Qed.

Lemma mvp_originals_length : o = #|md.(ind_bodies)|.
Proof. by rw /o /mvp_originals length_map. Qed.

Lemma mvp_compile_original_body i b : nth_error md.(ind_bodies) i = Some b ->
  nth_error mt.(ind_bodies) i = Some (nested_declaration_body target u o (mvp_params md) i (mvp_original_body Σ kn target md b)).
Proof.
  intros hb. cbn [mt mvp_compile nested_declaration_block ind_bodies]. rw nth_error_mapi nth_error_app_lt.
  { rw /mvp_originals length_map. now apply nth_error_Some_length in hb. }
  rw /mvp_originals nth_error_map hb. reflexivity.
Qed.

Lemma mvp_retained t Γ : closedn #|Γ| t -> no_ind_occ kn t -> no_ind_occ target t ->
  nested_retained kn target Γ (rn t).
Proof.
  intros hc hk ht. rw /nested_retained /no_block_occ nested_map_names_closed hc.
  rw no_ind_occ_mvp_rename_source // no_ind_occ_mvp_rename_target //.
Qed.

Lemma mvp_params_retained Γ n : np + n <= #|Γ| -> All (nested_retained kn target Γ) (mvp_params_at np n).
Proof.
  intros le. rw /mvp_params_at. apply All_map, All_of_In. intros p hp%in_seq.
  rw /nested_retained /no_block_occ /=. rw !andb_true_r. apply Nat.ltb_lt. lia.
Qed.

Lemma mvp_view_rec_valid t Γ : closedn #|Γ| t -> no_ind_occ target t -> mvp_rec_shapeb kn u (mvp_arities np md.(ind_bodies)) t ->
  nested_field_valid kn target mt o Γ (mvp_view_of_term target u (rn t)) *
  (forall t', mvp_view_of_term target u (rn t) <> nfv_constant t').
Proof.
  induction t in Γ |- *; cbn [mvp_rec_shapeb]; try discriminate.
  - cbn [closedn no_ind_occ]. move=> /andP [hcA hcB] /andP [htA htB] /andP [hkA hB].
    have hrA := mvp_retained t1 Γ hcA hkA htA.
    destruct (IHt2 (vass na sA (rn t1) :: Γ) hcB htB hB) as [hv hnc].
    cbn [rn nested_map_names mvp_view_of_term]. fold rn.
    rw no_ind_occ_mvp_rename_target //. revert hv hnc.
    case: (mvp_view_of_term target u (rn t2)) => [t'|i args|ind v ps cs ix c|na' sA' sB' A' body] hv hnc.
    1: exfalso; exact (hnc t' eq_refl).
    all: split; [constructor; [exact hrA|exact hv]|discriminate].
  - move=> hc ht /andP [/andP [/andP [hk hu] hl] hargs].
    apply eqb_eq in hk. apply eqb_eq in hu. apply eqb_eq in hl.
    cbn [rn nested_map_names mvp_view_of_term nested_map_inductive inductive_mind inductive_ind]. fold rn.
    rw /mvp_rename hk hu !eqb_refl /=.
    rw /mvp_arities nth_error_map in hl.
    destruct (nth_error md.(ind_bodies) (inductive_ind ind)) as [b|] eqn:hb; cbn in hl; [|discriminate].
    have hi : inductive_ind ind < #|md.(ind_bodies)| by (apply nth_error_Some; rw hb; discriminate).
    injection hl as hl.
    split; [|discriminate].
    econstructor.
    + rw mvp_originals_length. exact hi.
    + exact (mvp_compile_original_body _ _ hb).
    + rw nested_declaration_body_realargs mvp_params_length /= /mvp_original_indices
        List.length_rev !length_map. lia.
    + cbn in hc, ht. move/andP: ht => [_ ht]. apply All_map, All_of_In. intros a ha.
      apply mvp_retained.
      * now move/forallb_forall: hc => /(_ a ha).
      * now move/forallb_forall: hargs => /(_ a ha).
      * now move/forallb_forall: ht => /(_ a ha).
Qed.

Lemma mvp_original_field_valid g n t Γ : #|Γ| = np + n -> closedn #|Γ| t -> mvp_field_okb Σ kn target md t ->
  (n < g -> mvp_genuine Σ kn t = false) ->
  (forall ind k, mvp_occurrence Σ kn target md g n t = Some (ind, k) -> In k (mvp_keys Σ kn target md)) ->
  (forall ind k, mvp_occurrence Σ kn target md g n t = Some (ind, k) ->
     #|mvp_key_caps Σ kn target md k| = #|mvp_occ_captures Σ n t|) ->
  nested_field_valid kn target mt o Γ (mvp_original_field Σ kn target md g n t).
Proof.
  move=> hl hc /andP [ht hshape] hgen hkeys hcaps. rw /mvp_original_field.
  destruct (mvp_occurrence Σ kn target md g n t) as [[ind k]|] eqn:ho.
  - have hin := hkeys ind k eq_refl. have hcap := hcaps ind k eq_refl. move: ho. rw /mvp_occurrence.
    destruct (mvp_iocc Σ kn t) eqn:hn; [|discriminate]. destruct (g <=? n); [|discriminate].
    destruct t; try discriminate.
    cbn [andb]. intros e. injection e as e1 e2. subst ind0.
    have hlu := mvp_iocc_lookup _ _ _ _ _ hn.
    destruct (lookup_global Σ (inductive_mind ind)) as [[|cmd]|] eqn:hlk; try (cbn in hlu; contradiction).
    destruct (nth_error (ind_bodies cmd) (inductive_ind ind)) as [bc|] eqn:hb; [|contradiction].
    have [hic [hnp [hlen [_ [hidx hne]]]]] := mvp_iocc_split_at _ _ _ _ _ _ _ hn hlk hb.
    have hc' : mvp_container Σ k = Some cmd
      by rw -e2; apply mvp_container_lookup; [exact hlk|exact (mvp_icontainer_noletb _ hic)].
    have hcl : forall i, In i (mvp_occ_captures Σ n (tInd ind ui args)) -> i < n
      := mvp_occ_captures_in Σ n ind ui args _ eq_refl.
    econstructor.
    + exact hne.
    + rw mvp_originals_length. exact (mvp_compile_body Σ kn target md _ cmd _ bc hin hc' hb).
    + rw nested_declaration_body_realargs mvp_params_length.
      cbn [mvp_copy_body nbv_captures nbv_indices].
      rw !length_app ?length_map ?List.length_rev hcap /mvp_occ_indices /mvp_copy_indices
        ?length_map ?length_skipn ?mapi_length ?List.length_rev hnp ?mvp_params_at_length ?length_seq.
      lia.
    + apply All_app_inv; [apply mvp_params_retained; lia|]. apply All_app_inv.
      { apply All_map, All_of_In. intros i hi. apply (in_rev _ _) in hi. have := hcl i hi.
        rw /nested_retained /no_block_occ /= !andb_true_r. intros hi'. apply Nat.ltb_lt. lia. }
      rw /mvp_occ_indices. apply All_map, All_of_In. intros a ha.
      have ha' : In a args by rw -(firstn_skipn (mvp_ind_npars Σ ind args) args); apply in_or_app; right.
      apply mvp_retained.
      * cbn in hc. move/forallb_forall: hc. apply. exact ha'.
      * move/forallb_forall: hidx. apply. by rw -hnp.
      * cbn in ht. move/andP: ht => [_ ht]. move/forallb_forall: ht. apply. exact ha'.
  - destruct (no_ind_occ kn t) eqn:hk.
    + rw mvp_view_of_term_constant; [exact (no_ind_occ_mvp_rename_target kn target t hk ht)|].
      constructor. exact (mvp_retained t Γ hc hk ht).
    + destruct (mvp_iocc Σ kn t) eqn:hn.
      { exfalso. destruct (Nat.leb_spec g n) as [le|lt].
        - move: ho. rw /mvp_occurrence hn. move/Nat.leb_le: le => -> /=.
          destruct t; discriminate.
        - have := hgen lt. by rw /mvp_genuine hn hk. }
      cbn in hshape. rename hshape into hr.
      exact (fst (mvp_view_rec_valid t Γ hc ht hr)).
Qed.

Lemma mvp_params_context_length : #|nested_binders_context (mvp_params md)| = np.
Proof. by rw /nested_binders_context List.length_rev length_map mvp_params_length. Qed.

Lemma mvp_original_constructor_valid b c : mvp_source_okb md -> mvp_fields_okb Σ kn target md ->
  mvp_indexed_capb Σ kn target md -> mvp_caps_okb Σ kn target md ->
  In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) (mvp_original_constructor Σ kn target md c).2.
Proof.
  intros hs hf hidx hcaps hb hc.
  move: hs => /forallb_forall /(_ b hb) /andP [_ /forallb_forall /(_ c hc) /andP [_ hcl]].
  have [_ [hri _]] := mvp_indexed_capb_spec Σ kn target md hidx b hb.
  move: hf => /forallb_forall /(_ b hb) /forallb_forall /(_ c hc) hf.
  apply mvp_fields_valid.
  - intros i d Γ' hd hl. rw mvp_params_context_length in hl. cbn [Nat.add].
    destruct (mvp_orig_sorts_nth _ _ _ _ _ _ _ _ _ hd) as [d0 [hd0 ->]]. clear hd. rename hd0 into hd.
    cbn [mvp_set_sort decl_type]. set (d := d0) in *.
    apply mvp_original_field_valid.
    + exact hl.
    + rw hl. have := mvp_fields_closedb_nth _ _ _ hcl i d hd. by rw /np /mvp_npars Nat.add_comm.
    + move/forallb_forall: hf; apply. apply (in_rev (cstr_args c)). exact (nth_error_In _ _ hd).
    + exact (mvp_first_occ_before Σ kn _ i d hd).
    + intros ind k ho. exact (mvp_keys_complete Σ kn target md b c i d ind k hb hc hd ho).
    + intros ind k ho. rw -(mvp_binders_sim_length _ _ (mvp_caps_okb_spec Σ kn target md b c i d ind k hcaps hb hc hd ho)).
      apply mvp_cap_binders_length.
  - intros Γ' hl. rw mvp_params_context_length in hl.
    apply All_app_inv; [apply mvp_params_retained; cbn; lia|].
    apply All_map, All_of_In. intros t ht. have [h1 [h2 h3]] := hri c t hc ht.
    apply mvp_retained; [|exact h2|exact h3]. rw hl. eapply closed_upwards; [exact h1|].
    rw mvp_orig_sorts_length List.length_rev /np /mvp_npars. lia.
Qed.
End Valid.

(** ** (b2) A decision procedure for the validity of views

    Used for the copies: their validity depends on how the occurrence
    arguments are placed in the container's fields (target-mentioning
    arguments only at spine positions), which is checked on the compiled
    block rather than derived. *)

Section ValidB.
Context (source target : kername) (md : mutual_inductive_body) (originals : nat).

Definition nested_retainedb (n : nat) t := closedn n t && no_ind_occ source t && no_ind_occ target t.

Lemma nested_retainedb_spec Γ t : nested_retainedb #|Γ| t -> nested_retained source target Γ t.
Proof. by rw /nested_retainedb /nested_retained /no_block_occ. Qed.

Lemma nested_retainedb_All Γ l : forallb (nested_retainedb #|Γ|) l -> All (nested_retained source target Γ) l.
Proof. intros h. apply All_of_In. intros x hx. apply nested_retainedb_spec. now move/forallb_forall: h => /(_ x hx). Qed.

Definition realargs_okb (j : nat) (l : list term) : bool :=
  match nth_error md.(ind_bodies) j with Some body => #|l| =? ind_realargs body | None => false end.

Fixpoint nested_field_validb (n : nat) (v : nested_field_view) : bool :=
  match v with
  | nfv_constant t => nested_retainedb n t
  | nfv_recursive i args => (i <? originals) && realargs_okb i args && forallb (nested_retainedb n) args
  | nfv_container ind _ _ captures indices copy =>
      negb (ind.(inductive_mind) == source) && realargs_okb (originals + copy) (captures ++ indices) &&
      forallb (nested_retainedb n) (captures ++ indices)
  | nfv_product _ _ _ A body => nested_retainedb n A && nested_field_validb (S n) body
  end.

Lemma realargs_okb_spec j l : realargs_okb j l -> ∑ body, (nth_error md.(ind_bodies) j = Some body) × (#|l| = ind_realargs body).
Proof. rw /realargs_okb. destruct nth_error as [body|]; [|discriminate]. move/Nat.eqb_eq => h. now exists body. Qed.

Lemma nested_field_validb_spec v : forall Γ, nested_field_validb #|Γ| v -> nested_field_valid source target md originals Γ v.
Proof.
  induction v as [t|i args|ind w ps cs ix c|na sA sB A body IH]; intros Γ; cbn [nested_field_validb].
  - intros h. constructor. exact (nested_retainedb_spec Γ t h).
  - move/andP=> [/andP [/Nat.ltb_lt hi /realargs_okb_spec [b [hb hl]]] ha].
    econstructor; [exact hi|exact hb|exact hl|exact (nested_retainedb_All Γ _ ha)].
  - move/andP=> [/andP [hk /realargs_okb_spec [b [hb hl]]] ha]. econstructor.
    + intros e. rw e eqb_refl in hk. discriminate.
    + exact hb.
    + exact hl.
    + exact (nested_retainedb_All Γ _ ha).
  - move/andP=> [hA hb]. constructor; [exact (nested_retainedb_spec Γ A hA)|]. now apply IH.
Qed.
End ValidB.

Fixpoint nested_constructor_validb source target md originals (n : nat) (v : nested_constructor_view) : bool :=
  match v with
  | ncv_result args => forallb (nested_retainedb source target n) args
  | ncv_argument _ _ _ field rest => nested_field_validb source target md originals n field &&
      nested_constructor_validb source target md originals (S n) rest
  end.

Lemma nested_constructor_validb_spec source target md originals v : forall Γ,
  nested_constructor_validb source target md originals #|Γ| v -> nested_constructor_valid source target md originals Γ v.
Proof.
  induction v as [args|na sA sB field rest IH]; intros Γ; cbn [nested_constructor_validb].
  - intros h. constructor. exact (nested_retainedb_All source target Γ _ h).
  - move/andP=> [hf hr]. constructor; [exact (nested_field_validb_spec source target md originals field Γ hf)|].
    now apply IH.
Qed.

(** The checked validity of the copies of [mvp_compile]. *)
(** G7c-3 invariance of the compiled copy fields: a field reduced by the
    spine [mvp_beta] and not by the single-redex [mvp_beta1] had an invalid view
    (the block was refused by [mvp_copies_validb] in both modes); on a valid
    old view the compiler reduces as before. *)
Lemma mvp_beta_new_invalid source target md originals u n t t' :
  mvp_beta1 target t = None -> mvp_beta target t = Some t' ->
  nested_field_validb source target md originals n (mvp_view_of_term target u (mvp_beta_or1 target t)) = false.
Proof.
  intros h1 h. rw /mvp_beta_or1 h1 (mvp_beta_view _ u _ _ h). cbn [nested_field_validb].
  by rw /nested_retainedb (mvp_beta_occ _ _ _ h) andb_false_r.
Qed.

Lemma mvp_beta_or_valid1 source target md originals u n t :
  nested_field_validb source target md originals n (mvp_view_of_term target u (mvp_beta_or1 target t)) = true ->
  mvp_beta target t = mvp_beta1 target t /\ mvp_beta_or target t = mvp_beta_or1 target t.
Proof.
  intros hv.
  have hn : mvp_beta1 target t = None -> mvp_beta target t = None.
  { intros h1. destruct (mvp_beta target t) eqn:e; [|reflexivity].
    rw (mvp_beta_new_invalid source target md originals u n t _ h1 e) in hv. discriminate. }
  split; [|exact (mvp_beta_or_of1 target t hn)].
  destruct (mvp_beta1 target t) eqn:e1; [exact (mvp_beta_of1 _ _ _ e1)|exact (hn eq_refl)].
Qed.

(** Run 19 (perf): the validity of the copy constructors against a given
    compiled block [mt] and count [no] of originals.  [mvp_copies_validb]
    passes [mvp_compile] and [#|mvp_originals|] as ARGUMENTS of this
    function, so that [vm_compute] (call-by-value) computes them once
    instead of once per constructor, as it did when they stood under the
    two [fun]s (about 60 s + 22 s per constructor on the real block). *)
Definition mvp_copies_validb_in kn target (mt : mutual_inductive_body) (no npars : nat) (cps : list nested_body_view) : bool :=
  forallb (fun bv => forallb (fun c => nested_constructor_validb kn target mt no npars c.2) bv.(nbv_constructors)) cps.

Definition mvp_copies_validb Σ kn target md : bool :=
  mvp_caps_okb Σ kn target md &&
  mvp_copies_validb_in kn target (mvp_compile Σ kn target md) #|mvp_originals Σ kn target md| (mvp_npars md)
    (mvp_copies Σ kn target md).

Theorem mvp_compile_valid Σ kn target md : kn <> target -> mvp_source_okb md -> mvp_fields_okb Σ kn target md ->
  mvp_copies_validb Σ kn target md -> mvp_indexed_capb Σ kn target md ->
  All (fun bv => All (fun c => nested_constructor_valid kn target (mvp_compile Σ kn target md)
      #|mvp_originals Σ kn target md| (nested_binders_context (mvp_params md)) c.2) bv.(nbv_constructors))
    (mvp_originals Σ kn target md ++ mvp_copies Σ kn target md).
Proof.
  intros ne hs hf hcv hidx. move/andP: hcv => [hcaps hc]. apply All_app_inv.
  - rw /mvp_originals. apply All_map, All_of_In. intros b hb.
    cbn [mvp_original_body nbv_constructors]. apply All_map, All_of_In. intros c' hc'.
    exact (mvp_original_constructor_valid Σ kn target md ne b c' hs hf hidx hcaps hb hc').
  - apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
    apply nested_constructor_validb_spec. rw mvp_params_context_length.
    move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

(** ** E2 stage 3 (K1): invariance of the compiled target

    A copy field that the stage 3 compiler reduces and the previous one did not
    (its head lambda body is the block under a lift) had an invalid view in the
    previous compiler: the block was refused by the copy validity check.  So
    on a block accepted before stage 3 the recogniser returns the same answers
    ([mvp_fields_okb_s2_spec]), the key set is the same and the compiled target
    is literally the previous one ([mvp_k1_invariance]). *)
Lemma mvp_beta_new_invalid_s2 source target md originals u n t t' :
  mvp_beta_s2 target t = None -> mvp_beta target t = Some t' ->
  nested_field_validb source target md originals n (mvp_view_of_term target u (mvp_beta_or_s2 target t)) = false.
Proof.
  intros h1 h. rw /mvp_beta_or_s2 h1 (mvp_beta_view _ u _ _ h). cbn [nested_field_validb].
  by rw /nested_retainedb (mvp_beta_occ _ _ _ h) andb_false_r.
Qed.

Lemma nested_constructor_validb_prepend source target md originals bs v : forall n,
  nested_constructor_validb source target md originals n (nested_parameters_prepend bs v) ->
  nested_constructor_validb source target md originals (#|bs| + n) v.
Proof.
  induction bs as [|b bs IH]; intros n; [exact id|]. cbn [nested_parameters_prepend nested_constructor_validb length].
  move=> /andP [_ h]. have := IH _ h. rw Nat.add_succ_r. exact id.
Qed.

Lemma mvp_copy_field_s2_nonew Σ kn target md source mdx originals C cmd k m q tc n :
  nested_field_validb source target mdx originals n (mvp_copy_field_m_s2 Σ kn target md C cmd k m q tc) ->
  isSome (mvp_beta_s2 target (subst (List.rev k.2) q (subst_instance k.1.2 tc))) ||
  negb (isSome (mvp_beta target (subst (List.rev k.2) q (subst_instance k.1.2 tc)))).
Proof.
  rw /mvp_copy_field_m_s2. cbv zeta.
  destruct (mvp_classify _ _ _ _ _ tc) as [b idx|na s1 s2 X b idx|] eqn:ec.
  - intros _. destruct (mvp_classify_rec _ _ _ _ _ _ _ _ ec) as [-> _]. cbn. by rw ?orb_true_r.
  - intros _. destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ ec) as [-> _]. cbn. by rw ?orb_true_r.
  - intros hv. destruct (mvp_beta_s2 target _) eqn:e1; [reflexivity|]. destruct (mvp_beta target _) eqn:e; [|reflexivity].
    rw (mvp_beta_new_invalid_s2 _ _ _ _ _ _ _ _ e1 e) in hv. discriminate.
Qed.

Lemma mvp_copy_fields_s2_nonew Σ kn target md source mdx originals C cmd k res T : forall q n,
  nested_constructor_validb source target mdx originals n
    (mvp_fields (mvp_copy_field_s2 Σ kn target md C cmd k) q (mvp_copy_sorts_s2 Σ kn target md C cmd k q T) res) ->
  mvp_fields_nonewb target k q T.
Proof.
  induction T as [|d T IH]; intros q n; [done|].
  cbn [mvp_copy_sorts_s2 mvp_fields nested_constructor_validb mvp_fields_nonewb mvp_set_sort decl_type decl_name decl_sort].
  move=> /andP [hf hr]. rw (IH _ _ hr) andb_true_r.
  exact (mvp_copy_field_s2_nonew _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf).
Qed.

(** The copy validity check of the previous compiler. *)
Definition mvp_copies_validb_s2 Σ kn target md : bool :=
  forallb (fun bv => forallb (fun c => nested_constructor_validb kn target (mvp_compile_s2 Σ kn target md)
      #|mvp_originals_s2 Σ kn target md| (mvp_npars md) c.2) bv.(nbv_constructors))
    (mvp_copies_s2 Σ kn target md).

Lemma mvp_copies_validb_s2_nonew Σ kn target md : mvp_copies_validb_s2 Σ kn target md = true ->
  forall k cmd, In k (mvp_keys_s2 Σ kn target md) -> mvp_container Σ k = Some cmd -> mvp_key_nonewb target k cmd.
Proof.
  intros hv k cmd hk hc. rw /mvp_key_nonewb. apply forallb_forall. intros b hb. apply forallb_forall. intros c hc'.
  have hbv : In (mvp_copy_body_s2 Σ kn target md k.1.1 cmd k b) (mvp_copies_s2 Σ kn target md).
  { rw /mvp_copies_s2. apply (proj2 (in_concat _ _)). exists (mvp_copies_of_s2 Σ kn target md k).
    split; [now apply in_map|]. rw /mvp_copies_of_s2 hc. now apply in_map. }
  have h1 := proj1 (forallb_forall _ _) hv _ hbv. cbn [mvp_copy_body_s2 nbv_constructors] in h1.
  have h2 := proj1 (forallb_forall _ _) h1 _ (in_map (mvp_copy_constructor_s2 Σ kn target md k.1.1 cmd k) _ _ hc').
  rw /mvp_copy_constructor_s2 in h2. cbv zeta in h2. cbn [snd] in h2.
  have h3 := nested_constructor_validb_prepend _ _ _ _ _ _ _ h2.
  have h4 := mvp_copy_fields_s2_nonew _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3.
  have e : map decl_type (List.rev c.(cstr_args)) = map decl_type (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))
    by rw !map_rev mvp_inst_sorts_types.
  by rw (mvp_fields_nonewb_types target k 0 _ _ e).
Qed.

Lemma mvp_key_nonewb_noup target k cmd : mvp_key_nonewb target k cmd -> mvp_key_noupb target k cmd.
Proof.
  rw /mvp_key_nonewb /mvp_key_noupb. move=> h. apply forallb_forall. intros b hb. apply forallb_forall. intros c hc.
  apply mvp_fields_nonewb_noup. exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h b hb) c hc).
Qed.

(** Stage 3 invariance, as one theorem: on a block whose fields pass the
    previous field check and whose previous copies are valid, the stage 3
    field check holds, the key set and the compiled target are the previous
    ones, and no copy field crosses a lift. *)
Theorem mvp_k1_invariance Σ kn target md : mvp_ssw = false -> mvp_ftl = [] ->
  mvp_fields_okb_s2 Σ kn target md = true -> mvp_copies_validb_s2 Σ kn target md = true ->
  mvp_fields_okb Σ kn target md = true /\
  mvp_keys Σ kn target md = mvp_keys_s2 Σ kn target md /\
  mvp_compile Σ kn target md = mvp_compile_s2 Σ kn target md /\
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd -> mvp_key_noupb target k cmd).
Proof.
  intros hsw hft hf hv. destruct (mvp_fields_okb_s2_spec _ _ _ _ hf) as [h1 hi]. split; [exact h1|].
  have hn := mvp_copies_validb_s2_nonew _ _ _ _ hv. split; [exact (mvp_keys_eq_s2 _ _ _ _ hi)|]. split.
  - exact (mvp_compile_eq_s2 _ _ _ _ hi hsw hft hn).
  - intros k cmd hk hc. apply mvp_key_nonewb_noup. apply (hn k cmd); [|exact hc].
    by rw -(mvp_keys_eq_s2 _ _ _ _ hi).
Qed.

(** ** Occurrence-field sorts (checked premise for [ncc_typed])

    An occurrence field [tInd C u args] of a source constructor is compiled
    to the copy [tInd (target, o + base + i) u params]; the copy body keeps
    the sort of the container body, read at the key instance (G2).  The
    field is typed at its source sort [decl_sort], so [ncc_typed] needs the
    copy sort to be that sort.  This is decided syntactically: the
    instantiated body sort must be literally the field sort. *)
Fixpoint mvp_occ_sorts_okb Σ kn target md (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence Σ kn target md g q d.(decl_type) with
    | Some (ind, k) =>
      match mvp_container Σ k with
      | Some cmd =>
        match nth_error cmd.(ind_bodies) ind.(inductive_ind) with
        | Some b => eqb (subst_instance k.1.2 b.(ind_sort)) d.(decl_sort)
        | None => false
        end
      | None => false
      end
    | None => true
    end && mvp_occ_sorts_okb Σ kn target md g (S q) T
  end.

Definition mvp_copy_sorts_okb Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => mvp_occ_sorts_okb Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) 0
    (List.rev c.(cstr_args)))
    b.(ind_ctors)) md.(ind_bodies).

(** ** Ordering and block restrictions (for [ncc_typed] and (b3))

    Typing a compiled constructor field happens in the context of the
    earlier COMPILED fields.  Where a source occurrence field (or a
    container's recursive field, for the copies) is compiled to a copy
    [tInd], the context changes; moving the typing of the later fields
    across that change would need typing strengthening, which is not
    available.  Documented decidable restriction (user decision
    2026-11-08, option 2): in every source constructor the fields from the
    first genuine occurrence ([mvp_first_occ]) on are all nested
    occurrences (copy keys); earlier fields, including block-free ones that
    [nested_occ] would accept, are fixed (G13 fix).  In every container
    constructor the recursive fields (those mentioning the container) come
    after all the other fields.  The trailing fields are then typed directly
    by [type_Ind] in any well-formed context. *)

(** A list of flags is [false]s followed by [true]s. *)
Fixpoint trailingb (l : list bool) : bool :=
  match l with
  | [] => true
  | b :: l => if b then forallb (fun x => x) l else trailingb l
  end.

Lemma forallb_id_repeat (l : list bool) : forallb (fun x => x) l = true <-> l = repeat true #|l|.
Proof.
  induction l as [|[] l IH]; cbn; [easy| |].
  - rw IH. split; [intros e; now f_equal|now intros [= e]].
  - split; [discriminate|intros [=]].
Qed.

Lemma trailingb_spec l : reflect (exists n m, l = repeat false n ++ repeat true m) (trailingb l).
Proof.
  apply iff_reflect. induction l as [|[] l IH]; cbn.
  - split; [reflexivity|]. intros _. now exists 0, 0.
  - split.
    + intros [[|n] [m e]]; cbn in e; [|discriminate].
      destruct m as [|m]; [discriminate|]. injection e as e. apply forallb_id_repeat.
      now rw e repeat_length.
    + intros h. apply forallb_id_repeat in h. exists 0, (S #|l|). cbn. now rw -h.
  - split.
    + intros [[|n] [m e]]; cbn in e.
      * destruct m; discriminate.
      * injection e as e. apply IH. now exists n, m.
    + intros h. apply IH in h. destruct h as [n [m e]]. exists (S n), m. now rw e.
Qed.

(** The occurrence flags of the fields from the first genuine occurrence on. *)
Definition mvp_occ_flags Σ kn (c : constructor_body) : list bool :=
  let T := List.rev c.(cstr_args) in
  map (fun d => mvp_iocc Σ kn d.(decl_type)) (skipn (mvp_first_occ Σ kn T) T).

Definition mvp_rec_flags (C : kername) (c : constructor_body) : list bool :=
  map (fun d => negb (no_ind_occ C d.(decl_type))) (List.rev c.(cstr_args)).

(** Source side: every field from the first genuine occurrence on is a
    nested occurrence (hence compiled to a copy).  Block-free fields before
    the first genuine occurrence are fixed fields and are unconstrained.
    This is implied by the former check (all nested occurrences trailing,
    [mvp_occ_orderb_of_trailing]). *)
Definition mvp_occ_orderb Σ kn md : bool :=
  forallb (fun b => forallb (fun c => forallb (fun x => x) (mvp_occ_flags Σ kn c)) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_occ_flags_of_trailing Σ kn T :
  trailingb (map (fun d => mvp_iocc Σ kn d.(decl_type)) T) ->
  forallb (fun d => mvp_iocc Σ kn d.(decl_type)) (skipn (mvp_first_occ Σ kn T) T).
Proof.
  induction T as [|d T IH]; cbn; [reflexivity|].
  have hall : forall n, forallb (fun d => mvp_iocc Σ kn d.(decl_type)) T ->
    forallb (fun d => mvp_iocc Σ kn d.(decl_type)) (skipn n T).
  { intros n h. apply forallb_forall. intros x hx.
    have hx' : In x T by rw -(firstn_skipn n T); apply in_or_app; right.
    now move/forallb_forall: h => /(_ x hx'). }
  rw /mvp_genuine. destruct (mvp_iocc Σ kn (decl_type d)) eqn:e; cbn.
  - rw forallb_map. intros h. destruct (negb _); cbn; [now rw e h|exact (hall _ h)].
  - exact IH.
Qed.

(** The former check (all nested occurrences trailing) implies [mvp_occ_orderb]. *)
Lemma mvp_occ_orderb_of_trailing Σ kn md :
  forallb (fun b => forallb (fun c => trailingb (map (fun d => mvp_iocc Σ kn d.(decl_type)) (List.rev c.(cstr_args))))
    b.(ind_ctors)) md.(ind_bodies) ->
  mvp_occ_orderb Σ kn md.
Proof.
  rw /mvp_occ_orderb. move/forallb_forall=> h. apply/forallb_forall. intros b hb.
  move/forallb_forall: (h b hb) => h'. apply/forallb_forall. intros c hc.
  rw /mvp_occ_flags forallb_map. exact (mvp_occ_flags_of_trailing Σ kn _ (h' c hc)).
Qed.

(** Container side: recursive fields last, for every container used. *)
Definition mvp_rec_orderb (C : kername) (cmd : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => trailingb (mvp_rec_flags C c)) b.(ind_ctors)) cmd.(ind_bodies).

(** Container side, G1: a fixed field after a recursive field is typed in
    the container's parameter context alone (lift of its lowering, accepted
    by [mvp_check] in the global environment at the empty instance).  This
    replaces "recursive fields last" ([mvp_rec_orderb], which implies it:
    [mvp_copy_orderb_of_rec_orderb]). *)
Definition mvp_copy_late_fieldb (Σ : global_declarations) (cmd : mutual_inductive_body) q (d : context_decl) : bool :=
  let T' := mvp_lower q d.(decl_type) in
  (lift0 q T' == d.(decl_type)) &&
  mvp_check (lookup_global Σ) mvp_mono_inst cmd.(ind_params) T' (tSort d.(decl_sort)).

Fixpoint mvp_copy_late_fieldsb Σ C cmd (seen : bool) q (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (negb (no_ind_occ C d.(decl_type)) || negb seen || mvp_copy_late_fieldb Σ cmd q d)
    && mvp_copy_late_fieldsb Σ C cmd (seen || negb (no_ind_occ C d.(decl_type))) (S q) T
  end.

(** The domain [X] of a recursive container field [forall x : X, C ...]
    ([mk_pi]) is likewise typed in the container's parameter context. *)
Definition mvp_copy_late_termb (Σ : global_declarations) (cmd : mutual_inductive_body) q (T : term) (s : sort) : bool :=
  let T' := mvp_lower q T in
  (lift0 q T' == T) && mvp_check (lookup_global Σ) mvp_mono_inst cmd.(ind_params) T' (tSort s).

(** Run 58 (option C): a late container field, typed in the parameters and
    the leading fields [Λ] of its constructor (fields the copy keeps as they
    are), after lowering it by [n] (the fields between the leading ones and
    the late field, which it must not mention). *)
Definition mvp_copy_late_term1b (Σ : global_declarations) (cmd : mutual_inductive_body) (Λ : context) n (T : term) (s : sort) : bool :=
  let T' := mvp_lower n T in
  (lift0 n T' == T) && mvp_check (lookup_global Σ) mvp_mono_inst (cmd.(ind_params) ,,, Λ) T' (tSort s).

Definition mvp_copy_late_field1b (Σ : global_declarations) (cmd : mutual_inductive_body) (Λ : context) (g q : nat) (d : context_decl) : bool :=
  mvp_copy_late_term1b Σ cmd Λ (q - g) d.(decl_type) d.(decl_sort).

Fixpoint mvp_copy_pi_domsb Σ C cmd q (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
    | mk_pi _ s1 s2 X b _ => mvp_copy_late_termb Σ cmd q X s1 &&
      match nth_error cmd.(ind_bodies) b with
      | Some cb => (cb.(ind_sort) == s2) && (Sort.sort_of_product s1 s2 == d.(decl_sort))
      | None => false
      end
    | _ => true
    end && mvp_copy_pi_domsb Σ C cmd (S q) T
  end.

Lemma mvp_copy_pi_domsb_spec Σ C cmd T : forall q, mvp_copy_pi_domsb Σ C cmd q T ->
  forall Ξ1 d Ξ2 na s1 s2 X b idx, T = Ξ1 ++ d :: Ξ2 ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) (q + #|Ξ1|) d.(decl_type) = mk_pi na s1 s2 X b idx ->
  mvp_copy_late_termb Σ cmd (q + #|Ξ1|) X s1 /\
  exists cb, nth_error cmd.(ind_bodies) b = Some cb /\ cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).
Proof.
  induction T as [|d0 T IH]; intros q h Ξ1 d Ξ2 na s1 s2 X b idx e hc; [destruct Ξ1; discriminate|].
  cbn [mvp_copy_pi_domsb] in h. move/andP: h => [h0 h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r in hc |- *. move: h0. rw hc => /andP [hl h].
    split; [exact hl|]. destruct nth_error as [cb|]; [|discriminate].
    move/andP: h => [e1 e2]. apply eqb_eq in e1, e2. now exists cb.
  - injection e as -> e. cbn [length] in hc |- *. rw -Nat.add_succ_comm in hc |- *.
    exact (IH _ h1 Ξ1 d Ξ2 na s1 s2 X b idx e hc).
Qed.

Lemma mvp_copy_pi_domsb_of_no_pi Σ C cmd T : forall q,
  (forall i d na s1 s2 X b idx, nth_error T i = Some d ->
    mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) (q + i) d.(decl_type) <> mk_pi na s1 s2 X b idx) ->
  mvp_copy_pi_domsb Σ C cmd q T.
Proof.
  induction T as [|d0 T IH]; intros q h; [reflexivity|].
  cbn [mvp_copy_pi_domsb]. apply/andP; split.
  - destruct mvp_classify as [|na s1 s2 X b idx|] eqn:e; try reflexivity. exfalso. apply (h 0 d0 na s1 s2 X b idx eq_refl). by rw Nat.add_0_r.
  - apply IH. intros i d na s1 s2 X b idx hi. rw Nat.add_succ_comm. exact (h (S i) d na s1 s2 X b idx hi).
Qed.

Definition mvp_copy_orderb Σ C (cmd : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => mvp_copy_late_fieldsb Σ C cmd false 0 (List.rev c.(cstr_args)) &&
    mvp_copy_pi_domsb Σ C cmd 0 (List.rev c.(cstr_args)))
    b.(ind_ctors)) cmd.(ind_bodies).

Definition mvp_containers_orderb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with Some cmd => mvp_copy_orderb Σ k.1.1 cmd | None => true end)
    (mvp_keys Σ kn target md).

(** The former container check. *)
Definition mvp_containers_rec_orderb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with Some cmd => mvp_rec_orderb k.1.1 cmd | None => true end)
    (mvp_keys Σ kn target md).

Lemma mvp_copy_late_fieldsb_spec Σ C cmd T : forall seen q, mvp_copy_late_fieldsb Σ C cmd seen q T ->
  forall Ξ1 d Ξ2, T = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
  seen || negb (forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1) ->
  mvp_copy_late_fieldb Σ cmd (q + #|Ξ1|) d.
Proof.
  induction T as [|d0 T IH]; intros seen q h Ξ1 d Ξ2 e hno hs; [destruct Ξ1; discriminate|].
  cbn [mvp_copy_late_fieldsb] in h. move/andP: h => [h0 h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. cbn in hs. rw orb_false_r in hs.
    move: h0. by rw hno hs.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm. apply (IH _ _ h1 Ξ1 d Ξ2 e hno).
    move: hs. cbn [forallb]. destruct seen, (no_ind_occ C e0.(decl_type)); cbn; auto.
Qed.

Lemma mvp_copy_orderb_spec Σ C cmd : mvp_copy_orderb Σ C cmd ->
  forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) ->
  forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
  forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1 = false ->
  mvp_copy_late_fieldb Σ cmd #|Ξ1| d.
Proof.
  move=> h b c hb hc Ξ1 d Ξ2 e hno hf.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) /andP [h _].
  exact (mvp_copy_late_fieldsb_spec _ _ _ _ false 0 h Ξ1 d Ξ2 e hno ltac:(by rw hf)).
Qed.

Lemma mvp_copy_orderb_pi Σ C cmd : mvp_copy_orderb Σ C cmd ->
  forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) ->
  forall Ξ1 d Ξ2 na s1 s2 X b' idx, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b' idx ->
  mvp_copy_late_termb Σ cmd #|Ξ1| X s1 /\
  exists cb, nth_error cmd.(ind_bodies) b' = Some cb /\ cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).
Proof.
  move=> h b c hb hc Ξ1 d Ξ2 na s1 s2 X b' idx e hcl.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) /andP [_ h].
  exact (mvp_copy_pi_domsb_spec _ _ _ _ 0 h Ξ1 d Ξ2 na s1 s2 X b' idx e hcl).
Qed.

Lemma mvp_rec_orderb_spec C cmd :
  mvp_rec_orderb C cmd = true <->
  forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) ->
    exists n m, mvp_rec_flags C c = repeat false n ++ repeat true m.
Proof.
  rw /mvp_rec_orderb. split.
  - intros h b c hb hc. apply/trailingb_spec.
    move/forallb_forall: h => h. move/forallb_forall: (h b hb) => h2. exact (h2 c hc).
  - intros h. apply/forallb_forall. intros b hb. apply/forallb_forall. intros c hc. apply/trailingb_spec. exact (h b c hb hc).
Qed.

Lemma mvp_copy_late_fieldsb_of_trailing Σ C cmd n m : forall (T : context) (seen : bool) q,
  map (fun d => negb (no_ind_occ C d.(decl_type))) T = repeat false n ++ repeat true m ->
  (seen -> n = 0) -> mvp_copy_late_fieldsb Σ C cmd seen q T.
Proof.
  induction n as [|n IHn].
  - induction m as [|m IHm]; intros [|d T] seen q hT hs; try discriminate; [reflexivity|].
    cbn in hT. injection hT as h1 h2. cbn [mvp_copy_late_fieldsb]. rw h1 orb_true_r /=.
    apply (IHm T true (S q) h2). done.
  - intros [|d T] seen q hT hs; [discriminate|]. cbn in hT. injection hT as h1 h2.
    have hs' : seen = false by destruct seen; [have := hs eq_refl|].
    subst seen. cbn [mvp_copy_late_fieldsb]. rw h1 /=. apply (IHn T false (S q) h2). done.
Qed.

Lemma mvp_copy_orderb_of_rec_orderb Σ C cmd : mvp_rec_orderb C cmd ->
  (forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) ->
    forall i d na s1 s2 X b' idx, nth_error (List.rev c.(cstr_args)) i = Some d ->
    mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) i d.(decl_type) <> mk_pi na s1 s2 X b' idx) ->
  mvp_copy_orderb Σ C cmd.
Proof.
  move=> h hp. apply/forallb_forall => b hb. apply/forallb_forall => c hc.
  destruct (proj1 (mvp_rec_orderb_spec C cmd) h b c hb hc) as (n & m & e).
  apply/andP; split; [exact (mvp_copy_late_fieldsb_of_trailing Σ C cmd n m _ false 0 e ltac:(done))|].
  apply mvp_copy_pi_domsb_of_no_pi. exact (hp b c hb hc).
Qed.




Lemma mvp_occ_orderb_spec Σ kn md : mvp_occ_orderb Σ kn md = true ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d, nth_error (List.rev c.(cstr_args)) i = Some d -> mvp_first_occ Σ kn (List.rev c.(cstr_args)) <= i ->
  mvp_iocc Σ kn d.(decl_type).
Proof.
  rw /mvp_occ_orderb. move=> h b c hb hc i d hi hle.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc). rw /mvp_occ_flags forallb_map.
  move/forallb_forall; apply. apply (nth_error_In _ (i - mvp_first_occ Σ kn (List.rev c.(cstr_args)))).
  rw nth_error_skipn. now replace (_ + (i - _)) with i by lia.
Qed.

Lemma mvp_containers_orderb_spec Σ kn target md :
  mvp_containers_orderb Σ kn target md = true <->
  forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd -> mvp_copy_orderb Σ k.1.1 cmd = true.
Proof.
  rw /mvp_containers_orderb. split.
  - move=> /forallb_forall h k cmd hk e. move: (h k hk). now rw e.
  - intros h. apply/forallb_forall. intros k hk.
    destruct (mvp_container Σ k) eqn:e; [now apply h|reflexivity].
Qed.

(** Late fields (G1).  A field at or after the first genuine occurrence
    that is not an occurrence (so it is kept as is and does not become a
    copy) is typed in the parameter context alone: it is syntactically the
    lift of its lowering, and the lowering is accepted by the decidable
    inference [mvp_check] in the arities environment of the source block.
    This replaces the former requirement that such fields be absent
    ([mvp_occ_orderb], which implies it: [mvp_late_okb_of_occ_orderb]). *)
(** G7d-2: the source-side checks of late fields and of the index arguments
    of original occurrences are parameterised by [app]: [false] is the
    former check ([mvp_check]/[mvp_inst_check] with [mvp_src_oki], kept by
    the closed gate), [true] the application-aware one with constraint-free
    polymorphic instances (capture gate).  [false] implies [true]
    ([mvp_order_okb_app]). *)
Definition mvp_src_check (app : bool) Σ kn (md : mutual_inductive_body) (Γ : context) (t T : term) : bool :=
  if app then mvp_check_app (mvp_ext_lookup Σ kn md) mvp_poly_inst Γ t T
  else mvp_check (mvp_ext_lookup Σ kn md) (mvp_src_oki md) Γ t T.

Definition mvp_src_ic (app : bool) Σ kn (md : mutual_inductive_body) (Γ : context) (ts : list term) (Δ : context) : bool :=
  if app then mvp_inst_check_app (mvp_ext_lookup Σ kn md) mvp_poly_inst Γ ts Δ
  else mvp_inst_check (mvp_ext_lookup Σ kn md) (mvp_src_oki md) Γ ts Δ.

Lemma mvp_src_check_app Σ kn md Γ t T : mvp_src_check false Σ kn md Γ t T -> mvp_src_check true Σ kn md Γ t T.
Proof. exact (mvp_check_app_of_check _ _ _ (fun ud u h => mvp_poly_inst_of_mono ud u h) Γ t T). Qed.

Lemma mvp_src_ic_app Σ kn md Γ ts Δ : mvp_src_ic false Σ kn md Γ ts Δ -> mvp_src_ic true Σ kn md Γ ts Δ.
Proof. exact (mvp_inst_check_app_of _ _ _ (fun ud u h => mvp_poly_inst_of_mono ud u h) Γ ts Δ). Qed.

Definition mvp_late_field0b (app : bool) Σ kn md q (d : context_decl) : bool :=
  let T' := mvp_lower q d.(decl_type) in
  (lift0 q T' == d.(decl_type)) &&
  mvp_src_check app Σ kn md md.(ind_params) T' (tSort d.(decl_sort)).

(** G7a: a late field may also mention the leading fields (the fields
    before the first genuine occurrence [g]; [Γg] is
    [params ,,, leading fields]): it is the lift of its lowering by [q - g],
    and the lowering is accepted by [mvp_check] in [Γg]. *)
Definition mvp_late_field1b (app : bool) Σ kn md (Γg : context) g q (d : context_decl) : bool :=
  let T' := mvp_lower (q - g) d.(decl_type) in
  (lift0 (q - g) T' == d.(decl_type)) &&
  mvp_src_check app Σ kn md Γg T' (tSort d.(decl_sort)).

Definition mvp_late_fieldb (app : bool) Σ kn md (Γg : context) g q (d : context_decl) : bool :=
  mvp_late_field0b app Σ kn md q d || mvp_late_field1b app Σ kn md Γg g q d.

Fixpoint mvp_late_fieldsb (app : bool) Σ kn target md (Γg : context) g q (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    ((q <? g) || isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) || mvp_late_fieldb app Σ kn md Γg g q d)
    && mvp_late_fieldsb app Σ kn target md Γg g (S q) T
  end.

Definition mvp_late_okb (app : bool) Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_late_fieldsb app Σ kn target md (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_late_fieldsb_spec app Σ kn target md Γg g T : forall q, mvp_late_fieldsb app Σ kn target md Γg g q T ->
  forall i d, nth_error T i = Some d -> g <= q + i ->
  mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = None -> mvp_late_fieldb app Σ kn md Γg g (q + i) d.
Proof.
  induction T as [|d0 T IH]; intros q h i d hi hle hn; [destruct i; discriminate|].
  cbn [mvp_late_fieldsb] in h. move/andP: h => [h0 h1]. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r in hle hn |- *. move: h0. rw hn /=.
    case: (Nat.ltb_spec q g) => hq /=; [lia|]. exact.
  - rw -Nat.add_succ_comm. apply (IH (S q) h1 i d hi); rw Nat.add_succ_comm; assumption.
Qed.

Lemma mvp_late_fieldsb_of_occ app Σ kn target md Γg g T : forall q,
  (forall i d, nth_error T i = Some d -> g <= q + i -> mvp_iocc Σ kn d.(decl_type)) ->
  mvp_late_fieldsb app Σ kn target md Γg g q T.
Proof.
  induction T as [|d0 T IH]; intros q h; [reflexivity|].
  cbn [mvp_late_fieldsb]. apply/andP; split.
  - case: (Nat.ltb_spec q g) => hq //=.
    destruct (mvp_occurrence Σ kn target md g q d0.(decl_type)) eqn:e; [reflexivity|].
    destruct (mvp_occurrence_none _ _ _ _ _ _ e) as [hno|hlt]; [|lia].
    have := h 0 d0 eq_refl ltac:(lia). by rw hno.
  - apply IH. intros i d hi hle. apply (h (S i) d hi). lia.
Qed.

Lemma mvp_late_okb_spec app Σ kn target md : mvp_late_okb app Σ kn target md ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d, nth_error (List.rev c.(cstr_args)) i = Some d -> mvp_first_occ Σ kn (List.rev c.(cstr_args)) <= i ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = None ->
  mvp_late_fieldb app Σ kn md
    (md.(ind_params) ,,, List.rev (firstn (mvp_first_occ Σ kn (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.
Proof.
  move=> h b c hb hc i d hi hle hn.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) h.
  exact (mvp_late_fieldsb_spec _ _ _ _ _ _ _ _ 0 h i d hi hle hn).
Qed.

(** The pre-G7a late check (late fields typed in the parameters alone)
    implies the new one. *)
Fixpoint mvp_late_fields0b Σ kn target md g q (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    ((q <? g) || isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) || mvp_late_field0b false Σ kn md q d)
    && mvp_late_fields0b Σ kn target md g (S q) T
  end.

Definition mvp_late_old_okb Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in
    mvp_late_fields0b Σ kn target md (mvp_first_occ Σ kn T) 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_late_fieldsb_of_old Σ kn target md Γg g T : forall q,
  mvp_late_fields0b Σ kn target md g q T -> mvp_late_fieldsb false Σ kn target md Γg g q T.
Proof.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_late_fields0b mvp_late_fieldsb].
  move=> /andP [h0 h1]. rw (IH _ h1) andb_true_r /mvp_late_fieldb.
  move/orP: h0 => [->|->] //=. by rw orb_true_r.
Qed.

Lemma mvp_late_okb_of_old Σ kn target md : mvp_late_old_okb Σ kn target md -> mvp_late_okb false Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /forallb_forall hc.
  apply/forallb_forall => c hc'. exact (mvp_late_fieldsb_of_old _ _ _ _ _ _ _ 0 (hc c hc')).
Qed.

(** ** G5: index arguments of the original fields

    Restriction (decidable, [mvp_orig_lead_okb], mirroring [mvp_lead_instb]
    for copies): the index arguments of a container occurrence at position
    [q >= g] mention only the parameters and the [g] fields before the first
    genuine occurrence; after lowering away the [q - g] later fields they
    are accepted by [mvp_inst_check] (in the source arities environment) in
    [params ,,, first g fields] against the container's index telescope
    under the occurrence's universe instance.  An index-free container
    passes trivially ([mvp_orig_instb_free]). *)
Definition mvp_orig_instb (app : bool) Σ kn md (Γ : context) (q : nat) (t : term) : bool :=
  match t with
  | tInd ind u args =>
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cmd) =>
      match nth_error cmd.(ind_bodies) ind.(inductive_ind) with
      | Some bc =>
        forallb (mvp_lower_okb q) (skipn cmd.(ind_npars) args) &&
        mvp_src_ic app Σ kn md Γ
          (map (mvp_lower q) (skipn cmd.(ind_npars) args)) (List.rev (subst_instance u bc.(ind_indices)))
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Fixpoint mvp_orig_leadsb (app : bool) Σ kn target md (Γ : context) g q (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (if isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) then mvp_orig_instb app Σ kn md Γ (q - g) d.(decl_type)
     else true) && mvp_orig_leadsb app Σ kn target md Γ g (S q) T
  end.

Definition mvp_orig_lead_okb (app : bool) Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_orig_leadsb app Σ kn target md (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_orig_leadsb_spec app Σ kn target md Γ g T : forall q, mvp_orig_leadsb app Σ kn target md Γ g q T ->
  forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  mvp_orig_instb app Σ kn md Γ (q + i - g) d.(decl_type).
Proof.
  induction T as [|d0 T IH]; intros q h i d ik hi ho; [destruct i; discriminate|].
  cbn [mvp_orig_leadsb] in h. move/andP: h => [h0 h1]. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r in ho |- *. by rw ho in h0.
  - rw -Nat.add_succ_comm. apply (IH (S q) h1 i d ik hi). by rw Nat.add_succ_comm.
Qed.

Lemma mvp_orig_lead_okb_spec app Σ kn target md : mvp_orig_lead_okb app Σ kn target md ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d ik, nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = Some ik ->
  mvp_orig_instb app Σ kn md (md.(ind_params) ,,, List.rev (firstn (mvp_first_occ Σ kn (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (i - mvp_first_occ Σ kn (List.rev c.(cstr_args))) d.(decl_type).
Proof.
  move=> h b c hb hc i d ik hi ho.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) h.
  exact (mvp_orig_leadsb_spec _ _ _ _ _ _ _ _ 0 h i d ik hi ho).
Qed.

(** Index-free containers pass trivially. *)
Lemma mvp_orig_instb_free app Σ kn md Γ q ind u args cmd bc : mvp_iocc Σ kn (tInd ind u args) ->
  lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cmd) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> bc.(ind_indices) = [] ->
  mvp_orig_instb app Σ kn md Γ q (tInd ind u args).
Proof.
  intros h hl hb he. have [_ [_ [hlen _]]] := mvp_iocc_split_at _ _ _ _ _ _ _ h hl hb.
  rw he /= Nat.add_0_r in hlen.
  rw /mvp_orig_instb hl hb he skipn_all2 /=; [lia|]. rw /mvp_src_ic. by case: app.
Qed.

Lemma mvp_orig_lead_okb_free app Σ kn target md :
  (forall t, mvp_iocc Σ kn t -> mvp_occ_indices Σ kn target t = []) -> mvp_orig_lead_okb app Σ kn target md.
Proof.
  intros hf. apply/forallb_forall => b hb. apply/forallb_forall => c hc. cbn zeta.
  generalize 0. generalize (md.(ind_params) ,,, List.rev (firstn (mvp_first_occ Σ kn (List.rev c.(cstr_args))) (List.rev c.(cstr_args)))).
  generalize (mvp_first_occ Σ kn (List.rev c.(cstr_args))).
  induction (List.rev c.(cstr_args)) as [|d T IH]; intros g Γ q; [reflexivity|].
  cbn [mvp_orig_leadsb]. rw IH andb_true_r.
  destruct (mvp_occurrence Σ kn target md g q d.(decl_type)) eqn:ho; [|reflexivity]. cbn [isSome].
  have [hn _] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
  have he := hf _ hn. destruct (decl_type d) as [| | | | | | | | | | ind u args| | | | | | | | literal_family literal_payload | ]; try discriminate.
  have hlu := mvp_iocc_lookup _ _ _ _ _ hn.
  destruct (lookup_global Σ (inductive_mind ind)) as [[|cmd]|] eqn:hlk; try (cbn in hlu; contradiction).
  destruct (nth_error (ind_bodies cmd) (inductive_ind ind)) as [bc|] eqn:hbc; [|contradiction].
  have [_ [hnp [hlen _]]] := mvp_iocc_split_at _ _ _ _ _ _ _ hn hlk hbc.
  apply (mvp_orig_instb_free _ _ _ _ _ _ _ _ _ cmd bc hn hlk hbc).
  move: he. rw /mvp_occ_indices hnp => /map_eq_nil he.
  have := f_equal (@length _) he. rw length_skipn /=. move=> e. apply length_zero_iff_nil. lia.
Qed.

Definition mvp_order_okb (app : bool) Σ kn target md : bool :=
  mvp_late_okb app Σ kn target md && mvp_containers_orderb Σ kn target md && mvp_orig_lead_okb app Σ kn target md.

Lemma mvp_late_okb_of_occ_orderb app Σ kn target md : mvp_occ_orderb Σ kn md -> mvp_late_okb app Σ kn target md.
Proof.
  move=> h. apply/forallb_forall => b hb. apply/forallb_forall => c hc.
  apply mvp_late_fieldsb_of_occ. intros i d hi hle.
  exact (mvp_occ_orderb_spec Σ kn md h b c hb hc i d hi hle).
Qed.



(** G7d-2: the mono form of the order checks implies the application-aware one. *)
Lemma mvp_late_fieldsb_app Σ kn target md Γg g T : forall q,
  mvp_late_fieldsb false Σ kn target md Γg g q T -> mvp_late_fieldsb true Σ kn target md Γg g q T.
Proof.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_late_fieldsb].
  move=> /andP [h0 h1]. rw (IH _ h1) andb_true_r.
  move/orP: h0 => [->|h0] //. apply/orP; right. move: h0. rw /mvp_late_fieldb /mvp_late_field0b /mvp_late_field1b.
  move=> /orP [/andP [-> h]|/andP [-> h]]; rw (mvp_src_check_app _ _ _ _ _ _ h) //= orb_true_r //.
Qed.

Lemma mvp_orig_leadsb_app Σ kn target md Γ g T : forall q,
  mvp_orig_leadsb false Σ kn target md Γ g q T -> mvp_orig_leadsb true Σ kn target md Γ g q T.
Proof.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_orig_leadsb].
  move=> /andP [h0 h1]. rw (IH _ h1) andb_true_r.
  destruct (isSome _); [|reflexivity]. move: h0. rw /mvp_orig_instb.
  destruct (decl_type d) as [| | | | | | | | | | ind u args| | | | | | | | | ]; try easy.
  destruct lookup_global as [[|cmd]|]; try easy. destruct nth_error; [|easy].
  move=> /andP [-> h] /=. exact (mvp_src_ic_app _ _ _ _ _ _ h).
Qed.

Lemma mvp_order_okb_app Σ kn target md : mvp_order_okb false Σ kn target md -> mvp_order_okb true Σ kn target md.
Proof.
  rw /mvp_order_okb. move=> /andP [/andP [h1 ->] h3]. rw andb_true_r. apply/andP; split.
  - move: h1. apply forallb_impl => b _. apply forallb_impl => c _. exact (mvp_late_fieldsb_app _ _ _ _ _ _ _ 0).
  - move: h3. apply forallb_impl => b _. apply forallb_impl => c _. exact (mvp_orig_leadsb_app _ _ _ _ _ _ _ 0).
Qed.

(** ** Item 6: the original index arguments against the key's index telescope

    The capture gate checks the index arguments of an original occurrence
    against [mvp_occ_index_tele]: the container's index telescope when the
    container's index context is closed and checked alone (the former
    check, then literally the same computation as [mvp_orig_instb true]),
    and otherwise the index telescope of the occurrence's key
    ([mvp_key_indices], the copy's own index context).  The closed gate
    keeps [mvp_order_okb false] untouched. *)
Definition mvp_orig_inst_ixb Σ kn md (Γ : context) (q : nat) (k : mvp_key) (t : term) : bool :=
  match t with
  | tInd ind u args =>
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cmd) =>
      match nth_error cmd.(ind_bodies) ind.(inductive_ind) with
      | Some bc =>
        forallb (mvp_lower_okb q) (skipn cmd.(ind_npars) args) &&
        mvp_src_ic true Σ kn md Γ
          (map (mvp_lower q) (skipn cmd.(ind_npars) args)) (mvp_occ_index_tele Σ k u bc)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Fixpoint mvp_orig_leads_ixb Σ kn target md (Γ : context) g q (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence Σ kn target md g q d.(decl_type) with
    | Some ik => mvp_orig_inst_ixb Σ kn md Γ (q - g) ik.2 d.(decl_type)
    | None => true
    end && mvp_orig_leads_ixb Σ kn target md Γ g (S q) T
  end.

Definition mvp_orig_lead_capb Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_orig_leads_ixb Σ kn target md (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_orig_leads_ixb_spec Σ kn target md Γ g T : forall q, mvp_orig_leads_ixb Σ kn target md Γ g q T ->
  forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  mvp_orig_inst_ixb Σ kn md Γ (q + i - g) ik.2 d.(decl_type).
Proof.
  induction T as [|d0 T IH]; intros q h i d ik hi ho; [destruct i; discriminate|].
  cbn [mvp_orig_leads_ixb] in h. move/andP: h => [h0 h1]. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r in ho |- *. by rw ho in h0.
  - rw -Nat.add_succ_comm. apply (IH (S q) h1 i d ik hi). by rw Nat.add_succ_comm.
Qed.

Lemma mvp_orig_lead_capb_spec Σ kn target md : mvp_orig_lead_capb Σ kn target md ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d ik, nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = Some ik ->
  mvp_orig_inst_ixb Σ kn md (md.(ind_params) ,,, List.rev (firstn (mvp_first_occ Σ kn (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (i - mvp_first_occ Σ kn (List.rev c.(cstr_args))) ik.2 d.(decl_type).
Proof.
  move=> h b c hb hc i d ik hi ho.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) h.
  exact (mvp_orig_leads_ixb_spec _ _ _ _ _ _ _ 0 h i d ik hi ho).
Qed.

(** E1 step 3: this is the order check as it was until E1 step 2 (the
    index arguments of an original occurrence compared syntactically).  It
    is kept literally; the present check is [mvp_order_capb] below. *)
Definition mvp_order_e1c_capb Σ kn target md : bool :=
  mvp_late_okb true Σ kn target md && mvp_containers_orderb Σ kn target md && mvp_orig_lead_capb Σ kn target md.

(** On an occurrence whose container passes the former copy index check,
    the new check is the former one. *)
Lemma mvp_orig_inst_ixb_of_old Σ kn target md Γ g q q' t ind k :
  mvp_occurrence Σ kn target md g q t = Some (ind, k) ->
  (forall cmd, mvp_container Σ k = Some cmd -> mvp_copy_indices_capb Σ cmd) ->
  mvp_orig_instb true Σ kn md Γ q' t -> mvp_orig_inst_ixb Σ kn md Γ q' k t.
Proof.
  intros ho hix. have [args [et [em _]]] := mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho. subst t.
  rw /mvp_orig_instb /mvp_orig_inst_ixb em.
  destruct (lookup_global Σ k.1.1) as [[|cmd]|] eqn:hlk; try easy.
  destruct (nth_error cmd.(ind_bodies) ind.(inductive_ind)) as [bc|] eqn:hbc; [|easy].
  have hc : mvp_container Σ k = Some cmd by exact (mvp_occurrence_container _ _ _ _ _ _ _ _ _ _ ho hlk).
  by rw /mvp_occ_index_tele (mvp_copy_indices_capb_spec _ _ (hix cmd hc) _ _ hbc).
Qed.

Lemma mvp_orig_leads_ixb_of_old Σ kn target md Γ g T : forall q,
  (forall i d ind k, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some (ind, k) ->
     forall cmd, mvp_container Σ k = Some cmd -> mvp_copy_indices_capb Σ cmd) ->
  mvp_orig_leadsb true Σ kn target md Γ g q T -> mvp_orig_leads_ixb Σ kn target md Γ g q T.
Proof.
  induction T as [|d T IH]; intros q hk; [reflexivity|]. cbn [mvp_orig_leadsb mvp_orig_leads_ixb].
  move=> /andP [h0 h1]. apply/andP; split.
  - destruct (mvp_occurrence Σ kn target md g q d.(decl_type)) as [[ind k]|] eqn:ho; [|reflexivity]. cbn [isSome] in h0.
    apply (mvp_orig_inst_ixb_of_old _ _ _ _ _ _ _ _ _ _ _ ho); [|exact h0].
    apply (hk 0 d ind k eq_refl). by rw Nat.add_0_r.
  - apply (IH (S q)); [|exact h1]. intros i d' ind k hi ho. apply (hk (S i) d' ind k hi). by rw -Nat.add_succ_comm.
Qed.

(** No block accepted by the former order check (together with the former
    copy index check of its keys) is rejected. *)
Lemma mvp_order_e1c_capb_of_old Σ kn target md :
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd -> mvp_copy_indices_capb Σ cmd) ->
  mvp_order_okb true Σ kn target md -> mvp_order_e1c_capb Σ kn target md.
Proof.
  intros hix. rw /mvp_order_okb /mvp_order_e1c_capb. move=> /andP [/andP [-> ->] h3] /=.
  apply/forallb_forall => b hb. apply/forallb_forall => c hc. cbv zeta.
  move/forallb_forall: h3 => /(_ b hb) /forallb_forall /(_ c hc) h. cbv zeta in h.
  apply (mvp_orig_leads_ixb_of_old _ _ _ _ _ _ _ 0); [|exact h].
  intros i d ind k hi ho cmd hcm. exact (hix k cmd (mvp_keys_complete Σ kn target md b c i d ind k hb hc hi ho) hcm).
Qed.

(** ** E1 step 3: the original index arguments up to conversion

    [mvp_orig_inst_cvb cv] is [mvp_orig_inst_ixb] with the instance check
    up to conversion [mvp_inst_check_cvi] (oracle [cv]) in place of
    [mvp_inst_check_app]; the telescope is the same [mvp_occ_index_tele].
    It accepts everything the former check accepts and is monotone in the
    oracle. *)
Definition mvp_orig_inst_cvb (cv : context -> Sort.t -> term -> term -> bool) Σ kn md (Γ : context) (q : nat)
  (k : mvp_key) (t : term) : bool :=
  match t with
  | tInd ind u args =>
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cmd) =>
      match nth_error cmd.(ind_bodies) ind.(inductive_ind) with
      | Some bc =>
        forallb (mvp_lower_okb q) (skipn cmd.(ind_npars) args) &&
        mvp_inst_check_cvi (mvp_ext_lookup Σ kn md) mvp_poly_inst cv Γ
          (map (mvp_lower q) (skipn cmd.(ind_npars) args)) (mvp_occ_index_tele Σ k u bc)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Fixpoint mvp_orig_leads_cvb (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md (Γ : context) g q
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence Σ kn target md g q d.(decl_type) with
    | Some ik => mvp_orig_inst_cvb cv Σ kn md Γ (q - g) ik.2 d.(decl_type)
    | None => true
    end && mvp_orig_leads_cvb cv Σ kn target md Γ g (S q) T
  end.

Definition mvp_orig_lead_cvb (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_orig_leads_cvb cv Σ kn target md (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_orig_leads_cvb_spec cv Σ kn target md Γ g T : forall q, mvp_orig_leads_cvb cv Σ kn target md Γ g q T ->
  forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  mvp_orig_inst_cvb cv Σ kn md Γ (q + i - g) ik.2 d.(decl_type).
Proof.
  induction T as [|d0 T IH]; intros q h i d ik hi ho; [destruct i; discriminate|].
  cbn [mvp_orig_leads_cvb] in h. move/andP: h => [h0 h1]. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r in ho |- *. by rw ho in h0.
  - rw -Nat.add_succ_comm. apply (IH (S q) h1 i d ik hi). by rw Nat.add_succ_comm.
Qed.

Lemma mvp_orig_lead_cvb_spec cv Σ kn target md : mvp_orig_lead_cvb cv Σ kn target md ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d ik, nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = Some ik ->
  mvp_orig_inst_cvb cv Σ kn md (md.(ind_params) ,,, List.rev (firstn (mvp_first_occ Σ kn (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (i - mvp_first_occ Σ kn (List.rev c.(cstr_args))) ik.2 d.(decl_type).
Proof.
  move=> h b c hb hc i d ik hi ho.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) h.
  exact (mvp_orig_leads_cvb_spec _ _ _ _ _ _ _ _ 0 h i d ik hi ho).
Qed.

(** Old implies new, and monotonicity in the oracle. *)
Lemma mvp_orig_inst_cvb_of_ixb cv Σ kn md Γ q k t : mvp_orig_inst_ixb Σ kn md Γ q k t -> mvp_orig_inst_cvb cv Σ kn md Γ q k t.
Proof.
  rw /mvp_orig_inst_ixb /mvp_orig_inst_cvb /mvp_src_ic.
  destruct t as [| | | | | | | | | |ind u args| | | | | | | | | ]; try easy.
  destruct lookup_global as [[|cmd]|]; try easy. destruct nth_error as [bc|]; [|easy].
  move=> /andP [-> h] /=. apply mvp_inst_check_cvi_of_cv. exact (mvp_inst_check_cv_of_app _ _ cv _ _ _ h).
Qed.

Lemma mvp_orig_inst_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn md Γ q k t :
  mvp_orig_inst_cvb cv1 Σ kn md Γ q k t -> mvp_orig_inst_cvb cv2 Σ kn md Γ q k t.
Proof.
  rw /mvp_orig_inst_cvb.
  destruct t as [| | | | | | | | | |ind u args| | | | | | | | | ]; try easy.
  destruct lookup_global as [[|cmd]|]; try easy. destruct nth_error as [bc|]; [|easy].
  move=> /andP [-> h] /=. exact (mvp_inst_check_cvi_mono _ _ cv1 cv2 hcv _ _ _ h).
Qed.

Lemma mvp_orig_leads_cvb_of_ixb cv Σ kn target md Γ g T : forall q,
  mvp_orig_leads_ixb Σ kn target md Γ g q T -> mvp_orig_leads_cvb cv Σ kn target md Γ g q T.
Proof.
  induction T as [|d T IH]; intros q; [easy|]. cbn [mvp_orig_leads_ixb mvp_orig_leads_cvb]. move=> /andP [h0 h1].
  rw (IH _ h1) andb_true_r. destruct mvp_occurrence; [exact (mvp_orig_inst_cvb_of_ixb _ _ _ _ _ _ _ _ h0)|easy].
Qed.

Lemma mvp_orig_leads_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn target md Γ g T : forall q,
  mvp_orig_leads_cvb cv1 Σ kn target md Γ g q T -> mvp_orig_leads_cvb cv2 Σ kn target md Γ g q T.
Proof.
  induction T as [|d T IH]; intros q; [easy|]. cbn [mvp_orig_leads_cvb]. move=> /andP [h0 h1].
  rw (IH _ h1) andb_true_r. destruct mvp_occurrence; [exact (mvp_orig_inst_cvb_mono cv1 cv2 hcv _ _ _ _ _ _ _ h0)|easy].
Qed.

Lemma mvp_orig_lead_cvb_of_capb cv Σ kn target md : mvp_orig_lead_capb Σ kn target md -> mvp_orig_lead_cvb cv Σ kn target md.
Proof.
  rw /mvp_orig_lead_capb /mvp_orig_lead_cvb. apply forallb_impl => b _. apply forallb_impl => c _. cbv zeta.
  apply mvp_orig_leads_cvb_of_ixb.
Qed.

Lemma mvp_orig_lead_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn target md :
  mvp_orig_lead_cvb cv1 Σ kn target md -> mvp_orig_lead_cvb cv2 Σ kn target md.
Proof.
  rw /mvp_orig_lead_cvb. apply forallb_impl => b _. apply forallb_impl => c _. cbv zeta.
  apply (mvp_orig_leads_cvb_mono cv1 cv2 hcv).
Qed.

(** The order check of the capture gate, with the oracle of the gate. *)
Definition mvp_order_cvb (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  mvp_late_okb true Σ kn target md && mvp_containers_orderb Σ kn target md && mvp_orig_lead_cvb cv Σ kn target md.

(** Run 45 (D2, step (a)): the conversion-aware late check.  A late field
    refused by the literal check [mvp_late_fieldb true] is checked again,
    behind the switch [dx] (an explicit argument: the flag record is read
    once, in [mvp_order_capb]), by the conversion-aware inference
    [mvp_infer_cv] at an oracle [cv]: the lowered type must infer the sort
    [tSort d.(decl_sort)] literally, in the parameters alone or in the
    leading prefix.  The old check runs first and decides alone whenever it
    accepts. *)
Definition mvp_late_cvb (cv : context -> Sort.t -> term -> term -> bool) Σ kn md (Γ : context) (T' : term) (s : Sort.t) : bool :=
  match mvp_infer_cv (mvp_ext_lookup Σ kn md) mvp_poly_inst cv Γ T' with
  | Some TS => TS == tSort s
  | None => false
  end.

Definition mvp_late_field0_cvb (cv : context -> Sort.t -> term -> term -> bool) Σ kn md q (d : context_decl) : bool :=
  let T' := mvp_lower q d.(decl_type) in
  if lift0 q T' == d.(decl_type) then mvp_late_cvb cv Σ kn md md.(ind_params) T' d.(decl_sort) else false.

Definition mvp_late_field1_cvb (cv : context -> Sort.t -> term -> term -> bool) Σ kn md (Γg : context) g q (d : context_decl) : bool :=
  let T' := mvp_lower (q - g) d.(decl_type) in
  if lift0 (q - g) T' == d.(decl_type) then mvp_late_cvb cv Σ kn md Γg T' d.(decl_sort) else false.

Definition mvp_late_fieldb_d (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) Σ kn md (Γg : context) g q
  (d : context_decl) : bool :=
  if mvp_late_fieldb true Σ kn md Γg g q d then true
  else if dx then
    (if mvp_late_field0_cvb cv Σ kn md q d then true else mvp_late_field1_cvb cv Σ kn md Γg g q d)
  else false.

Fixpoint mvp_late_fieldsb_d (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md (Γg : context) g q
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    if (if q <? g then true
        else if isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) then true
        else mvp_late_fieldb_d dx cv Σ kn md Γg g q d)
    then mvp_late_fieldsb_d dx cv Σ kn target md Γg g (S q) T
    else false
  end.

(** Run 46 (refusal cost): the row above is written with explicit [if]s.
    Under [vm_compute] (call by value) the former text
    [(q <? g) || isSome (..) || mvp_late_fieldb_d ..] evaluated the late
    check, and behind [mvp_dx] its two inference alternatives, on EVERY row,
    also on the leading rows and on the rows of an occurrence where the
    result is not read (on the native block: 183 rows of 211, 19 s of the
    25 s of the check), and went on after a refused row.  The former text
    is kept as [mvp_late_fieldsb_d_r45]; the two are equal. *)
Fixpoint mvp_late_fieldsb_d_r45 (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md (Γg : context) g q
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    ((q <? g) || isSome (mvp_occurrence Σ kn target md g q d.(decl_type)) || mvp_late_fieldb_d dx cv Σ kn md Γg g q d)
    && mvp_late_fieldsb_d_r45 dx cv Σ kn target md Γg g (S q) T
  end.

Lemma mvp_late_fieldsb_d_r45_eq dx cv Σ kn target md Γg g T : forall q,
  mvp_late_fieldsb_d dx cv Σ kn target md Γg g q T = mvp_late_fieldsb_d_r45 dx cv Σ kn target md Γg g q T.
Proof.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_late_fieldsb_d mvp_late_fieldsb_d_r45].
  rw IH. destruct (q <? g); [reflexivity|].
  destruct (isSome (mvp_occurrence Σ kn target md g q d.(decl_type))); reflexivity.
Qed.

Definition mvp_late_okb_d (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_late_fieldsb_d dx cv Σ kn target md (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_late_fieldsb_d_spec dx cv Σ kn target md Γg g T : forall q, mvp_late_fieldsb_d dx cv Σ kn target md Γg g q T ->
  forall i d, nth_error T i = Some d -> g <= q + i ->
  mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = None -> mvp_late_fieldb_d dx cv Σ kn md Γg g (q + i) d.
Proof.
  intros q; rw ?mvp_late_fieldsb_d_r45_eq; revert q.
  induction T as [|d0 T IH]; intros q h i d hi hle hn; [destruct i; discriminate|].
  cbn [mvp_late_fieldsb_d_r45] in h. move/andP: h => [h0 h1]. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r in hle hn |- *. move: h0. rw hn /=.
    case: (Nat.ltb_spec q g) => hq /=; [lia|]. exact.
  - rw -Nat.add_succ_comm. apply (IH (S q) h1 i d hi); rw Nat.add_succ_comm; assumption.
Qed.

Lemma mvp_late_okb_d_spec dx cv Σ kn target md : mvp_late_okb_d dx cv Σ kn target md ->
  forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall i d, nth_error (List.rev c.(cstr_args)) i = Some d -> mvp_first_occ Σ kn (List.rev c.(cstr_args)) <= i ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = None ->
  mvp_late_fieldb_d dx cv Σ kn md
    (md.(ind_params) ,,, List.rev (firstn (mvp_first_occ Σ kn (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
    (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.
Proof.
  move=> h b c hb hc i d hi hle hn.
  move/forallb_forall: h => /(_ b hb) /forallb_forall /(_ c hc) h.
  exact (mvp_late_fieldsb_d_spec _ _ _ _ _ _ _ _ _ 0 h i d hi hle hn).
Qed.

(** The literal late check implies the new one at either value of the
    switch, and with the switch off the new one is the literal one. *)
Lemma mvp_late_fieldsb_d_of_old dx cv Σ kn target md Γg g T : forall q,
  mvp_late_fieldsb true Σ kn target md Γg g q T -> mvp_late_fieldsb_d dx cv Σ kn target md Γg g q T.
Proof.
  intros q; rw ?mvp_late_fieldsb_d_r45_eq; revert q.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_late_fieldsb mvp_late_fieldsb_d_r45].
  move=> /andP [h0 h1]. rw (IH _ h1) andb_true_r /mvp_late_fieldb_d.
  move: h0. case: (q <? g) => //=. case: (isSome _) => //=. by move=> ->.
Qed.

Lemma mvp_late_okb_d_of_old dx cv Σ kn target md : mvp_late_okb true Σ kn target md -> mvp_late_okb_d dx cv Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /forallb_forall hc.
  apply/forallb_forall => c hc'. exact (mvp_late_fieldsb_d_of_old _ _ _ _ _ _ _ _ _ 0 (hc c hc')).
Qed.

Lemma mvp_late_fieldsb_d_off cv Σ kn target md Γg g T : forall q,
  mvp_late_fieldsb_d false cv Σ kn target md Γg g q T = mvp_late_fieldsb true Σ kn target md Γg g q T.
Proof.
  intros q; rw ?mvp_late_fieldsb_d_r45_eq; revert q.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_late_fieldsb mvp_late_fieldsb_d_r45].
  rw IH /mvp_late_fieldb_d. by case: (mvp_late_fieldb true Σ kn md Γg g q d).
Qed.

Lemma mvp_late_okb_d_off cv Σ kn target md : mvp_late_okb_d false cv Σ kn target md = mvp_late_okb true Σ kn target md.
Proof.
  rw /mvp_late_okb_d /mvp_late_okb. apply forallb_ext => b. apply forallb_ext => c. cbv zeta.
  apply mvp_late_fieldsb_d_off.
Qed.

Lemma mvp_late_fieldsb_d_on cv Σ kn target md Γg g T : forall q,
  mvp_late_fieldsb_d false cv Σ kn target md Γg g q T -> mvp_late_fieldsb_d true cv Σ kn target md Γg g q T.
Proof.
  intros q; rw ?mvp_late_fieldsb_d_r45_eq; revert q.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_late_fieldsb_d_r45].
  move=> /andP [h0 h1]. rw (IH _ h1) andb_true_r /mvp_late_fieldb_d.
  move: h0. case: (q <? g) => //=. case: (isSome _) => //=. rw /mvp_late_fieldb_d.
  by case: (mvp_late_fieldb true Σ kn md Γg g q d).
Qed.

Lemma mvp_late_okb_d_on cv Σ kn target md : mvp_late_okb_d false cv Σ kn target md -> mvp_late_okb_d true cv Σ kn target md.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => b hb. move: (h b hb) => /forallb_forall hc.
  apply/forallb_forall => c hc'. exact (mvp_late_fieldsb_d_on _ _ _ _ _ _ _ _ 0 (hc c hc')).
Qed.

(** A larger oracle keeps the successes of the conversion-aware late
    check ([mvp_infer_cv_mono]). *)
Lemma mvp_late_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn md Γ T' s :
  mvp_late_cvb cv1 Σ kn md Γ T' s -> mvp_late_cvb cv2 Σ kn md Γ T' s.
Proof.
  rw /mvp_late_cvb.
  destruct (mvp_infer_cv (mvp_ext_lookup Σ kn md) mvp_poly_inst cv1 Γ T') as [TS|] eqn:e; [|discriminate].
  rw (mvp_infer_cv_mono _ _ cv1 cv2 hcv _ _ _ e). exact id.
Qed.

Lemma mvp_late_fieldb_d_mono dx (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn md Γg g q d :
  mvp_late_fieldb_d dx cv1 Σ kn md Γg g q d -> mvp_late_fieldb_d dx cv2 Σ kn md Γg g q d.
Proof.
  rw /mvp_late_fieldb_d. destruct (mvp_late_fieldb true Σ kn md Γg g q d); [reflexivity|].
  destruct dx; [|exact id].
  destruct (mvp_late_field0_cvb cv1 Σ kn md q d) eqn:e0.
  - intros _. move: e0. rw /mvp_late_field0_cvb. cbv zeta.
    destruct (lift0 q (mvp_lower q d.(decl_type)) == d.(decl_type)); [|discriminate].
    intros e0. rw (mvp_late_cvb_mono cv1 cv2 hcv _ _ _ _ _ _ e0). reflexivity.
  - destruct (mvp_late_field0_cvb cv2 Σ kn md q d); [reflexivity|].
    rw /mvp_late_field1_cvb. cbv zeta.
    destruct (lift0 (q - g) (mvp_lower (q - g) d.(decl_type)) == d.(decl_type)); [|discriminate].
    exact (mvp_late_cvb_mono cv1 cv2 hcv _ _ _ _ _ _).
Qed.

(** The lead check behind the switch [dx]: the former check at the oracle
    [cv], and, when it refuses and [dx] is on, the same check at the
    oracle [cvl] of the late check. *)
Definition mvp_orig_lead_dvb_r45 (dx : bool) (cvl cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  if mvp_orig_lead_cvb cv Σ kn target md then true
  else if dx then mvp_orig_lead_cvb cvl Σ kn target md else false.

(** Run 46 (refusal cost): when [cvl] extends [cv] (as [mvp_late_cv]
    extends [mvp_gate_cv], [mvp_gate_cv_late]) the check at [cvl] alone
    decides the alternative above, [mvp_orig_lead_dvb_r45_eq]: with the
    switch on the lead check is evaluated once, at [cvl], instead of once at
    each oracle when the first refuses. *)
Definition mvp_orig_lead_dvb (dx : bool) (cvl cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  if dx then mvp_orig_lead_cvb cvl Σ kn target md else mvp_orig_lead_cvb cv Σ kn target md.

Lemma mvp_orig_lead_dvb_r45_eq dx (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_orig_lead_dvb dx cvl cv Σ kn target md = mvp_orig_lead_dvb_r45 dx cvl cv Σ kn target md.
Proof.
  rw /mvp_orig_lead_dvb /mvp_orig_lead_dvb_r45. destruct dx.
  - destruct (mvp_orig_lead_cvb cv Σ kn target md) eqn:e; [|reflexivity].
    exact (mvp_orig_lead_cvb_mono cv cvl hcv _ _ _ _ e).
  - destruct (mvp_orig_lead_cvb cv Σ kn target md); reflexivity.
Qed.

Lemma mvp_orig_lead_dvb_late dx (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_orig_lead_dvb dx cvl cv Σ kn target md -> mvp_orig_lead_cvb cvl Σ kn target md.
Proof.
  rw /mvp_orig_lead_dvb. destruct dx; [exact id|].
  exact (mvp_orig_lead_cvb_mono cv cvl hcv _ _ _ _).
Qed.

(** The order check with the late check and the lead check behind the
    switch [dx]: [cvl] is the oracle of the late check (and of the second
    lead alternative), [cv] the former oracle of the lead check. *)
Definition mvp_order_dvb (dx : bool) (cvl cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  mvp_late_okb_d dx cvl Σ kn target md && mvp_containers_orderb Σ kn target md && mvp_orig_lead_dvb dx cvl cv Σ kn target md.

Lemma mvp_order_dvb_of_cvb dx (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_order_cvb cv Σ kn target md -> mvp_order_dvb dx cvl cv Σ kn target md.
Proof.
  rw /mvp_order_cvb /mvp_order_dvb /mvp_orig_lead_dvb. move=> /andP [/andP [h -> ] h2].
  rw (mvp_late_okb_d_of_old dx cvl _ _ _ _ h) /=. destruct dx; [|exact h2].
  exact (mvp_orig_lead_cvb_mono cv cvl hcv _ _ _ _ h2).
Qed.

Lemma mvp_order_dvb_off cvl cv Σ kn target md : mvp_order_dvb false cvl cv Σ kn target md = mvp_order_cvb cv Σ kn target md.
Proof.
  rw /mvp_order_cvb /mvp_order_dvb /mvp_orig_lead_dvb mvp_late_okb_d_off.
  by destruct (mvp_orig_lead_cvb cv Σ kn target md).
Qed.

Lemma mvp_order_dvb_on (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_order_dvb false cvl cv Σ kn target md -> mvp_order_dvb true cvl cv Σ kn target md.
Proof.
  rw /mvp_order_dvb /mvp_orig_lead_dvb. move=> /andP [/andP [h -> ] h2]. rw (mvp_late_okb_d_on cvl _ _ _ _ h) /=.
  exact (mvp_orig_lead_cvb_mono cv cvl hcv _ _ _ _ h2).
Qed.

(** The run 45 text of the order check (rows with [||], lead check at both
    oracles), and its equality with the text above when [cvl] extends
    [cv]. *)
Definition mvp_late_okb_d_r45 (dx : bool) (cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let T := List.rev c.(cstr_args) in let g := mvp_first_occ Σ kn T in
    mvp_late_fieldsb_d_r45 dx cv Σ kn target md (md.(ind_params) ,,, List.rev (firstn g T)) g 0 T) b.(ind_ctors)) md.(ind_bodies).

Definition mvp_order_dvb_r45 (dx : bool) (cvl cv : context -> Sort.t -> term -> term -> bool) Σ kn target md : bool :=
  mvp_late_okb_d_r45 dx cvl Σ kn target md && mvp_containers_orderb Σ kn target md
  && mvp_orig_lead_dvb_r45 dx cvl cv Σ kn target md.

Lemma mvp_late_okb_d_r45_eq dx cv Σ kn target md :
  mvp_late_okb_d dx cv Σ kn target md = mvp_late_okb_d_r45 dx cv Σ kn target md.
Proof.
  rw /mvp_late_okb_d /mvp_late_okb_d_r45. apply forallb_ext => b. apply forallb_ext => c. cbv zeta.
  apply mvp_late_fieldsb_d_r45_eq.
Qed.

Lemma mvp_order_dvb_r45_eq dx (cvl cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv Γ s T B -> cvl Γ s T B) Σ kn target md :
  mvp_order_dvb dx cvl cv Σ kn target md = mvp_order_dvb_r45 dx cvl cv Σ kn target md.
Proof.
  rw /mvp_order_dvb /mvp_order_dvb_r45 mvp_late_okb_d_r45_eq (mvp_orig_lead_dvb_r45_eq dx cvl cv hcv). reflexivity.
Qed.

(** Run 46: the order check keeps its successes at a larger late oracle. *)
Lemma mvp_late_fieldsb_d_mono dx (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn target md Γg g T : forall q,
  mvp_late_fieldsb_d dx cv1 Σ kn target md Γg g q T -> mvp_late_fieldsb_d dx cv2 Σ kn target md Γg g q T.
Proof.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_late_fieldsb_d].
  destruct (q <? g); [exact (IH _)|].
  destruct (isSome (mvp_occurrence Σ kn target md g q d.(decl_type))); [exact (IH _)|].
  destruct (mvp_late_fieldb_d dx cv1 Σ kn md Γg g q d) eqn:e; [|discriminate].
  rw (mvp_late_fieldb_d_mono dx cv1 cv2 hcv _ _ _ _ _ _ _ e). exact (IH _).
Qed.

Lemma mvp_late_okb_d_mono dx (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn target md :
  mvp_late_okb_d dx cv1 Σ kn target md -> mvp_late_okb_d dx cv2 Σ kn target md.
Proof.
  rw /mvp_late_okb_d. intros h. apply forallb_forall. intros b hb. apply forallb_forall. intros c hc.
  pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h b hb) c hc) as h0. cbv zeta in h0 |- *.
  exact (mvp_late_fieldsb_d_mono dx cv1 cv2 hcv _ _ _ _ _ _ _ _ h0).
Qed.

Lemma mvp_order_dvb_mono dx (cvl1 cvl2 cv : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cvl1 Γ s T B -> cvl2 Γ s T B) Σ kn target md :
  mvp_order_dvb dx cvl1 cv Σ kn target md -> mvp_order_dvb dx cvl2 cv Σ kn target md.
Proof.
  rw /mvp_order_dvb /mvp_orig_lead_dvb. move=> /andP [/andP [h -> ] h2].
  rw (mvp_late_okb_d_mono dx cvl1 cvl2 hcv _ _ _ _ h) /=. destruct dx; [|exact h2].
  exact (mvp_orig_lead_cvb_mono cvl1 cvl2 hcv _ _ _ _ h2).
Qed.

(** The order check of the capture gate.  Run 46: the late oracle is
    [mvp_late_cve] at the sixteenth switch [mvp_ex]; with the switch off the
    check is the run 45 one ([mvp_order_capb_r45_eq]), and the switch only
    adds successes ([mvp_order_capb_ex_on]). *)
Definition mvp_order_capb Σ kn target md : bool :=
  mvp_order_dvb mvp_dx (mvp_late_cve mvp_ex Σ kn md) (mvp_gate_cv Σ kn md) Σ kn target md.

(** The run 45 text of the gate's order check. *)
Definition mvp_order_capb_r45 Σ kn target md : bool :=
  mvp_order_dvb_r45 mvp_dx (mvp_late_cv Σ kn md) (mvp_gate_cv Σ kn md) Σ kn target md.

Lemma mvp_order_dvb_cve_off dx cv Σ kn target md :
  mvp_order_dvb dx (mvp_late_cve false Σ kn md) cv Σ kn target md = mvp_order_dvb dx (mvp_late_cv Σ kn md) cv Σ kn target md.
Proof.
  destruct (mvp_order_dvb dx (mvp_late_cv Σ kn md) cv Σ kn target md) eqn:e.
  - exact (mvp_order_dvb_mono dx _ _ cv (mvp_late_cv_e false Σ kn md) _ _ _ _ e).
  - destruct (mvp_order_dvb dx (mvp_late_cve false Σ kn md) cv Σ kn target md) eqn:e'; [|reflexivity].
    rw (mvp_order_dvb_mono dx _ _ cv (mvp_late_cve_off Σ kn md) _ _ _ _ e') in e. discriminate e.
Qed.

Lemma mvp_order_dvb_cve_on dx cv Σ kn target md :
  mvp_order_dvb dx (mvp_late_cve false Σ kn md) cv Σ kn target md -> mvp_order_dvb dx (mvp_late_cve true Σ kn md) cv Σ kn target md.
Proof. exact (mvp_order_dvb_mono dx _ _ cv (mvp_late_cve_on Σ kn md) _ _ _ _). Qed.

Lemma mvp_order_capb_r45_eq Σ kn target md : mvp_ex = false ->
  mvp_order_capb Σ kn target md = mvp_order_capb_r45 Σ kn target md.
Proof.
  rw /mvp_order_capb /mvp_order_capb_r45. intros ->. rw mvp_order_dvb_cve_off.
  exact (mvp_order_dvb_r45_eq _ _ _ (mvp_gate_cv_late Σ kn md) _ _ _ _).
Qed.

Lemma mvp_order_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ kn target md :
  mvp_order_cvb cv1 Σ kn target md -> mvp_order_cvb cv2 Σ kn target md.
Proof. rw /mvp_order_cvb. move=> /andP [-> h] /=. exact (mvp_orig_lead_cvb_mono cv1 cv2 hcv _ _ _ _ h). Qed.

(** No block accepted by the former order check is rejected. *)
Lemma mvp_order_capb_of_e1c Σ kn target md : mvp_order_e1c_capb Σ kn target md -> mvp_order_capb Σ kn target md.
Proof.
  rw /mvp_order_e1c_capb /mvp_order_capb. move=> /andP [h0 h]. apply (mvp_order_dvb_of_cvb _ _ _ (mvp_gate_cv_late_e _ Σ kn md)).
  rw /mvp_order_cvb h0 /=. exact (mvp_orig_lead_cvb_of_capb _ _ _ _ _ h).
Qed.

Lemma mvp_order_capb_of_old Σ kn target md :
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd -> mvp_copy_indices_capb Σ cmd) ->
  mvp_order_okb true Σ kn target md -> mvp_order_capb Σ kn target md.
Proof. intros hix h. exact (mvp_order_capb_of_e1c _ _ _ _ (mvp_order_e1c_capb_of_old _ _ _ _ hix h)). Qed.


(** The compiled block hard-codes [Finite], no variance and
    [ind_npars_rec = #|params|]; the source must agree for the arities of
    the two blocks to be renamings of each other.  (G4: indices are no
    longer forced empty here; see [mvp_indexed_okb].)
    Documented decidable restriction. *)
Definition mvp_block_okb (md : mutual_inductive_body) : bool :=
  match md.(ind_finite) with Finite => true | _ => false end &&
  match md.(ind_variance) with None => true | _ => false end &&
  Nat.eqb md.(ind_npars_rec) #|md.(ind_params)|.

Lemma mvp_block_okb_spec md :
  mvp_block_okb md = true <->
  md.(ind_finite) = Finite /\ md.(ind_variance) = None /\ md.(ind_npars_rec) = #|md.(ind_params)|.
Proof.
  rw /mvp_block_okb. destruct (ind_finite md), (ind_variance md); cbn;
    try (split; [discriminate|intros (? & ? & _); discriminate]).
  split.
  - move=> e. apply Nat.eqb_eq in e. repeat split; exact e.
  - intros (_ & _ & e). now apply Nat.eqb_eq.
Qed.

(** ** Copy restrictions (for (b3), user decision 2026-11-08)

    Typing a copy constructor instantiates the container's own constructor
    typing at the key arguments ([PCUICSubstitution.substitution]).  Four
    documented decidable restrictions make that possible without typing
    strengthening (the key generalisation item, see the handoff):
    - [mvp_args_okb]: every key argument is a direct occurrence, i.e. an
      original target body at the abstract instance and the uniform
      parameters, and the container parameter it instantiates has type
      literally [tSort] of that body's sort (conv_Sort is -only),
      or (G6) a closed universe-free term checked by [mvp_check] in the
      earlier environment against the (closed) parameter type
      ([mvp_closed_arg_okb]);
    - [mvp_monomorphicb]: containers are monomorphic (the compiler does not
      instantiate the container's universes);
    - [mvp_rec_fields_okb]: container fields mentioning the container are
      direct recursive references ([mk_rec]), no function domains;
    - [mvp_rec_sorts_okb]: such a field's declared sort is literally the
      sort of the referenced container body. *)

Definition mvp_monomorphicb (cmd : mutual_inductive_body) : bool :=
  match cmd.(ind_universes) with Monomorphic_ctx => true | _ => false end.

Lemma mvp_monomorphicb_spec cmd : reflect (cmd.(ind_universes) = Monomorphic_ctx) (mvp_monomorphicb cmd).
Proof. rw /mvp_monomorphicb. destruct (ind_universes cmd); constructor; congruence. Qed.

(** The final sort of a telescope type. *)
Fixpoint mvp_tele_sort (T : term) : option sort :=
  match T with
  | tSort b => Some b
  | tProd _ _ _ _ B => mvp_tele_sort B
  | _ => None
  end.

(** Run 53 (fix 1): the conversion oracle of the copies with δ/β
    ([mvp_cv_d2] of NestedMvpConvD.v: first [mvp_copy_cv], then the stacked
    lift and inductive-lift moves [mvp_cv_d2s], then one n-ary δβ step on the
    inferred or the expected side, [mvp_cv_d2l] / [mvp_cv_d2r]).  It accepts
    everything [mvp_copy_cv] accepts ([mvp_copy_cvy_of]); its soundness is
    [mvp_cv_d2_sound]. *)
Definition mvp_copy_cvy (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_d2 (lookup_global Σ) mvp_poly_inst Σ.

Lemma mvp_copy_cvy_of Σ Γ s T B : mvp_copy_cv Σ Γ s T B -> mvp_copy_cvy Σ Γ s T B.
Proof. rw /mvp_copy_cvy /mvp_cv_d2 /mvp_copy_cv. by move=> ->. Qed.

(** The lead restriction of the capture check (run 53): the one with
    [mvp_copy_cv], then -- behind the switch given as argument, [mvp_yx] in
    the gate -- the one with [mvp_copy_cvy]. *)
Definition mvp_lead_yb (yx : bool) (Σ : global_declarations) (C : kername) (cmd : mutual_inductive_body) : bool :=
  if mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ C cmd then true
  else if yx then mvp_copy_lead_cvb (mvp_copy_cvy Σ) Σ C cmd else false.

Lemma mvp_lead_yb_cvy yx Σ C cmd : mvp_lead_yb yx Σ C cmd -> mvp_copy_lead_cvb (mvp_copy_cvy Σ) Σ C cmd.
Proof.
  rw /mvp_lead_yb. destruct (mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ C cmd) eqn:e.
  - intros _. exact (mvp_copy_lead_cvb_mono _ _ (mvp_copy_cvy_of Σ) Σ C cmd e).
  - by destruct yx.
Qed.

Lemma mvp_lead_yb_of_cvb yx Σ C cmd : mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ C cmd -> mvp_lead_yb yx Σ C cmd.
Proof. rw /mvp_lead_yb. by move=> ->. Qed.

Lemma mvp_lead_yb_false Σ C cmd : mvp_lead_yb false Σ C cmd = mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ C cmd.
Proof. rw /mvp_lead_yb. by destruct (mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ C cmd). Qed.

Lemma mvp_lead_yb_mono Σ C cmd : mvp_lead_yb false Σ C cmd -> mvp_lead_yb true Σ C cmd.
Proof. rw mvp_lead_yb_false. exact (mvp_lead_yb_of_cvb true Σ C cmd). Qed.

Section CopyChecks.
Context (ue : option LevelSet.t) (D : global_declarations) (target : kername) (md : mutual_inductive_body).

(** G2: the container parameter is read at the occurrence instance [ui]. *)
Definition mvp_direct_arg_okb (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| 0) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) && is_nil b.(ind_indices)
    | None => false
    end
  | _ => false
  end.

Definition mvp_direct_arg_ok (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  exists j b, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| 0) /\
    nth_error md.(ind_bodies) j = Some b /\ p.(decl_type)@[ui] = tSort b.(ind_sort) /\
    b.(ind_indices) = [].

Lemma mvp_direct_arg_okb_spec ui a p : reflect (mvp_direct_arg_ok ui a p) (mvp_direct_arg_okb ui a p).
Proof.
  apply iff_reflect. rw /mvp_direct_arg_okb /mvp_direct_arg_ok. split.
  - intros (j & b & -> & hb & ht & hi). cbn. rw hb ht hi !eqb_refl. reflexivity.
  - intros h0. destruct a; try discriminate. destruct ind as [m j].
    move/andP: h0 => [/andP [/andP [e1 e2] e3] h].
    apply eqb_eq in e1, e2, e3. cbn in e1. subst.
    move: h. change (inductive_ind (mkInd target j)) with j.
    destruct (nth_error (ind_bodies md) j) as [b|] eqn:hb; [|discriminate].
    move=> /andP [ht hi]. apply eqb_eq in ht. exists j, b. split; [reflexivity|]. split; [exact hb|].
    split; [exact ht|]. now destruct (ind_indices b).
Qed.

(** G6 (B1): a closed key argument.  A term that does not mention the
    block (it is checked in the environment [D] of the earlier
    declarations), is closed, universe-free ([mvp_ufreeb ue], so it is
    universe-well-formed everywhere) and checks by [mvp_check] against the
    container parameter's type read at [ui], itself closed (so the earlier
    key arguments do not substitute into it).  Example: [nat] for the
    parameter of [list]. *)
Definition mvp_closed_arg_okb (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  closedu 0 a && mvp_ufreeb ue a && closedn 0 a && closedn 0 (subst_instance ui p.(decl_type)) &&
  mvp_check (lookup_global D) mvp_mono_inst [] a (subst_instance ui p.(decl_type)).

(** G6 (A): a lambda key argument [fun (x : A) => I_j pars], one binder,
    over a closed, universe-free, checked domain [A] (as for closed
    arguments), whose body is an index-free original body of the target at
    its own parameters (lifted over the binder).  The container parameter's
    type read at [ui] must be [forall (x' : A), Type_b] for the body sort [b]
    (binder names may differ, relevances agree), and the lambda's codomain
    annotation is [Sort.super b].  Example: [fun n => Tree] for
    [P : nat -> Type] in [pfbox]. *)
Definition mvp_lam_arg_okb (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    (sA' == sA) && (sS' == sS) && (A' == A) && (b' == b) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A &&
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && (sS == Sort.super b) &&
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| 1) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some bd => (bd.(ind_sort) == b) && is_nil bd.(ind_indices)
    | None => false
    end
  | _, _ => false
  end.

Lemma mvp_lam_arg_okb_inv ui a p : mvp_lam_arg_okb ui a p = true ->
  ∑ na na' sA b j bd A, a = tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| 1)) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\
    nth_error md.(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\ bd.(ind_indices) = [].
Proof.
  rw /mvp_lam_arg_okb. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7] h8] h9] h10] h11] h12] h13] h14] h15].
  repeat match goal with H : is_true (_ == _) |- _ => apply eqb_eq in H end.
  destruct ind as [m j]. cbn in *. subst.
  destruct (nth_error (ind_bodies md) j) as [bd|] eqn:hb; [|discriminate].
  move/andP: h15 => [e15 hi]. apply eqb_eq in e15. subst u.
  exists na, na0, sA, (ind_sort bd), j, bd, a1. repeat split; try assumption.
  all: try reflexivity. all: by destruct (ind_indices bd).
Qed.

(** G6b (S1, v1): a captured key argument.  After [mvp_abstract] a key
    argument that was an earlier bare field [tRel i] of the source
    constructor is [tRel j] for the j-th innermost leading capture field of
    the copy, i.e. the j-th entry of [List.rev caps] where [caps] is the
    capture telescope [mvp_key_caps] (outermost first).  Its type is the
    lowered, renamed type of the captured field; in v1 it must be closed
    (no parameter, no earlier capture), universe-free, checked at the
    binder's sort, and syntactically equal to the container parameter's type
    read at [ui] (which is closed as well, as for closed key arguments).  So
    a capture of a field [n : nat] against a parameter [(n : nat)] is
    accepted, while fields whose types mention the parameters are left for a
    later version.  These checks are not yet part of the gate [mvp_arg_okb]
    (layers (c)/(d) of the G6b entry of the handoff). *)
Definition mvp_cap_binder_okb (nb : nested_binder) : bool :=
  closedu 0 nb.(nb_type) && mvp_ufreeb ue nb.(nb_type) && closedn 0 nb.(nb_type) &&
  mvp_check (lookup_global D) mvp_mono_inst [] nb.(nb_type) (tSort nb.(nb_sort)) &&
  (relevance_of_sort nb.(nb_sort) == nb.(nb_name).(binder_relevance)).

Definition mvp_cap_telescope_okb (caps : list nested_binder) : bool :=
  forallb mvp_cap_binder_okb caps.

Definition mvp_cap_arg_okb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tRel j =>
    match nth_error (List.rev caps) j with
    | Some nb => (nb.(nb_type) == subst_instance ui p.(decl_type)) && closedn 0 (subst_instance ui p.(decl_type))
    | None => false
    end
  | _ => false
  end.

Lemma mvp_cap_arg_okb_inv caps ui a p : mvp_cap_arg_okb caps ui a p = true ->
  exists j nb, a = tRel j /\ nth_error (List.rev caps) j = Some nb /\
    nb.(nb_type) = subst_instance ui p.(decl_type) /\ closedn 0 (subst_instance ui p.(decl_type)).
Proof.
  rw /mvp_cap_arg_okb. destruct a; try discriminate.
  destruct (nth_error (List.rev caps) n) as [nb|] eqn:e; [|discriminate].
  intros h. apply andb_prop in h as [h1 h2]. apply eqb_eq in h1. exists n, nb. auto.
Qed.

Lemma mvp_cap_telescope_okb_nth caps j nb : mvp_cap_telescope_okb caps = true ->
  nth_error (List.rev caps) j = Some nb ->
  closedu 0 nb.(nb_type) /\ mvp_ufreeb ue nb.(nb_type) /\ closedn 0 nb.(nb_type) /\
  mvp_check (lookup_global D) mvp_mono_inst [] nb.(nb_type) (tSort nb.(nb_sort)) = true /\
  relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance).
Proof.
  intros h hn. apply nth_error_In in hn. apply in_rev in hn.
  have h' := proj1 (forallb_forall _ _) h _ hn. rw /mvp_cap_binder_okb in h'.
  apply andb_prop in h' as [h' h5]. apply eqb_eq in h5.
  apply andb_prop in h' as [h' h4]. apply andb_prop in h' as [h' h3]. apply andb_prop in h' as [h1 h2]. auto.
Qed.

(** Run 32 (N4): a capture binder checked with the lift-aware level test
    and the application-aware inference.  [mvp_cap_binder_wb] is
    [mvp_cap_binder_okb] and, in the mode with a level set [L], one more
    alternative: the same five conditions, the universe test being
    [mvp_levels_wb L] (levels in [L], lifts and applications allowed) and
    the sort being inferred by [mvp_infer_app] at the polymorphic instance
    oracle [mvp_poly_inst].  Examples: a captured field of type
    [binder_annot (Up name)] or [list term] (a polymorphic container at a
    declared level).  The tests are nested [if]s, cheapest first, because
    [vm_compute] is call-by-value.

    Run 117 (T2): when the inferred type is not literally the recorded
    sort, one more alternative, [mvp_cap_sort_cvb] (NestedMvpCapSort.v):
    the inferred type is a sort equal to the recorded one for the oracle
    (e.g. inferred [Type{0, BasicAst.191, l}], recorded [Type{l}]).  It is
    evaluated only where the binder was refused before.

    Run 175 (cert 23, decision (c)): at the switch [mvp_px] (whose
    soundness class [mvp_px_sound] gives [use_sprop = false]), a binder
    refused by the level test is tried once more with the level test that
    also accepts [Prop] ([mvp_levels_wbx true], NestedMvpInfer.v), then the
    same closedness and relevance tests and the application-aware
    inference.  Example: the binder [Π t. Π t. Prop] of a [conv_prims] key.
    At [mvp_px = false] (e.g. [mvp_hx_off]) the check is the old one. *)
Definition mvp_cap_binder_wb (nb : nested_binder) : bool :=
  if mvp_cap_binder_okb nb then true
  else match ue with
       | Some L =>
         if closedu 0 nb.(nb_type) then
         if mvp_levels_wb L nb.(nb_type) then
         if closedn 0 nb.(nb_type) then
         if relevance_of_sort nb.(nb_sort) == nb.(nb_name).(binder_relevance) then
           if mvp_check_app (lookup_global D) mvp_poly_inst [] nb.(nb_type) (tSort nb.(nb_sort)) then true
           else mvp_cap_sort_cvb (lookup_global D) L nb.(nb_type) nb.(nb_sort)
         else false else false
         else if mvp_px then
         if mvp_levels_wbx true L nb.(nb_type) then
         if closedn 0 nb.(nb_type) then
         if relevance_of_sort nb.(nb_sort) == nb.(nb_name).(binder_relevance) then
           mvp_check_app (lookup_global D) mvp_poly_inst [] nb.(nb_type) (tSort nb.(nb_sort))
         else false else false else false
         else false
         else false
       | None => false
       end.

Definition mvp_cap_telescope_wb (caps : list nested_binder) : bool :=
  forallb mvp_cap_binder_wb caps.

(** The dispatcher: the old telescope check, then (switch [w], the callers
    pass [mvp_wx]) the run 32 one. *)
Definition mvp_cap_tel_wb (w : bool) (caps : list nested_binder) : bool :=
  if mvp_cap_telescope_okb caps then true else if w then mvp_cap_telescope_wb caps else false.

Lemma mvp_cap_tel_wb_off caps : mvp_cap_tel_wb false caps = mvp_cap_telescope_okb caps.
Proof. rw /mvp_cap_tel_wb. destruct (mvp_cap_telescope_okb caps); reflexivity. Qed.

Lemma mvp_cap_tel_wb_of_okb w caps : mvp_cap_telescope_okb caps -> mvp_cap_tel_wb w caps.
Proof. rw /mvp_cap_tel_wb. intros ->. reflexivity. Qed.

Lemma mvp_cap_tel_wb_nil w : mvp_cap_tel_wb w [] = true.
Proof. reflexivity. Qed.

Lemma mvp_cap_tel_wb_in w caps nb : mvp_cap_tel_wb w caps -> In nb caps -> mvp_cap_binder_wb nb.
Proof.
  rw /mvp_cap_tel_wb. destruct (mvp_cap_telescope_okb caps) eqn:e.
  - intros _ hin. rw /mvp_cap_binder_wb (proj1 (forallb_forall _ _) e nb hin). reflexivity.
  - destruct w; [|discriminate]. intros h hin. exact (proj1 (forallb_forall _ _) h nb hin).
Qed.

(** The two ways [mvp_cap_binder_wb] holds. *)
Lemma mvp_cap_binder_wb_inv nb : mvp_cap_binder_wb nb ->
  (closedu 0 nb.(nb_type) = true) × (closedn 0 nb.(nb_type) = true) ×
  (relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance)) ×
  (((mvp_ufreeb ue nb.(nb_type) = true) ×
    (mvp_check (lookup_global D) mvp_mono_inst [] nb.(nb_type) (tSort nb.(nb_sort)) = true)) +
   (∑ L, (ue = Some L) × (mvp_levels_wb L nb.(nb_type) = true) ×
         ((mvp_check_app (lookup_global D) mvp_poly_inst [] nb.(nb_type) (tSort nb.(nb_sort)) = true) +
          (mvp_cap_sort_cvb (lookup_global D) L nb.(nb_type) nb.(nb_sort) = true))) +
   (* run 175: the [Prop]-aware level test, at [mvp_px] *)
   ((mvp_px = true) × ∑ L, (ue = Some L) × (mvp_levels_wbx true L nb.(nb_type) = true) ×
         (mvp_check_app (lookup_global D) mvp_poly_inst [] nb.(nb_type) (tSort nb.(nb_sort)) = true))).
Proof.
  rw /mvp_cap_binder_wb. destruct (mvp_cap_binder_okb nb) eqn:e.
  - intros _. move: e. rw /mvp_cap_binder_okb.
    move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
    split; [exact h1|split; [exact h3|split; [exact (eqb_eq _ _ h5)|left; left; split; [exact h2|exact h4]]]].
  - destruct ue as [L|]; [|discriminate].
    destruct (closedu 0 (nb_type nb)) eqn:h1; [|discriminate].
    destruct (mvp_levels_wb L (nb_type nb)) eqn:h2.
    + destruct (closedn 0 (nb_type nb)) eqn:h3; [|discriminate].
      destruct (relevance_of_sort (nb_sort nb) == binder_relevance (nb_name nb)) eqn:h5; [|discriminate].
      destruct (mvp_check_app (lookup_global D) mvp_poly_inst [] (nb_type nb) (tSort (nb_sort nb))) eqn:h4.
      * intros _. split; [reflexivity|split; [reflexivity|split; [exact (eqb_eq _ _ h5)|left; right; exists L; split; [reflexivity|split; [exact h2|left; reflexivity]]]]].
      * intros h6. split; [reflexivity|split; [reflexivity|split; [exact (eqb_eq _ _ h5)|left; right; exists L; split; [reflexivity|split; [exact h2|right; exact h6]]]]].
    + destruct mvp_px eqn:hp; [|discriminate].
      destruct (mvp_levels_wbx true L (nb_type nb)) eqn:h7; [|discriminate].
      destruct (closedn 0 (nb_type nb)) eqn:h3; [|discriminate].
      destruct (relevance_of_sort (nb_sort nb) == binder_relevance (nb_name nb)) eqn:h5; [|discriminate].
      intros h4. split; [reflexivity|split; [reflexivity|split; [exact (eqb_eq _ _ h5)|right; split; [reflexivity|exists L; split; [reflexivity|split; [exact h7|exact h4]]]]]].
Qed.

(** G7b-1 (B9): a direct key argument at closed index arguments: an
    original body of the target at its own parameters (lifted over [m]
    capture binders) and at index arguments [idx] that are closed,
    universe-free and check, in the empty context of the earlier
    declarations [D] (as closed key arguments do), against the body's index
    telescope, itself closed (it does not mention the block parameters).
    The container parameter's type read at [ui] is the body's sort: the
    argument is a fully applied fiber.  Example: [T 0] in [list (T 0)] for
    [T : nat -> Type]. *)
Definition mvp_idx_arg_okb (t : term) : bool := closedu 0 t && mvp_ufreeb ue t && closedn 0 t.

Definition mvp_idirect_arg_mb (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b =>
      let idx := skipn #|md.(ind_params)| pars in
      (pars == mvp_params_at #|md.(ind_params)| m ++ idx) &&
      (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) &&
      closedn_ctx 0 b.(ind_indices) && forallb mvp_idx_arg_okb idx &&
      mvp_inst_check (lookup_global D) mvp_mono_inst [] idx (List.rev b.(ind_indices))
    | None => false
    end
  | _ => false
  end.

Lemma mvp_idirect_arg_mb_inv m ui a p : mvp_idirect_arg_mb m ui a p = true ->
  ∑ j b idx, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| m ++ idx) /\
    nth_error md.(ind_bodies) j = Some b /\ subst_instance ui p.(decl_type) = tSort b.(ind_sort) /\
    closedn_ctx 0 b.(ind_indices) /\ forallb mvp_idx_arg_okb idx /\
    mvp_inst_check (lookup_global D) mvp_mono_inst [] idx (List.rev b.(ind_indices)).
Proof.
  rw /mvp_idirect_arg_mb. destruct a; try discriminate. destruct ind as [mi j].
  move/andP => [/andP [e1 e2] h].
  apply eqb_eq in e1, e2. cbn in e1. subst.
  move: h. change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies md) j) as [b|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [/andP [e3 ht] hcl] hidx] hck]. apply eqb_eq in e3, ht.
  exists j, b, (skipn #|md.(ind_params)| args). rw -e3. by repeat split.
Qed.

(** A bare variable is not such an argument. *)
Lemma mvp_idirect_arg_mb_rel m ui j p : mvp_idirect_arg_mb m ui (tRel j) p = false.
Proof. reflexivity. Qed.

Definition mvp_arg_okb (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_okb ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_okb ui a p ||
  mvp_idirect_arg_mb 0 ui a p.

(** The pre-G7b key-argument check; [mvp_arg_okb] only widens it. *)
Definition mvp_arg_old_okb (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_okb ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_okb ui a p.

Lemma mvp_arg_okb_of_old ui a p : mvp_arg_old_okb ui a p -> mvp_arg_okb ui a p.
Proof. rw /mvp_arg_old_okb /mvp_arg_okb. by move=> ->. Qed.

Definition mvp_arg_ok (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  mvp_direct_arg_ok ui a p \/ mvp_closed_arg_okb ui a p = true \/ mvp_lam_arg_okb ui a p = true \/
  mvp_idirect_arg_mb 0 ui a p = true.

Lemma mvp_arg_okb_spec ui a p : reflect (mvp_arg_ok ui a p) (mvp_arg_okb ui a p).
Proof.
  apply iff_reflect. rw /mvp_arg_okb /mvp_arg_ok. split.
  - intros [h|[h|[h|h]]].
    + move/mvp_direct_arg_okb_spec: h => ->. reflexivity.
    + rw h orb_true_r. reflexivity.
    + rw h orb_true_r. reflexivity.
    + rw h orb_true_r. reflexivity.
  - move/orP => [/orP [/orP [h|h]|h]|h]; [left; now apply/mvp_direct_arg_okb_spec|right; now left|right; right; now left|right; right; now right].
Qed.

Definition mvp_args_okb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb2 (mvp_arg_okb k.1.2) k.2 (List.rev cmd.(ind_params)).

Lemma mvp_args_okb_spec k cmd : mvp_args_okb k cmd = true <-> Forall2 (mvp_arg_ok k.1.2) k.2 (List.rev cmd.(ind_params)).
Proof.
  rw /mvp_args_okb. generalize k.2 (List.rev (ind_params cmd)). generalize k.1.2 => ui. clear k.
  induction l as [|a l IH]; intros [|p l']; cbn; split; try easy; try (intros h; now inversion h).
  - move/andP => [/mvp_arg_okb_spec h1 /IH h2]. now constructor.
  - intros h. inversion h; subst. apply/andP; split; [now apply/mvp_arg_okb_spec|now apply IH].
Qed.
(** G6b (v1 gate): a bare variable is not an accepted key argument, so an
    accepted key has no captures and its copies have no capture telescope. *)
Lemma mvp_arg_okb_rel ui j p : mvp_arg_okb ui (tRel j) p = false.
Proof. rw /mvp_arg_okb /mvp_direct_arg_okb /mvp_closed_arg_okb /mvp_lam_arg_okb /=. destruct ue; reflexivity. Qed.

(** Run 9: the closed gate accepts no reference to a copy as a key
    argument, hence no key with an inner occurrence: on its keys the
    compiled key arguments are the previous ones. *)
Lemma mvp_arg_okb_copyref ui p j pars : lookup_global D target = None -> #|md.(ind_bodies)| <= j ->
  mvp_arg_okb ui (tInd (mkInd target j) (mvp_instance md) pars) p = false.
Proof.
  intros hl hj. have hn : nth_error md.(ind_bodies) j = None by apply nth_error_None.
  rw /mvp_arg_okb /mvp_direct_arg_okb /mvp_closed_arg_okb /mvp_lam_arg_okb /mvp_idirect_arg_mb /mvp_check.
  cbn. rw hn hl !andb_false_r. reflexivity.
Qed.

(** D1 (run 37): nor a lift (inference has no lift arm). *)
Lemma mvp_arg_okb_up ui p s s' X : mvp_arg_okb ui (tUp s s' X) p = false.
Proof.
  rw /mvp_arg_okb /mvp_direct_arg_okb /mvp_closed_arg_okb /mvp_lam_arg_okb /mvp_idirect_arg_mb /mvp_check.
  cbn [mvp_infer]. rw !andb_false_r. reflexivity.
Qed.

(** Run 49: nor a lambda over a lift. *)
Lemma mvp_arg_okb_lamup ui p na sA sS A B s s' X : mvp_arg_okb ui (tLambda na sA sS A B (tUp s s' X)) p = false.
Proof.
  rw /mvp_arg_okb /mvp_direct_arg_okb /mvp_closed_arg_okb /mvp_lam_arg_okb /mvp_idirect_arg_mb /mvp_check.
  cbn. rw ?andb_false_r. cbn [orb].
  destruct B; try reflexivity.
Qed.

(** Stage 3: nor a lambda over a reference to a copy. *)
Lemma mvp_arg_okb_lamcopyref ui p na sA sS A B j pars : lookup_global D target = None -> #|md.(ind_bodies)| <= j ->
  mvp_arg_okb ui (tLambda na sA sS A B (tInd (mkInd target j) (mvp_instance md) pars)) p = false.
Proof.
  intros hl hj. have hn : nth_error md.(ind_bodies) j = None by apply nth_error_None.
  rw /mvp_arg_okb /mvp_direct_arg_okb /mvp_closed_arg_okb /mvp_lam_arg_okb /mvp_idirect_arg_mb /mvp_check.
  cbn. rw ?hn ?hl ?andb_false_r. cbn [orb].
  destruct B; try reflexivity. destruct ((decl_type p)@[ui]) as [| | | | |na' sA' sS' A' B'| | | | | | | | | | | | | | ]; try reflexivity.
  destruct B'; try reflexivity. by rw !andb_false_r.
Qed.

Lemma mvp_args_okb_arg_c kn g q cs (l : list term) C ui cmd : lookup_global D target = None ->
  mvp_args_okb (C, ui, map (fun a => mvp_arg_c D kn target md g q cs a) l) cmd ->
  map (fun a => mvp_arg_c D kn target md g q cs a) l =
  map (fun a => nested_map_names (mvp_rename kn target) (mvp_abstract cs q a)) l.
Proof.
  intros hl. rw /mvp_args_okb. cbn [fst snd]. generalize (List.rev cmd.(ind_params)) => l'.
  induction l as [|a l IH] in l' |- *; [reflexivity|]. destruct l' as [|p l']; [discriminate|].
  cbn. move/andP => [ha hr]. f_equal; [|exact (IH _ hr)].
  move: ha. rw /mvp_arg_c. destruct (mvp_inner_view D kn q a) as [[n t]|] eqn:ev; [|reflexivity].
  destruct (mvp_occ_k D kn target md (mvp_inner_keys D kn target md) g (n + q) t) as [[ind' k']|]; [|reflexivity].
  destruct (mvp_inner_view_inv _ _ _ _ _ _ ev) as [(-> & -> & hi)|[(-> & hli & _ & na & sA & sS & A & B & ->)|[(-> & -> & hu)|(-> & hg & _ & na & sA & sS & A & B & b & -> & ->)]]].
  4: { destruct (mvp_rewrap_1_lamup _ _ target cs q _ hg) as (na' & sA' & sS' & A' & B' & s0 & s0' & F & e). rw e.
       match goal with |- context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 (tLambda ?n1 ?n2 ?n3 ?n4 ?n5 (tUp ?z ?z' ?Y))] =>
         destruct (mvp_lcs_lamup_up a1 a2 a3 a4 a5 a6 a7 a8 n1 n2 n3 n4 n5 z z' Y) as (s1 & X1 & e1) end.
       rw e1. by rw mvp_arg_okb_lamup. }
  - rw mvp_lcs_occ; [exact hi|reflexivity|].
    rw (mvp_rewrap_0_occ _ _ _ _ _ _ _ hi). rw mvp_arg_okb_copyref; [exact hl|lia|discriminate].
  - rw mvp_lcs_lam; [exact hli|].
    destruct (mvp_rewrap_1_lam _ _ target cs q _ hli) as (na' & sA' & sS' & A' & B' & e). rw e.
    rw mvp_arg_okb_lamcopyref; [exact hl|lia|discriminate].
  - destruct (mvp_rewrap_0_up kn target cs q _ (proj1 (proj2 (mvp_upl_occ_h_inv _ _ _ hu)))) as (s0 & s0' & X & e). rw e.
    match goal with |- context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 (tUp ?z ?z' ?Y)] =>
      destruct (mvp_lcs_up a1 a2 a3 a4 a5 a6 a7 a8 z z' Y) as (s1 & X1 & e1) end.
    rw e1. by rw mvp_arg_okb_up.
Qed.

Lemma mvp_args_okb_rel_free k cmd : mvp_args_okb k cmd -> forall j, ~ In (tRel j) k.2.
Proof.
  rw /mvp_args_okb. generalize (List.rev cmd.(ind_params)) => l'. generalize k.2 => l. generalize k.1.2 => ui.
  induction l as [|a l IH] in l' |- *; intros h j; [easy|]. destruct l' as [|p l']; [discriminate|].
  cbn in h. move/andP: h => [ha hl]. intros [->|hin]; [|exact (IH _ hl j hin)].
  by rw mvp_arg_okb_rel in ha.
Qed.

(** G6b (S1), layer (c): the key-argument checks of a key with capture
    telescope [caps] ([m = #|caps|] captures).  After [mvp_abstract] the key
    arguments live in [params ,,, captures], so a direct argument is an
    original body at the parameters lifted over the [m] captures, a lambda
    argument's body at the parameters lifted over [S m] binders, a closed
    argument is unchanged and a captured variable is checked by
    [mvp_cap_arg_okb].  With [m = 0] the first three are the gate's checks
    ([mvp_direct_arg_mb_0], [mvp_lam_arg_mb_0], [mvp_args_okb_capb]).  These
    generalised checks are what the typing layer (NestedMvpCtorTyping.v,
    Section Copy) assumes; the gate [mvp_arg_okb] itself is unchanged. *)
Definition mvp_direct_arg_mb (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| m) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) && is_nil b.(ind_indices)
    | None => false
    end
  | _ => false
  end.

Lemma mvp_direct_arg_mb_0 ui a p : mvp_direct_arg_mb 0 ui a p = mvp_direct_arg_okb ui a p.
Proof. reflexivity. Qed.

Lemma mvp_direct_arg_mb_inv m ui a p : mvp_direct_arg_mb m ui a p = true ->
  ∑ j b, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| m) /\
    nth_error md.(ind_bodies) j = Some b /\ subst_instance ui p.(decl_type) = tSort b.(ind_sort) /\
    b.(ind_indices) = [].
Proof.
  rw /mvp_direct_arg_mb. destruct a; try discriminate. destruct ind as [mi j].
  move/andP => [/andP [/andP [e1 e2] e3] h].
  apply eqb_eq in e1, e2, e3. cbn in e1. subst.
  move: h. change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies md) j) as [b|] eqn:hb; [|discriminate].
  move=> /andP [ht hi]. apply eqb_eq in ht. exists j, b. split; [reflexivity|]. split; [exact hb|].
  split; [exact ht|]. now destruct (ind_indices b).
Qed.

Definition mvp_lam_arg_mb (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    (sA' == sA) && (sS' == sS) && (A' == A) && (b' == b) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A &&
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && (sS == Sort.super b) &&
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| (S m)) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some bd => (bd.(ind_sort) == b) && is_nil bd.(ind_indices)
    | None => false
    end
  | _, _ => false
  end.

Lemma mvp_lam_arg_mb_0 ui a p : mvp_lam_arg_mb 0 ui a p = mvp_lam_arg_okb ui a p.
Proof. reflexivity. Qed.

Lemma mvp_lam_arg_mb_inv m ui a p : mvp_lam_arg_mb m ui a p = true ->
  ∑ na na' sA b j bd A, a = tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S m))) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\
    nth_error md.(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\ bd.(ind_indices) = [].
Proof.
  rw /mvp_lam_arg_mb. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7] h8] h9] h10] h11] h12] h13] h14] h15].
  repeat match goal with H : is_true (_ == _) |- _ => apply eqb_eq in H end.
  destruct ind as [mi j]. cbn in *. subst.
  destruct (nth_error (ind_bodies md) j) as [bd|] eqn:hb; [|discriminate].
  move/andP: h15 => [e15 hi]. apply eqb_eq in e15. subst u.
  exists na, na0, sA, (ind_sort bd), j, bd, a1. repeat split; try assumption.
  all: try reflexivity. all: by destruct (ind_indices bd).
Qed.

(** G7b-2: an original body at index arguments that may mention the
    captures (and the block parameters): [list (T n)] with [n] an earlier
    field, captured by the copy.  The index arguments are checked in the
    context [params ,,, captures] of the copy against the index telescope
    of the body (which lives over the parameters, hence is lifted over the
    captures); no closedness is required. *)
Definition mvp_cidx_arg_okb (t : term) : bool := closedu 0 t && mvp_ufreeb ue t.

Definition mvp_cdirect_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b =>
      let idx := skipn #|md.(ind_params)| pars in
      (pars == mvp_params_at #|md.(ind_params)| #|caps| ++ idx) &&
      (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) &&
      forallb mvp_cidx_arg_okb idx &&
      mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps) idx
        (List.rev (lift_context #|caps| 0 b.(ind_indices)))
    | None => false
    end
  | _ => false
  end.

Lemma mvp_cdirect_arg_mb_inv caps ui a p : mvp_cdirect_arg_mb caps ui a p = true ->
  ∑ j b idx, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| #|caps| ++ idx) /\
    nth_error md.(ind_bodies) j = Some b /\ subst_instance ui p.(decl_type) = tSort b.(ind_sort) /\
    forallb mvp_cidx_arg_okb idx /\
    mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps) idx
      (List.rev (lift_context #|caps| 0 b.(ind_indices))).
Proof.
  rw /mvp_cdirect_arg_mb. destruct a; try discriminate. destruct ind as [mi j].
  move/andP => [/andP [e1 e2] h].
  apply eqb_eq in e1, e2. cbn in e1. subst.
  move: h. change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies md) j) as [b|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [e3 ht] hidx] hck]. apply eqb_eq in e3, ht.
  exists j, b, (skipn #|md.(ind_params)| args). rw -e3. by repeat split.
Qed.

Lemma mvp_cdirect_arg_mb_rel caps ui j p : mvp_cdirect_arg_mb caps ui (tRel j) p = false.
Proof. reflexivity. Qed.

(** G7c-1: a single-binder lambda key at index arguments, in capture mode:
    [fun k : A => I_j params idx] with [A] closed (as for [mvp_lam_arg_mb])
    and [idx] checked in [params ,,, captures ,, k : A] against the index
    telescope of the body (lifted over the captures and the binder).  The
    index arguments may mention [k], the captures and the parameters. *)
Definition mvp_clam_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    (sA' == sA) && (sS' == sS) && (A' == A) && (b' == b) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A && mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && (sS == Sort.super b) &&
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some bd =>
      let idx := skipn #|md.(ind_params)| pars in
      (bd.(ind_sort) == b) &&
      (pars == mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx) &&
      forallb mvp_cidx_arg_okb idx &&
      mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) idx
        (List.rev (lift_context (S #|caps|) 0 bd.(ind_indices)))
    | None => false
    end
  | _, _ => false
  end.

Lemma mvp_clam_arg_mb_inv caps ui a p : mvp_clam_arg_mb caps ui a p = true ->
  ∑ na na' sA b j bd A idx,
    a = tLambda na sA (Sort.super b) A (tSort b)
          (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx)) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\ mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\
    nth_error md.(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\
    forallb mvp_cidx_arg_okb idx /\
    mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) idx
      (List.rev (lift_context (S #|caps|) 0 bd.(ind_indices))).
Proof.
  rw /mvp_clam_arg_mb. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hcu] hfree] hcl] hck] e6] e7] e8] e9] h].
  apply eqb_eq in e1, e2, e3, e4, e5, e6, e7, e8, e9. destruct ind as [mi j]. cbn in e8. subst.
  move: h. change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies md) j) as [bd|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [e10 e11] hidx] hinst]. apply eqb_eq in e10, e11.
  eexists _, _, _, _, j, bd, _, (skipn #|md.(ind_params)| args). rw -e11.
  repeat split; try eassumption; reflexivity.
Qed.

Lemma mvp_clam_arg_mb_rel caps ui j p : mvp_clam_arg_mb caps ui (tRel j) p = false.
Proof. reflexivity. Qed.

(** G7c-3: a lambda telescope key at index arguments, in capture mode:
    [fun (x1 : A1) .. (xn : An) => I_j params idx], [n >= 1], against the
    parameter type [A1 -> .. -> An -> Type_b].  First version: the
    telescope is non-dependent, every [Ai] is closed, universe-free and
    checked (as for [mvp_clam_arg_mb]); the codomain annotation of each
    lambda is the rest of the parameter type up to binder names
    ([mvp_tele_eqb]), and both are the final sort or closed and checked
    ([mvp_tele_okb]); [idx] is checked in [params ,,, captures ,,, Δ]
    against the index telescope of the body lifted over the captures and
    the binders [Δ].  [mvp_clam_arg_mb] is the case [n = 1]
    ([mvp_clamn_arg_mb_of1]). *)
Fixpoint mvp_tele_eqb (X Y : term) : bool :=
  match X, Y with
  | tSort b, tSort b' => b == b'
  | tProd na s1 s2 A B, tProd na' s1' s2' A' B' =>
    (s1 == s1') && (s2 == s2') && (A == A') && (na.(binder_relevance) == na'.(binder_relevance)) &&
    mvp_tele_eqb B B'
  | _, _ => false
  end.

Definition mvp_tele_okb (T : term) (s : sort) : bool :=
  match T with
  | tSort b => s == Sort.super b
  | tProd _ _ _ _ _ =>
    closedu 0 T && mvp_ufreeb ue T && closedn 0 T && mvp_check (lookup_global D) mvp_mono_inst [] T (tSort s) &&
    closedu_sort 0 s
  | _ => false
  end.

(** Run 43 (key 10): the same test for a remaining telescope outside the
    fragment of the plain inference (lifts, universe-polymorphic constants
    and inductives, e.g. [forall _ : list@{u} (context_decl ..), Type]): the
    telescope is universe-closed and closed, passes the lift-aware level
    test at the level set of the key ([mvp_levels_wb]; so this case exists
    in capture mode with a level set only), and the conversion-aware
    inference at the copy-side oracle [mvp_copy_cv D], in the environment
    WITHOUT the block, gives exactly the expected sort.  A separate
    flag-free function, read only through [mvp_tele_wb], i.e. only when
    [mvp_tele_okb] refuses, and only by the telescope check [mvp_clamn_ib]
    that is behind the switch [mvp_tx]. *)
Definition mvp_tele_ib (T : term) (s : sort) : bool :=
  match ue, T with
  | Some L, tProd _ _ _ _ _ =>
    if closedu 0 T && closedn 0 T && closedu_sort 0 s then
      if mvp_levels_wb L T then
        mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] T == Some (tSort s)
      else false
    else false
  | _, _ => false
  end.

Definition mvp_tele_wb (T : term) (s : sort) : bool :=
  if mvp_tele_okb T s then true else mvp_tele_ib T s.

Lemma mvp_tele_wb_of_okb T s : mvp_tele_okb T s = true -> mvp_tele_wb T s = true.
Proof. rw /mvp_tele_wb. by move=> ->. Qed.

Lemma mvp_tele_ib_inv T s : mvp_tele_ib T s = true ->
  { L : LevelSet.t | ue = Some L /\ closedu 0 T = true /\ closedn 0 T = true /\ closedu_sort 0 s = true /\
    mvp_levels_wb L T = true /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] T = Some (tSort s) }.
Proof.
  rw /mvp_tele_ib. destruct ue as [L|]; [|discriminate]. destruct T; try discriminate.
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:e; [|discriminate] end.
  move: e => /andP [/andP [hcu hcl] hcs].
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:hlv; [|discriminate] end.
  intros h. apply eqb_eq in h. exists L. by repeat split.
Qed.

(** Run 43 (keys 9, 10): the domain of a lambda of the telescope.
    [mvp_dom_okb] is the test of [mvp_clamn_mb] (plain inference at the
    empty instance); [mvp_dom_ib] is the same widening as [mvp_tele_ib], for
    a domain outside that fragment (a lift, a universe-polymorphic
    inductive or constant): closed, universe-closed, within the level set of
    the key, and given exactly the annotated sort by the conversion-aware
    inference in the environment WITHOUT the block.  Read only by
    [mvp_clamn_ib] (behind [mvp_tx]) through [mvp_dom_wb], i.e. only when
    [mvp_dom_okb] refuses. *)
Definition mvp_dom_okb (A : term) (s : sort) : bool :=
  closedu 0 A && mvp_ufreeb ue A && closedn 0 A && mvp_check (lookup_global D) mvp_mono_inst [] A (tSort s).

Definition mvp_dom_ib (A : term) (s : sort) : bool :=
  match ue with
  | Some L =>
    if closedu 0 A && closedn 0 A then
      if mvp_levels_wb L A then
        mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] A == Some (tSort s)
      else false
    else false
  | None => false
  end.

Definition mvp_dom_wb (A : term) (s : sort) : bool :=
  if mvp_dom_okb A s then true else mvp_dom_ib A s.

Lemma mvp_dom_wb_of_okb A s : closedu 0 A -> mvp_ufreeb ue A -> closedn 0 A ->
  mvp_check (lookup_global D) mvp_mono_inst [] A (tSort s) -> mvp_dom_wb A s = true.
Proof. intros h1 h2 h3 h4. by rw /mvp_dom_wb /mvp_dom_okb h1 h2 h3 h4. Qed.

Lemma mvp_dom_ib_inv A s : mvp_dom_ib A s = true ->
  { L : LevelSet.t | ue = Some L /\ closedu 0 A = true /\ closedn 0 A = true /\
    mvp_levels_wb L A = true /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] A = Some (tSort s) }.
Proof.
  rw /mvp_dom_ib. destruct ue as [L|]; [|discriminate].
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:e; [|discriminate] end.
  move: e => /andP [hcu hcl].
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:hlv; [|discriminate] end.
  intros h. apply eqb_eq in h. exists L. by repeat split.
Qed.

Lemma mvp_dom_wb_closed A s : mvp_dom_wb A s = true -> closedu 0 A = true /\ closedn 0 A = true.
Proof.
  rw /mvp_dom_wb. destruct (mvp_dom_okb A s) eqn:h.
  - intros _. move: h. rw /mvp_dom_okb. move=> /andP [/andP [/andP [h1 _] h3] _]. by split.
  - intros hi. destruct (mvp_dom_ib_inv _ _ hi) as (L & _ & h1 & h3 & _). by split.
Qed.

(** The telescope check before E2 stage 3, kept as a reference
    ([mvp_clamn_mb_of_s2]). *)
Fixpoint mvp_clamn_mb_s2 (caps : list nested_binder) (Δ : context) (a T : term) {struct a} : bool :=
  match a, T with
  | tLambda na sA sS A B t, tProd na' sA' sS' A' T' =>
    (sA' == sA) && (sS' == sS) && (A' == A) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A && mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && negb (Sort.is_propositional sS) &&
    mvp_tele_eqb B T' && mvp_tele_okb B sS && mvp_tele_okb T' sS &&
    mvp_clamn_mb_s2 caps (vass na sA A :: Δ) t T'
  | tInd ind u pars, tSort b =>
    negb (is_nil Δ) && (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some bd =>
      let idx := skipn #|md.(ind_params)| pars in
      (bd.(ind_sort) == b) &&
      (pars == mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|) ++ idx) &&
      forallb mvp_cidx_arg_okb idx &&
      mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps ,,, Δ) idx
        (List.rev (lift_context (#|Δ| + #|caps|) 0 bd.(ind_indices)))
    | None => false
    end
  | _, _ => false
  end.

(** E2 stage 3 (K1): the body of the telescope may be the block under
    outer lifts, [tUp s1 s2 (.. (tInd ..))]: each lift is accepted by the
    oracle, its sorts are universe-closed sorts of the environment
    ([mvp_ue_sortb], so the case exists in capture mode with a level set
    only), its target is the expected sort and its source the sort expected
    of what it lifts. *)
Definition mvp_ue_sortb (s : sort) : bool :=
  closedu_sort 0 s && match ue with Some L => mvp_sort_okb L s | None => false end.

Fixpoint mvp_clamn_mb (caps : list nested_binder) (Δ : context) (a T : term) {struct a} : bool :=
  match a, T with
  | tLambda na sA sS A B t, tProd na' sA' sS' A' T' =>
    (sA' == sA) && (sS' == sS) && (A' == A) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A && mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && negb (Sort.is_propositional sS) &&
    mvp_tele_eqb B T' && mvp_tele_okb B sS && mvp_tele_okb T' sS &&
    mvp_clamn_mb caps (vass na sA A :: Δ) t T'
  | tInd ind u pars, tSort b =>
    negb (is_nil Δ) && (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some bd =>
      let idx := skipn #|md.(ind_params)| pars in
      (bd.(ind_sort) == b) &&
      (pars == mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|) ++ idx) &&
      forallb mvp_cidx_arg_okb idx &&
      mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps ,,, Δ) idx
        (List.rev (lift_context (#|Δ| + #|caps|) 0 bd.(ind_indices)))
    | None => false
    end
  | tUp s1 s2 A, tSort b =>
    (s2 == b) && mvp_upb s1 s2 && mvp_ue_sortb s1 && mvp_ue_sortb s2 && mvp_clamn_mb caps Δ A (tSort s1)
  | _, _ => false
  end.

Definition mvp_clamn_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_clamn_mb caps [] a (subst_instance ui p.(decl_type)).
Definition mvp_clamn_arg_mb_s2 (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_clamn_mb_s2 caps [] a (subst_instance ui p.(decl_type)).

Lemma mvp_clamn_mb_of_s2 caps a : forall Δ T, mvp_clamn_mb_s2 caps Δ a T = true -> mvp_clamn_mb caps Δ a T = true.
Proof.
  induction a; intros Δ T; destruct T; cbn [mvp_clamn_mb_s2 mvp_clamn_mb]; try discriminate.
  - move=> /andP [h1 h2]. apply/andP; split; [exact h1|]. exact (IHa3 _ _ h2).
  - exact id.
Qed.

Lemma mvp_clamn_arg_mb_of_s2 caps ui a p : mvp_clamn_arg_mb_s2 caps ui a p -> mvp_clamn_arg_mb caps ui a p.
Proof. apply mvp_clamn_mb_of_s2. Qed.

(** The chain of accepted lifts from a sort to another. *)
Inductive mvp_up_chain : sort -> sort -> Prop :=
| mvp_up_chain_refl s : mvp_up_chain s s
| mvp_up_chain_step s1 s2 s3 : mvp_up_chain s1 s2 -> mvp_upb s2 s3 -> mvp_up_chain s1 s3.

(** A chain of accepted lifts is a cumulativity step of a sound oracle. *)
Lemma mvp_up_chain_leq {cf : checker_flags} ϕ (hup : mvp_up_sound ϕ) b s : mvp_up_chain b s -> leq_sort ϕ b s.
Proof.
  induction 1 as [s|s1 s2 s3 _ IH h]; [reflexivity|].
  etransitivity; [exact IH|exact (mvp_up_sound_prf _ _ h)].
Qed.

Inductive mvp_clamn_spec (caps : list nested_binder) : context -> term -> term -> Type :=
| clamn_leaf Δ j bd idx :
    nth_error md.(ind_bodies) j = Some bd ->
    forallb mvp_cidx_arg_okb idx ->
    mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps ,,, Δ) idx
      (List.rev (lift_context (#|Δ| + #|caps|) 0 bd.(ind_indices))) ->
    mvp_clamn_spec caps Δ
      (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|) ++ idx))
      (tSort bd.(ind_sort))
| clamn_leaf_w Δ j bd idx L :
    nth_error md.(ind_bodies) j = Some bd ->
    ue = Some L ->
    forallb (fun t => closedu 0 t && mvp_levels_wb L t) idx ->
    mvp_inst_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D)
      (md.(ind_params) ,,, nested_binders_context caps ,,, Δ) idx
      (List.rev (lift_context (#|Δ| + #|caps|) 0 bd.(ind_indices))) ->
    mvp_clamn_spec caps Δ
      (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|) ++ idx))
      (tSort bd.(ind_sort))
| clamn_lam Δ na na' sA sS A B t T' :
    na'.(binder_relevance) = na.(binder_relevance) ->
    mvp_dom_wb A sA ->
    relevance_of_sort sA = na.(binder_relevance) -> Sort.is_propositional sS = false ->
    mvp_tele_eqb B T' -> mvp_tele_wb B sS -> mvp_tele_wb T' sS ->
    mvp_clamn_spec caps (vass na sA A :: Δ) t T' ->
    mvp_clamn_spec caps Δ (tLambda na sA sS A B t) (tProd na' sA sS A T')
| clamn_up Δ s1 s2 A :
    mvp_upb s1 s2 -> mvp_ue_sortb s1 -> mvp_ue_sortb s2 ->
    mvp_clamn_spec caps Δ A (tSort s1) ->
    mvp_clamn_spec caps Δ (tUp s1 s2 A) (tSort s2).

Lemma mvp_clamn_mbP caps a : forall Δ T, mvp_clamn_mb caps Δ a T = true -> mvp_clamn_spec caps Δ a T.
Proof.
  induction a; intros Δ T; cbn [mvp_clamn_mb]; try discriminate.
  - destruct T; try discriminate.
    move=> /andP [/andP [/andP [/andP [e1 h1] h2] h3] h]. apply eqb_eq in e1. subst.
    apply clamn_up; try assumption. exact (IHa _ _ h).
  - destruct T; try discriminate.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e5] hcu] hfree] hcl] hck] e6] hnp] heq] hB] hT] h].
    apply eqb_eq in e1, e2, e3, e5, e6. subst. apply clamn_lam; try assumption.
    + exact (mvp_dom_wb_of_okb _ _ hcu hfree hcl hck).
    + by apply negbTE.
    + exact (mvp_tele_wb_of_okb _ _ hB).
    + exact (mvp_tele_wb_of_okb _ _ hT).
    + exact (IHa3 _ _ h).
  - destruct T; try discriminate.
    move=> /andP [/andP [/andP [hΔ e8] e9] h]. apply eqb_eq in e8, e9. destruct ind as [mi j]. cbn in e8. subst.
    move: h. change (inductive_ind (mkInd target j)) with j.
    destruct (nth_error (ind_bodies md) j) as [bd|] eqn:hb; [|discriminate].
    move=> /andP [/andP [/andP [e10 e11] hidx] hinst]. apply eqb_eq in e10, e11.
    have hl := clamn_leaf caps Δ j bd (skipn #|md.(ind_params)| args) hb hidx hinst.
    rw -e11 e10 in hl. exact hl.
Qed.

(** Run 39 (D1): the telescope forms never end on a copy reference (their
    leaves are original bodies), even under lifts. *)
Lemma mvp_clamn_spec_strip_copy caps Δ a T J u args : mvp_clamn_spec caps Δ a T ->
  mvp_strip_up a = tInd (mkInd target J) u args -> #|md.(ind_bodies)| <= J -> False.
Proof.
  intros h. induction h; cbn [mvp_strip_up]; intros hsx hJx.
  all: try discriminate hsx.
  all: try (match goal with IH : mvp_strip_up _ = _ -> _ |- _ => exact (IH hsx hJx) end).
  all: inversion hsx; subst.
  all: match goal with hb : nth_error _ _ = Some _ |- _ => apply nth_error_Some_length in hb end.
  all: lia.
Qed.

(** Run 43 (key 10): the telescope check with the domains of the lambdas
    ([mvp_dom_wb]) and the remaining telescopes of
    the lambdas and of the parameter type ([mvp_tele_wb]) also accepted by the
    conversion-aware inference; the other tests of the
    lambda arm are those of [mvp_clamn_mb], and below the lambdas the check
    is [mvp_clamn_mb] itself.  A separate flag-free function: [mvp_clamn_mb]
    keeps its text, and the only caller of this one is the last arm of
    [mvp_arg_capb], behind the switch [mvp_tx].
    Restrictions (run 43): the domain of a lambda is still compared
    LITERALLY with the domain of the parameter type ([A' == A], no
    conversion, no lift on either side), and so are the two sorts and the
    remaining telescopes ([mvp_tele_eqb]); the widened tests exist only with
    a level set (capture mode) and refuse a domain or a telescope that
    mentions the block or a level outside the level set of the key (a
    container declared with universe constraints stays refused); the
    beta-field side is not widened: [mvp_beta_clamb] still re-checks
    [mvp_clamn_arg_mb], so a key accepted only by this arm whose beta-field
    needs that alternative stays refused. *)
Fixpoint mvp_clamn_ib (caps : list nested_binder) (Δ : context) (a T : term) {struct a} : bool :=
  match a, T with
  | tLambda na sA sS A B t, tProd na' sA' sS' A' T' =>
    if (sA' == sA) && (sS' == sS) && (A' == A) &&
       (na'.(binder_relevance) == na.(binder_relevance)) &&
       (relevance_of_sort sA == na.(binder_relevance)) && negb (Sort.is_propositional sS) &&
       mvp_tele_eqb B T'
    then
      if mvp_dom_wb A sA then
        if mvp_tele_wb B sS then
          if mvp_tele_wb T' sS then mvp_clamn_ib caps (vass na sA A :: Δ) t T' else false
        else false
      else false
    else false
  | _, _ => mvp_clamn_mb caps Δ a T
  end.

Definition mvp_clamn_arg_ib (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_clamn_ib caps [] a (subst_instance ui p.(decl_type)).

Lemma mvp_clamn_ibP caps a : forall Δ T, mvp_clamn_ib caps Δ a T = true -> mvp_clamn_spec caps Δ a T.
Proof.
  induction a; intros Δ T; try exact (mvp_clamn_mbP caps _ Δ T).
  destruct T; try exact (mvp_clamn_mbP caps _ Δ _).
  cbn [mvp_clamn_ib].
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:e; [|discriminate] end.
  move: e => /andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e5] e6] hnp] heq].
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:hck; [|discriminate] end.
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:hB; [|discriminate] end.
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:hT; [|discriminate] end.
  intros h. apply eqb_eq in e1, e2, e3, e5, e6. subst. apply clamn_lam; try assumption.
  - by apply negbTE.
  - exact (IHa3 _ _ h).
Qed.

Lemma mvp_clamn_arg_ibP caps ui a p : mvp_clamn_arg_ib caps ui a p = true ->
  mvp_clamn_spec caps [] a (subst_instance ui p.(decl_type)).
Proof. exact (mvp_clamn_ibP caps a [] _). Qed.

(** The new telescope class never accepts a copy reference, nor a lambda
    over a copy reference (its leaves are original bodies). *)
Lemma mvp_clamn_arg_ib_not_copy caps ui a p J u args : mvp_clamn_arg_ib caps ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd target J) u args -> False.
Proof.
  intros h hJ ->. exact (mvp_clamn_spec_strip_copy _ _ _ _ _ _ _ (mvp_clamn_arg_ibP _ _ _ _ h) eq_refl hJ).
Qed.

Lemma mvp_clamn_arg_ib_not_lamcopy caps ui a p na sA sS A B J u args : mvp_clamn_arg_ib caps ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd target J) u args) -> False.
Proof.
  intros h hJ ->. apply mvp_clamn_arg_ibP in h. inversion h; subst.
  match goal with h' : mvp_clamn_spec _ _ (tInd _ _ _) _ |- _ =>
    exact (mvp_clamn_spec_strip_copy _ _ _ _ _ _ _ h' eq_refl hJ) end.
Qed.

(** Run 30 (S2): the telescope check at the empty telescope without the
    non-emptiness test of the leaf, for a key argument that is a lifted
    reference to the block ([tUp s1 s2 (tInd target ..)], possibly under
    several lifts).  A separate flag-free function: [mvp_clamn_mb] keeps
    its text, and the callers of this one are behind the switch
    [mvp_ssw]. *)
Fixpoint mvp_clam0_mb (caps : list nested_binder) (a T : term) {struct a} : bool :=
  match a, T with
  | tInd ind u pars, tSort b =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some bd =>
      let idx := skipn #|md.(ind_params)| pars in
      (bd.(ind_sort) == b) &&
      (pars == mvp_params_at #|md.(ind_params)| #|caps| ++ idx) &&
      forallb mvp_cidx_arg_okb idx &&
      mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, nested_binders_context caps) idx
        (List.rev (lift_context #|caps| 0 bd.(ind_indices)))
    | None => false
    end
  | tUp s1 s2 A, tSort b =>
    (s2 == b) && mvp_upb s1 s2 && mvp_ue_sortb s1 && mvp_ue_sortb s2 && mvp_clam0_mb caps A (tSort s1)
  | _, _ => false
  end.

Lemma mvp_clam0_mbP caps a : forall T, mvp_clam0_mb caps a T = true -> mvp_clamn_spec caps [] a T.
Proof.
  induction a; intros T; cbn [mvp_clam0_mb]; try discriminate.
  - destruct T; try discriminate.
    move=> /andP [/andP [/andP [/andP [e1 h1] h2] h3] h]. apply eqb_eq in e1. subst.
    apply clamn_up; try assumption. exact (IHa _ h).
  - destruct T; try discriminate.
    move=> /andP [/andP [e8 e9] h]. apply eqb_eq in e8, e9. destruct ind as [mi j]. cbn in e8. subst.
    move: h. change (inductive_ind (mkInd target j)) with j.
    destruct (nth_error (ind_bodies md) j) as [bd|] eqn:hb; [|discriminate].
    move=> /andP [/andP [/andP [e10 e11] hidx] hinst]. apply eqb_eq in e10, e11.
    have hl := clamn_leaf caps [] j bd (skipn #|md.(ind_params)| args) hb hidx hinst.
    change (#|@nil context_decl| + #|caps|) with #|caps| in hl. rw -e11 e10 in hl. exact hl.
Qed.

(** Run 35 (S2 leaf with index arguments): the same check with the index
    arguments of the lifted occurrence outside the fragment of the plain
    inference (applications, lifts, polymorphic constants and inductives:
    [typing Σ Γ (f x) (Up T)]).  The two index tests of the leaf are
    replaced: each index argument is universe-closed and passes the
    lift-aware level test at the level set of the key ([mvp_levels_wb]; so
    this case exists in capture mode with a level set only), and the
    arguments instantiate the index telescope of the body by the
    conversion-aware instance check at the copy-side oracle [mvp_copy_cv D]
    in the environment WITHOUT the block (hence the index arguments are
    free of the block; their free variables are block parameters and
    captures).  A separate flag-free function, read only behind the switch
    [mvp_ox] ([mvp_s2_arg_mb]) and only when [mvp_clam0_mb] refuses. *)
Definition mvp_cidx_wb (idx : list term) : bool :=
  match ue with
  | Some L => forallb (fun t => closedu 0 t && mvp_levels_wb L t) idx
  | None => false
  end.

Fixpoint mvp_clam0_ib (caps : list nested_binder) (a T : term) {struct a} : bool :=
  match a, T with
  | tInd ind u pars, tSort b =>
    if (ind.(inductive_mind) == target) && (u == mvp_instance md) then
      match nth_error md.(ind_bodies) ind.(inductive_ind) with
      | Some bd =>
        let idx := skipn #|md.(ind_params)| pars in
        if (bd.(ind_sort) == b) && (pars == mvp_params_at #|md.(ind_params)| #|caps| ++ idx) then
          if mvp_cidx_wb idx then
            mvp_inst_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D)
              (md.(ind_params) ,,, nested_binders_context caps) idx
              (List.rev (lift_context #|caps| 0 bd.(ind_indices)))
          else false
        else false
      | None => false
      end
    else false
  | tUp s1 s2 A, tSort b =>
    if (s2 == b) && mvp_upb s1 s2 && mvp_ue_sortb s1 && mvp_ue_sortb s2 then mvp_clam0_ib caps A (tSort s1) else false
  | _, _ => false
  end.

Lemma mvp_clam0_ibP caps a : forall T, mvp_clam0_ib caps a T = true -> mvp_clamn_spec caps [] a T.
Proof.
  induction a; intros T; cbn [mvp_clam0_ib]; try discriminate.
  - destruct T; try discriminate.
    match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:e; [|discriminate] end.
    move: e => /andP [/andP [/andP [e1 h1] h2] h3] h. apply eqb_eq in e1. subst.
    apply clamn_up; try assumption. exact (IHa _ h).
  - destruct T; try discriminate.
    match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:e; [|discriminate] end.
    move: e => /andP [e8 e9]. apply eqb_eq in e8, e9. destruct ind as [mi j]. cbn in e8. subst.
    change (inductive_ind (mkInd target j)) with j.
    destruct (nth_error (ind_bodies md) j) as [bd|] eqn:hb; [|discriminate]. cbv zeta.
    match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:e; [|discriminate] end.
    move: e => /andP [e10 e11]. apply eqb_eq in e10, e11.
    rw /mvp_cidx_wb. destruct ue as [L|] eqn:eL; [|discriminate].
    match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:hidx; [|discriminate] end.
    intros hinst.
    have hl := clamn_leaf_w caps [] j bd (skipn #|md.(ind_params)| args) L hb eL hidx hinst.
    change (#|@nil context_decl| + #|caps|) with #|caps| in hl. rw -e11 e10 in hl. exact hl.
Qed.

(** The lifts of the body of a checked telescope form a chain of accepted
    lifts up to the final sort of the parameter type. *)
Lemma mvp_clamn_spec_up caps Δ a T : mvp_clamn_spec caps Δ a T ->
  forall m bdy b, mvp_lam_body m a = Some bdy -> mvp_up_src bdy = Some b ->
  exists s, mvp_tele_sort T = Some s /\ mvp_up_chain b s.
Proof.
  induction 1 as [Δ j bd idx hb hix hic | Δ j bd idx L hb eL hix hic
                 | Δ na na' sA sS A B t T' hrel hdom hr hnp heq hB hT hsp IH
                 | Δ s1 s2 A hu h1 h2 hsp IH]; intros m bdy b hl hs.
  - destruct m; [|discriminate]. cbn in hl. injection hl as <-. discriminate.
  - destruct m; [|discriminate]. cbn in hl. injection hl as <-. discriminate.
  - destruct m as [|m]; cbn in hl; [injection hl as <-; discriminate|].
    cbn [mvp_tele_sort]. exact (IH _ _ _ hl hs).
  - destruct m; [|discriminate]. cbn in hl. injection hl as <-. cbn [mvp_up_src] in hs.
    exists s2. split; [reflexivity|].
    destruct (mvp_up_src A) as [b0|] eqn:eA.
    + injection hs as <-. destruct (IH 0 A b0 eq_refl eA) as (s & es & hle). cbn in es. injection es as <-.
      exact (mvp_up_chain_step _ _ _ hle hu).
    + injection hs as <-. exact (mvp_up_chain_step _ _ _ (mvp_up_chain_refl _) hu).
Qed.

Lemma mvp_super_not_prop b : Sort.is_propositional (Sort.super b) = false.
Proof. by destruct b. Qed.

(** The single-binder check is the case [n = 1]. *)
Lemma mvp_clamn_arg_mb_of1 caps ui a p : mvp_clam_arg_mb caps ui a p -> mvp_clamn_arg_mb caps ui a p.
Proof.
  rw /mvp_clam_arg_mb /mvp_clamn_arg_mb. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hcu] hfree] hcl] hck] e6] e7] e8] e9] h].
  cbn [mvp_clamn_mb mvp_tele_eqb mvp_tele_okb is_nil negb andb length Nat.add].
  rw e1 e2 e3 e5 hcu hfree hcl hck e6 e8 e9 /=.
  apply eqb_eq in e1, e2, e4, e7. subst. rw mvp_super_not_prop !eqb_refl /=. exact h.
Qed.

(** E2 stage 1b: a closed key argument WITH LIFTS, capture mode only.  As
    [mvp_closed_arg_okb], the closed inference being the one with the lift
    case ([mvp_check_up]) and the universe test the level test with the
    lift case ([mvp_levels_upb], against the levels [L] of the mode).  With
    the inputs that refuse every lift it implies [mvp_closed_arg_okb]
    ([mvp_up_arg_okb_none]).  Example: [tUp Set u nat] for the parameter of
    a container whose parameter lives at [Type@{u}]. *)
Definition mvp_up_arg_okb (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match ue with
  | Some L =>
    closedu 0 a && mvp_levels_upb L a && closedn 0 a && closedn 0 (subst_instance ui p.(decl_type)) &&
    mvp_check_up (lookup_global D) mvp_mono_inst [] a (subst_instance ui p.(decl_type))
  | None => false
  end.

Lemma mvp_up_arg_okb_inv ui a p : mvp_up_arg_okb ui a p ->
  ∑ L, ue = Some L × closedu 0 a × mvp_levels_upb L a × closedn 0 a ×
    closedn 0 (subst_instance ui p.(decl_type)) ×
    mvp_check_up (lookup_global D) mvp_mono_inst [] a (subst_instance ui p.(decl_type)).
Proof.
  rw /mvp_up_arg_okb. destruct ue as [L|]; [|discriminate].
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5]. exists L. repeat split; assumption.
Qed.

(** Gate gap (d2): a block PARAMETER variable as key argument.  The copies
    of a container live over the parameters of the block followed by the
    capture binders, so the [i]-th parameter of the block is the variable
    [#|caps| + i] there.  It is accepted when its declared type is
    syntactically the type of the container parameter at the key instance,
    and that type is closed, universe-free and inferred in the empty
    context (as for a capture binder, [mvp_cap_binder_okb]).  Example: the
    first argument [H] of [primitive_typing_hyps H (fun ..) ..] in the
    typing block, [H : checker_flags] being a parameter of the block.
    Read only when the mode flag [mvp_extb] is on, so the check at
    [mvp_orc_none] is unchanged. *)
Definition mvp_par_arg_okb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_extb &&
  match a with
  | tRel j =>
    (#|caps| <=? j) &&
    match nth_error md.(ind_params) (j - #|caps|) with
    | Some d =>
      (d.(decl_type) == subst_instance ui p.(decl_type)) && closedn 0 (subst_instance ui p.(decl_type)) &&
      mvp_ufreeb ue (subst_instance ui p.(decl_type)) &&
      isSome (mvp_infer (lookup_global D) mvp_mono_inst [] (subst_instance ui p.(decl_type)))
    | None => false
    end
  | _ => false
  end.

Lemma mvp_par_arg_okb_inv caps ui a p : mvp_par_arg_okb caps ui a p ->
  ∑ i d T', a = tRel (#|caps| + i) × nth_error md.(ind_params) i = Some d ×
    d.(decl_type) = subst_instance ui p.(decl_type) × closedn 0 (subst_instance ui p.(decl_type)) ×
    mvp_ufreeb ue (subst_instance ui p.(decl_type)) ×
    mvp_check (lookup_global D) mvp_mono_inst [] (subst_instance ui p.(decl_type)) T'.
Proof.
  rw /mvp_par_arg_okb. destruct mvp_extb; [|discriminate]. cbn [andb].
  destruct a; try discriminate.
  move=> /andP [hle h]. apply Nat.leb_le in hle.
  destruct (nth_error md.(ind_params) (n - #|caps|)) as [d|] eqn:hn; [|discriminate].
  move: h => /andP [/andP [/andP [e hc] hf] hi]. apply eqb_eq in e.
  destruct (mvp_infer (lookup_global D) mvp_mono_inst [] (subst_instance ui p.(decl_type))) as [T'|] eqn:hT; [|discriminate].
  exists (n - #|caps|), d, T'. repeat split; try assumption.
  - f_equal. lia.
  - rw /mvp_check hT. apply eqb_refl.
Qed.

(** Gate gap (d2): the capture-mode key-argument check gets the block
    parameter variable as a last disjunct. *)
Definition mvp_arg_r9_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p || mvp_idirect_arg_mb #|caps| ui a p || mvp_cdirect_arg_mb caps ui a p ||
  mvp_clam_arg_mb caps ui a p || mvp_clamn_arg_mb caps ui a p || mvp_up_arg_okb ui a p ||
  mvp_par_arg_okb caps ui a p.

(** Run 9 stage 2 (O2, copies of copies): a key argument that is a
    reference to an EARLIER COPY of the compiled block, at the block
    parameters and without capture arguments.  The copy is read in the
    compiled target: it must have no index (so its key captures nothing)
    and its sort must be the sort expected by the container parameter.
    The compile is forced only on a reference above the originals. *)
Context (kn : kername).

Definition mvp_copyref_arg_mb (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    if (ind.(inductive_mind) == target) && (#|md.(ind_bodies)| <=? ind.(inductive_ind)) then
      (u == mvp_instance md) && (pars == mvp_params_at #|md.(ind_params)| m) &&
      match nth_error (mvp_compile D kn target md).(ind_bodies) ind.(inductive_ind) with
      | Some b => (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) && is_nil b.(ind_indices)
      | None => false
      end
    else false
  | _ => false
  end.

Lemma mvp_copyref_arg_mb_inv m ui a p : mvp_copyref_arg_mb m ui a p ->
  ∑ j b, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| m) /\
    #|md.(ind_bodies)| <= j /\ nth_error (mvp_compile D kn target md).(ind_bodies) j = Some b /\
    subst_instance ui p.(decl_type) = tSort b.(ind_sort) /\ b.(ind_indices) = [].
Proof.
  rw /mvp_copyref_arg_mb. destruct a as [| | | | | | | | | | [mind j] u pars| | | | | | | | | ]; try discriminate.
  cbn [inductive_mind inductive_ind].
  destruct (mind == target) eqn:e1; [|discriminate]. destruct (#|md.(ind_bodies)| <=? j) eqn:e2; [|discriminate].
  cbn [andb]. destruct (u == mvp_instance md) eqn:e3; [|discriminate].
  destruct (pars == mvp_params_at #|md.(ind_params)| m) eqn:e4; [|discriminate]. cbn [andb].
  destruct (nth_error _ j) as [b|] eqn:hb; [|discriminate].
  destruct (subst_instance ui (decl_type p) == tSort (ind_sort b)) eqn:e5; [|discriminate]. cbn [andb].
  intros hi. exists j, b.
  rw (eqb_eq _ _ e1) (eqb_eq _ _ e3) (eqb_eq _ _ e4).
  split; [reflexivity|split; [exact (proj1 (Nat.leb_le _ _) e2)|split; [exact hb|split; [exact (eqb_eq _ _ e5)|]]]].
  destruct (ind_indices b); [reflexivity|discriminate].
Qed.

(** Run 9, stage 3 (ML1): a key argument [fun _ : A => I_j params] whose
    body is a reference to an earlier, capture-free and index-free copy
    (the compiled form of [fun _ : A => C (I ..)]).  The conditions on the
    lambda are those of [mvp_lam_arg_mb]; the body is looked up in the
    compiled block, at a copy position. *)
Definition mvp_lamcopyref_arg_mb (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    (sA' == sA) && (sS' == sS) && (A' == A) && (b' == b) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A &&
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && (sS == Sort.super b) &&
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| (S m)) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) &&
    match nth_error (mvp_compile D kn target md).(ind_bodies) ind.(inductive_ind) with
    | Some bd => (bd.(ind_sort) == b) && is_nil bd.(ind_indices)
    | None => false
    end
  | _, _ => false
  end.

Lemma mvp_lamcopyref_arg_mb_inv m ui a p : mvp_lamcopyref_arg_mb m ui a p = true ->
  ∑ na na' sA b j bd A, a = tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S m))) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error (mvp_compile D kn target md).(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\ bd.(ind_indices) = [].
Proof.
  rw /mvp_lamcopyref_arg_mb. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7] h8] h9] h10] h11] h12] h13] h14] hle] h15].
  move/Nat.leb_le: hle => hle.
  repeat match goal with H : is_true (_ == _) |- _ => apply eqb_eq in H end.
  destruct ind as [mi j]. cbn [inductive_mind inductive_ind] in *. subst.
  destruct (nth_error (ind_bodies (mvp_compile D kn target md)) j) as [bd|] eqn:hb; [|discriminate].
  move/andP: h15 => [e15 hi]. apply eqb_eq in e15. subst u.
  exists na, na0, sA, (ind_sort bd), j, bd, a1. repeat split; try assumption.
  all: try reflexivity. all: by destruct (ind_indices bd).
Qed.

(** Run 10, stage 3 (captures below the first level): a reference to a copy
    taking indices, each index a variable of the context whose type is,
    syntactically, the expected index type. *)
Fixpoint mvp_rel_inst_check (Γ : context) (rs : list term) (Δ : context) : bool :=
  match rs, Δ with
  | [], [] => true
  | tRel r :: rs, d :: Δ =>
    negb (isSome d.(decl_body)) &&
    match nth_error Γ r with
    | Some d' => (d.(decl_type) == lift0 (S r) d'.(decl_type)) && mvp_rel_inst_check Γ rs (subst_telescope [tRel r] 0 Δ)
    | None => false
    end
  | _, _ => false
  end.

(** Run 11 (C4): the same check for variables lying below [o] further
    binders: every variable is at least [o] and is looked up, lowered by
    [o], in [Γ]. *)
Fixpoint mvp_rel_inst_check_at (o : nat) (Γ : context) (rs : list term) (Δ : context) : bool :=
  match rs, Δ with
  | [], [] => true
  | tRel r :: rs, d :: Δ =>
    negb (isSome d.(decl_body)) && (o <=? r) &&
    match nth_error Γ (r - o) with
    | Some d' => (d.(decl_type) == lift0 (S r) d'.(decl_type)) && mvp_rel_inst_check_at o Γ rs (subst_telescope [tRel r] 0 Δ)
    | None => false
    end
  | _, _ => false
  end.

(** The τ reading of such a reference: the [p]-th index is the variable
    of a capture whose binder type is, syntactically, the type of the
    [p]-th index binder of the copy. *)
Definition mvp_ccap_typeb (caps : list nested_binder) (r : term) (d : context_decl) : bool :=
  match r with
  | tRel r => (r <? #|caps|) &&
    match nth_error caps (#|caps| - 1 - r) with Some c => d.(decl_type) == c.(nb_type) | None => false end
  | _ => false
  end.

Definition mvp_ccopyref_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    if (ind.(inductive_mind) == target) && (#|md.(ind_bodies)| <=? ind.(inductive_ind)) then
      (u == mvp_instance md) &&
      match nth_error (mvp_compile D kn target md).(ind_bodies) ind.(inductive_ind) with
      | Some b =>
        let rs := skipn #|md.(ind_params)| pars in
        (pars == mvp_params_at #|md.(ind_params)| #|caps| ++ rs) &&
        (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) &&
        mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps) rs
          (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|caps|)) 0
            (List.rev (subst_instance (mvp_instance md) b.(ind_indices)))) &&
        forallb2 (mvp_ccap_typeb caps) rs (List.rev b.(ind_indices))
      | None => false
      end
    else false
  | _ => false
  end.

Lemma mvp_ccopyref_arg_mb_inv caps ui a p : mvp_ccopyref_arg_mb caps ui a p ->
  ∑ j b rs, a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| #|caps| ++ rs) /\
    #|md.(ind_bodies)| <= j /\ nth_error (mvp_compile D kn target md).(ind_bodies) j = Some b /\
    subst_instance ui p.(decl_type) = tSort b.(ind_sort) /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|caps|)) 0
        (List.rev (subst_instance (mvp_instance md) b.(ind_indices)))) /\
    forallb2 (mvp_ccap_typeb caps) rs (List.rev b.(ind_indices)).
Proof.
  rw /mvp_ccopyref_arg_mb. destruct a as [| | | | | | | | | | [mind j] u pars| | | | | | | | | ]; try discriminate.
  cbn [inductive_mind inductive_ind].
  destruct (mind == target) eqn:e1; [|discriminate]. destruct (#|md.(ind_bodies)| <=? j) eqn:e2; [|discriminate].
  cbn [andb]. destruct (u == mvp_instance md) eqn:e3; [|discriminate]. cbn [andb].
  destruct (nth_error _ j) as [b|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [e4 e5] hc] hty]. exists j, b, (skipn #|md.(ind_params)| pars).
  rw (eqb_eq _ _ e1) (eqb_eq _ _ e3) -(eqb_eq _ _ e4).
  split; [reflexivity|split; [exact (proj1 (Nat.leb_le _ _) e2)|split; [exact hb|split; [exact (eqb_eq _ _ e5)|split; [exact hc|exact hty]]]]].
Qed.

(** The run 9 check, kept under its own name; the current one adds the
    reference to an indexed copy. *)
Definition mvp_arg_s5_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_r9_capb caps ui a p || mvp_copyref_arg_mb #|caps| ui a p || mvp_lamcopyref_arg_mb #|caps| ui a p.

(** Run 11 (C4): a lambda [fun k : A => I_j params rs] over a reference to
    an indexed copy, each index a variable of [params ,,, captures ,, k : A]
    other than [k] (so a capture, read one binder lower by
    [mvp_lccap_typeb]).  The lambda conditions are those of
    [mvp_lamcopyref_arg_mb]; the index check is that of
    [mvp_ccopyref_arg_mb] under the binder. *)
(** Run 27: [mvp_wfct] moved here (used by the C3 arm of [mvp_lccap_typeb]). *)
Fixpoint mvp_wfct (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => mvp_wfct k A && mvp_wfct (S k) B
  | tInd ind _ args => negb (ind.(inductive_mind) == target) && forallb (mvp_wfct k) args
  | tConst c _ => negb (c == target)
  | _ => false
  end.

Definition mvp_lccap_typeb (A : term) (caps : list nested_binder) (r : term) (d : context_decl) : bool :=
  match r with
  | tRel (S r) => mvp_ccap_typeb caps (tRel r) d
  | tRel 0 => mvp_cx && mvp_wfct 0 A && (d.(decl_type) == A)
  | _ => false
  end.
(** Run 26 (C3): at [mvp_cx] the index may also be the lambda's own
    variable [tRel 0], whose index binder must then be the lambda domain
    [A] (closed, so this is the binder [mvp_cap_binders_lam] gives the
    capture [0]).  Run 27: [A] must moreover be in the closed,
    target-free domain fragment [mvp_wfct 0] (decidable; the τ side reads
    the lambda variable in the target-free part of the target genv).  At [mvp_cx = false] this arm is [false]: the gate is the
    run 11 one. *)

Definition mvp_lamccopyref_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    (sA' == sA) && (sS' == sS) && (A' == A) && (b' == b) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A && mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && (sS == Sort.super b) &&
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) &&
    match nth_error (mvp_compile D kn target md).(ind_bodies) ind.(inductive_ind) with
    | Some bd =>
      let rs := skipn #|md.(ind_params)| pars in
      (bd.(ind_sort) == b) &&
      (pars == mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs) &&
      mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
        (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
          (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) &&
      forallb2 (mvp_lccap_typeb A caps) rs (List.rev bd.(ind_indices))
    | None => false
    end
  | _, _ => false
  end.

Lemma mvp_lamccopyref_arg_mb_inv caps ui a p : mvp_lamccopyref_arg_mb caps ui a p = true ->
  ∑ na na' sA b j bd A rs,
    a = tLambda na sA (Sort.super b) A (tSort b)
          (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\ mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error (mvp_compile D kn target md).(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lccap_typeb A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rw /mvp_lamccopyref_arg_mb. destruct a; try by []. destruct a2; try by []. destruct a3; try by [].
  destruct (subst_instance ui (decl_type p)) eqn:ep; try by []. destruct t2; try by [].
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hcu] hfree] hcl] hck] e6] e7] e8] e9] hle] h].
  move/Nat.leb_le: hle => hle.
  apply eqb_eq in e1, e2, e3, e4, e5, e6, e7, e8, e9. destruct ind as [mi j]. cbn in e8, hle. subst.
  move: h. change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies (mvp_compile D kn target md)) j) as [bd|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [e10 e11] hrel] hty]. apply eqb_eq in e10, e11.
  eexists _, _, _, _, j, bd, _, (skipn #|md.(ind_params)| args). rw -e11.
  repeat split; try eassumption; reflexivity.
Qed.

(** The run 10 check, kept under its own name; the current one adds the
    lambda over a reference to an indexed copy (run 11, C4). *)
Definition mvp_arg_r10_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_s5_capb caps ui a p || mvp_ccopyref_arg_mb caps ui a p.

(** The run 11 to run 14 check, kept under its own name. *)
Definition mvp_arg_r14_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_r10_capb caps ui a p || mvp_lamccopyref_arg_mb caps ui a p.

(** Run 15 (K'): an OPAQUE key argument [a] (for instance
    [fun j => match j with O => I_j | S _ => nat end]) whose only block
    references are direct references [H] to an index-free original body
    [I_j] at the block parameters.  The untrusted abstraction [mvp_habs]
    proposes [a0] with [a = a0{0 := H}] (checked syntactically); [a0] must
    be closed under the hole variable, universe-free, and checked by the
    extended inference [mvp_check_x] in the earlier declarations [D] under
    the hole [x : Type_b] ([b] the body sort, closed: [mvp_sort_free]),
    against the container parameter's type read at [ui], itself closed.
    Restrictions: a single body [j] per argument, closed (block-parameter
    free) abstracted term, closed sorts in [a0]. *)
Definition mvp_hole_ref (m j : nat) : term :=
  tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| m).

Definition mvp_hole_arg_at (m : nat) (ui : Instance.t) (a : term) (p : context_decl) (j : nat) (b : one_inductive_body) : bool :=
  let a0 := mvp_habs (mvp_hole_ref m j) 0 a in
  (subst [mvp_hole_ref m j] 0 a0 == a) && closedn 1 a0 && closedu 0 a0 &&
  is_nil b.(ind_indices) && mvp_sort_free b.(ind_sort) &&
  closedn 0 (subst_instance ui p.(decl_type)) && closedu 0 (subst_instance ui p.(decl_type)) &&
  mvp_check_x (lookup_global D) mvp_mono_inst mvp_sort_free [mvp_hole_decl b.(ind_sort)] a0
    (lift0 1 (subst_instance ui p.(decl_type))).

Definition mvp_hole_arg_mb (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  existsb (fun j => match nth_error md.(ind_bodies) j with
    | Some b => mvp_hole_arg_at m ui a p j b
    | None => false end) (seq 0 #|md.(ind_bodies)|).

Lemma mvp_hole_arg_mb_inv m ui a p : mvp_hole_arg_mb m ui a p = true ->
  ∑ j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref m j] 0 a0 /\
    closedn 1 a0 /\ closedu 0 a0 /\ b.(ind_indices) = [] /\ mvp_sort_free b.(ind_sort) /\
    closedn 0 (subst_instance ui p.(decl_type)) /\ closedu 0 (subst_instance ui p.(decl_type)) /\
    mvp_check_x (lookup_global D) mvp_mono_inst mvp_sort_free [mvp_hole_decl b.(ind_sort)] a0
      (lift0 1 (subst_instance ui p.(decl_type))).
Proof.
  rw /mvp_hole_arg_mb. intros h.
  have [j _ hj] : { j : nat & In j (seq 0 #|md.(ind_bodies)|) & (match nth_error md.(ind_bodies) j with
    | Some b => mvp_hole_arg_at m ui a p j b | None => false end) = true }.
  { move: h. generalize (seq 0 #|md.(ind_bodies)|). intros l h.
    induction l as [|x l ih]; cbn [existsb] in h; [discriminate|].
    move: h. set (f := match nth_error md.(ind_bodies) x with Some b => _ | None => false end).
    destruct f eqn:hx; intros h.
    - exists x; [now left|exact hx].
    - destruct (ih h) as [y hy hy']. exists y; [now right|exact hy']. }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|discriminate].
  move: hj. rw /mvp_hole_arg_at. set (a0 := mvp_habs _ 0 a).
  move/andP => [/andP [/andP [/andP [/andP [/andP [/andP [e c1] c2] hi] hs] c3] c4] hc].
  apply eqb_eq in e. exists j, b, a0. repeat split; try assumption.
  - by rw e.
  - by destruct (ind_indices b).
Qed.

(** Run 18 (M3b stage 2): the hole arm open in the block parameters and the
    captures.  The abstracted key [a0] lives in the context of the key
    arguments (the block parameters, then the capture telescope) extended by
    the hole; that context is checked well formed in [D] ([mvp_wfctx_l]),
    made of universe-closed assumptions, and [a0] is checked there by
    [mvp_check_x].  The container parameter type read at [ui] is closed,
    universe-closed and inferred in [D] (so it is free of the block).  The
    hole reference [mvp_hole_ref #|caps| j] is the direct reference at the
    block parameters, as for the run 15 arm. *)
Definition mvp_hole_pctx (caps : list nested_binder) : context :=
  md.(ind_params) ,,, nested_binders_context caps.

Definition mvp_hole_arg_p_at (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) (j : nat) (b : one_inductive_body) : bool :=
  let H := mvp_hole_ref #|caps| j in
  let Γ := mvp_hole_pctx caps in
  let T := subst_instance ui p.(decl_type) in
  let a0 := mvp_habs H 0 a in
  (* Run 19: written with [if] (the unfolding of the [&&] chain, see
     [mvp_hole_arg_p_at_andb]) so that [vm_compute] stops at the first
     failing check instead of evaluating every conjunct. *)
  if (subst [H] 0 a0 == a) then if closedu 0 a0 then
  if is_nil b.(ind_indices) then if mvp_sort_free b.(ind_sort) then
  if closedn 0 T then if closedu 0 T then
  if forallb is_assumption Γ then if forallb (fun d => closedu 0 d.(decl_type)) Γ then
  if isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free [] T) then
  if mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] Γ then
  mvp_check_x (lookup_global D) mvp_mono_inst mvp_sort_free (Γ ,, mvp_hole_decl b.(ind_sort)) a0 (lift0 1 T)
  else false else false else false else false else false else false else false else false else false else false.

Lemma mvp_hole_arg_p_at_andb caps ui a p j b : mvp_hole_arg_p_at caps ui a p j b =
  let H := mvp_hole_ref #|caps| j in
  let Γ := mvp_hole_pctx caps in
  let T := subst_instance ui p.(decl_type) in
  let a0 := mvp_habs H 0 a in
  (subst [H] 0 a0 == a) && closedu 0 a0 &&
  is_nil b.(ind_indices) && mvp_sort_free b.(ind_sort) &&
  closedn 0 T && closedu 0 T &&
  isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free [] T) &&
  forallb is_assumption Γ && forallb (fun d => closedu 0 d.(decl_type)) Γ &&
  mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] Γ &&
  mvp_check_x (lookup_global D) mvp_mono_inst mvp_sort_free (Γ ,, mvp_hole_decl b.(ind_sort)) a0 (lift0 1 T).
Proof.
  rw /mvp_hole_arg_p_at /=.
  destruct (_ == a), (closedu 0 _), (is_nil _), (mvp_sort_free _), (closedn 0 _), (closedu 0 (subst_instance ui _)),
    (isSome _), (forallb is_assumption _), (forallb _ (mvp_hole_pctx caps)), (mvp_wfctx_l _ _ _ _ _); reflexivity.
Qed.

Definition mvp_hole_arg_p_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  existsb (fun j => match nth_error md.(ind_bodies) j with
    | Some b => mvp_hole_arg_p_at caps ui a p j b
    | None => false end) (seq 0 #|md.(ind_bodies)|).

Lemma mvp_hole_arg_p_mb_inv caps ui a p : mvp_hole_arg_p_mb caps ui a p = true ->
  ∑ j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref #|caps| j] 0 a0 /\
    closedu 0 a0 /\ b.(ind_indices) = [] /\ mvp_sort_free b.(ind_sort) /\
    closedn 0 (subst_instance ui p.(decl_type)) /\ closedu 0 (subst_instance ui p.(decl_type)) /\
    isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free [] (subst_instance ui p.(decl_type))) /\
    forallb is_assumption (mvp_hole_pctx caps) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps) /\
    mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] (mvp_hole_pctx caps) /\
    mvp_check_x (lookup_global D) mvp_mono_inst mvp_sort_free (mvp_hole_pctx caps ,, mvp_hole_decl b.(ind_sort)) a0
      (lift0 1 (subst_instance ui p.(decl_type))).
Proof.
  rw /mvp_hole_arg_p_mb. intros h.
  have [j _ hj] : { j : nat & In j (seq 0 #|md.(ind_bodies)|) & (match nth_error md.(ind_bodies) j with
    | Some b => mvp_hole_arg_p_at caps ui a p j b | None => false end) = true }.
  { move: h. generalize (seq 0 #|md.(ind_bodies)|). intros l h.
    induction l as [|x l ih]; cbn [existsb] in h; [discriminate|].
    move: h. set (f := match nth_error md.(ind_bodies) x with Some b => _ | None => false end).
    destruct f eqn:hx; intros h.
    - exists x; [now left|exact hx].
    - destruct (ih h) as [y hy hy']. exists y; [now right|exact hy']. }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|discriminate].
  move: hj. rw mvp_hole_arg_p_at_andb /=. set (a0 := mvp_habs _ 0 a).
  move/andP => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e cu] hi] hs] cT] cuT] hT] ha] hcu] hw] hc].
  apply eqb_eq in e. exists j, b, a0. repeat split; try assumption.
  - by rw e.
  - by destruct (ind_indices b).
Qed.


(** Run 21 (ruling 3): an open key argument with no block occurrence.  It
    lives in the context of the key arguments (the block parameters, then
    the capture telescope), checked well formed in [D] and made of
    universe-closed assumptions; the argument is checked there by
    [mvp_check_x] against the container parameter type read at [ui], which
    is closed, universe-closed and inferred in [D].  Read only when
    [mvp_kx] is set ([mvp_hole_x_mb]). *)
Definition mvp_open_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  let Γ := mvp_hole_pctx caps in
  let T := subst_instance ui p.(decl_type) in
  if closedu 0 a then if closedn 0 T then if closedu 0 T then
  if forallb is_assumption Γ then if forallb (fun d => closedu 0 d.(decl_type)) Γ then
  if isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free [] T) then
  if mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] Γ then
  mvp_check_x (lookup_global D) mvp_mono_inst mvp_sort_free Γ a T
  else false else false else false else false else false else false else false.

Lemma mvp_open_arg_mb_inv caps ui a p : mvp_open_arg_mb caps ui a p = true ->
  closedu 0 a /\
  closedn 0 (subst_instance ui p.(decl_type)) /\ closedu 0 (subst_instance ui p.(decl_type)) /\
  isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free [] (subst_instance ui p.(decl_type))) /\
  forallb is_assumption (mvp_hole_pctx caps) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps) /\
  mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] (mvp_hole_pctx caps) /\
  mvp_check_x (lookup_global D) mvp_mono_inst mvp_sort_free (mvp_hole_pctx caps) a (subst_instance ui p.(decl_type)).
Proof.
  rw /mvp_open_arg_mb.
  repeat match goal with |- context [if ?b then _ else _] => let e := fresh "e" in destruct b eqn:e end;
    try discriminate.
  intros h. repeat split; assumption.
Qed.

(** Both hole arms, and (run 21, under [mvp_kx]) the open arm. *)
Definition mvp_hole_x_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  if mvp_hole_arg_mb #|caps| ui a p then true else
  if mvp_hx then (if mvp_hole_arg_p_mb caps ui a p then true else mvp_kx && mvp_open_arg_mb caps ui a p) else false.

Lemma mvp_hole_x_mb_orb caps ui a p : mvp_hole_x_mb caps ui a p =
  mvp_hole_arg_mb #|caps| ui a p || mvp_hx && (mvp_hole_arg_p_mb caps ui a p || mvp_kx && mvp_open_arg_mb caps ui a p).
Proof. rw /mvp_hole_x_mb. by destruct (mvp_hole_arg_mb _ _ _ _), mvp_hx, (mvp_hole_arg_p_mb _ _ _ _). Qed.

(** Without [mvp_kx], the run-18 reading. *)
Lemma mvp_hole_x_mb_nokx caps ui a p : mvp_kx = false -> mvp_hole_x_mb caps ui a p =
  mvp_hole_arg_mb #|caps| ui a p || mvp_hx && mvp_hole_arg_p_mb caps ui a p.
Proof. move=> e. rw mvp_hole_x_mb_orb e. by rw orb_false_r. Qed.

(** Run 16 (table): a reduction certificate [c] of the copy-field table,
    checked on a key-specialised fixed field [t] with reduct [t'].  The
    target occurrence is abstracted to a hole ([mvp_habs] is untrusted, the
    round trip is checked), the abstracted term is inferred in [D] under the
    hole binder, and the certificate is replayed there.  Restricted to blocks
    without parameters and index-free hole bodies. *)
Definition mvp_tbl_red_at (c : NestedMvpNorm.mvp_nc) (t t' : term) (j : nat) (b : one_inductive_body) : bool :=
  let H := mvp_hole_ref 0 j in
  let t0 := mvp_habs H 0 t in
  is_nil md.(ind_params) && (subst [H] 0 t0 == t) && closedn 1 t0 && closedu 0 t0 &&
  is_nil b.(ind_indices) && mvp_sort_free b.(ind_sort) &&
  isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free [mvp_hole_decl b.(ind_sort)] t0) &&
  match NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) c t0 with
  | Some t0' => (subst [H] 0 t0' == t') && closedu 0 t0'
  | None => false end.

Definition mvp_tbl_redb (c : NestedMvpNorm.mvp_nc) (t t' : term) : bool :=
  existsb (fun j => match nth_error md.(ind_bodies) j with
    | Some b => mvp_tbl_red_at c t t' j b
    | None => false end) (seq 0 #|md.(ind_bodies)|).

(** The reduction oracle read by the model certificate: only fields with a
    table entry; [false] at the empty table. *)
Definition mvp_nokb (t t' : term) : bool :=
  match mvp_ftcert t with Some c => mvp_tbl_redb c t t' | None => false end.

Lemma mvp_nokb_nil t t' : mvp_ftl = [] -> mvp_nokb t t' = false.
Proof. rw /mvp_nokb /mvp_ftcert. by move=> ->. Qed.

(** The gate conjunct: every table entry that reduces is checked. *)
Definition mvp_tbl_okb : bool :=
  forallb (fun p => match NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) p.2 p.1 with
    | Some t' => mvp_tbl_redb p.2 p.1 t'
    | None => true end) mvp_ftl.

Lemma mvp_tbl_okb_nil (hft : mvp_ftl = []) : mvp_tbl_okb.
Proof. by rw /mvp_tbl_okb hft. Qed.

Lemma mvp_tbl_okb_nokb t c t' : mvp_tbl_okb -> mvp_ftcert t = Some c ->
  NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) c t = Some t' -> mvp_nokb t t'.
Proof.
  rw /mvp_tbl_okb /mvp_nokb /mvp_ftcert. intros hok.
  destruct (find (fun p => p.1 == t) mvp_ftl) as [[t1 c1]|] eqn:hf; [|discriminate].
  cbn. intros [= <-] hr.
  have hin := find_some _ _ hf. destruct hin as [hin e]. cbn in e. apply eqb_eq in e. subst t1.
  have := proj1 (forallb_forall _ _) hok _ hin. cbn. by rw hr.
Qed.

Lemma mvp_tbl_redb_inv c t t' : mvp_tbl_redb c t t' = true ->
  ∑ j b t0 t0', nth_error md.(ind_bodies) j = Some b /\ md.(ind_params) = [] /\
    t = subst [mvp_hole_ref 0 j] 0 t0 /\ t' = subst [mvp_hole_ref 0 j] 0 t0' /\
    closedn 1 t0 /\ closedu 0 t0 /\ closedu 0 t0' /\ b.(ind_indices) = [] /\ mvp_sort_free b.(ind_sort) /\
    (exists T, mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free [mvp_hole_decl b.(ind_sort)] t0 = Some T) /\
    NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) c t0 = Some t0'.
Proof.
  rw /mvp_tbl_redb. intros h.
  have [j _ hj] : { j : nat & In j (seq 0 #|md.(ind_bodies)|) & (match nth_error md.(ind_bodies) j with
    | Some b => mvp_tbl_red_at c t t' j b | None => false end) = true }.
  { move: h. generalize (seq 0 #|md.(ind_bodies)|). intros l h.
    induction l as [|x l ih]; cbn [existsb] in h; [discriminate|].
    move: h. set (f := match nth_error md.(ind_bodies) x with Some b => _ | None => false end).
    destruct f eqn:hx; intros h.
    - exists x; [now left|exact hx].
    - destruct (ih h) as [y hy hy']. exists y; [now right|exact hy']. }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|discriminate].
  move: hj. rw /mvp_tbl_red_at. set (t0 := mvp_habs _ 0 t).
  destruct (mvp_infer_xa _ _ _ _ t0) as [T|] eqn:hT; [|by rw !andb_false_r andb_false_l].
  destruct (NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) _ c t0) as [t0'|] eqn:hr; [|by rw andb_false_r].
  move/andP => [/andP [/andP [/andP [/andP [/andP [/andP [hp e] c1] c2] hi] hs] _] /andP [e' c3]].
  apply eqb_eq in e. apply eqb_eq in e'. exists j, b, t0, t0'. repeat split; try assumption.
  - by destruct (ind_params md).
  - by rw e.
  - by rw e'.
  - by destruct (ind_indices b).
  - by exists T.
Qed.

(** Run 17 (M3a): the replay of a table certificate on a field that is open
    in the earlier fields.  [Dl] lists the domain entries of the earlier
    fields and of the captures, innermost first (the [fd ++ cd] of
    [mvp_beta_fieldsb]).  Its longest prefix of closed, target-free,
    universe-free entries of the [mvp_wfc] fragment ([mvp_dpre]) is read as
    an assumption context ([mvp_dctx], sorts inferred, untrusted, checked by
    [mvp_wfctx_l]); the abstracted field is inferred under that context plus
    the hole binder, and the certificate is replayed there. *)
(* [mvp_wfct]: defined above [mvp_lccap_typeb] (run 27). *)

Definition mvp_dok (B : term) : bool := mvp_wfct 0 B && closedu 0 B.

Fixpoint mvp_dpre (Dl : list term) : list term :=
  match Dl with
  | [] => []
  | B :: Dl' => if mvp_dok B then B :: mvp_dpre Dl' else []
  end.

Fixpoint mvp_dctx (Dl : list term) : context :=
  match Dl with
  | [] => []
  | B :: Dl' =>
    let Γ' := mvp_dctx Dl' in
    match mvp_infer_l (lookup_global D) mvp_mono_inst mvp_sort_free Γ' B with
    | Some (tSort s) => vass {| binder_name := nAnon; binder_relevance := relevance_of_sort s |} s B :: Γ'
    | _ => vass mvp_hole_name Sort.type0 B :: Γ'
    end
  end.

Lemma mvp_dctx_nth Dl : forall i d, nth_error (mvp_dctx Dl) i = Some d ->
  d.(decl_body) = None /\ nth_error Dl i = Some d.(decl_type).
Proof.
  induction Dl as [|B Dl IH]; intros i d; cbn; [by destruct i|].
  destruct (mvp_infer_l _ _ _ _ B) as [[]|]; destruct i as [|i]; cbn; try (intros [= <-]; by split); apply IH.
Qed.

Lemma mvp_dctx_length Dl : #|mvp_dctx Dl| = #|Dl|.
Proof.
  induction Dl as [|B Dl IH]; cbn; [done|].
  destruct (mvp_infer_l _ _ _ _ B) as [[]|]; cbn; by rw IH.
Qed.

Lemma mvp_dpre_nth Dl : forall i B, nth_error (mvp_dpre Dl) i = Some B ->
  nth_error Dl i = Some B /\ mvp_dok B.
Proof.
  induction Dl as [|B0 Dl IH]; intros i B; cbn; [by destruct i|].
  destruct (mvp_dok B0) eqn:hd; [|by destruct i]. destruct i as [|i]; cbn; [intros [= <-]; by split|apply IH].
Qed.

Definition mvp_tbl_dred_at (Dl : list term) (c : NestedMvpNorm.mvp_nc) (t t' : term) (j : nat) (b : one_inductive_body) : bool :=
  let H := mvp_hole_ref 0 j in
  let t0 := mvp_habs H 0 t in
  let Γd := mvp_dctx (mvp_dpre Dl) in
  is_nil md.(ind_params) && (subst [H] 0 t0 == t) && closedu 0 t0 &&
  is_nil b.(ind_indices) && mvp_sort_free b.(ind_sort) &&
  mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] Γd &&
  isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free (Γd ,, mvp_hole_decl b.(ind_sort)) t0) &&
  match NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) c t0 with
  | Some t0' => (subst [H] 0 t0' == t') && closedu 0 t0'
  | None => false end.

Definition mvp_tbl_dredb (Dl : list term) (c : NestedMvpNorm.mvp_nc) (t t' : term) : bool :=
  existsb (fun j => match nth_error md.(ind_bodies) j with
    | Some b => mvp_tbl_dred_at Dl c t t' j b
    | None => false end) (seq 0 #|md.(ind_bodies)|).

(** Run 18 (M3b stage 2): the replay with block parameters.  The field
    lives under the parameters, then the domain entries [Dl] (captures and
    earlier fields, innermost first); all of [Dl] must be in the closed
    prefix, the hole stands for the direct reference at the parameters
    [mvp_hole_ref #|Dl| j], and the certificate is replayed under
    [params ,,, Γd ,, hole], a context checked well formed in [D]. *)
Definition mvp_tbl_dpred_at (Dl : list term) (c : NestedMvpNorm.mvp_nc) (t t' : term) (j : nat) (b : one_inductive_body) : bool :=
  let H := mvp_hole_ref #|Dl| j in
  let t0 := mvp_habs H 0 t in
  let Γd := md.(ind_params) ,,, mvp_dctx (mvp_dpre Dl) in
  (#|mvp_dpre Dl| == #|Dl|) && (subst [H] 0 t0 == t) && closedu 0 t0 &&
  is_nil b.(ind_indices) && mvp_sort_free b.(ind_sort) &&
  forallb is_assumption md.(ind_params) && forallb (fun d => closedu 0 d.(decl_type)) md.(ind_params) &&
  mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] Γd &&
  isSome (mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free (Γd ,, mvp_hole_decl b.(ind_sort)) t0) &&
  match NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) c t0 with
  | Some t0' => (subst [H] 0 t0' == t') && closedu 0 t0'
  | None => false end.

Definition mvp_tbl_dpredb (Dl : list term) (c : NestedMvpNorm.mvp_nc) (t t' : term) : bool :=
  existsb (fun j => match nth_error md.(ind_bodies) j with
    | Some b => mvp_tbl_dpred_at Dl c t t' j b
    | None => false end) (seq 0 #|md.(ind_bodies)|).

Lemma mvp_tbl_dpredb_inv Dl c t t' : mvp_tbl_dpredb Dl c t t' = true ->
  ∑ j b t0 t0', nth_error md.(ind_bodies) j = Some b /\ #|mvp_dpre Dl| = #|Dl| /\
    t = subst [mvp_hole_ref #|Dl| j] 0 t0 /\ t' = subst [mvp_hole_ref #|Dl| j] 0 t0' /\
    closedu 0 t0 /\ closedu 0 t0' /\ b.(ind_indices) = [] /\ mvp_sort_free b.(ind_sort) /\
    forallb is_assumption md.(ind_params) /\ forallb (fun d => closedu 0 d.(decl_type)) md.(ind_params) /\
    mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] (md.(ind_params) ,,, mvp_dctx (mvp_dpre Dl)) /\
    (exists T, mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free
       ((md.(ind_params) ,,, mvp_dctx (mvp_dpre Dl)) ,, mvp_hole_decl b.(ind_sort)) t0 = Some T) /\
    NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) c t0 = Some t0'.
Proof.
  rw /mvp_tbl_dpredb. intros h.
  have [j _ hj] : { j : nat & In j (seq 0 #|md.(ind_bodies)|) & (match nth_error md.(ind_bodies) j with
    | Some b => mvp_tbl_dpred_at Dl c t t' j b | None => false end) = true }.
  { move: h. generalize (seq 0 #|md.(ind_bodies)|). intros l h.
    induction l as [|x l ih]; cbn [existsb] in h; [discriminate|].
    move: h. set (f := match nth_error md.(ind_bodies) x with Some b => _ | None => false end).
    destruct f eqn:hx; intros h.
    - exists x; [now left|exact hx].
    - destruct (ih h) as [y hy hy']. exists y; [now right|exact hy']. }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|discriminate].
  move: hj. rw /mvp_tbl_dpred_at. set (t0 := mvp_habs _ 0 t).
  destruct (mvp_infer_xa _ _ _ _ t0) as [T|] eqn:hT; [|by rw !andb_false_r andb_false_l].
  destruct (NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) _ c t0) as [t0'|] eqn:hr; [|by rw andb_false_r].
  move/andP => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hl e] c2] hi] hs] ha] hcu] hw] _] /andP [e' c3]].
  apply eqb_eq in e. apply eqb_eq in e'. apply eqb_eq in hl. exists j, b, t0, t0'. repeat split; try assumption.
  - by rw e.
  - by rw e'.
  - by destruct (ind_indices b).
  - by exists T.
Qed.

(** The run 17 oracle, kept under its own name: the run 16 replay (under
    the hole alone) or the replay under the earlier-field context. *)
Definition mvp_nokdb_r17 (Dl : list term) (t t' : term) : bool :=
  match mvp_ftcert t with Some c => mvp_tbl_redb c t t' || mvp_tbl_dredb Dl c t t' | None => false end.

(** Run 18: the oracle read by the model certificate, with the replay
    under the block parameters added. *)
Definition mvp_nokdb (Dl : list term) (t t' : term) : bool :=
  match mvp_ftcert t with
  | Some c => if mvp_tbl_redb c t t' then true else if mvp_tbl_dredb Dl c t t' then true
              else if mvp_hx then mvp_tbl_dpredb Dl c t t' else false
  | None => false end.

(** Run 19: the boolean ([||]/[&&]) reading of the lazy definition. *)
Lemma mvp_nokdb_orb Dl t t' : mvp_nokdb Dl t t' =
  match mvp_ftcert t with Some c => mvp_tbl_redb c t t' || mvp_tbl_dredb Dl c t t' || mvp_hx && mvp_tbl_dpredb Dl c t t' | None => false end.
Proof. rw /mvp_nokdb. destruct (mvp_ftcert t); [|done]. by case: (mvp_tbl_redb _ _ _); case: (mvp_tbl_dredb _ _ _ _). Qed.

Lemma mvp_nokdb_of_r17 Dl t t' : mvp_nokdb_r17 Dl t t' -> mvp_nokdb Dl t t'.
Proof.
  rw /mvp_nokdb_r17 /mvp_nokdb. destruct (mvp_ftcert t); [|done].
  by case: (mvp_tbl_redb _ _ _); case: (mvp_tbl_dredb _ _ _ _).
Qed.

(** Run 19: with the mode switch off, the oracle is the run 17 one. *)
Lemma mvp_nokdb_off Dl t t' : mvp_hx = false -> mvp_nokdb Dl t t' = mvp_nokdb_r17 Dl t t'.
Proof.
  move=> e. rw /mvp_nokdb /mvp_nokdb_r17 e. destruct (mvp_ftcert t); [|done].
  by case: (mvp_tbl_redb _ _ _); case: (mvp_tbl_dredb _ _ _ _).
Qed.

Lemma mvp_nokdb_of_nokb Dl t t' : mvp_nokb t t' -> mvp_nokdb Dl t t'.
Proof. rw /mvp_nokb /mvp_nokdb. destruct (mvp_ftcert t); [|done]. by move=> ->. Qed.

Lemma mvp_tbl_dredb_inv Dl c t t' : mvp_tbl_dredb Dl c t t' = true ->
  ∑ j b t0 t0', nth_error md.(ind_bodies) j = Some b /\ md.(ind_params) = [] /\
    t = subst [mvp_hole_ref 0 j] 0 t0 /\ t' = subst [mvp_hole_ref 0 j] 0 t0' /\
    closedu 0 t0 /\ closedu 0 t0' /\ b.(ind_indices) = [] /\ mvp_sort_free b.(ind_sort) /\
    mvp_wfctx_l (lookup_global D) mvp_mono_inst mvp_sort_free [] (mvp_dctx (mvp_dpre Dl)) /\
    (exists T, mvp_infer_xa (lookup_global D) mvp_mono_inst mvp_sort_free
       (mvp_dctx (mvp_dpre Dl) ,, mvp_hole_decl b.(ind_sort)) t0 = Some T) /\
    NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global D) c t0 = Some t0'.
Proof.
  rw /mvp_tbl_dredb. intros h.
  have [j _ hj] : { j : nat & In j (seq 0 #|md.(ind_bodies)|) & (match nth_error md.(ind_bodies) j with
    | Some b => mvp_tbl_dred_at Dl c t t' j b | None => false end) = true }.
  { move: h. generalize (seq 0 #|md.(ind_bodies)|). intros l h.
    induction l as [|x l ih]; cbn [existsb] in h; [discriminate|].
    move: h. set (f := match nth_error md.(ind_bodies) x with Some b => _ | None => false end).
    destruct f eqn:hx; intros h.
    - exists x; [now left|exact hx].
    - destruct (ih h) as [y hy hy']. exists y; [now right|exact hy']. }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|discriminate].
  move: hj. rw /mvp_tbl_dred_at. set (t0 := mvp_habs _ 0 t).
  destruct (mvp_infer_xa _ _ _ _ t0) as [T|] eqn:hT; [|by rw !andb_false_r andb_false_l].
  destruct (NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) _ c t0) as [t0'|] eqn:hr; [|by rw andb_false_r].
  move/andP => [/andP [/andP [/andP [/andP [/andP [/andP [hp e] c2] hi] hs] hw] _] /andP [e' c3]].
  apply eqb_eq in e. apply eqb_eq in e'. exists j, b, t0, t0'. repeat split; try assumption.
  - by destruct (ind_params md).
  - by rw e.
  - by rw e'.
  - by destruct (ind_indices b).
  - by exists T.
Qed.

(** The run 15 to run 17 check, kept under its own name. *)
Definition mvp_arg_r17_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_r14_capb caps ui a p || mvp_hole_arg_mb #|caps| ui a p.

(** Run 18: the parameter-open hole arm added ([mvp_hole_x_mb]). *)
(** Run 30 (S2): a key argument that is a lifted reference to the block,
    [tUp s1 s2 (tInd target ..)] (at least one lift), checked against the
    instantiated parameter type by [mvp_clam0_mb].  Behind the switch
    [mvp_ssw]. *)
(** Run 35: when [mvp_clam0_mb] refuses and the switch [o] is set (the
    caller passes [mvp_ox]) the leaf with widened index arguments
    [mvp_clam0_ib] is tried.  A flag-free dispatcher with an explicit
    boolean; at [o = false] it is [mvp_clam0_mb] ([mvp_clam0_wb_off]). *)
Definition mvp_clam0_wb (o : bool) (caps : list nested_binder) (a T : term) : bool :=
  if mvp_clam0_mb caps a T then true else if o then mvp_clam0_ib caps a T else false.

Lemma mvp_clam0_wb_off caps a T : mvp_clam0_wb false caps a T = mvp_clam0_mb caps a T.
Proof. rw /mvp_clam0_wb. destruct (mvp_clam0_mb caps a T); reflexivity. Qed.

Lemma mvp_clam0_wb_of_mb o caps a T : mvp_clam0_mb caps a T = true -> mvp_clam0_wb o caps a T = true.
Proof. rw /mvp_clam0_wb. intros ->. reflexivity. Qed.

Lemma mvp_clam0_wb_mono o caps a T : mvp_clam0_wb false caps a T = true -> mvp_clam0_wb o caps a T = true.
Proof. rw mvp_clam0_wb_off. exact (mvp_clam0_wb_of_mb o caps a T). Qed.

Lemma mvp_clam0_wbP o caps a T : mvp_clam0_wb o caps a T = true -> mvp_clamn_spec caps [] a T.
Proof.
  rw /mvp_clam0_wb. destruct (mvp_clam0_mb caps a T) eqn:e.
  - intros _. exact (mvp_clam0_mbP _ _ _ e).
  - destruct o; [|discriminate]. exact (mvp_clam0_ibP _ _ _).
Qed.

Definition mvp_s2_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  if mvp_ssw then (if mvp_noup a then false else mvp_clam0_wb mvp_ox caps a (subst_instance ui p.(decl_type))) else false.

Lemma mvp_s2_arg_mb_noup caps ui a p : mvp_s2_arg_mb caps ui a p = true -> mvp_noup a = false.
Proof. rw /mvp_s2_arg_mb. destruct mvp_ssw; [|discriminate]. by destruct (mvp_noup a). Qed.

Lemma mvp_s2_arg_mb_spec caps ui a p : mvp_s2_arg_mb caps ui a p = true ->
  mvp_clamn_spec caps [] a (subst_instance ui p.(decl_type)).
Proof.
  rw /mvp_s2_arg_mb. destruct mvp_ssw; [|discriminate]. destruct (mvp_noup a); [discriminate|].
  exact (mvp_clam0_wbP _ _ _ _).
Qed.

Lemma mvp_s2_arg_mb_off caps ui a p : mvp_ssw = false -> mvp_s2_arg_mb caps ui a p = false.
Proof. rw /mvp_s2_arg_mb. by move=> ->. Qed.

(** Run 35 (N3): the open argument class at the lift-aware inference.  The
    argument is a term over the block parameters and the captures of its
    key, typed in the environment [D] without the block (so it does not
    mention the block) by the inference up to the copy-side oracle
    [mvp_copy_cv D], at polymorphic instances, against the container
    parameter type read at [ui], which is closed.  It is the run 21 class
    [mvp_open_arg_mb] with [mvp_infer_cv] in place of the monomorphic,
    lift-free [mvp_check_x]: the argument, the parameter type and the
    capture types may contain lifts, polymorphic constants and lambdas;
    their universes are tested by [mvp_levels_xb] against the level set
    of the key.  A separate flag-free function, read only behind the
    switch [mvp_ox] ([mvp_arg_capb]) and only when the three earlier arms
    refuse. *)
Definition mvp_open_arg_ib (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  let Γ := mvp_hole_pctx caps in
  let T := subst_instance ui p.(decl_type) in
  match ue with
  | Some L =>
    if closedu 0 a then if closedn 0 T then if closedu 0 T then
    if forallb is_assumption Γ then if forallb (fun d => closedu 0 d.(decl_type)) Γ then
    if mvp_levels_xb L a then if mvp_levels_xb L T then
    if forallb (fun d => mvp_levels_xb L d.(decl_type)) Γ then
    if mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] Γ then
      match mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] T with
      | Some (tSort s) => mvp_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D) Γ s a T
      | _ => false
      end
    else false else false else false else false else false else false else false else false else false
  | None => false
  end.

Lemma mvp_open_arg_ib_inv caps ui a p : mvp_open_arg_ib caps ui a p = true ->
  { L : LevelSet.t & { s : sort | ue = Some L /\
  closedu 0 a /\
  closedn 0 (subst_instance ui p.(decl_type)) /\ closedu 0 (subst_instance ui p.(decl_type)) /\
  forallb is_assumption (mvp_hole_pctx caps) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps) /\
  mvp_levels_xb L a /\ mvp_levels_xb L (subst_instance ui p.(decl_type)) /\
  forallb (fun d => mvp_levels_xb L d.(decl_type)) (mvp_hole_pctx caps) /\
  mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] (mvp_hole_pctx caps) /\
  mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] (subst_instance ui p.(decl_type)) = Some (tSort s) /\
  mvp_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D) (mvp_hole_pctx caps) s a (subst_instance ui p.(decl_type)) } }.
Proof.
  rw /mvp_open_arg_ib. destruct ue as [L|]; [|discriminate].
  repeat match goal with |- context [if ?b then _ else _] =>
    lazymatch type of b with bool => let e := fresh "e" in destruct b eqn:e end end;
    try discriminate.
  destruct (mvp_infer_cv _ _ _ [] _) as [T0|]; [|intros h; discriminate h].
  destruct T0; try (intros h; discriminate h).
  intros h. exists L. eexists. repeat split; assumption.
Qed.

Lemma mvp_open_arg_ib_none caps ui a p : ue = None -> mvp_open_arg_ib caps ui a p = false.
Proof. rw /mvp_open_arg_ib. by move=> ->. Qed.

(** Run 36 (decision P): the open argument class with the sort [Prop].
    It is [mvp_open_arg_ib] with the level test [mvp_levels_pb] (which also
    accepts [Prop]) in place of [mvp_levels_xb]; it refuses outright when
    the old level test accepts (then [mvp_open_arg_ib] has already given
    the answer, and the inference is not run twice).  Flag-free; read only
    through [mvp_open_arg_wb] below, behind the switch [mvp_px]. *)
Definition mvp_open_arg_pb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  let Γ := mvp_hole_pctx caps in
  let T := subst_instance ui p.(decl_type) in
  match ue with
  | Some L =>
    if closedu 0 a then if closedn 0 T then if closedu 0 T then
    if forallb is_assumption Γ then if forallb (fun d => closedu 0 d.(decl_type)) Γ then
    if (if mvp_levels_xb L a then if mvp_levels_xb L T then forallb (fun d => mvp_levels_xb L d.(decl_type)) Γ
        else false else false) then false else
    if mvp_levels_pb L a then if mvp_levels_pb L T then
    if forallb (fun d => mvp_levels_pb L d.(decl_type)) Γ then
    if mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] Γ then
      match mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] T with
      | Some (tSort s) => mvp_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D) Γ s a T
      | _ => false
      end
    else false else false else false else false else false else false else false else false else false
  | None => false
  end.

(** The dispatcher, with the switch as an explicit boolean (the run 29
    rule: a flag-free function does not read the flag record). *)
Definition mvp_open_arg_wb (b : bool) (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  if mvp_open_arg_ib caps ui a p then true else if b then mvp_open_arg_pb caps ui a p else false.

Lemma mvp_open_arg_wb_false caps ui a p : mvp_open_arg_wb false caps ui a p = mvp_open_arg_ib caps ui a p.
Proof. rw /mvp_open_arg_wb. destruct (mvp_open_arg_ib caps ui a p); reflexivity. Qed.

Lemma mvp_open_arg_wb_mono caps ui a p : mvp_open_arg_wb false caps ui a p = true -> forall b, mvp_open_arg_wb b caps ui a p = true.
Proof. rw /mvp_open_arg_wb. destruct (mvp_open_arg_ib caps ui a p); [reflexivity|discriminate]. Qed.

Lemma mvp_open_arg_wb_none b caps ui a p : ue = None -> mvp_open_arg_wb b caps ui a p = false.
Proof.
  intros e. rw /mvp_open_arg_wb (mvp_open_arg_ib_none caps ui a p e) /mvp_open_arg_pb e.
  destruct b; reflexivity.
Qed.

Lemma mvp_open_arg_pb_inv caps ui a p : mvp_open_arg_pb caps ui a p = true ->
  { L : LevelSet.t & { s : sort | ue = Some L /\
  closedu 0 a /\
  closedn 0 (subst_instance ui p.(decl_type)) /\ closedu 0 (subst_instance ui p.(decl_type)) /\
  forallb is_assumption (mvp_hole_pctx caps) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps) /\
  mvp_levels_pb L a /\ mvp_levels_pb L (subst_instance ui p.(decl_type)) /\
  forallb (fun d => mvp_levels_pb L d.(decl_type)) (mvp_hole_pctx caps) /\
  mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] (mvp_hole_pctx caps) /\
  mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] (subst_instance ui p.(decl_type)) = Some (tSort s) /\
  mvp_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D) (mvp_hole_pctx caps) s a (subst_instance ui p.(decl_type)) } }.
Proof.
  rw /mvp_open_arg_pb. destruct ue as [L|]; [|discriminate].
  repeat match goal with |- context [if ?b then _ else _] =>
    lazymatch type of b with bool => let e := fresh "e" in destruct b eqn:e end end;
    try discriminate.
  destruct (mvp_infer_cv _ _ _ [] _) as [T0|]; [|intros h; discriminate h].
  destruct T0; try (intros h; discriminate h).
  intros h. exists L. eexists. repeat split; assumption.
Qed.

(** The two classes, with the level tests as a disjunction: the old one,
    or (only at [b]) the one that accepts [Prop]. *)
Lemma mvp_open_arg_wb_inv b caps ui a p : mvp_open_arg_wb b caps ui a p = true ->
  { L : LevelSet.t & { s : sort | ue = Some L /\
  closedu 0 a /\
  closedn 0 (subst_instance ui p.(decl_type)) /\ closedu 0 (subst_instance ui p.(decl_type)) /\
  forallb is_assumption (mvp_hole_pctx caps) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps) /\
  ((mvp_levels_xb L a /\ mvp_levels_xb L (subst_instance ui p.(decl_type)) /\
    forallb (fun d => mvp_levels_xb L d.(decl_type)) (mvp_hole_pctx caps)) \/
   (b = true /\ mvp_levels_pb L a /\ mvp_levels_pb L (subst_instance ui p.(decl_type)) /\
    forallb (fun d => mvp_levels_pb L d.(decl_type)) (mvp_hole_pctx caps))) /\
  mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] (mvp_hole_pctx caps) /\
  mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] (subst_instance ui p.(decl_type)) = Some (tSort s) /\
  mvp_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D) (mvp_hole_pctx caps) s a (subst_instance ui p.(decl_type)) } }.
Proof.
  rw /mvp_open_arg_wb. destruct (mvp_open_arg_ib caps ui a p) eqn:hi.
  - intros _. destruct (mvp_open_arg_ib_inv caps ui a p hi) as (L & s & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11).
    exists L, s. repeat (split; [assumption|]). split; [left; repeat split; assumption|]. repeat split; assumption.
  - destruct b; [|discriminate]. intros hp.
    destruct (mvp_open_arg_pb_inv caps ui a p hp) as (L & s & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11).
    exists L, s. repeat (split; [assumption|]). split; [right; repeat split; assumption|]. repeat split; assumption.
Qed.

(** Run 45 (D2, step (d)): the open argument class at the extended oracle.
    [mvp_copy_dv D] is the copy-side oracle with the entries of
    NestedMvpConvD.v ([mvp_cv_d2]: delta-beta, lifts under the arguments of
    an inductive type, and [mvp_cv_upw], a lift of the universe instance
    of an inductive type whose arguments are lifted accordingly).
    [mvp_open_arg_db b] is [mvp_open_arg_ib] at that oracle; the level test
    is the old one or, only at [b], the one that accepts [Prop]
    ([mvp_levels3_xpb]).  Flag-free; read only through [mvp_clamn_arg_db]
    below, behind the switches [mvp_tx] and [mvp_dx], after every earlier
    arm has refused. *)
Definition mvp_copy_dv : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_d2 (lookup_global D) mvp_poly_inst D.

Definition mvp_levels3_xpb (b : bool) (L : LevelSet.t) (a T : term) (Γ : context) : bool :=
  if (if mvp_levels_xb L a then if mvp_levels_xb L T then forallb (fun d => mvp_levels_xb L d.(decl_type)) Γ
      else false else false) then true
  else if b then
    (if mvp_levels_pb L a then if mvp_levels_pb L T then forallb (fun d => mvp_levels_pb L d.(decl_type)) Γ
     else false else false)
  else false.

Lemma mvp_levels3_xpb_inv b L a T Γ : mvp_levels3_xpb b L a T Γ = true ->
  (mvp_levels_xb L a /\ mvp_levels_xb L T /\ forallb (fun d => mvp_levels_xb L d.(decl_type)) Γ) \/
  (b = true /\ mvp_levels_pb L a /\ mvp_levels_pb L T /\ forallb (fun d => mvp_levels_pb L d.(decl_type)) Γ).
Proof.
  rw /mvp_levels3_xpb.
  destruct (mvp_levels_xb L a) eqn:e1; [destruct (mvp_levels_xb L T) eqn:e2;
    [destruct (forallb (fun d => mvp_levels_xb L d.(decl_type)) Γ) eqn:e3|]|].
  1: intros _; left; repeat split; assumption.
  all: destruct b; [|discriminate].
  all: destruct (mvp_levels_pb L a) eqn:e4; [|discriminate].
  all: destruct (mvp_levels_pb L T) eqn:e5; [|discriminate].
  all: intros e6; right; repeat split; assumption.
Qed.

Lemma mvp_levels3_xpb_mono L a T Γ : mvp_levels3_xpb false L a T Γ = true -> forall b, mvp_levels3_xpb b L a T Γ = true.
Proof.
  rw /mvp_levels3_xpb.
  destruct (if mvp_levels_xb L a then if mvp_levels_xb L T then forallb (fun d => mvp_levels_xb L d.(decl_type)) Γ
      else false else false); [reflexivity|discriminate].
Qed.

(** The facts an accepted open argument gives, at an oracle [cv]. *)
Definition mvp_open_arg_spec (cv : context -> Sort.t -> term -> term -> bool) (b : bool)
  (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : Type :=
  { L : LevelSet.t & { s : sort | ue = Some L /\
  closedu 0 a /\
  closedn 0 (subst_instance ui p.(decl_type)) /\ closedu 0 (subst_instance ui p.(decl_type)) /\
  forallb is_assumption (mvp_hole_pctx caps) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps) /\
  ((mvp_levels_xb L a /\ mvp_levels_xb L (subst_instance ui p.(decl_type)) /\
    forallb (fun d => mvp_levels_xb L d.(decl_type)) (mvp_hole_pctx caps)) \/
   (b = true /\ mvp_levels_pb L a /\ mvp_levels_pb L (subst_instance ui p.(decl_type)) /\
    forallb (fun d => mvp_levels_pb L d.(decl_type)) (mvp_hole_pctx caps))) /\
  mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] (mvp_hole_pctx caps) /\
  mvp_infer_cv (lookup_global D) mvp_poly_inst cv [] (subst_instance ui p.(decl_type)) = Some (tSort s) /\
  mvp_check_cvi (lookup_global D) mvp_poly_inst cv (mvp_hole_pctx caps) s a (subst_instance ui p.(decl_type)) } }.

Lemma mvp_open_arg_wb_spec b caps ui a p : mvp_open_arg_wb b caps ui a p = true ->
  mvp_open_arg_spec (mvp_copy_cv D) b caps ui a p.
Proof. exact (mvp_open_arg_wb_inv b caps ui a p). Qed.

Definition mvp_open_arg_db (b : bool) (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  let Γ := mvp_hole_pctx caps in
  let T := subst_instance ui p.(decl_type) in
  match ue with
  | Some L =>
    if closedu 0 a then if closedn 0 T then if closedu 0 T then
    if forallb is_assumption Γ then if forallb (fun d => closedu 0 d.(decl_type)) Γ then
    if mvp_levels3_xpb b L a T Γ then
    if mvp_ctx_check_cv (lookup_global D) mvp_poly_inst mvp_copy_dv [] Γ then
      match mvp_infer_cv (lookup_global D) mvp_poly_inst mvp_copy_dv [] T with
      | Some (tSort s) => mvp_check_cvi (lookup_global D) mvp_poly_inst mvp_copy_dv Γ s a T
      | _ => false
      end
    else false else false else false else false else false else false else false
  | None => false
  end.

Lemma mvp_open_arg_db_inv b caps ui a p : mvp_open_arg_db b caps ui a p = true ->
  mvp_open_arg_spec mvp_copy_dv b caps ui a p.
Proof.
  rw /mvp_open_arg_db /mvp_open_arg_spec. cbv zeta. destruct ue as [L|]; [|discriminate].
  destruct (closedu 0 a) eqn:e1; [|discriminate].
  destruct (closedn 0 (subst_instance ui p.(decl_type))) eqn:e2; [|discriminate].
  destruct (closedu 0 (subst_instance ui p.(decl_type))) eqn:e3; [|discriminate].
  destruct (forallb is_assumption (mvp_hole_pctx caps)) eqn:e4; [|discriminate].
  destruct (forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps)) eqn:e5; [|discriminate].
  destruct (mvp_levels3_xpb b L a _ _) eqn:e6; [|discriminate].
  destruct (mvp_ctx_check_cv _ _ _ [] _) eqn:e7; [|discriminate].
  destruct (mvp_infer_cv _ _ _ [] _) as [T0|] eqn:e8; [|intros h; discriminate h].
  destruct T0; try (intros h; discriminate h).
  intros h. exists L. eexists. repeat (split; [first [reflexivity|assumption]|]).
  split; [exact (mvp_levels3_xpb_inv _ _ _ _ _ e6)|]. repeat split; assumption.
Qed.

Lemma mvp_open_arg_db_none b caps ui a p : ue = None -> mvp_open_arg_db b caps ui a p = false.
Proof. rw /mvp_open_arg_db. by move=> ->. Qed.

Lemma mvp_open_arg_db_mono caps ui a p : mvp_open_arg_db false caps ui a p = true -> forall b, mvp_open_arg_db b caps ui a p = true.
Proof.
  rw /mvp_open_arg_db. cbv zeta. destruct ue as [L|]; [|discriminate].
  destruct (closedu 0 a); [|discriminate].
  destruct (closedn 0 (subst_instance ui p.(decl_type))); [|discriminate].
  destruct (closedu 0 (subst_instance ui p.(decl_type))); [|discriminate].
  destruct (forallb is_assumption (mvp_hole_pctx caps)); [|discriminate].
  destruct (forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx caps)); [|discriminate].
  destruct (mvp_levels3_xpb false L a _ _) eqn:e6; [|discriminate].
  intros h b. rw (mvp_levels3_xpb_mono _ _ _ _ e6 b). exact h.
Qed.

(** Run 39 (D1): a LIFTED reference to a copy,
    [tUp s_m s' (.. (tUp s0 s1 r) ..)], where [r] is accepted by
    [mvp_ccopyref_arg_mb] at the sort [s0] (the copy sort is the innermost
    lift source) and the outermost lift target [s'] is the container
    parameter type [tSort s'] read at [ui].  Every lift is accepted by the
    oracle ([mvp_upb], sound by [mvp_up_sound]); every lift source and
    target passes [mvp_ue_sortb] (free of universe variables and the level
    test, as the lifts of [mvp_clamn_spec]), so it is well formed and the
    instance [ui] does not move the innermost source ([closedu]).  This is the compiled text of a lifted inner
    occurrence ([mvp_rewrap] keeps the lifts around the copy reference).
    [mvp_upc] reads the chain (each lift target is the source of the lift
    above it); [mvp_upc_wb] is generic in the class [f] of the stripped
    reference, so that the [_mt] twin below is the same text.  Read only
    behind the switch [mvp_lx]. *)
Fixpoint mvp_upc (t : term) (s' : sort) : option (sort * term) :=
  match t with
  | tUp s1 s2 b =>
    if s2 == s' then if mvp_upb s1 s2 then if mvp_ue_sortb s1 then if mvp_ue_sortb s2 then mvp_upc b s1
    else None else None else None else None
  | _ => Some (s', t)
  end.

Definition mvp_upc_wb (f : term -> context_decl -> bool) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  if mvp_noup a then false else
  match subst_instance ui p.(decl_type) with
  | tSort s' =>
    match mvp_upc a s' with
    | Some (s0, x) => if closedu 0 (tSort s0) then f x (vass p.(decl_name) p.(decl_sort) (tSort s0)) else false
    | None => false
    end
  | _ => false
  end.

Definition mvp_upcopy_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_upc_wb (mvp_ccopyref_arg_mb caps ui) ui a p.

Lemma mvp_upc_strip t s' s0 x : mvp_upc t s' = Some (s0, x) -> x = mvp_strip_up t /\ mvp_noup x = true.
Proof.
  induction t in s' |- *; cbn [mvp_upc mvp_strip_up]; try (intros [= <- <-]; split; reflexivity).
  case: ifP => // _. case: ifP => // _. case: ifP => // _. case: ifP => // _. exact (IHt _).
Qed.

Lemma mvp_upcopy_arg_mb_inv caps ui a p : mvp_upcopy_arg_mb caps ui a p = true ->
  { s' : sort & { s0 : sort & { x : term |
    mvp_noup a = false /\ subst_instance ui p.(decl_type) = tSort s' /\
    mvp_upc a s' = Some (s0, x) /\ closedu 0 (tSort s0) /\
    mvp_ccopyref_arg_mb caps ui x (vass p.(decl_name) p.(decl_sort) (tSort s0)) = true } } }.
Proof.
  rw /mvp_upcopy_arg_mb /mvp_upc_wb.
  destruct (mvp_noup a) eqn:hn; [discriminate|].
  destruct (subst_instance ui p.(decl_type)) eqn:hT; try discriminate.
  lazymatch type of hT with _ = tSort ?s1 =>
    destruct (mvp_upc a s1) as [[s0 x]|] eqn:hu; [|discriminate];
    destruct (closedu 0 (tSort s0)) eqn:hc; [|discriminate];
    intros h; exists s1, s0, x; repeat split; assumption end.
Qed.

Lemma mvp_upcopy_arg_mb_noup caps ui a p : mvp_upcopy_arg_mb caps ui a p = true -> mvp_noup a = false.
Proof. intros h. destruct (mvp_upcopy_arg_mb_inv caps ui a p h) as (s' & s0 & x & hn & _). exact hn. Qed.

Lemma mvp_upcopy_arg_mb_none caps ui a p : ue = None -> mvp_upcopy_arg_mb caps ui a p = false.
Proof.
  intros e. rw /mvp_upcopy_arg_mb /mvp_upc_wb. destruct a; try reflexivity. cbn [mvp_noup].
  destruct (subst_instance ui p.(decl_type)); try reflexivity. cbn [mvp_upc].
  rw /mvp_ue_sortb e. cbv iota. rw andb_false_r.
  case: (_ == _); [|reflexivity]. case: (mvp_upb _ _); reflexivity.
Qed.

(** Run 45 (D2, step (d)): the last arm of the dispatcher.  The telescope
    class of run 43 first; when it refuses, and only at [dx], the open
    argument class at the extended oracle ([mvp_open_arg_db]).  The
    switches are explicit booleans (flag-free function). *)
Definition mvp_clamn_arg_db (dx px : bool) (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  if mvp_clamn_arg_ib caps ui a p then true else if dx then mvp_open_arg_db px caps ui a p else false.

Lemma mvp_clamn_arg_db_inv dx px caps ui a p : mvp_clamn_arg_db dx px caps ui a p = true ->
  {mvp_clamn_arg_ib caps ui a p = true} + {dx = true /\ mvp_open_arg_db px caps ui a p = true}.
Proof.
  rw /mvp_clamn_arg_db. destruct (mvp_clamn_arg_ib caps ui a p); [left; reflexivity|].
  destruct dx; [|discriminate]. intros h. right. split; [reflexivity|exact h].
Qed.

Lemma mvp_clamn_arg_db_off px caps ui a p : mvp_clamn_arg_db false px caps ui a p = mvp_clamn_arg_ib caps ui a p.
Proof. rw /mvp_clamn_arg_db. destruct (mvp_clamn_arg_ib caps ui a p); reflexivity. Qed.

Lemma mvp_clamn_arg_db_mono_d px caps ui a p : mvp_clamn_arg_db false px caps ui a p = true ->
  forall dx, mvp_clamn_arg_db dx px caps ui a p = true.
Proof. rw /mvp_clamn_arg_db. destruct (mvp_clamn_arg_ib caps ui a p); [reflexivity|discriminate]. Qed.

Lemma mvp_clamn_arg_db_mono_p dx caps ui a p : mvp_clamn_arg_db dx false caps ui a p = true ->
  forall px, mvp_clamn_arg_db dx px caps ui a p = true.
Proof.
  rw /mvp_clamn_arg_db. destruct (mvp_clamn_arg_ib caps ui a p); [reflexivity|].
  destruct dx; [|discriminate]. exact (mvp_open_arg_db_mono caps ui a p).
Qed.

Lemma mvp_clamn_arg_db_none dx px caps ui a p : ue = None ->
  mvp_clamn_arg_db dx px caps ui a p = mvp_clamn_arg_ib caps ui a p.
Proof.
  intros e. rw /mvp_clamn_arg_db (mvp_open_arg_db_none px caps ui a p e).
  destruct (mvp_clamn_arg_ib caps ui a p); destruct dx; reflexivity.
Qed.

(** Run 48 (route G; moved here from NestedMvpLamUp.v in run 49, text
    unchanged): a lambda over a lifted reference to an indexed copy.  After
    the normaliser step of NestedMvpUpInd.v and one certified eta step, the
    family argument of a polymorphic container whose family parameter is an
    arity (such as [sigT]) is [fun t : A => tUp v v' X] (codomain annotation
    [tSort v']) with [X] an inner occurrence; its compiled form is a lambda
    over a lift chain over a reference to a copy,
    [fun t : A => tUp c v' (I_j params captures t)], where [c] is the sort
    of the copy.  The chain is read by [mvp_upc] (the reader of run 39) from
    the codomain sort [v'] of the lambda, and the lambda over the stripped
    reference, re-annotated at the innermost lift source [c], is the run 11
    class [mvp_lamccopyref_arg_mb] at the parameter type re-annotated the
    same way.  No arity lift [tUpA] is read.  Explicit [if]s only.  Read by
    [mvp_arg_capb] behind the eighteenth switch [mvp_gx] (run 49). *)
Definition mvp_lamupc_arg_mb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) body, tProd na' sA' sS' A' (tSort b') =>
    if mvp_noup body then false else
    if b' == b then if sS == Sort.super b then if sS' == sS then
      match mvp_upc body b with
      | Some (c, x) =>
        if closedu 0 (tProd na' sA' (Sort.super c) A' (tSort c)) then
          mvp_lamccopyref_arg_mb caps ui (tLambda na sA (Sort.super c) A (tSort c) x)
            (vass p.(decl_name) p.(decl_sort) (tProd na' sA' (Sort.super c) A' (tSort c)))
        else false
      | None => false
      end
    else false else false else false
  | _, _ => false
  end.

(** The class is disjoint from the unlifted one: the body is a lift. *)
Lemma mvp_lamupc_arg_mb_inv caps ui a p : mvp_lamupc_arg_mb caps ui a p = true ->
  ∑ na na' sA b c j bd A rs body,
    a = tLambda na sA (Sort.super b) A (tSort b) body /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    mvp_noup body = false /\
    mvp_upc body b =
      Some (c, tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\ mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error (mvp_compile D kn target md).(ind_bodies) j = Some bd /\ bd.(ind_sort) = c /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lccap_typeb A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rw /mvp_lamupc_arg_mb. destruct a; try discriminate. destruct a2; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  destruct (mvp_noup a3) eqn:hn; [discriminate|].
  case: ifP => // e1. case: ifP => // e2. case: ifP => // e3.
  apply eqb_eq in e1, e2, e3. subst.
  lazymatch goal with |- context [mvp_upc a3 ?b] => destruct (mvp_upc a3 b) as [[c x]|] eqn:hu; [|discriminate] end.
  case: ifP => // hcl h.
  destruct (mvp_lamccopyref_arg_mb_inv _ _ _ _ h)
    as (xna & xna' & xsA & xb & j & bd & xA & rs & ea & ep' & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hri & hty).
  cbn [decl_type vass] in ep'. rw (PCUICUnivSubst.closedu_subst_instance ui _ hcl) in ep'.
  injection ea as ? ? _ ? ? ?. injection ep' as ? ? _ ? _. subst.
  repeat eexists; first [reflexivity | eassumption | idtac].
Qed.

Lemma mvp_lamupc_arg_mb_none caps ui a p : ue = None -> mvp_lamupc_arg_mb caps ui a p = false.
Proof.
  intros e. destruct (mvp_lamupc_arg_mb caps ui a p) eqn:h; [|reflexivity].
  destruct (mvp_lamupc_arg_mb_inv _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & _ & _ & hn & hu & _).
  exfalso. move: hn hu. destruct body; try discriminate. intros _. cbn [mvp_upc].
  rw /mvp_ue_sortb e. cbv iota. rw andb_false_r.
  case: (_ == _); [|discriminate]. case: (mvp_upb _ _); discriminate.
Qed.

Lemma mvp_upc_chain t : forall s c x, mvp_upc t s = Some (c, x) -> mvp_up_chain c s.
Proof.
  induction t; intros s0 c x; cbn [mvp_upc]; try solve [intros [= <- _]; constructor].
  case: eqb_spec => // ->. destruct (mvp_upb _ _) eqn:hu; [|discriminate].
  destruct (mvp_ue_sortb s) ; [|discriminate]. destruct (mvp_ue_sortb _); [|discriminate].
  intros h. exact (mvp_up_chain_step _ _ _ (IHt _ _ _ h) hu).
Qed.

(** Run 55: the run 51 reader of route E stage 1 (formerly
    NestedMvpLamX.v), moved before [mvp_arg_capb] so that the eighth arm
    behind the twentieth switch [mvp_ax] can read it.  Text unchanged up to
    the section variables. *)

(** (b): the capture test; the lambda variable at the domain itself. *)
Definition mvp_lxcap_typeb (A : term) (caps : list nested_binder) (r : term) (d : context_decl) : bool :=
  match r with
  | tRel (S r) => mvp_ccap_typeb caps (tRel r) d
  | tRel 0 => if mvp_cx then d.(decl_type) == A else false
  | _ => false
  end.

Lemma mvp_lxcap_of_lccap A caps r d : mvp_lccap_typeb A caps r d = true -> mvp_lxcap_typeb A caps r d = true.
Proof.
  rw /mvp_lccap_typeb /mvp_lxcap_typeb. destruct r as [[|r]| | | | | | | | | | | | | | | | | | | ]; try discriminate; [|exact id].
  move=> /andP [/andP [-> _] ->]. reflexivity.
Qed.

Lemma mvp_forallb2_impl {X Y : Type} (f g : X -> Y -> bool) : (forall x y, f x y = true -> g x y = true) ->
  forall l l', forallb2 f l l' = true -> forallb2 g l l' = true.
Proof.
  intros hfg. induction l as [|x l IH]; intros [|y l']; cbn; try discriminate; [reflexivity|].
  move=> /andP [h1 h2]. by rw (hfg _ _ h1) (IH _ h2).
Qed.

Section LamXIn.
Context (mt : mutual_inductive_body).

(** The lambda over the stripped reference: [mvp_lamccopyref_arg_mb] with
    (a) and (b).  The tests are sequenced by explicit [if]s, cheapest
    first. *)
Definition mvp_lamxcopyref_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    if sA' == sA then if sS' == sS then if A' == A then if b' == b then
    if na'.(binder_relevance) == na.(binder_relevance) then
    if relevance_of_sort sA == na.(binder_relevance) then if sS == Sort.super b then
    if ind.(inductive_mind) == target then if u == mvp_instance md then
    if #|md.(ind_bodies)| <=? ind.(inductive_ind) then
      match nth_error mt.(ind_bodies) ind.(inductive_ind) with
      | Some bd =>
        let rs := skipn #|md.(ind_params)| pars in
        if bd.(ind_sort) == b then
        if pars == mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs then
        if forallb2 (mvp_lxcap_typeb A caps) rs (List.rev bd.(ind_indices)) then
        if mvp_dom_wb A sA then
          mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
            (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
              (List.rev (subst_instance (mvp_instance md) bd.(ind_indices))))
        else false else false else false else false
      | None => false
      end
    else false else false else false else false else false else false else false else false else false else false
  | _, _ => false
  end.

Lemma mvp_lamxcopyref_arg_mb_mt_inv caps ui a p : mvp_lamxcopyref_arg_mb_mt caps ui a p = true ->
  ∑ na na' sA b j bd A rs,
    a = tLambda na sA (Sort.super b) A (tSort b)
          (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    mvp_dom_wb A sA = true /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error mt.(ind_bodies) j = Some bd /\ bd.(ind_sort) = b /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lxcap_typeb A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rw /mvp_lamxcopyref_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate. destruct a3; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  case: ifP => // e1. case: ifP => // e2. case: ifP => // e3. case: ifP => // e4.
  case: ifP => // e5. case: ifP => // e6. case: ifP => // e7. case: ifP => // e8. case: ifP => // e9.
  case: ifP => // hle. move/Nat.leb_le: hle => hle.
  apply eqb_eq in e1, e2, e3, e4, e5, e6, e7, e8, e9. destruct ind as [mi j]. cbn in e8, hle. subst.
  change (inductive_ind (mkInd target j)) with j.
  destruct (nth_error (ind_bodies mt) j) as [bd|] eqn:hb; [|discriminate]. cbv zeta.
  case: ifP => // e10. case: ifP => // e11. case: ifP => // hty. case: ifP => // hdom. intros hrel.
  apply eqb_eq in e10, e11.
  eexists _, _, _, _, j, bd, _, (skipn #|md.(ind_params)| args). rw -e11.
  repeat split; try eassumption; reflexivity.
Qed.

(** The lambda over the lift chain: the text of [mvp_lamupc_arg_mb] over
    the reader above. *)
Definition mvp_lamupx_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) body, tProd na' sA' sS' A' (tSort b') =>
    if mvp_noup body then false else
    if b' == b then if sS == Sort.super b then if sS' == sS then
      match mvp_upc body b with
      | Some (c, x) =>
        if closedu 0 (tProd na' sA' (Sort.super c) A' (tSort c)) then
          mvp_lamxcopyref_arg_mb_mt caps ui (tLambda na sA (Sort.super c) A (tSort c) x)
            (vass p.(decl_name) p.(decl_sort) (tProd na' sA' (Sort.super c) A' (tSort c)))
        else false
      | None => false
      end
    else false else false else false
  | _, _ => false
  end.

Lemma mvp_lamupx_arg_mb_mt_inv caps ui a p : mvp_lamupx_arg_mb_mt caps ui a p = true ->
  ∑ na na' sA b c j bd A rs body,
    a = tLambda na sA (Sort.super b) A (tSort b) body /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    mvp_noup body = false /\
    mvp_upc body b =
      Some (c, tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    mvp_dom_wb A sA = true /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error mt.(ind_bodies) j = Some bd /\ bd.(ind_sort) = c /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lxcap_typeb A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rw /mvp_lamupx_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  destruct (mvp_noup a3) eqn:hn; [discriminate|].
  case: ifP => // e1. case: ifP => // e2. case: ifP => // e3.
  apply eqb_eq in e1, e2, e3. subst.
  lazymatch goal with |- context [mvp_upc a3 ?b] => destruct (mvp_upc a3 b) as [[c x]|] eqn:hu; [|discriminate] end.
  case: ifP => // hcl h.
  destruct (mvp_lamxcopyref_arg_mb_mt_inv _ _ _ _ h)
    as (xna & xna' & xsA & xb & j & bd & xA & rs & ea & ep' & hrel & hdom & hr & hj & hb & eb & hri & hty).
  cbn [decl_type vass] in ep'. rw (PCUICUnivSubst.closedu_subst_instance ui _ hcl) in ep'.
  injection ea as ? ? _ ? ? ?. injection ep' as ? ? _ ? _. subst.
  repeat eexists; first [reflexivity | eassumption | idtac].
Qed.

End LamXIn.

(** At the compiled target. *)
Definition mvp_lamupx_arg_mb : list nested_binder -> Instance.t -> term -> context_decl -> bool :=
  mvp_lamupx_arg_mb_mt (mvp_compile D kn target md).

(** As the run 48 class, the class is empty without a level set. *)
Lemma mvp_lamupx_arg_mb_mt_none mt caps ui a p : ue = None -> mvp_lamupx_arg_mb_mt mt caps ui a p = false.
Proof.
  intros e. destruct (mvp_lamupx_arg_mb_mt mt caps ui a p) eqn:h; [|reflexivity].
  destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & _ & _ & hn & hu & _).
  exfalso. move: hn hu. destruct body; try discriminate. intros _. cbn [mvp_upc].
  rw /mvp_ue_sortb e. cbv iota. rw andb_false_r.
  case: (_ == _); [|discriminate]. case: (mvp_upb _ _); discriminate.
Qed.

Lemma mvp_lamupx_arg_mb_none caps ui a p : ue = None -> mvp_lamupx_arg_mb caps ui a p = false.
Proof. exact (mvp_lamupx_arg_mb_mt_none _ caps ui a p). Qed.


Definition mvp_arg_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  if mvp_arg_r14_capb caps ui a p then true else
  if mvp_hole_x_mb caps ui a p then true else
  if mvp_s2_arg_mb caps ui a p then true else
  if (if mvp_lx then mvp_upcopy_arg_mb caps ui a p else false) then true else
  if (if mvp_ox then mvp_open_arg_wb mvp_px caps ui a p else false) then true else
  if (if mvp_tx then mvp_clamn_arg_db mvp_dx mvp_px caps ui a p else false) then true else
  if (if mvp_gx then mvp_lamupc_arg_mb caps ui a p else false) then true else
  if mvp_ax then mvp_lamupx_arg_mb caps ui a p else false.
(* Run 55: the run 51 class [mvp_lamupx_arg_mb] (route E stage 1) as an
   eighth arm, behind the twentieth switch [mvp_ax]. *)
(* Run 49 (route G): the lambda over a lifted copy reference
   [mvp_lamupc_arg_mb] last, behind the eighteenth switch [mvp_gx], in the
   form [if old then true else if switch then new else false]. *)
(* Run 19: [if] rather than [||] (the same function, [orb] unfolded), so
   that [vm_compute] does not evaluate the hole arms when the earlier
   arms accept.  Run 30: the S2 arm [mvp_s2_arg_mb] added last.  Run 35:
   the open arm [mvp_open_arg_ib] after it, behind [mvp_ox].  Run 36: the
   open arm reads [mvp_open_arg_wb mvp_px], which is [mvp_open_arg_ib]
   when [mvp_px] is off ([mvp_open_arg_wb_false]).  Run 39: the lifted copy
   reference [mvp_upcopy_arg_mb] before the open arm, behind [mvp_lx]
   (explicit [if]: at [mvp_lx = false] the line is [if false then ..]).
   Run 43: the telescope arm [mvp_clamn_arg_ib] last, behind [mvp_tx].
   Run 45: that arm is [mvp_clamn_arg_db mvp_dx mvp_px], which is
   [mvp_clamn_arg_ib] when [mvp_dx] is off ([mvp_clamn_arg_db_off]). *)

Lemma mvp_arg_capb_orb caps ui a p : mvp_arg_capb caps ui a p =
  mvp_arg_r14_capb caps ui a p || mvp_hole_x_mb caps ui a p || mvp_s2_arg_mb caps ui a p ||
  (mvp_lx && mvp_upcopy_arg_mb caps ui a p) || (mvp_ox && mvp_open_arg_wb mvp_px caps ui a p) ||
  (mvp_tx && mvp_clamn_arg_db mvp_dx mvp_px caps ui a p) || (mvp_gx && mvp_lamupc_arg_mb caps ui a p) ||
  (mvp_ax && mvp_lamupx_arg_mb caps ui a p).
Proof.
  rw /mvp_arg_capb.
  (* linear case split: each disjunct is decided before the next is split *)
  case: (mvp_arg_r14_capb _ _ _ _) => //. case: (mvp_hole_x_mb _ _ _ _) => //. case: (mvp_s2_arg_mb _ _ _ _) => //.
  case: mvp_lx; case: (mvp_upcopy_arg_mb _ _ _ _) => //.
  all: case: mvp_ox; case: (mvp_open_arg_wb _ _ _ _ _) => //.
  all: case: mvp_tx; case: (mvp_clamn_arg_db _ _ _ _ _ _) => //.
  all: case: mvp_gx; case: (mvp_lamupc_arg_mb _ _ _ _) => //.
  all: case: mvp_ax; case: (mvp_lamupx_arg_mb _ _ _ _) => //.
Qed.

Lemma mvp_arg_capb_of_r17 caps ui a p : mvp_arg_r17_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof.
  rw /mvp_arg_r17_capb /mvp_arg_capb /mvp_hole_x_mb.
  by move=> /orP [->|->]; [|case: (mvp_arg_r14_capb _ _ _ _)].
Qed.

(** Run 19: with the mode switch off, the check is the run 17 one, so the
    plain and frozen gates (which resolve [mvp_hxf] to [mvp_hx_off]) keep
    their run 17 acceptance. *)
Lemma mvp_arg_capb_off caps ui a p : mvp_hx = false -> mvp_ssw = false -> mvp_ox = false -> mvp_lx = false ->
  mvp_tx = false -> mvp_gx = false -> mvp_ax = false ->
  mvp_arg_capb caps ui a p = mvp_arg_r17_capb caps ui a p.
Proof.
  move=> e e' e'' el et eg ea. rw /mvp_arg_capb /mvp_arg_r17_capb /mvp_hole_x_mb e /mvp_s2_arg_mb e' e'' el et eg ea.
  by case: (mvp_arg_r14_capb _ _ _ _); case: (mvp_hole_arg_mb _ _ _ _).
Qed.

Lemma mvp_arg_capb_of_r14 caps ui a p : mvp_arg_r14_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. rw /mvp_arg_capb. by move=> ->. Qed.

Lemma mvp_arg_capb_of_r10 caps ui a p : mvp_arg_r10_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_r14. rw /mvp_arg_r14_capb. by rw h. Qed.

Lemma mvp_arg_capb_of_s5 caps ui a p : mvp_arg_s5_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_r10. rw /mvp_arg_r10_capb. by rw h. Qed.

(** The stage 2 check, kept under its own name, implies the current one. *)
Definition mvp_arg_s2_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_r9_capb caps ui a p || mvp_copyref_arg_mb #|caps| ui a p.

Lemma mvp_arg_capb_of_s2 caps ui a p : mvp_arg_s2_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_s5. move: h. rw /mvp_arg_s5_capb /mvp_arg_s2_capb. move=> h. by rw h. Qed.

Lemma mvp_arg_capb_of_r9 caps ui a p : mvp_arg_r9_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_s5. rw /mvp_arg_s5_capb. by rw h. Qed.

(** E2 stage 1b to stage 4: the capture-mode key-argument check before the
    block parameter variable (the lifted closed argument as a last
    disjunct). *)
Definition mvp_arg_e2s4_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p || mvp_idirect_arg_mb #|caps| ui a p || mvp_cdirect_arg_mb caps ui a p ||
  mvp_clam_arg_mb caps ui a p || mvp_clamn_arg_mb caps ui a p || mvp_up_arg_okb ui a p.

Lemma mvp_arg_capb_of_e2s4 caps ui a p : mvp_arg_e2s4_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_r9. move: h. rw /mvp_arg_e2s4_capb /mvp_arg_r9_capb. by move=> ->. Qed.

(** The capture-mode key-argument check before E2 stage 3 (the telescope
    body is the block itself). *)
Definition mvp_arg_e2s2_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p || mvp_idirect_arg_mb #|caps| ui a p || mvp_cdirect_arg_mb caps ui a p ||
  mvp_clam_arg_mb caps ui a p || mvp_clamn_arg_mb_s2 caps ui a p || mvp_up_arg_okb ui a p.

Lemma mvp_arg_capb_of_e2s2 caps ui a p : mvp_arg_e2s2_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof.
  intros h. apply mvp_arg_capb_of_e2s4. move: h.
  rw /mvp_arg_e2s2_capb /mvp_arg_e2s4_capb.
  destruct (mvp_clamn_arg_mb_s2 caps ui a p) eqn:e.
  - intros _. by rw (mvp_clamn_arg_mb_of_s2 _ _ _ _ e) !orb_true_r.
  - rw orb_false_r. move=> /orP [->|->]; by rw ?orb_true_r.
Qed.

(** The pre-E2 capture-mode key-argument check (G7c-3: the lambda telescope
    key as a last disjunct). *)
Definition mvp_arg_g7c3_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p || mvp_idirect_arg_mb #|caps| ui a p || mvp_cdirect_arg_mb caps ui a p ||
  mvp_clam_arg_mb caps ui a p || mvp_clamn_arg_mb_s2 caps ui a p.

Lemma mvp_arg_capb_of_g7c3 caps ui a p : mvp_arg_g7c3_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof.
  intros h. apply mvp_arg_capb_of_e2s2. move: h. rw /mvp_arg_g7c3_capb /mvp_arg_e2s2_capb. by move=> ->.
Qed.

(** The pre-G7c-3 capture-mode key-argument check. *)
Definition mvp_arg_g7c2_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p || mvp_idirect_arg_mb #|caps| ui a p || mvp_cdirect_arg_mb caps ui a p ||
  mvp_clam_arg_mb caps ui a p.

Lemma mvp_arg_capb_of_g7c2 caps ui a p : mvp_arg_g7c2_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_r9. move: h. rw /mvp_arg_g7c2_capb /mvp_arg_r9_capb. by move=> ->. Qed.

(** The pre-G7c capture-mode key-argument check. *)
Definition mvp_arg_g7b2_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p || mvp_idirect_arg_mb #|caps| ui a p || mvp_cdirect_arg_mb caps ui a p.

Lemma mvp_arg_capb_of_g7b2 caps ui a p : mvp_arg_g7b2_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_r9. move: h. rw /mvp_arg_g7b2_capb /mvp_arg_r9_capb. by move=> ->. Qed.

(** The pre-G7b-2 capture-mode key-argument check. *)
Definition mvp_arg_g7b1_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p || mvp_idirect_arg_mb #|caps| ui a p.

Lemma mvp_arg_capb_of_g7b1 caps ui a p : mvp_arg_g7b1_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_r9. move: h. rw /mvp_arg_g7b1_capb /mvp_arg_r9_capb. by move=> ->. Qed.

(** The pre-G7b capture-mode key-argument check; [mvp_arg_capb] only widens it. *)
Definition mvp_arg_old_capb (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_direct_arg_mb #|caps| ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_mb #|caps| ui a p ||
  mvp_cap_arg_okb caps ui a p.

Lemma mvp_arg_capb_of_old caps ui a p : mvp_arg_old_capb caps ui a p -> mvp_arg_capb caps ui a p.
Proof. intros h. apply mvp_arg_capb_of_r9. move: h. rw /mvp_arg_old_capb /mvp_arg_r9_capb. by move=> ->. Qed.

(** Run 11: the check of the key arguments of a key against the raw
    (closed) parameter types, frozen under its own name at run 12. *)
Definition mvp_args_r11_capb (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb2 (mvp_arg_capb caps k.1.2) k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb mvp_wx caps.

(** Run 12 (D): dependent key arguments.  Argument [i] is checked by the
    same classes against the parameter type instantiated by the earlier
    arguments, [T_i = subst prev 0 (p_i@[ui])] ([prev] most recent first).
    Decidable restriction: [T_i] is assumption-typed, closed, universe-closed,
    universe-free and inferred to be a type in the source environment, and an
    earlier argument whose variable occurs in [p_i@[ui]] is a closed-class
    argument (closed, universe-closed, typed in the source environment, hence
    block-free).  So [T_i] is closed and block-free. *)
Definition mvp_inst_decl (ui : Instance.t) (s : list term) (p : context_decl) : context_decl :=
  vass p.(decl_name) p.(decl_sort) (subst s 0 (subst_instance ui p.(decl_type))).

Definition mvp_dsafe_argb (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_closed_arg_okb ui a p || mvp_up_arg_okb ui a p.

Definition mvp_ddeps_okb (safe : list bool) (t : term) : bool :=
  forallb (fun j => nth j safe false || noccur_between j 1 t) (seq 0 #|safe|).

Definition mvp_dtype_okb (T : term) : bool :=
  closedn 0 T && closedu 0 T && mvp_ufreeb ue T &&
  match mvp_infer (lookup_global D) mvp_mono_inst [] T with Some (tSort _) => true | _ => false end.

(** Run 33 (N4 at the argument side): the type of a dependent container
    parameter at the earlier key arguments.  The run 32 test first; when it
    refuses and the switch [w] is set (the callers pass [mvp_nx]) one more
    alternative: the lift-aware level test [mvp_levels_wb] and the
    application-aware inference [mvp_infer_app] at [mvp_poly_inst] (the tests
    of [mvp_cap_binder_wb]).  Flag-free, with an explicit boolean; the new
    part is evaluated only under the [else]. *)
Definition mvp_dtype_wb (w : bool) (T : term) : bool :=
  if mvp_dtype_okb T then true
  else if w then
    match ue with
    | Some L =>
      if closedn 0 T then
        if closedu 0 T then
          if mvp_levels_wb L T then
            match mvp_infer_app (lookup_global D) mvp_poly_inst [] T with Some (tSort _) => true | _ => false end
          else false
        else false
      else false
    | None => false
    end
  else false.

Lemma mvp_dtype_wb_off T : mvp_dtype_wb false T = mvp_dtype_okb T.
Proof. rw /mvp_dtype_wb. destruct (mvp_dtype_okb T); reflexivity. Qed.

Lemma mvp_dtype_wb_of_okb w T : mvp_dtype_okb T = true -> mvp_dtype_wb w T = true.
Proof. rw /mvp_dtype_wb. intros ->. reflexivity. Qed.

Lemma mvp_dtype_wb_inv w T : mvp_dtype_wb w T = true ->
  (mvp_dtype_okb T = true) +
  {L : LevelSet.t & (ue = Some L) × (closedn 0 T = true) × (closedu 0 T = true) × (mvp_levels_wb L T = true) ×
     {s : sort & mvp_infer_app (lookup_global D) mvp_poly_inst [] T = Some (tSort s)}}.
Proof.
  rw /mvp_dtype_wb. destruct (mvp_dtype_okb T); [intros _; left; reflexivity|].
  destruct w; [|discriminate]. destruct ue as [L|]; [|discriminate].
  destruct (closedn 0 T) eqn:hc; [|discriminate]. destruct (closedu 0 T) eqn:hcu; [|discriminate].
  destruct (mvp_levels_wb L T) eqn:hl; [|discriminate].
  destruct (mvp_infer_app (lookup_global D) mvp_poly_inst [] T) as [[]|] eqn:hi; try discriminate.
  intros _. right. exists L.
  split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact hl|eexists; reflexivity]]]].
Qed.

Fixpoint mvp_dargs_go (caps : list nested_binder) (ui : Instance.t) (prev : list term) (safe : list bool)
  (args : list term) (ps : context) : bool :=
  match args, ps with
  | [], [] => true
  | a :: args, p :: ps =>
    is_assumption p && mvp_dtype_wb mvp_nx (mvp_inst_decl ui prev p).(decl_type) &&
    mvp_ddeps_okb safe (subst_instance ui p.(decl_type)) &&
    mvp_arg_capb caps ui a (mvp_inst_decl ui prev p) &&
    mvp_dargs_go caps ui (a :: prev) (mvp_dsafe_argb ui a (mvp_inst_decl ui prev p) :: safe) args ps
  | _, _ => false
  end.

Definition mvp_dargs_capb (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_dargs_go caps k.1.2 [] [] k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb mvp_wx caps.

Definition mvp_args_capb (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_r11_capb caps k cmd || mvp_dargs_capb caps k cmd.

Lemma mvp_args_capb_of_r11 caps k cmd : mvp_args_r11_capb caps k cmd -> mvp_args_capb caps k cmd.
Proof. rw /mvp_args_capb. by move=> ->. Qed.

Lemma mvp_args_capb_telescope caps k cmd : mvp_args_capb caps k cmd -> mvp_cap_tel_wb mvp_wx caps.
Proof. rw /mvp_args_capb /mvp_args_r11_capb /mvp_dargs_capb. by move=> /orP [/andP [_ ->]|/andP [_ ->]]. Qed.

Lemma mvp_dargs_go_in caps ui prev safe args ps a : mvp_dargs_go caps ui prev safe args ps -> In a args ->
  exists p, mvp_arg_capb caps ui a p.
Proof.
  elim: args ps prev safe => [|a0 args ih] [|p ps] prev safe //=.
  move=> /andP [/andP [_ h1] h2] [<-|hin]; [by exists (mvp_inst_decl ui prev p)|exact (ih _ _ _ h2 hin)].
Qed.

(** Every argument accepted by [mvp_args_capb] passes a per-argument class. *)
Lemma mvp_args_capb_in caps k cmd a : mvp_args_capb caps k cmd -> In a k.2 -> exists p, mvp_arg_capb caps k.1.2 a p.
Proof.
  rw /mvp_args_capb /mvp_args_r11_capb /mvp_dargs_capb. move=> /orP [/andP [h _]|/andP [h _]] hin.
  - move: h. generalize (List.rev (ind_params cmd)). elim: (k.2) hin => [|a0 l ih] hin [|p ps] //=.
    move=> /andP [h1 h2]. destruct hin as [<-|hin]; [by exists p|exact (ih hin _ h2)].
  - exact (mvp_dargs_go_in _ _ _ _ _ _ _ h hin).
Qed.

(** Run 9, stage 2: the previous check of the key arguments of a key, kept
    under its own name, and the lemma "previous implies current". *)
Definition mvp_args_r9_capb (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb2 (mvp_arg_r9_capb caps k.1.2) k.2 (List.rev cmd.(ind_params)) && mvp_cap_telescope_okb caps.

Lemma mvp_args_capb_of_r9 caps k cmd : mvp_args_r9_capb caps k cmd -> mvp_args_capb caps k cmd.
Proof.
  intros h. apply mvp_args_capb_of_r11. move: h.
  rw /mvp_args_r9_capb /mvp_args_r11_capb. move=> /andP [h ht]. rw (mvp_cap_tel_wb_of_okb _ _ ht) andb_true_r.
  move: h. generalize (List.rev (ind_params cmd)). elim: (k.2) => [|a l ih] [|p ps] //=.
  move=> /andP [h1 h2]. by rw (mvp_arg_capb_of_r9 _ _ _ _ h1) (ih _ h2).
Qed.

(** Run 9, stage 1: the capture-aware key-argument check accepts no
    reference to a copy either (the class is added at stage 2), so on the
    keys it accepts the compiled key arguments are the previous ones. *)
Lemma mvp_arg_r9_capb_copyref caps ui p j pars : lookup_global D target = None -> #|md.(ind_bodies)| <= j ->
  mvp_arg_r9_capb caps ui (tInd (mkInd target j) (mvp_instance md) pars) p = false.
Proof.
  intros hl hj. have hn : nth_error md.(ind_bodies) j = None by apply nth_error_None.
  rw /mvp_arg_r9_capb /mvp_direct_arg_mb /mvp_closed_arg_okb /mvp_lam_arg_mb /mvp_cap_arg_okb /mvp_idirect_arg_mb
    /mvp_cdirect_arg_mb /mvp_clam_arg_mb /mvp_clamn_arg_mb /mvp_up_arg_okb /mvp_par_arg_okb /mvp_check /mvp_check_up.
  cbn. rw ?hn ?hl ?andb_false_r. destruct ue; destruct (subst_instance ui (decl_type p)); cbn; rw ?andb_false_r; reflexivity.
Qed.

(** Run 9, stage 3: nor is a lambda over a copy reference. *)
Lemma mvp_arg_r9_capb_lamcopyref caps ui p na sA sS A B j pars : lookup_global D target = None -> #|md.(ind_bodies)| <= j ->
  mvp_arg_r9_capb caps ui (tLambda na sA sS A B (tInd (mkInd target j) (mvp_instance md) pars)) p = false.
Proof.
  intros hl hj. have hn : nth_error md.(ind_bodies) j = None by apply nth_error_None.
  rw /mvp_arg_r9_capb /mvp_direct_arg_mb /mvp_closed_arg_okb /mvp_lam_arg_mb /mvp_cap_arg_okb /mvp_idirect_arg_mb
    /mvp_cdirect_arg_mb /mvp_clam_arg_mb /mvp_clamn_arg_mb /mvp_up_arg_okb /mvp_par_arg_okb /mvp_check /mvp_check_up.
  cbn. rw ?hn ?hl ?andb_false_r.
  destruct ue; destruct B; destruct (subst_instance ui (decl_type p)); cbn; rw ?andb_false_r; try reflexivity.
  all: match goal with |- context [match ?t with _ => _ end] => is_var t; destruct t end; cbn; rw ?andb_false_r; reflexivity.
Qed.


Lemma mvp_arg_okb_capb ui a p : mvp_arg_okb ui a p -> mvp_arg_capb [] ui a p.
Proof.
  intros h. apply mvp_arg_capb_of_s5. rw /mvp_arg_s5_capb /mvp_arg_r9_capb. change (#|@nil nested_binder|) with 0.
  rw mvp_direct_arg_mb_0 mvp_lam_arg_mb_0. rw /mvp_arg_okb in h.
  move/orP: h => [->|->]; [reflexivity|by rw orb_true_r].
Qed.

Lemma mvp_args_okb_capb k cmd : mvp_args_okb k cmd -> mvp_args_capb [] k cmd.
Proof.
  intros h. apply mvp_args_capb_of_r11. move: h.
  rw /mvp_args_okb /mvp_args_r11_capb mvp_cap_tel_wb_nil andb_true_r.
  generalize (List.rev cmd.(ind_params)) => l'. generalize k.2 => l. generalize k.1.2 => ui.
  induction l as [|a l IH] in l' |- *; destruct l' as [|p l']; cbn; try easy.
  move/andP => [ha hl]. by rw (mvp_arg_okb_capb _ _ _ ha) (IH _ hl).
Qed.

(** ** Run 31 (D3): the argument classes reading a compiled block given as a VALUE

    [mvp_copyref_arg_mb], [mvp_lamcopyref_arg_mb], [mvp_ccopyref_arg_mb] and
    [mvp_lamccopyref_arg_mb] read [mvp_compile D kn target md]: under the
    call-by-value [vm_compute] the whole block is compiled again at every
    such call.  The [_mt] twins below are the SAME texts with the compiled
    block [mt] as an argument (the definitions above are unchanged);
    [mvp_args_capb_mt_eq] says that at [mt := mvp_compile D kn target md]
    they are the definitions above. *)
Section CopyChecksIn.
Context (mt : mutual_inductive_body).

Definition mvp_copyref_arg_mb_mt (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    if (ind.(inductive_mind) == target) && (#|md.(ind_bodies)| <=? ind.(inductive_ind)) then
      (u == mvp_instance md) && (pars == mvp_params_at #|md.(ind_params)| m) &&
      match nth_error mt.(ind_bodies) ind.(inductive_ind) with
      | Some b => (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) && is_nil b.(ind_indices)
      | None => false
      end
    else false
  | _ => false
  end.

Definition mvp_lamcopyref_arg_mb_mt (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    (sA' == sA) && (sS' == sS) && (A' == A) && (b' == b) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A &&
    mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && (sS == Sort.super b) &&
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| (S m)) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) &&
    match nth_error mt.(ind_bodies) ind.(inductive_ind) with
    | Some bd => (bd.(ind_sort) == b) && is_nil bd.(ind_indices)
    | None => false
    end
  | _, _ => false
  end.

Definition mvp_arg_s5_capb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_r9_capb caps ui a p || mvp_copyref_arg_mb_mt #|caps| ui a p || mvp_lamcopyref_arg_mb_mt #|caps| ui a p.

Definition mvp_ccopyref_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    if (ind.(inductive_mind) == target) && (#|md.(ind_bodies)| <=? ind.(inductive_ind)) then
      (u == mvp_instance md) &&
      match nth_error mt.(ind_bodies) ind.(inductive_ind) with
      | Some b =>
        let rs := skipn #|md.(ind_params)| pars in
        (pars == mvp_params_at #|md.(ind_params)| #|caps| ++ rs) &&
        (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) &&
        mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps) rs
          (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|caps|)) 0
            (List.rev (subst_instance (mvp_instance md) b.(ind_indices)))) &&
        forallb2 (mvp_ccap_typeb caps) rs (List.rev b.(ind_indices))
      | None => false
      end
    else false
  | _ => false
  end.

Definition mvp_arg_r10_capb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_s5_capb_mt caps ui a p || mvp_ccopyref_arg_mb_mt caps ui a p.

Definition mvp_lamccopyref_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) (tInd ind u pars), tProd na' sA' sS' A' (tSort b') =>
    (sA' == sA) && (sS' == sS) && (A' == A) && (b' == b) &&
    (na'.(binder_relevance) == na.(binder_relevance)) &&
    closedu 0 A && mvp_ufreeb ue A && closedn 0 A && mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) &&
    (relevance_of_sort sA == na.(binder_relevance)) && (sS == Sort.super b) &&
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) &&
    match nth_error mt.(ind_bodies) ind.(inductive_ind) with
    | Some bd =>
      let rs := skipn #|md.(ind_params)| pars in
      (bd.(ind_sort) == b) &&
      (pars == mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs) &&
      mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
        (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
          (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) &&
      forallb2 (mvp_lccap_typeb A caps) rs (List.rev bd.(ind_indices))
    | None => false
    end
  | _, _ => false
  end.

Definition mvp_arg_r14_capb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_arg_r10_capb_mt caps ui a p || mvp_lamccopyref_arg_mb_mt caps ui a p.

Definition mvp_upcopy_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  mvp_upc_wb (mvp_ccopyref_arg_mb_mt caps ui) ui a p.

Definition mvp_lamupc_arg_mb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a, subst_instance ui p.(decl_type) with
  | tLambda na sA sS A (tSort b) body, tProd na' sA' sS' A' (tSort b') =>
    if mvp_noup body then false else
    if b' == b then if sS == Sort.super b then if sS' == sS then
      match mvp_upc body b with
      | Some (c, x) =>
        if closedu 0 (tProd na' sA' (Sort.super c) A' (tSort c)) then
          mvp_lamccopyref_arg_mb_mt caps ui (tLambda na sA (Sort.super c) A (tSort c) x)
            (vass p.(decl_name) p.(decl_sort) (tProd na' sA' (Sort.super c) A' (tSort c)))
        else false
      | None => false
      end
    else false else false else false
  | _, _ => false
  end.

Definition mvp_arg_capb_mt (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  if mvp_arg_r14_capb_mt caps ui a p then true else
  if mvp_hole_x_mb caps ui a p then true else
  if mvp_s2_arg_mb caps ui a p then true else
  if (if mvp_lx then mvp_upcopy_arg_mb_mt caps ui a p else false) then true else
  if (if mvp_ox then mvp_open_arg_wb mvp_px caps ui a p else false) then true else
  if (if mvp_tx then mvp_clamn_arg_db mvp_dx mvp_px caps ui a p else false) then true else
  if (if mvp_gx then mvp_lamupc_arg_mb_mt caps ui a p else false) then true else
  if mvp_ax then mvp_lamupx_arg_mb_mt mt caps ui a p else false.

Definition mvp_args_r11_capb_mt (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb2 (mvp_arg_capb_mt caps k.1.2) k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb mvp_wx caps.

Fixpoint mvp_dargs_go_mt (caps : list nested_binder) (ui : Instance.t) (prev : list term) (safe : list bool)
  (args : list term) (ps : context) : bool :=
  match args, ps with
  | [], [] => true
  | a :: args, p :: ps =>
    is_assumption p && mvp_dtype_wb mvp_nx (mvp_inst_decl ui prev p).(decl_type) &&
    mvp_ddeps_okb safe (subst_instance ui p.(decl_type)) &&
    mvp_arg_capb_mt caps ui a (mvp_inst_decl ui prev p) &&
    mvp_dargs_go_mt caps ui (a :: prev) (mvp_dsafe_argb ui a (mvp_inst_decl ui prev p) :: safe) args ps
  | _, _ => false
  end.

Definition mvp_dargs_capb_mt (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_dargs_go_mt caps k.1.2 [] [] k.2 (List.rev cmd.(ind_params)) && mvp_cap_tel_wb mvp_wx caps.

Definition mvp_args_capb_mt (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_args_r11_capb_mt caps k cmd || mvp_dargs_capb_mt caps k cmd.

End CopyChecksIn.

Lemma mvp_lamupc_arg_mb_mt_eq caps ui a p :
  mvp_lamupc_arg_mb_mt (mvp_compile D kn target md) caps ui a p = mvp_lamupc_arg_mb caps ui a p.
Proof. reflexivity. Qed.

Lemma mvp_arg_capb_mt_eq caps ui a p :
  mvp_arg_capb_mt (mvp_compile D kn target md) caps ui a p = mvp_arg_capb caps ui a p.
Proof. reflexivity. Qed.

Lemma mvp_args_capb_mt_eq caps k cmd :
  mvp_args_capb_mt (mvp_compile D kn target md) caps k cmd = mvp_args_capb caps k cmd.
Proof. reflexivity. Qed.

(** Run 55: the containments of the run 51 class (formerly NestedMvpLamX.v). *)
Section LamXIn2.
Context (mt : mutual_inductive_body).
(** The class contains the run 48 class. *)
Lemma mvp_lamxcopyref_of_lamccopyref caps ui a p :
  mvp_lamccopyref_arg_mb_mt mt caps ui a p = true -> mvp_lamxcopyref_arg_mb_mt mt caps ui a p = true.
Proof.
  rw /mvp_lamccopyref_arg_mb_mt /mvp_lamxcopyref_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate. destruct a3; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hcu] hfree] hcl] hck] e6] e7] e8] e9] hle] hm].
  move: hm. rw e1 e2 e3 e4 e5 e6 e7 e8 e9 hle.
  destruct (nth_error (ind_bodies mt) (inductive_ind ind)) as [bd|]; [|discriminate]. cbv zeta.
  move=> /andP [/andP [/andP [e10 e11] hrel] hty]. rw e10 e11 hrel.
  rw (mvp_forallb2_impl _ _ (mvp_lxcap_of_lccap _ _) _ _ hty) (mvp_dom_wb_of_okb _ _ hcu hfree hcl hck). reflexivity.
Qed.

Lemma mvp_lamupx_of_lamupc caps ui a p :
  mvp_lamupc_arg_mb_mt mt caps ui a p = true -> mvp_lamupx_arg_mb_mt mt caps ui a p = true.
Proof.
  rw /mvp_lamupc_arg_mb_mt /mvp_lamupx_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  destruct (mvp_noup a3); [discriminate|].
  case: ifP => // _. case: ifP => // _. case: ifP => // _.
  lazymatch goal with |- context [mvp_upc a3 ?b] => destruct (mvp_upc a3 b) as [[c x]|]; [|discriminate] end.
  case: ifP => // _. exact (mvp_lamxcopyref_of_lamccopyref _ _ _ _).
Qed.

End LamXIn2.

Lemma mvp_lamupx_arg_mb_of_lamupc caps ui a p :
  mvp_lamupc_arg_mb caps ui a p = true -> mvp_lamupx_arg_mb caps ui a p = true.
Proof. exact (mvp_lamupx_of_lamupc _ caps ui a p). Qed.


End CopyChecks.

Section ContainerChecks.
Context (C : kername) (cmd : mutual_inductive_body).
Let classify q t := mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t.

Fixpoint mvp_rec_fields_okb (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (no_ind_occ C d.(decl_type) ||
     match classify q d.(decl_type) with mk_fixed => false | _ => true end) &&
    mvp_rec_fields_okb (S q) T
  end.

(** The former check: recursive container fields are direct ([mk_rec]). *)
Fixpoint mvp_rec_fields_direct_okb (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (no_ind_occ C d.(decl_type) ||
     match classify q d.(decl_type) with mk_rec _ _ => true | _ => false end) &&
    mvp_rec_fields_direct_okb (S q) T
  end.

Lemma mvp_rec_fields_okb_of_direct q T : mvp_rec_fields_direct_okb q T -> mvp_rec_fields_okb q T.
Proof.
  induction T as [|d T IH] in q |- *; [done|]. cbn.
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  move: h1. destruct no_ind_occ; [done|]. cbn. by destruct classify.
Qed.

Lemma mvp_rec_fields_direct_no_pi q T : mvp_rec_fields_direct_okb q T ->
  forall i d na s1 s2 X b idx, nth_error T i = Some d -> classify (q + i) d.(decl_type) <> mk_pi na s1 s2 X b idx.
Proof.
  induction T as [|d0 T IH] in q |- *; intros h i d na s1 s2 X b idx hi; [destruct i; discriminate|].
  cbn in h. move/andP: h => [h1 h2]. destruct i as [|i]; cbn in hi.
  - injection hi as <-. rw Nat.add_0_r. intros e. move: h1. rw e.
    destruct (no_ind_occ C d0.(decl_type)) eqn:hn; [|done]. intros _.
    destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ e) as [ed _]. move: hn. rw ed. cbn.
    rw eqb_refl. cbn. rw andb_false_r. discriminate.
  - rw -Nat.add_succ_comm. exact (IH _ h2 i d na s1 s2 X b idx hi).
Qed.

Lemma mvp_rec_fields_okb_spec q T : mvp_rec_fields_okb q T = true <->
  forall i d, nth_error T i = Some d -> no_ind_occ C d.(decl_type) \/ classify (q + i) d.(decl_type) <> mk_fixed.
Proof.
  induction T as [|d T IH] in q |- *; cbn.
  - split; [intros _ [] ? ?; discriminate|reflexivity].
  - split.
    + move/andP => [h1 /IH h2] [|i] d' hi; cbn in hi.
      * injection hi as <-. rw Nat.add_0_r. move/orP: h1 => [h|h]; [now left|right].
        destruct (classify q _); try discriminate; congruence.
      * rw -plus_n_Sm. exact (h2 i d' hi).
    + intros h. apply/andP; split.
      * destruct (h 0 d eq_refl) as [h'|e]; apply/orP; [now left|right]. rw Nat.add_0_r in e.
        destruct (classify q _); congruence.
      * apply IH. intros i d' hi. rw plus_Sn_m plus_n_Sm. exact (h (S i) d' hi).
Qed.

Fixpoint mvp_rec_sorts_okb (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match classify q d.(decl_type) with
    | mk_rec b _ =>
      match nth_error cmd.(ind_bodies) b with
      | Some cb => cb.(ind_sort) == d.(decl_sort)
      | None => false
      end
    | _ => true
    end && mvp_rec_sorts_okb (S q) T
  end.

Lemma mvp_rec_sorts_okb_spec q T : mvp_rec_sorts_okb q T = true <->
  forall i d b idx, nth_error T i = Some d -> classify (q + i) d.(decl_type) = mk_rec b idx ->
    exists cb, nth_error cmd.(ind_bodies) b = Some cb /\ cb.(ind_sort) = d.(decl_sort).
Proof.
  induction T as [|d T IH] in q |- *; cbn.
  - split; [intros _ [] ? ? ? ?; discriminate|reflexivity].
  - split.
    + move/andP => [h1 /IH h2] [|i] d' b idx hi; cbn in hi.
      * injection hi as <-. rw Nat.add_0_r. intros e. rw e in h1.
        destruct nth_error as [cb|]; [|easy]. apply eqb_eq in h1. now exists cb.
      * rw -plus_n_Sm. exact (h2 i d' b idx hi).
    + intros h. apply/andP; split.
      * destruct (classify q _) as [b idx| | ] eqn:e; try reflexivity.
        rw -(Nat.add_0_r q) in e. destruct (h 0 d b idx eq_refl e) as [cb [-> ->]]. apply eqb_refl.
      * apply IH. intros i d' b idx hi. rw plus_Sn_m plus_n_Sm. exact (h (S i) d' b idx hi).
Qed.

Definition mvp_ctors_allb (f : context -> bool) : bool :=
  forallb (fun b => forallb (fun c => f (List.rev c.(cstr_args))) b.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_ctors_allb_spec f : mvp_ctors_allb f = true <->
  forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) -> f (List.rev c.(cstr_args)) = true.
Proof.
  rw /mvp_ctors_allb. split.
  - move=> /forallb_forall h b c hb hc. move: (h b hb) => /forallb_forall h'. exact (h' c hc).
  - intros h. apply/forallb_forall => b hb. apply/forallb_forall => c hc. exact (h b c hb hc).
Qed.
End ContainerChecks.

(** ** G6 (A): β-fields (decidable, per key)

    A fixed container field whose specialisation at a key is recognised by
    [mvp_beta] (a lambda key argument applied in the field) is compiled to
    its β-reduct.  The reduct is typed directly ([mvp_beta_redb]): it is a
    product of closed, universe-free, checked domains ending in an
    index-free original of the block at the abstract instance and the
    parameters.  Later fixed fields are typed in the container's parameter
    context ([mvp_copy_late_fieldb]), as after a recursive field, and a
    container with a β-field at some key must be index-free (its leading
    fields stop at the first β-field). *)
Section BetaChecks.
Context (ue : option LevelSet.t) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Fixpoint mvp_beta_redb (d : nat) (t : term) (s : sort) : bool :=
  match t with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) && mvp_beta_redb (S d) T s2
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| d) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => (b.(ind_sort) == s) && is_nil b.(ind_indices)
    | None => false
    end
  | _ => false
  end.

Definition mvp_beta_spec (k : mvp_key) (q : nat) (t : term) : term :=
  subst (List.rev k.2) q (subst_instance k.1.2 t).

(** G7c-1: the β-field of an indexed lambda key ([mvp_clam_arg_mb]).  The
    reduct is not rechecked: the field [X] itself (before reduction) is a
    product of closed checked domains ending in the application of a term
    that is, syntactically, a key argument accepted by [mvp_clam_arg_mb]
    lifted to the depth of the field ([cands] pairs the key arguments with
    the container parameters; [d] is the depth after the parameters and
    [#|caps|] the number of captures, under which the key arguments live).
    The reduct is then typed by substitution from the typing of that key
    argument.  The sort of the lambda body is the sort of the reduct. *)
Definition mvp_lam_sortb (a : term) (s : sort) : bool :=
  match a with tLambda _ _ _ _ (tSort b) _ => b == s | _ => false end.

(** G7c-3: the body sort of a lambda telescope key, read off the parameter
    type. *)
Definition mvp_lamn_sortb (ui : Instance.t) (p : context_decl) (s : sort) : bool :=
  mvp_tele_sort (subst_instance ui p.(decl_type)) == Some s.

Fixpoint mvp_beta_clamb (caps : list nested_binder) (ui : Instance.t) (cands : list (term × context_decl))
  (d : nat) (X : term) (s : sort) : bool :=
  match X with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) &&
    (* E2 stage 3 (K1): no lifted β-leaf under a product (the reduct would
       be an ill-annotated product) *)
    negb (isSome (mvp_beta_src target T)) &&
    mvp_beta_clamb caps ui cands (S d) T s2
  | tApp _ _ _ _ _ lam _ =>
    existsb (fun ap => mvp_clam_arg_mb ue Σ target md caps ui ap.1 ap.2 && mvp_lam_sortb ap.1 s &&
                       (lam == lift0 (d - #|caps|) ap.1)) cands ||
    existsb (fun ap => mvp_clamn_arg_mb ue Σ target md caps ui ap.1 ap.2 && mvp_lamn_sortb ui ap.2 s &&
                       (mvp_head lam == lift0 (d - #|caps|) ap.1)) cands
  | _ => false
  end.

(** G7c-3: a single-binder candidate of [mvp_beta_clamb] is a telescope
    candidate (the case [n = 1]). *)
Lemma mvp_clam_cand_of1 caps ui s lam n (ap : term × context_decl) :
  mvp_clam_arg_mb ue Σ target md caps ui ap.1 ap.2 && mvp_lam_sortb ap.1 s && (lam == lift0 n ap.1) = true ->
  mvp_clamn_arg_mb ue Σ target md caps ui ap.1 ap.2 && mvp_lamn_sortb ui ap.2 s && (mvp_head lam == lift0 n ap.1) = true.
Proof.
  move=> /andP [/andP [h1 h2] h3]. rw (mvp_clamn_arg_mb_of1 _ _ _ _ _ _ _ _ h1) /=.
  destruct (mvp_clam_arg_mb_inv _ _ _ _ _ _ _ _ h1) as (na & na' & sA & b & j & bd & A & idx & ea & ep & _).
  rw ea in h2, h3 |- *. cbn [mvp_lam_sortb] in h2. apply eqb_eq in h2. subst s.
  apply eqb_eq in h3. subst lam.
  rw /mvp_lamn_sortb ep. cbn [mvp_tele_sort lift]. rw eqb_refl /=.
  rw /mvp_head. cbn [mvp_app_spine fst]. apply eqb_refl.
Qed.

(** The alternative β-field check of capture mode, and of closed mode
    (none). *)
(** Run 9, stage 3 (ML1): the β-reduct of a copy field may end in a
    reference to an earlier copy of the compiled block (a lambda key whose
    body is a container occurrence, [pbox (fun _ => list T)]).  The check is
    [mvp_beta_redb] with that leaf: a body of the compiled block at an index
    after the originals, without indices, of the expected sort; the sort is
    universe-checked ([mvp_ufreeb]), which gives its well-formedness.  This
    is an alternative of capture mode only: the closed mode check is
    unchanged. *)
Context (kn : kername).

Fixpoint mvp_beta_redcb (d : nat) (t : term) (s : sort) : bool :=
  match t with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) && mvp_beta_redcb (S d) T s2
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| d) && (#|md.(ind_bodies)| <=? ind.(inductive_ind)) &&
    mvp_ufreeb ue (tSort s) &&
    match nth_error (mvp_compile Σ kn target md).(ind_bodies) ind.(inductive_ind) with
    | Some b => (b.(ind_sort) == s) && is_nil b.(ind_indices)
    | None => false
    end
  | _ => false
  end.

Definition mvp_beta_copyb (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  negb (isSome (mvp_beta_src target X)) &&
  match mvp_beta target X with Some t' => mvp_beta_redcb (#|caps| + q) t' s | None => false end.

(** Run 11 (C4): the β-reduct may also end in a reference to an indexed
    copy at variables of the captures of the copy (a lambda key over a
    container occurrence that captures an earlier field,
    [pbox (fun _ => ctxbox P n)]).  [o] counts the binders after the
    captures (the earlier fields of the copy and the products of the
    reduct); the index variables lie below them, in the capture context,
    and are checked by [mvp_rel_inst_check_at]. *)
Fixpoint mvp_beta_redccb (caps : list nested_binder) (o : nat) (t : term) (s : sort) : bool :=
  match t with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) && mvp_beta_redccb caps (S o) T s2
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) && mvp_ufreeb ue (tSort s) &&
    match nth_error (mvp_compile Σ kn target md).(ind_bodies) ind.(inductive_ind) with
    | Some b =>
      let rs := skipn #|md.(ind_params)| pars in
      (b.(ind_sort) == s) &&
      (pars == mvp_params_at #|md.(ind_params)| (o + #|caps|) ++ rs) &&
      mvp_rel_inst_check_at o (md.(ind_params) ,,, nested_binders_context caps) rs
        (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (o + #|caps|))) 0
          (List.rev (subst_instance (mvp_instance md) b.(ind_indices))))
    | None => false
    end
  | _ => false
  end.

Definition mvp_beta_ccopyb (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  negb (isSome (mvp_beta_src target X)) &&
  match mvp_beta target X with Some t' => mvp_beta_redccb caps q t' s | None => false end.

(** Run 27 (C3, coordinator ruling 1 of run 27): the β-reduct may end in a
    reference to an indexed copy whose index points at a LOCAL binder (an
    earlier field of the copy, or a product of the reduct), e.g. the copy
    of [pbox] at the key [fun k => list (T k)], whose field [x : P n]
    reduces to the [list]-copy at the earlier field [n].  Restriction
    (decidable): such an index [tRel r] is accepted only when it is, at
    the leaf of the field, one of the arguments of the β-redex
    ([mvp_args]) whose lambda domain [T] is closed, mentions no inductive
    of the block being compiled ([no_ind_occ target]), and is
    syntactically the expected index type.  The side condition of the
    β-field ([mvp_beta_okb], checked by the field check) already
    guarantees that this argument lies in [T] (it is a variable whose
    domain entry is [T], or accepted by the closed-argument oracle).  Only
    at [mvp_cx]; [mvp_rel_inst_check_loc] is [mvp_rel_inst_check_at] with
    the extra local arm. *)
Fixpoint mvp_rel_inst_check_loc (loc : nat -> term -> bool) (o : nat) (Γ : context) (rs : list term) (Δ : context) : bool :=
  match rs, Δ with
  | [], [] => true
  | tRel r :: rs, d :: Δ =>
    negb (isSome d.(decl_body)) &&
    (loc r d.(decl_type) ||
     (o <=? r) &&
     match nth_error Γ (r - o) with
     | Some d' => d.(decl_type) == lift0 (S r) d'.(decl_type)
     | None => false
     end) &&
    mvp_rel_inst_check_loc loc o Γ rs (subst_telescope [tRel r] 0 Δ)
  | _, _ => false
  end.

Definition mvp_loc_argb (args : list ((sort × term) × term)) (r : nat) (T : term) : bool :=
  mvp_cx && closedn 0 T && no_ind_occ target T &&
  existsb (fun a => (a.2 == tRel r) && (a.1.2 == T)) args.

Definition mvp_beta_redlc_indb (caps : list nested_binder) (loc : nat -> term -> bool) (o : nat) (t : term) (s : sort) : bool :=
  match t with
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) && mvp_ufreeb ue (tSort s) &&
    match nth_error (mvp_compile Σ kn target md).(ind_bodies) ind.(inductive_ind) with
    | Some b =>
      let rs := skipn #|md.(ind_params)| pars in
      (b.(ind_sort) == s) &&
      (pars == mvp_params_at #|md.(ind_params)| (o + #|caps|) ++ rs) &&
      mvp_rel_inst_check_loc loc o (md.(ind_params) ,,, nested_binders_context caps) rs
        (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (o + #|caps|))) 0
          (List.rev (subst_instance (mvp_instance md) b.(ind_indices))))
    | None => false
    end
  | _ => false
  end.

(** The check walks the field [X] itself (not its reduct): its products
    are checked as in [mvp_beta_redccb], its leaf is reduced and the
    resulting copy reference is checked with the arguments of the leaf as
    local candidates. *)
Fixpoint mvp_beta_redlcb (caps : list nested_binder) (o : nat) (X : term) (s : sort) : bool :=
  match X with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) && mvp_beta_redlcb caps (S o) T s2
  | tApp _ _ _ _ _ _ _ =>
    match mvp_beta_leaf target X with
    | Some t' => mvp_beta_redlc_indb caps (mvp_loc_argb (mvp_args X)) o t' s
    | None => false
    end
  | _ => false
  end.

Definition mvp_beta_lccopyb (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  mvp_cx && negb (isSome (mvp_beta_src target X)) && mvp_beta_redlcb caps q X s.

Lemma mvp_beta_redlc_indb_inv caps loc o t s : mvp_beta_redlc_indb caps loc o t s = true ->
  ∑ ind u pars, t = tInd ind u pars.
Proof.
  rw /mvp_beta_redlc_indb. intros h. destruct t; cbv beta iota in h; try discriminate.
  do 3 eexists; reflexivity.
Qed.

Lemma mvp_beta_lccopyb_off caps q X s : mvp_cx = false -> mvp_beta_lccopyb caps q X s = false.
Proof. rw /mvp_beta_lccopyb. by move=> ->. Qed.

(** Run 48 (route G; moved here from NestedMvpLamUp.v in run 49, text
    unchanged): the β-field [P x] of a key whose argument [P] is
    [λ t. Up .. (copy .. t)].  The compiler's reduct ([mvp_beta_leaf]) drops
    the lifts, so the copy field is the bare reference [copy .. x], typed at
    the source [b] of the innermost lift ([mvp_beta_src]), which must be the
    sort of the copy: the check is the local-index check [mvp_beta_redlcb]
    at [b] instead of the field sort [s], plus the lift chain of the lambda
    body from [b] to [s] ([mvp_upc]).  [mvp_beta_lccopyb] is the same check
    for an unlifted body ([mvp_beta_src] undefined).  Read by
    [mvp_beta_alt] behind [mvp_gx] (run 49). *)
Definition mvp_beta_lcupb (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  if mvp_cx then
    match mvp_beta_src target X with
    | Some b =>
      match mvp_lam_body #|mvp_args X| (mvp_head X) with
      | Some bdy =>
        match mvp_upc ue bdy s with
        | Some (b', _) => if b' == b then mvp_beta_redlcb caps q X b else false
        | None => false
        end
      | None => false
      end
    | None => false
    end
  else false.

Lemma mvp_beta_lcupb_inv caps q X s : mvp_beta_lcupb caps q X s = true ->
  ∑ b, mvp_beta_src target X = Some b /\ mvp_up_chain b s /\
       mvp_beta_redlcb caps q X b = true.
Proof.
  rw /mvp_beta_lcupb. destruct mvp_cx; [|discriminate].
  destruct (mvp_beta_src target X) as [b|]; [|discriminate].
  destruct (mvp_lam_body _ _) as [bdy|]; [|discriminate].
  destruct (mvp_upc ue bdy s) as [[b' x]|] eqn:hu; [|discriminate].
  destruct (b' == b) eqn:e; [|discriminate]. apply eqb_eq in e. intros h. subst b'. exists b.
  repeat split; [eapply mvp_upc_chain; exact hu|exact h].
Qed.

Lemma mvp_beta_lcupb_off caps q X s : mvp_cx = false -> mvp_beta_lcupb caps q X s = false.
Proof. rw /mvp_beta_lcupb. by move=> ->. Qed.

Lemma mvp_beta_lcupb_nosrc caps q X s : mvp_beta_src target X = None -> mvp_beta_lcupb caps q X s = false.
Proof. rw /mvp_beta_lcupb. move=> ->. by destruct mvp_cx. Qed.

(** The alternative as it was until run 9 stage 2, kept under its own
    name; it implies the present one. *)
Definition mvp_beta_alt_r9 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  mvp_beta_clamb caps k.1.2 (combine k.2 (List.rev cmd.(ind_params))) (#|caps| + q) X s.

(** The alternative as it was until run 11, kept under its own name. *)
Definition mvp_beta_alt_r10 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  mvp_beta_alt_r9 caps k cmd q X s || mvp_beta_copyb caps q X s.

(** The alternative as it was until run 26, kept under its own name. *)
Definition mvp_beta_alt_r26 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  mvp_beta_alt_r10 caps k cmd q X s || mvp_beta_ccopyb caps q X s.

(** Run 27: the local-index alternative, only at [mvp_cx]. *)
Definition mvp_beta_alt (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  if mvp_beta_alt_r26 caps k cmd q X s || mvp_beta_lccopyb caps q X s then true
  else if mvp_gx then mvp_beta_lcupb caps q X s else false.
(* Run 49 (route G): the lifted local-index alternative [mvp_beta_lcupb]
   last, behind the eighteenth switch [mvp_gx], in the form
   [if old then true else if switch then new else false]. *)

Lemma mvp_beta_alt_orb caps k cmd q X s : mvp_beta_alt caps k cmd q X s =
  mvp_beta_alt_r26 caps k cmd q X s || mvp_beta_lccopyb caps q X s || (mvp_gx && mvp_beta_lcupb caps q X s).
Proof.
  rw /mvp_beta_alt.
  by case: (mvp_beta_alt_r26 _ _ _ _ _ _); case: (mvp_beta_lccopyb _ _ _ _); case: mvp_gx.
Qed.

Lemma mvp_beta_alt_gx_off caps k cmd q X s : mvp_gx = false ->
  mvp_beta_alt caps k cmd q X s = mvp_beta_alt_r26 caps k cmd q X s || mvp_beta_lccopyb caps q X s.
Proof. intros h. by rw mvp_beta_alt_orb h orb_false_r. Qed.

Lemma mvp_beta_alt_of_r26 caps k cmd q X s : mvp_beta_alt_r26 caps k cmd q X s -> mvp_beta_alt caps k cmd q X s.
Proof. rw /mvp_beta_alt. by move=> ->. Qed.

Lemma mvp_beta_alt_off caps k cmd q X s : mvp_cx = false -> mvp_beta_alt caps k cmd q X s = mvp_beta_alt_r26 caps k cmd q X s.
Proof. intros h. by rw mvp_beta_alt_orb mvp_beta_lccopyb_off // mvp_beta_lcupb_off // andb_false_r !orb_false_r. Qed.

Lemma mvp_beta_alt_of_r10 caps k cmd q X s : mvp_beta_alt_r10 caps k cmd q X s -> mvp_beta_alt caps k cmd q X s.
Proof. intros h. apply mvp_beta_alt_of_r26. rw /mvp_beta_alt_r26. by rw h. Qed.

Lemma mvp_beta_alt_of_r9 caps k cmd q X s : mvp_beta_alt_r9 caps k cmd q X s -> mvp_beta_alt caps k cmd q X s.
Proof. intros h. apply mvp_beta_alt_of_r10. by rw /mvp_beta_alt_r10 h. Qed.
Definition mvp_beta_noalt (q : nat) (X : term) (s : sort) : bool := false.

(** E2 stage 3 (K1): the lifts of a lifted β-field accepted by the capture
    check form a chain of accepted lifts, from the sort of its reduct to the
    sort of the field. *)
Lemma mvp_beta_alt_up caps k cmd q X s b :
  mvp_beta_alt caps k cmd q X s = true -> mvp_beta_src target X = Some b -> mvp_up_chain b s.
Proof.
  rw mvp_beta_alt_orb. move=> /orP [/orP [h|h]|/andP [_ h]];
    [|intros hs; move: h; rw /mvp_beta_lccopyb hs andb_false_r; discriminate
     |intros hs; destruct (mvp_beta_lcupb_inv _ _ _ _ h) as (b' & hb & hc & _); rw hb in hs; injection hs as <-; exact hc].
  move: h. rw /mvp_beta_alt_r26. move=> /orP [h|h]; [|intros hs; move: h; rw /mvp_beta_ccopyb hs; discriminate].
  move: h. rw /mvp_beta_alt_r10. move=> /orP [h|h]; [|intros hs; move: h; rw /mvp_beta_copyb hs; discriminate].
  move: h. rw /mvp_beta_alt_r9. set cands := combine _ _. set d := _ + q.
  destruct X as [| | | | | | | |na0 sA0 sB0 A0 B0 lam x| | | | | | | | | | | ]; try discriminate. intros h hs.
  have hex : exists ap : term × context_decl,
      mvp_clamn_arg_mb ue Σ target md caps k.1.2 ap.1 ap.2 && mvp_lamn_sortb k.1.2 ap.2 s &&
      (mvp_head lam == lift0 (d - #|caps|) ap.1) = true.
  { cbn [mvp_beta_clamb] in h. move/orP: h => [/existsb_exists [ap [_ h]]|/existsb_exists [ap [_ h]]]; exists ap; [|exact h].
    exact (mvp_clam_cand_of1 _ _ _ _ _ _ h). }
  destruct hex as [ap hap]. move/andP: hap => [/andP [h1 h2] h3].
  apply eqb_eq in h2, h3.
  have hsp := mvp_clamn_mbP ue Σ target md caps _ _ _ h1.
  move: hs. rw /mvp_beta_src mvp_head_tApp h3.
  destruct (mvp_lam_body _ _) as [bdy|] eqn:hl; [|discriminate].
  destruct (mvp_lam_body_lift_inv _ _ _ _ _ hl) as (b0 & hl0 & ->). rw mvp_up_src_lift.
  destruct (mvp_strip_up _); try discriminate. destruct (_ == _); [|discriminate]. intros hs.
  destruct (mvp_clamn_spec_up _ _ _ _ _ _ _ _ hsp _ _ _ hl0 hs) as (s' & es & hle).
  rw h2 in es. injection es as <-. exact hle.
Qed.

(** G6b: [m] is the number of captures of the key; the copy fields live
    after the capture telescope, so a reduct at field [q] is read at depth
    [m + q].  Capture-free keys have [m = 0].  [cd] lists the capture types,
    innermost first: the argument of a β-redex may be a capture variable
    ([P n] at the key [(fun k => T, n)]), whose value lies in its (closed)
    capture type.  The [q] earlier container fields get a dummy domain
    ([tRel 0] is never [mvp_wf 0]), so a redex argument bound by an earlier
    container field is still refused; with [cd = []] this is the check
    without captures. *)
Definition mvp_beta_doms (cd : list term) (q : nat) : list term :=
  match cd with [] => [] | _ => repeat (tRel 0) q ++ cd end.
Definition mvp_cap_doms (caps : list nested_binder) : list term := List.rev (map nb_type caps).
(** G7c-2a: the domain entry of an earlier container field.  A fixed field
    (no occurrence of the container) that is not a β-field enters with its
    key-specialised type [X]; every other field keeps the dummy.  Only the
    entries that are [mvp_wf 0] are ever used ([mvp_beta_okb]).  The
    accumulator [fd] of the field check is [None] in closed mode (the
    domains are [mvp_beta_doms], as before) and [Some l] in capture mode,
    [l] listing the entries of the earlier fields, innermost first. *)
Definition mvp_fdom (kc : kername) (t X : term) : term :=
  if no_ind_occ kc t && match mvp_beta target X with Some _ => false | None => true end then X else tRel 0.
Definition mvp_beta_fdom (k : mvp_key) (q : nat) (dc : context_decl) : term :=
  mvp_fdom k.1.1 dc.(decl_type) (mvp_beta_spec k q dc.(decl_type)).
Definition mvp_beta_fdoms (fd : option (list term)) (cd : list term) (q : nat) : list term :=
  match fd with None => mvp_beta_doms cd q | Some l => l ++ cd end.
Fixpoint mvp_beta_fdl (k : mvp_key) (q : nat) (Ξ : context) (l : list term) : list term :=
  match Ξ with [] => l | dc :: Ξ => mvp_beta_fdl k (S q) Ξ (mvp_beta_fdom k q dc :: l) end.

(** G7c-1: [alt] is the alternative check of the β-field ([old || alt]):
    [mvp_beta_noalt] in closed mode, [mvp_beta_alt] in capture mode. *)
(** G7c-3: the closed gate ([fd = None]) stays single-redex: a β-field
    must be one of the pre-G7c-3 [mvp_beta1]. *)
Definition mvp_beta_single (fd : option (list term)) (X : term) : bool :=
  match fd with None => isSome (mvp_beta1 target X) | Some _ => true end.

(** Gate gaps after E2, step 1c (c1): the closedness test of the domain
    annotation of a β-field redex.  [mvp_wfc] is [mvp_wf] with one more
    case, a constant (it has no variable, and the model well-scopedness
    [wfm] has that case).  It is used in capture mode with the flag on;
    otherwise the test is [mvp_wf 0] as before.  [mvp_beta_fieldb_e2] is
    the previous text of the field check. *)
Fixpoint mvp_wfc (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => mvp_wfc k A && mvp_wfc (S k) B
  | tInd _ _ args => forallb (mvp_wfc k) args
  | tConst _ _ => true
  | _ => false
  end.

Lemma mvp_wfc_of_wf k t : mvp_wf k t = true -> mvp_wfc k t = true.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

Definition mvp_beta_aok (fd : option (list term)) : term -> bool :=
  match fd with
  | Some _ => if mvp_extb then (fun A => if mvp_wfc 0 A then true else mvp_wfu 0 A) else mvp_wf 0
  | None => mvp_wf 0
  end.
(* Run 55: in capture mode, [mvp_wfc 0], else (lazily) [mvp_wfu 0], the domain
   test through [tUp] that the model side already reads
   ([tau_copy_ifields_certb] of ModelNestedNormBlock.v, which weakened the gate's
   test to [mvp_wfu 0] since run 51). A proved widening of an internal
   predicate: [mvp_wfc 0 A -> mvp_wfu 0 A] ([mvp_wfu_of_wfc0]), so the value is
   unchanged on every domain the previous test accepted; no switch (as run 54's
   [mvp_ycv] widening). *)

Lemma mvp_wfu_of_wfc0 k t : mvp_wfc k t = true -> mvp_wfu k t = true.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

Lemma mvp_beta_aok_of_wf fd A : mvp_wf 0 A -> mvp_beta_aok fd A.
Proof.
  rw /mvp_beta_aok. destruct fd; [|done]. destruct mvp_extb; [|done]. intros h. by rw (mvp_wfc_of_wf 0 A h).
Qed.

Lemma mvp_beta_aok_wfu fd A : mvp_beta_aok fd A -> mvp_wfu 0 A.
Proof.
  rw /mvp_beta_aok. destruct fd; [destruct mvp_extb|].
  - case: ifP => [h _|_]; [exact (mvp_wfu_of_wfc0 0 A h)|exact id].
  - intros h. exact (mvp_wfu_of_wfc0 0 A (mvp_wfc_of_wf 0 A h)).
  - intros h. exact (mvp_wfu_of_wfc0 0 A (mvp_wfc_of_wf 0 A h)).
Qed.

Lemma mvp_beta_aok_old fd A : match fd with Some _ => if mvp_extb then mvp_wfc 0 A else mvp_wf 0 A | None => mvp_wf 0 A end -> mvp_beta_aok fd A.
Proof. rw /mvp_beta_aok. destruct fd; [|exact id]. destruct mvp_extb; [|exact id]. intros h. by rw h. Qed.

Definition mvp_beta_fieldb_e2 (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  let X := mvp_beta_spec k q dc.(decl_type) in
  match mvp_beta target X with
  | None => true
  | Some t' => mvp_beta_single fd X &&
               mvp_beta_okb (mvp_wf 0) (fun _ _ => false) (mvp_beta_fdoms fd cd q) X &&
               (* E2 stage 3 (K1): the syntactic check of the reduct is
                  for the fields without lift *)
               (negb (isSome (mvp_beta_src target X)) && mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
                alt q X (subst_instance k.1.2 dc.(decl_sort)))
  end.

Definition mvp_beta_fieldb_r13 (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  let X := mvp_beta_spec k q dc.(decl_type) in
  match mvp_beta target X with
  | None => true
  | Some t' => mvp_beta_single fd X &&
               mvp_beta_okb (mvp_beta_aok fd) (fun _ _ => false) (mvp_beta_fdoms fd cd q) X &&
               (* E2 stage 3 (K1): the syntactic check of the reduct is
                  for the fields without lift *)
               (negb (isSome (mvp_beta_src target X)) && mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
                alt q X (subst_instance k.1.2 dc.(decl_sort)))
  end.

(** Run 14 (X): the closed-argument oracle of the β side condition.  A
    redex argument that is not a bound variable is accepted when it is
    closed, universe-closed (or within the level set [ue]), its expected
    domain [A] is closed and universe-closed, and [mvp_check] types it
    against [A] in the empty context of [Σ] (so it mentions no name of the
    block being compiled), and [A] itself is inferred to be a type
    ([mvp_xtypeb]; the model needs [A] well formed and this fork has no
    validity lemma).  It is used with the field accumulator only
    ([mvp_beta_xok], capture mode); in the closed gate the oracle stays
    [fun _ _ => false].  [mvp_beta_fieldb_r13] is the field check before. *)
Definition mvp_xtypeb (A : term) : bool :=
  mvp_ufreeb ue A &&
  match mvp_infer (lookup_global Σ) mvp_mono_inst [] A with Some (tSort _) => true | _ => false end.

Definition mvp_xokb (x A : term) : bool :=
  closedu 0 x && mvp_ufreeb ue x && closedn 0 x && closedu 0 A && closedn 0 A &&
  mvp_check (lookup_global Σ) mvp_mono_inst [] x A && mvp_xtypeb A.

Definition mvp_beta_xok (fd : option (list term)) : term -> term -> bool :=
  match fd with
  | Some _ => mvp_xokb
  | None => fun _ _ => false
  end.

Lemma mvp_beta_xok_false fd x A : (fun _ _ => false) x A -> mvp_beta_xok fd x A.
Proof. discriminate. Qed.

Definition mvp_beta_fieldb (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  let X := mvp_beta_spec k q dc.(decl_type) in
  match mvp_beta target X with
  | None => true
  | Some t' => mvp_beta_single fd X &&
               mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xok fd) (mvp_beta_fdoms fd cd q) X &&
               (* E2 stage 3 (K1): the syntactic check of the reduct is
                  for the fields without lift *)
               (negb (isSome (mvp_beta_src target X)) && mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
                alt q X (subst_instance k.1.2 dc.(decl_sort)))
  end.

Definition mvp_is_betab (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  no_ind_occ k.1.1 dc.(decl_type) &&
  match mvp_beta target (mvp_beta_spec k q dc.(decl_type)) with Some _ => true | None => false end.

Fixpoint mvp_no_betab (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T => negb (mvp_is_betab k q dc) && mvp_no_betab k (S q) T
  end.

Fixpoint mvp_beta_fieldsb (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    mvp_beta_fieldb alt fd m cd k q dc &&
    (negb (no_ind_occ k.1.1 dc.(decl_type)) || mvp_is_betab k q dc || negb seen || mvp_copy_late_fieldb Σ cmd q dc) &&
    mvp_beta_fieldsb alt (option_map (cons (mvp_beta_fdom k q dc)) fd) m cd k cmd (seen || mvp_is_betab k q dc) (S q) T
  end.

(** The leading fields up to the first non-fixed or β-field. *)
Fixpoint mvp_blead (k : mvp_key) (q : nat) (A : context) : nat :=
  match A with
  | [] => 0
  | dc :: A => if no_ind_occ k.1.1 dc.(decl_type) && negb (mvp_is_betab k q dc) then S (mvp_blead k (S q) A) else 0
  end.

Definition mvp_cmd_index_freeb (cmd : mutual_inductive_body) : bool :=
  forallb (fun cb => is_nil cb.(ind_indices) && forallb (fun c => is_nil c.(cstr_indices)) cb.(ind_ctors)) cmd.(ind_bodies).

(** G7c-2b: the lead checks of an indexed container at the β-lead [mvp_blead]
    (indices of recursive fields and of the result mention only the fields before
    the first β-field). *)
Definition mvp_blead_okb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    mvp_lead_ctorb_at false Σ k.1.1 cmd (mvp_blead k 0 (List.rev c.(cstr_args))) bc c) bc.(ind_ctors)) cmd.(ind_bodies).

(** The index side of the key check: no index at all, or no β-field (then the
    lead checks of [mvp_copy_lead_okb] apply as they are), or -- with the field
    accumulator only, i.e. never in the closed gate -- the lead checks at the β-lead. *)
Definition mvp_beta_idx_okb_e2 (fd : option (list term)) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_cmd_index_freeb cmd || mvp_ctors_allb cmd (mvp_no_betab k 0) ||
  match fd with Some _ => mvp_blead_okb k cmd | None => false end.

(** Gate gap (c-idx), after E2: the lead checks at the β-lead with the
    conversion oracle of the copies ([mvp_copy_cv], the one of
    [mvp_copy_lead_cvb]).  [mvp_blead_okb] is the syntactic check from before
    E1; the consumers ([NestedMvpCtorTyping]) already work with the checks
    [mvp_lead_ctorb_at_g] at [mvp_lead_cvic (mvp_copy_cv Σ) Σ], so this
    disjunct needs no new proof obligation.  It is guarded by the mode flag
    [mvp_extb]: at [mvp_orc_none] the check is the previous one
    ([mvp_beta_idx_okb_e2], kept by name). *)
Definition mvp_blead_cvb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cv Σ) Σ) k.1.1 cmd (mvp_blead k 0 (List.rev c.(cstr_args))) bc c)
      bc.(ind_ctors)) cmd.(ind_bodies).

Definition mvp_beta_idx_okb (fd : option (list term)) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_cmd_index_freeb cmd || mvp_ctors_allb cmd (mvp_no_betab k 0) ||
  match fd with Some _ => mvp_blead_okb k cmd || mvp_extb && mvp_blead_cvb k cmd | None => false end.

Lemma mvp_beta_idx_okb_of_e2 fd k cmd : mvp_beta_idx_okb_e2 fd k cmd -> mvp_beta_idx_okb fd k cmd.
Proof.
  rw /mvp_beta_idx_okb_e2 /mvp_beta_idx_okb. destruct fd; [|done].
  move=> /orP [->|->]; by rw ?orb_true_r.
Qed.

Definition mvp_beta_key_okb (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (mvp_beta_fieldsb alt fd m cd k cmd false 0) &&
  mvp_beta_idx_okb fd k cmd.

(** In the closed gate the index side is literally the old one. *)
Lemma mvp_beta_idx_okb_none k cmd :
  mvp_beta_idx_okb None k cmd = mvp_cmd_index_freeb cmd || mvp_ctors_allb cmd (mvp_no_betab k 0).
Proof. rw /mvp_beta_idx_okb. apply orb_false_r. Qed.
Lemma mvp_beta_idx_okb_of_none l k cmd : mvp_beta_idx_okb None k cmd -> mvp_beta_idx_okb (Some l) k cmd.
Proof. rw mvp_beta_idx_okb_none /mvp_beta_idx_okb. by move=> ->. Qed.

(** Run 53 (fix 1): the lead checks at the β-lead with the δ/β oracle
    [mvp_copy_cvy], and the index side that tries them -- behind the switch
    given as argument ([mvp_yx] in the gate) -- after [mvp_beta_idx_okb]. *)
Definition mvp_blead_cvyb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cvy Σ) Σ) k.1.1 cmd (mvp_blead k 0 (List.rev c.(cstr_args))) bc c)
      bc.(ind_ctors)) cmd.(ind_bodies).

Definition mvp_beta_idx_okb_y (yx : bool) (fd : option (list term)) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_beta_idx_okb fd k cmd then true
  else if yx then (match fd with Some _ => if mvp_extb then mvp_blead_cvyb k cmd else false | None => false end)
  else false.

Lemma mvp_beta_idx_okb_y_false fd k cmd : mvp_beta_idx_okb_y false fd k cmd = mvp_beta_idx_okb fd k cmd.
Proof. rw /mvp_beta_idx_okb_y. by destruct (mvp_beta_idx_okb fd k cmd). Qed.

Lemma mvp_beta_idx_okb_y_mono fd k cmd : mvp_beta_idx_okb_y false fd k cmd -> mvp_beta_idx_okb_y true fd k cmd.
Proof. rw /mvp_beta_idx_okb_y. by destruct (mvp_beta_idx_okb fd k cmd). Qed.

Lemma mvp_beta_idx_okb_y_inv yx fd k cmd : mvp_beta_idx_okb_y yx fd k cmd ->
  mvp_beta_idx_okb fd k cmd \/ (fd <> None /\ mvp_extb /\ mvp_blead_cvyb k cmd).
Proof.
  rw /mvp_beta_idx_okb_y. destruct (mvp_beta_idx_okb fd k cmd); [by left|].
  destruct yx; [|discriminate]. destruct fd; [|discriminate]. destruct mvp_extb; [|discriminate].
  intros h. right. by split.
Qed.

Definition mvp_beta_key_okb_y (yx : bool) (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (mvp_beta_fieldsb alt fd m cd k cmd false 0) &&
  mvp_beta_idx_okb_y yx fd k cmd.

Lemma mvp_beta_key_okb_y_false alt fd m cd k cmd : mvp_beta_key_okb_y false alt fd m cd k cmd = mvp_beta_key_okb alt fd m cd k cmd.
Proof. rw /mvp_beta_key_okb_y /mvp_beta_key_okb mvp_beta_idx_okb_y_false. reflexivity. Qed.

Lemma mvp_beta_key_okb_y_mono alt fd m cd k cmd : mvp_beta_key_okb_y false alt fd m cd k cmd -> mvp_beta_key_okb_y true alt fd m cd k cmd.
Proof. rw /mvp_beta_key_okb_y. move/andP => [-> h]. exact (mvp_beta_idx_okb_y_mono _ _ _ h). Qed.

Lemma mvp_beta_key_okb_y_of yx alt fd m cd k cmd : mvp_beta_key_okb alt fd m cd k cmd -> mvp_beta_key_okb_y yx alt fd m cd k cmd.
Proof.
  rw -mvp_beta_key_okb_y_false. destruct yx; [exact (mvp_beta_key_okb_y_mono _ _ _ _ _ _)|exact id].
Qed.

(** The alternative only widens the check. *)
Lemma mvp_beta_fieldb_of_old alt fd m cd k q dc : mvp_beta_fieldb mvp_beta_noalt fd m cd k q dc -> mvp_beta_fieldb alt fd m cd k q dc.
Proof.
  rw /mvp_beta_fieldb. destruct (mvp_beta target _); [|done].
  rw /mvp_beta_noalt orb_false_r. by move/andP => [-> ->].
Qed.

Lemma mvp_beta_fieldsb_of_old alt m cd k cmd T : forall fd seen q,
  mvp_beta_fieldsb mvp_beta_noalt fd m cd k cmd seen q T -> mvp_beta_fieldsb alt fd m cd k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros fd seen q; cbn [mvp_beta_fieldsb]; [done|].
  move/andP => [/andP [h1 h2] h3]. by rw (mvp_beta_fieldb_of_old alt _ _ _ _ _ _ h1) h2 (IH _ _ _ h3).
Qed.

Lemma mvp_beta_key_okb_of_old alt fd m cd k cmd : mvp_beta_key_okb mvp_beta_noalt fd m cd k cmd -> mvp_beta_key_okb alt fd m cd k cmd.
Proof.
  rw /mvp_beta_key_okb. move/andP => [h1 ->]. rw andb_true_r.
  move: h1. rw /mvp_ctors_allb. move/forallb_forall => h1. apply/forallb_forall => b hb.
  move: (h1 b hb). move/forallb_forall => h2. apply/forallb_forall => c hc.
  exact (mvp_beta_fieldsb_of_old alt _ _ _ _ _ _ _ _ (h2 c hc)).
Qed.

(** G7c-2a: the accumulated domains only widen the check.  The dummy
    entries of [mvp_beta_doms] are never [mvp_wf 0], and [mvp_beta_okb] is
    monotone in the entries that are. *)
Lemma mvp_beta_doms_nth cd q i B : nth_error (mvp_beta_doms cd q) i = Some B ->
  (i < q /\ B = tRel 0) \/ (q <= i /\ nth_error cd (i - q) = Some B).
Proof.
  unfold mvp_beta_doms. destruct cd as [|c cd]; [destruct i; discriminate|]. intro h.
  destruct (Nat.ltb_spec i q) as [lt|ge].
  - left. split; [exact lt|]. rw nth_error_app1 in h; [now rw repeat_length|].
    exact (repeat_spec _ _ _ (nth_error_In _ _ h)).
  - right. split; [exact ge|]. rw nth_error_app2 in h; [now rw repeat_length|].
    now rw repeat_length in h.
Qed.

Lemma mvp_beta_argsb_mono (aok : term -> bool) xok args : forall doms doms',
  (forall i A, nth_error doms i = Some A -> aok A -> nth_error doms' i = Some A) -> forall l,
  mvp_beta_argsb aok xok doms l args -> mvp_beta_argsb aok xok doms' l args.
Proof.
  induction args as [|[[sB A] x] args IH]; intros doms doms' hd l; cbn [mvp_beta_argsb]; [done|].
  destruct l; try done. move/andP => [hx0 hr]. rw (IH _ _ hd _ hr) andb_true_r.
  move: hx0. rw /mvp_beta_argb. move/andP => [/andP [h1 ha] hx]. rw h1 ha /=.
  destruct x; try exact hx. move/orP: hx => [hx|hx]; [|by rw hx orb_true_r].
  apply eqb_eq in hx. by rw (hd _ _ hx ha) eqb_refl.
Qed.

Lemma mvp_beta_okb_mono (aok : term -> bool) xok X : forall doms doms',
  (forall i A, nth_error doms i = Some A -> aok A -> nth_error doms' i = Some A) ->
  mvp_beta_okb aok xok doms X -> mvp_beta_okb aok xok doms' X.
Proof.
  induction X; intros doms doms' hd; cbn [mvp_beta_okb]; try done.
  - apply IHX2. intros [|i] A0; cbn; [done|]. apply hd.
  - clear IHX1 IHX2 IHX3 IHX4. rw /mvp_beta_leaf_okb. destruct (mvp_lam_body _ _) as [b|]; [|done].
    destruct (mvp_strip_up b); try done.
    exact (mvp_beta_argsb_mono aok xok _ _ _ hd _).
Qed.

Lemma mvp_beta_argsb_aok_mono (aok aok' : term -> bool) xok doms : (forall A, aok A -> aok' A) ->
  forall args l, mvp_beta_argsb aok xok doms l args -> mvp_beta_argsb aok' xok doms l args.
Proof.
  intros ha. induction args as [|[[sB A] x] args IH]; intros l; cbn [mvp_beta_argsb]; [done|].
  destruct l; try done. move/andP => [hx0 hr]. rw (IH _ hr) andb_true_r.
  move: hx0. rw /mvp_beta_argb. move/andP => [/andP [h1 h2] hx]. by rw h1 (ha _ h2) hx.
Qed.

Lemma mvp_beta_okb_aok_mono (aok aok' : term -> bool) xok X : (forall A, aok A -> aok' A) ->
  forall doms, mvp_beta_okb aok xok doms X -> mvp_beta_okb aok' xok doms X.
Proof.
  intros ha. induction X; intros doms; cbn [mvp_beta_okb]; try done.
  - apply IHX2.
  - clear IHX1 IHX2 IHX3 IHX4. rw /mvp_beta_leaf_okb. destruct (mvp_lam_body _ _) as [b|]; [|done].
    destruct (mvp_strip_up b); try done.
    exact (mvp_beta_argsb_aok_mono aok aok' xok _ ha _ _).
Qed.

Lemma mvp_beta_argsb_xok_mono (aok : term -> bool) (xok xok' : term -> term -> bool) doms :
  (forall x A, xok x A -> xok' x A) ->
  forall args l, mvp_beta_argsb aok xok doms l args -> mvp_beta_argsb aok xok' doms l args.
Proof.
  intros hx. induction args as [|[[sB A] x] args IH]; intros l; cbn [mvp_beta_argsb]; [done|].
  destruct l; try done. move/andP => [hx0 hr]. rw (IH _ hr) andb_true_r.
  move: hx0. rw /mvp_beta_argb. move/andP => [h1 h2]. rw h1 /=.
  destruct x; try exact (hx _ _ h2). move/orP: h2 => [->|h2]; [done|]. by rw (hx _ _ h2) orb_true_r.
Qed.

Lemma mvp_beta_okb_xok_mono (aok : term -> bool) (xok xok' : term -> term -> bool) X :
  (forall x A, xok x A -> xok' x A) ->
  forall doms, mvp_beta_okb aok xok doms X -> mvp_beta_okb aok xok' doms X.
Proof.
  intros hx. induction X; intros doms; cbn [mvp_beta_okb]; try done.
  - apply IHX2.
  - clear IHX1 IHX2 IHX3 IHX4. rw /mvp_beta_leaf_okb. destruct (mvp_lam_body _ _) as [b|]; [|done].
    destruct (mvp_strip_up b); try done.
    exact (mvp_beta_argsb_xok_mono aok xok xok' _ hx _ _).
Qed.

(** Run 14 (X): the field check before the closed-argument oracle implies
    the current one. *)
Lemma mvp_beta_fieldb_of_r13 alt fd m cd k q dc : mvp_beta_fieldb_r13 alt fd m cd k q dc -> mvp_beta_fieldb alt fd m cd k q dc.
Proof.
  rw /mvp_beta_fieldb_r13 /mvp_beta_fieldb. destruct (mvp_beta target _); [|done].
  move/andP => [/andP [-> h1] ->]. rw andb_true_r /=.
  exact (mvp_beta_okb_xok_mono _ _ _ _ (mvp_beta_xok_false fd) _ h1).
Qed.

Fixpoint mvp_beta_fieldsb_r13 (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    mvp_beta_fieldb_r13 alt fd m cd k q dc &&
    (negb (no_ind_occ k.1.1 dc.(decl_type)) || mvp_is_betab k q dc || negb seen || mvp_copy_late_fieldb Σ cmd q dc) &&
    mvp_beta_fieldsb_r13 alt (option_map (cons (mvp_beta_fdom k q dc)) fd) m cd k cmd (seen || mvp_is_betab k q dc) (S q) T
  end.

Definition mvp_beta_key_okb_r13 (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (mvp_beta_fieldsb_r13 alt fd m cd k cmd false 0) &&
  mvp_beta_idx_okb fd k cmd.

Lemma mvp_beta_fieldsb_of_r13 alt m cd k cmd T : forall fd seen q,
  mvp_beta_fieldsb_r13 alt fd m cd k cmd seen q T -> mvp_beta_fieldsb alt fd m cd k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros fd seen q; cbn [mvp_beta_fieldsb mvp_beta_fieldsb_r13]; [done|].
  move/andP => [/andP [h1 h2] h3]. by rw (mvp_beta_fieldb_of_r13 _ _ _ _ _ _ _ h1) h2 (IH _ _ _ h3).
Qed.

Lemma mvp_beta_key_okb_of_r13 alt fd m cd k cmd : mvp_beta_key_okb_r13 alt fd m cd k cmd -> mvp_beta_key_okb alt fd m cd k cmd.
Proof.
  rw /mvp_beta_key_okb_r13 /mvp_beta_key_okb. move/andP => [h1 ->]. rw andb_true_r.
  move: h1. rw /mvp_ctors_allb. move/forallb_forall => h1. apply/forallb_forall => b hb.
  move: (h1 b hb). move/forallb_forall => h2. apply/forallb_forall => c hc.
  exact (mvp_beta_fieldsb_of_r13 _ _ _ _ _ _ _ _ _ (h2 c hc)).
Qed.

(** In the closed gate (no field accumulator) the two checks are equal. *)
Lemma mvp_beta_fieldb_r13_none alt m cd k q dc : mvp_beta_fieldb_r13 alt None m cd k q dc = mvp_beta_fieldb alt None m cd k q dc.
Proof. reflexivity. Qed.

(** The previous field check implies the new one. *)
Lemma mvp_beta_fieldb_of_e2 alt fd m cd k q dc : mvp_beta_fieldb_e2 alt fd m cd k q dc -> mvp_beta_fieldb alt fd m cd k q dc.
Proof.
  rw /mvp_beta_fieldb_e2 /mvp_beta_fieldb. destruct (mvp_beta target _); [|done].
  move/andP => [/andP [-> h1] ->]. rw andb_true_r /=.
  exact (mvp_beta_okb_xok_mono _ _ _ _ (mvp_beta_xok_false fd) _
    (mvp_beta_okb_aok_mono (mvp_wf 0) _ _ _ (mvp_beta_aok_of_wf fd) _ h1)).
Qed.

Lemma mvp_beta_fdoms_of_none l cd q : #|l| = q -> forall i A, nth_error (mvp_beta_fdoms None cd q) i = Some A ->
  mvp_wf 0 A -> nth_error (mvp_beta_fdoms (Some l) cd q) i = Some A.
Proof.
  intros hl i A h hA. cbn [mvp_beta_fdoms] in h |- *.
  destruct (mvp_beta_doms_nth _ _ _ _ h) as [[_ ->]|[hge hn]]; [discriminate|].
  rw nth_error_app2; [lia|]. by rw hl.
Qed.

Lemma mvp_beta_fieldb_of_none alt l m cd k q dc : #|l| = q ->
  mvp_beta_fieldb alt None m cd k q dc -> mvp_beta_fieldb alt (Some l) m cd k q dc.
Proof.
  intros hl. rw /mvp_beta_fieldb. destruct (mvp_beta target _); [|done].
  move/andP => [/andP [_ h1] ->]. rw andb_true_r. cbn [mvp_beta_single andb].
  apply (mvp_beta_okb_aok_mono (mvp_wf 0) _ _ _ (mvp_beta_aok_of_wf (Some l))).
  apply (mvp_beta_okb_xok_mono _ _ _ _ (mvp_beta_xok_false (Some l))).
  exact (mvp_beta_okb_mono _ _ _ _ _ (mvp_beta_fdoms_of_none l cd q hl) h1).
Qed.

Lemma mvp_beta_fieldsb_of_none alt m cd k cmd T : forall l seen q, #|l| = q ->
  mvp_beta_fieldsb alt None m cd k cmd seen q T -> mvp_beta_fieldsb alt (Some l) m cd k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros l seen q hl; cbn [mvp_beta_fieldsb option_map]; [done|].
  move/andP => [/andP [h1 h2] h3]. rw (mvp_beta_fieldb_of_none alt _ _ _ _ _ _ hl h1) h2 /=.
  apply IH; [cbn; lia|exact h3].
Qed.

Lemma mvp_beta_key_okb_of_none alt m cd k cmd : mvp_beta_key_okb alt None m cd k cmd -> mvp_beta_key_okb alt (Some []) m cd k cmd.
Proof.
  rw /mvp_beta_key_okb. move/andP => [h1 h0]. rw (mvp_beta_idx_okb_of_none [] _ _ h0) andb_true_r.
  move: h1. rw /mvp_ctors_allb. move/forallb_forall => h1. apply/forallb_forall => b hb.
  move: (h1 b hb). move/forallb_forall => h2. apply/forallb_forall => c hc.
  exact (mvp_beta_fieldsb_of_none alt _ _ _ _ _ [] _ _ eq_refl (h2 c hc)).
Qed.

Lemma mvp_beta_fdl_snoc k Ξ : forall q d l,
  mvp_beta_fdl k q (Ξ ++ [d]) l = mvp_beta_fdom k (q + #|Ξ|) d :: mvp_beta_fdl k q Ξ l.
Proof.
  induction Ξ as [|e Ξ IH]; intros q d l; cbn [app mvp_beta_fdl length].
  - by rw Nat.add_0_r.
  - by rw IH -Nat.add_succ_comm.
Qed.

Lemma mvp_beta_fdl_length k Ξ : forall q l, #|mvp_beta_fdl k q Ξ l| = #|Ξ| + #|l|.
Proof.
  induction Ξ as [|e Ξ IH]; intros q l; cbn [mvp_beta_fdl length]; [done|]. rw IH /=. lia.
Qed.

(** *** Spec *)

Lemma mvp_beta_fieldsb_spec alt m cd k cmd T : forall fd seen q, mvp_beta_fieldsb alt fd m cd k cmd seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  mvp_beta_fieldb alt (option_map (mvp_beta_fdl k q Ξ1) fd) m cd k (q + #|Ξ1|) dc /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_betab k q Ξ1) -> mvp_copy_late_fieldb Σ cmd (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros fd seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_beta_fieldsb] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split; [by destruct fd|]. intros hno hb hs. cbn in hs. rw orb_false_r in hs.
    move: h0. by rw hno hb hs.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm.
    destruct (IH _ _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [by destruct fd|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_betab].
    destruct seen, (mvp_is_betab k q e0); cbn; auto.
Qed.

Lemma mvp_blead_le k q A : mvp_blead k q A <= #|A|.
Proof. induction A as [|d A IH] in q |- *; cbn; [lia|]. destruct (_ && _); [have := IH (S q)|]; lia. Qed.

Lemma mvp_blead_lead k q A : mvp_blead k q A <= mvp_lead k.1.1 A.
Proof.
  induction A as [|d A IH] in q |- *; cbn; [lia|].
  destruct (no_ind_occ k.1.1 d.(decl_type)); cbn; [|lia]. destruct (negb _); [have := IH (S q)|]; lia.
Qed.

Lemma mvp_blead_spec k A : forall q i d, nth_error A i = Some d -> i < mvp_blead k q A ->
  no_ind_occ k.1.1 d.(decl_type) /\ mvp_is_betab k (q + i) d = false.
Proof.
  induction A as [|d' A IH]; intros q [|i] d hd; cbn in *; try discriminate.
  - injection hd as ->. rw Nat.add_0_r. destruct (no_ind_occ _ _); cbn; [|lia].
    destruct (mvp_is_betab k q d); cbn; [lia|]. easy.
  - destruct (_ && _); [|lia]. intros h. rw -Nat.add_succ_comm. apply (IH (S q) i d hd). lia.
Qed.

(** A field at or after the β-lead that is fixed and not β is preceded by a
    non-fixed field or by a β-field. *)
Lemma mvp_blead_stop k q Ξ1 d T : mvp_blead k q (Ξ1 ++ d :: T) <= #|Ξ1| ->
  no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab k (q + #|Ξ1|) d = false ->
  forallb (fun e => no_ind_occ k.1.1 e.(decl_type)) Ξ1 = false \/ mvp_no_betab k q Ξ1 = false.
Proof.
  induction Ξ1 as [|e Ξ1 IH] in q |- *; cbn [app mvp_blead length forallb mvp_no_betab].
  - rw Nat.add_0_r. intros h hno hb. rw hno hb /= in h. lia.
  - destruct (no_ind_occ k.1.1 e.(decl_type)) eqn:he; cbn; [|now left].
    destruct (mvp_is_betab k q e) eqn:hb; cbn; [now right|].
    intros h hno hb'. rw -Nat.add_succ_comm in hb'. apply (IH (S q)); [lia|exact hno|exact hb'].
Qed.

Lemma mvp_blead_no_beta k q A : mvp_no_betab k q A -> mvp_blead k q A = mvp_lead k.1.1 A.
Proof.
  induction A as [|d A IH] in q |- *; cbn; [reflexivity|].
  move/andP=> [hb h]. rw (negbTE hb) /= andb_true_r. destruct no_ind_occ; [|reflexivity]. now rw IH.
Qed.

(** The recognised reduct only reaches the target's own originals. *)
Lemma mvp_beta_redb_spine d t s : mvp_beta_redb d t s -> mvp_spine_below target #|md.(ind_bodies)| t.
Proof.
  induction t in d, s |- *; cbn; try discriminate.
  - move/andP=> [_ h]. exact (IHt2 _ _ h).
  - move/andP=> [/andP [/andP [hm _] _] hb]. rw hm /=.
    destruct nth_error eqn:e; [|discriminate]. apply/Nat.ltb_lt. eapply nth_error_Some_length; exact e.
Qed.

Lemma mvp_beta_fieldb_some alt fd m cd k q dc t' : mvp_beta_fieldb alt fd m cd k q dc ->
  mvp_beta target (mvp_beta_spec k q dc.(decl_type)) = Some t' ->
  mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xok fd) (mvp_beta_fdoms fd cd q) (mvp_beta_spec k q dc.(decl_type)) = true /\
  (negb (isSome (mvp_beta_src target (mvp_beta_spec k q dc.(decl_type)))) &&
   mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
   alt q (mvp_beta_spec k q dc.(decl_type)) (subst_instance k.1.2 dc.(decl_sort))).
Proof. rw /mvp_beta_fieldb => h e. rw e in h. move/andP: h => [/andP [_ h1] h2]. split; assumption. Qed.

(** E2 stage 3 (K1): the lifts over the body of a β-field of an accepted
    key form a chain of accepted lifts from the sort of the block (the copy
    sort of the field) to the sort of the container field. *)
(** E2 stage 3 (K1) invariance of the β-field check.  [mvp_beta_clamb_s2],
    [mvp_beta_alt_s2] and [mvp_beta_fieldb_s2] are the checks before stage 3
    (previous β-step, previous side condition, previous telescope check, no
    lift guard).  On a field that the stage 3 β-step does not newly reduce --
    every copy field of a block accepted before stage 3,
    [mvp_copies_validb_s2_nonew] -- the previous check implies the new one. *)
Fixpoint mvp_beta_clamb_s2 (caps : list nested_binder) (ui : Instance.t) (cands : list (term × context_decl))
  (d : nat) (X : term) (s : sort) : bool :=
  match X with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) &&
    mvp_beta_clamb_s2 caps ui cands (S d) T s2
  | tApp _ _ _ _ _ lam _ =>
    existsb (fun ap => mvp_clam_arg_mb ue Σ target md caps ui ap.1 ap.2 && mvp_lam_sortb ap.1 s &&
                       (lam == lift0 (d - #|caps|) ap.1)) cands ||
    existsb (fun ap => mvp_clamn_arg_mb_s2 ue Σ target md caps ui ap.1 ap.2 && mvp_lamn_sortb ui ap.2 s &&
                       (mvp_head lam == lift0 (d - #|caps|) ap.1)) cands
  | _ => false
  end.

Definition mvp_beta_alt_s2 (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  mvp_beta_clamb_s2 caps k.1.2 (combine k.2 (List.rev cmd.(ind_params))) (#|caps| + q) X s.

Definition mvp_beta_fieldb_s2 (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  let X := mvp_beta_spec k q dc.(decl_type) in
  match mvp_beta_s2 target X with
  | None => true
  | Some t' => mvp_beta_single fd X &&
               mvp_beta_okb_s2 (mvp_wf 0) (fun _ _ => false) (mvp_beta_fdoms fd cd q) X &&
               (mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
                alt q X (subst_instance k.1.2 dc.(decl_sort)))
  end.

Lemma mvp_beta_clamb_of_s2 caps ui cands X : forall t' d s, mvp_beta_s2 target X = Some t' ->
  mvp_beta_clamb_s2 caps ui cands d X s = true -> mvp_beta_clamb caps ui cands d X s = true.
Proof.
  induction X; intros t' d0 sx; try discriminate.
  - cbn [mvp_beta_s2 mvp_beta_clamb_s2 mvp_beta_clamb].
    destruct (mvp_beta_s2 target X2) as [b|] eqn:e; [|discriminate]. intros _.
    have -> : mvp_beta_src target X2 = None.
    { destruct (mvp_beta_src target X2) as [b0|] eqn:es; [|reflexivity].
      destruct (mvp_beta_src_some _ _ _ es) as [e2 _]. rw e in e2. discriminate. }
    move=> /andP [-> h]. by rw (IHX2 _ _ _ eq_refl h).
  - intros _. cbn [mvp_beta_clamb_s2 mvp_beta_clamb]. move=> /orP [->|h]; [reflexivity|].
    apply/orP; right. apply existsb_exists in h as [ap [hin h]]. apply existsb_exists. exists ap. split; [exact hin|].
    move: h => /andP [/andP [h1 ->] ->]. by rw (mvp_clamn_arg_mb_of_s2 _ _ _ _ _ _ _ _ h1).
Qed.

Lemma mvp_beta_fieldb_e2_of_s2 caps cmd fd m cd k q dc :
  isSome (mvp_beta_s2 target (mvp_beta_spec k q dc.(decl_type))) ||
  negb (isSome (mvp_beta target (mvp_beta_spec k q dc.(decl_type)))) = true ->
  mvp_beta_fieldb_s2 (mvp_beta_alt_s2 caps k cmd) fd m cd k q dc = true ->
  mvp_beta_fieldb_e2 (mvp_beta_alt caps k cmd) fd m cd k q dc = true.
Proof.
  rw /mvp_beta_fieldb_s2 /mvp_beta_fieldb_e2. cbv zeta.
  destruct (mvp_beta_s2 target _) as [t'|] eqn:e1.
  - intros _. rw (mvp_beta_of_s2 _ _ _ e1) (mvp_beta_okb_of_s2 _ _ _ _ _ _ e1).
    have -> : mvp_beta_src target (mvp_beta_spec k q (decl_type dc)) = None.
    { destruct (mvp_beta_src target _) as [b0|] eqn:es; [|reflexivity].
      destruct (mvp_beta_src_some _ _ _ es) as [e2 _]. rw e1 in e2. discriminate. }
    cbn [isSome negb andb]. move=> /andP [-> /orP [->|h]]; [reflexivity|].
    have hr9 : mvp_beta_alt_r9 caps k cmd q (mvp_beta_spec k q (decl_type dc)) (decl_sort dc)@[k.1.2].
    { rw /mvp_beta_alt_r9 (mvp_beta_clamb_of_s2 _ _ _ _ _ _ _ e1 h). by rw ?orb_true_r. }
    by rw (mvp_beta_alt_of_r9 _ _ _ _ _ _ hr9) ?orb_true_r.
  - cbn [isSome orb]. by destruct (mvp_beta target _).
Qed.

Lemma mvp_beta_fieldb_of_s2 caps cmd fd m cd k q dc :
  isSome (mvp_beta_s2 target (mvp_beta_spec k q dc.(decl_type))) ||
  negb (isSome (mvp_beta target (mvp_beta_spec k q dc.(decl_type)))) = true ->
  mvp_beta_fieldb_s2 (mvp_beta_alt_s2 caps k cmd) fd m cd k q dc = true ->
  mvp_beta_fieldb (mvp_beta_alt caps k cmd) fd m cd k q dc = true.
Proof.
  intros h1 h2. exact (mvp_beta_fieldb_of_e2 _ _ _ _ _ _ _ (mvp_beta_fieldb_e2_of_s2 caps cmd fd m cd k q dc h1 h2)).
Qed.

Lemma mvp_beta_key_okb_up caps fd m cd k cmd :
  mvp_beta_key_okb (mvp_beta_alt caps k cmd) fd m cd k cmd = true ->
  forall bc c i d b, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_beta_src target (mvp_beta_spec k i d.(decl_type)) = Some b -> mvp_up_chain b d.(decl_sort)@[k.1.2].
Proof.
  rw /mvp_beta_key_okb => /andP [h _] bc c i d b hb hc hn hs.
  have hf := proj1 (mvp_ctors_allb_spec cmd _) h bc c hb hc.
  apply nth_error_split in hn as (Ξ1 & Ξ2 & e & <-).
  have [hfb _] := mvp_beta_fieldsb_spec _ _ _ _ _ _ _ _ _ hf Ξ1 d Ξ2 e. cbn [Nat.add] in hfb.
  destruct (mvp_beta_src_some _ _ _ hs) as [_ [t' et]].
  have [_ hr] := mvp_beta_fieldb_some _ _ _ _ _ _ _ _ hfb et.
  move: hr. rw hs /= => hr. exact (mvp_beta_alt_up _ _ _ _ _ _ _ hr hs).
Qed.

(** *** Run 44 (B'): the β-field check with open arguments

    [mvp_beta_fieldb] accepts an argument of a β-field that is not a field
    variable only when the closed oracle [mvp_xokb] does.  The [_w] checks
    below are the same texts with the oracle [mvp_beta_xokw]: an argument
    that [mvp_xokb] refuses is passed to the open-argument oracle
    [mvp_xoko] of NestedMvpXOracle.v, with the domains of the field, when
    the field is itself the application (its domains are then the ones
    [mvp_beta_okb] reads).  They read no switch and contain the old checks
    ([mvp_beta_key_okb_w_of]); with [ue = None] they are the old checks
    ([mvp_beta_key_okb_w_none]).  The capture gate evaluates them behind the
    switch [mvp_bx], after the old check has refused
    ([mvp_container_capb_atl]). *)
Definition mvp_beta_xokw (doms : list term) (X x A : term) : bool :=
  if mvp_xokb x A then true else if mvp_is_app X then mvp_xoko Σ ue doms x A else false.

Definition mvp_beta_fieldb_w (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  let X := mvp_beta_spec k q dc.(decl_type) in
  match mvp_beta target X with
  | None => true
  | Some t' => mvp_beta_single fd X &&
               mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokw (mvp_beta_fdoms fd cd q) X) (mvp_beta_fdoms fd cd q) X &&
               (negb (isSome (mvp_beta_src target X)) && mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
                alt q X (subst_instance k.1.2 dc.(decl_sort)))
  end.

Fixpoint mvp_beta_fieldsb_w (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    mvp_beta_fieldb_w alt fd m cd k q dc &&
    (negb (no_ind_occ k.1.1 dc.(decl_type)) || mvp_is_betab k q dc || negb seen || mvp_copy_late_fieldb Σ cmd q dc) &&
    mvp_beta_fieldsb_w alt (option_map (cons (mvp_beta_fdom k q dc)) fd) m cd k cmd (seen || mvp_is_betab k q dc) (S q) T
  end.

Definition mvp_beta_key_okb_w (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (mvp_beta_fieldsb_w alt fd m cd k cmd false 0) &&
  mvp_beta_idx_okb fd k cmd.

Lemma mvp_beta_xokw_of fd doms X x A : mvp_beta_xok fd x A -> mvp_beta_xokw doms X x A.
Proof. destruct fd; [|discriminate]. cbn [mvp_beta_xok]. rw /mvp_beta_xokw. by move=> ->. Qed.

Lemma mvp_beta_fieldb_w_of alt fd m cd k q dc : mvp_beta_fieldb alt fd m cd k q dc -> mvp_beta_fieldb_w alt fd m cd k q dc.
Proof.
  rw /mvp_beta_fieldb /mvp_beta_fieldb_w. cbv zeta. destruct (mvp_beta target _); [|done].
  move/andP => [/andP [-> h1] ->]. rw andb_true_r. cbn [andb].
  exact (mvp_beta_okb_xok_mono _ _ _ _ (fun x A => mvp_beta_xokw_of fd _ _ x A) _ h1).
Qed.

Lemma mvp_beta_fieldsb_w_of alt m cd k cmd T : forall fd seen q,
  mvp_beta_fieldsb alt fd m cd k cmd seen q T -> mvp_beta_fieldsb_w alt fd m cd k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros fd seen q; cbn [mvp_beta_fieldsb mvp_beta_fieldsb_w]; [done|].
  move/andP => [/andP [h1 h2] h3]. by rw (mvp_beta_fieldb_w_of _ _ _ _ _ _ _ h1) h2 (IH _ _ _ h3).
Qed.

Lemma mvp_beta_key_okb_w_of alt fd m cd k cmd : mvp_beta_key_okb alt fd m cd k cmd -> mvp_beta_key_okb_w alt fd m cd k cmd.
Proof.
  rw /mvp_beta_key_okb /mvp_beta_key_okb_w. move/andP => [h1 ->]. rw andb_true_r.
  move: h1. rw /mvp_ctors_allb. move/forallb_forall => h1. apply/forallb_forall => b hb.
  move: (h1 b hb). move/forallb_forall => h2. apply/forallb_forall => c hc.
  exact (mvp_beta_fieldsb_w_of alt _ _ _ _ _ _ _ _ (h2 c hc)).
Qed.

(** With no level set the open oracle refuses: the [_w] checks in capture
    mode are the old ones. *)
Lemma mvp_beta_xokw_none l doms X x A : ue = None -> mvp_beta_xokw doms X x A -> mvp_beta_xok (Some l) x A.
Proof.
  intros e. cbn [mvp_beta_xok]. rw /mvp_beta_xokw. destruct (mvp_xokb x A); [done|].
  rw e mvp_xoko_none. by destruct (mvp_is_app X).
Qed.

Lemma mvp_beta_fieldb_w_none alt l m cd k q dc : ue = None ->
  mvp_beta_fieldb_w alt (Some l) m cd k q dc -> mvp_beta_fieldb alt (Some l) m cd k q dc.
Proof.
  intros e. rw /mvp_beta_fieldb /mvp_beta_fieldb_w. cbv zeta. destruct (mvp_beta target _); [|done].
  move/andP => [/andP [-> h1] ->]. rw andb_true_r. cbn [andb].
  exact (mvp_beta_okb_xok_mono _ _ _ _ (fun x A => mvp_beta_xokw_none l _ _ x A e) _ h1).
Qed.

Lemma mvp_beta_fieldsb_w_none alt m cd k cmd T : ue = None -> forall l seen q,
  mvp_beta_fieldsb_w alt (Some l) m cd k cmd seen q T -> mvp_beta_fieldsb alt (Some l) m cd k cmd seen q T.
Proof.
  intros e. induction T as [|dc T IH]; intros l seen q; cbn [mvp_beta_fieldsb mvp_beta_fieldsb_w option_map]; [done|].
  move/andP => [/andP [h1 h2] h3]. by rw (mvp_beta_fieldb_w_none _ _ _ _ _ _ _ e h1) h2 (IH _ _ _ h3).
Qed.

Lemma mvp_beta_key_okb_w_none alt l m cd k cmd : ue = None ->
  mvp_beta_key_okb_w alt (Some l) m cd k cmd -> mvp_beta_key_okb alt (Some l) m cd k cmd.
Proof.
  intros e. rw /mvp_beta_key_okb /mvp_beta_key_okb_w. move/andP => [h1 ->]. rw andb_true_r.
  move: h1. rw /mvp_ctors_allb. move/forallb_forall => h1. apply/forallb_forall => b hb.
  move: (h1 b hb). move/forallb_forall => h2. apply/forallb_forall => c hc.
  exact (mvp_beta_fieldsb_w_none alt _ _ _ _ _ e _ _ _ (h2 c hc)).
Qed.

(** Run 53: [mvp_beta_key_okb_w] with the index side [mvp_beta_idx_okb_y]. *)
Definition mvp_beta_key_okb_wy (yx : bool) (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (mvp_beta_fieldsb_w alt fd m cd k cmd false 0) &&
  mvp_beta_idx_okb_y yx fd k cmd.

Lemma mvp_beta_key_okb_wy_false alt fd m cd k cmd : mvp_beta_key_okb_wy false alt fd m cd k cmd = mvp_beta_key_okb_w alt fd m cd k cmd.
Proof. rw /mvp_beta_key_okb_wy /mvp_beta_key_okb_w mvp_beta_idx_okb_y_false. reflexivity. Qed.

Lemma mvp_beta_key_okb_wy_mono alt fd m cd k cmd : mvp_beta_key_okb_wy false alt fd m cd k cmd -> mvp_beta_key_okb_wy true alt fd m cd k cmd.
Proof. rw /mvp_beta_key_okb_wy. move/andP => [-> h]. exact (mvp_beta_idx_okb_y_mono _ _ _ h). Qed.

Lemma mvp_beta_key_okb_wy_of yx alt fd m cd k cmd : mvp_beta_key_okb_y yx alt fd m cd k cmd -> mvp_beta_key_okb_wy yx alt fd m cd k cmd.
Proof.
  rw /mvp_beta_key_okb_y /mvp_beta_key_okb_wy. move/andP => [h1 ->]. rw andb_true_r.
  move: h1. rw /mvp_ctors_allb. move/forallb_forall => h1. apply/forallb_forall => b hb.
  move: (h1 b hb). move/forallb_forall => h2. apply/forallb_forall => c hc.
  exact (mvp_beta_fieldsb_w_of alt _ _ _ _ _ _ _ _ (h2 c hc)).
Qed.

Lemma mvp_beta_key_okb_wy_none yx alt l m cd k cmd : ue = None ->
  mvp_beta_key_okb_wy yx alt (Some l) m cd k cmd -> mvp_beta_key_okb_y yx alt (Some l) m cd k cmd.
Proof.
  intros e. rw /mvp_beta_key_okb_y /mvp_beta_key_okb_wy. move/andP => [h1 ->]. rw andb_true_r.
  move: h1. rw /mvp_ctors_allb. move/forallb_forall => h1. apply/forallb_forall => b hb.
  move: (h1 b hb). move/forallb_forall => h2. apply/forallb_forall => c hc.
  exact (mvp_beta_fieldsb_w_none alt _ _ _ _ _ e _ _ _ (h2 c hc)).
Qed.

Lemma mvp_beta_fieldsb_w_spec alt m cd k cmd T : forall fd seen q, mvp_beta_fieldsb_w alt fd m cd k cmd seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  mvp_beta_fieldb_w alt (option_map (mvp_beta_fdl k q Ξ1) fd) m cd k (q + #|Ξ1|) dc /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_betab k q Ξ1) -> mvp_copy_late_fieldb Σ cmd (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros fd seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_beta_fieldsb_w] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split; [by destruct fd|]. intros hno hb hs. cbn in hs. rw orb_false_r in hs.
    move: h0. by rw hno hb hs.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm.
    destruct (IH _ _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [by destruct fd|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_betab].
    destruct seen, (mvp_is_betab k q e0); cbn; auto.
Qed.

Lemma mvp_beta_fieldb_w_some alt fd m cd k q dc t' : mvp_beta_fieldb_w alt fd m cd k q dc ->
  mvp_beta target (mvp_beta_spec k q dc.(decl_type)) = Some t' ->
  mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokw (mvp_beta_fdoms fd cd q) (mvp_beta_spec k q dc.(decl_type)))
    (mvp_beta_fdoms fd cd q) (mvp_beta_spec k q dc.(decl_type)) = true /\
  (negb (isSome (mvp_beta_src target (mvp_beta_spec k q dc.(decl_type)))) &&
   mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
   alt q (mvp_beta_spec k q dc.(decl_type)) (subst_instance k.1.2 dc.(decl_sort))) = true.
Proof. rw /mvp_beta_fieldb_w => h e. rw e in h. move/andP: h => [/andP [_ h1] h2]. split; assumption. Qed.

Lemma mvp_beta_key_okb_w_up caps fd m cd k cmd :
  mvp_beta_key_okb_w (mvp_beta_alt caps k cmd) fd m cd k cmd = true ->
  forall bc c i d b, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_beta_src target (mvp_beta_spec k i d.(decl_type)) = Some b -> mvp_up_chain b d.(decl_sort)@[k.1.2].
Proof.
  rw /mvp_beta_key_okb_w => /andP [h _] bc c i d b hb hc hn hs.
  have hf := proj1 (mvp_ctors_allb_spec cmd _) h bc c hb hc.
  apply nth_error_split in hn as (Ξ1 & Ξ2 & e & <-).
  have [hfb _] := mvp_beta_fieldsb_w_spec _ _ _ _ _ _ _ _ _ hf Ξ1 d Ξ2 e. cbn [Nat.add] in hfb.
  destruct (mvp_beta_src_some _ _ _ hs) as [_ [t' et]].
  have [_ hr] := mvp_beta_fieldb_w_some _ _ _ _ _ _ _ _ hfb et.
  move: hr. rw hs /= => hr. exact (mvp_beta_alt_up _ _ _ _ _ _ _ hr hs).
Qed.

Lemma mvp_beta_key_okb_wy_up yx caps fd m cd k cmd :
  mvp_beta_key_okb_wy yx (mvp_beta_alt caps k cmd) fd m cd k cmd = true ->
  forall bc c i d b, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_beta_src target (mvp_beta_spec k i d.(decl_type)) = Some b -> mvp_up_chain b d.(decl_sort)@[k.1.2].
Proof.
  rw /mvp_beta_key_okb_wy => /andP [h _] bc c i d b hb hc hn hs.
  have hf := proj1 (mvp_ctors_allb_spec cmd _) h bc c hb hc.
  apply nth_error_split in hn as (Ξ1 & Ξ2 & e & <-).
  have [hfb _] := mvp_beta_fieldsb_w_spec _ _ _ _ _ _ _ _ _ hf Ξ1 d Ξ2 e. cbn [Nat.add] in hfb.
  destruct (mvp_beta_src_some _ _ _ hs) as [_ [t' et]].
  have [_ hr] := mvp_beta_fieldb_w_some _ _ _ _ _ _ _ _ hfb et.
  move: hr. rw hs /= => hr. exact (mvp_beta_alt_up _ _ _ _ _ _ _ hr hs).
Qed.

(** G7c-3: in closed mode a β-field is a single-argument one. *)
Lemma mvp_beta_fieldb_some1 alt m cd k q dc t' : mvp_beta_fieldb alt None m cd k q dc ->
  mvp_beta target (mvp_beta_spec k q dc.(decl_type)) = Some t' ->
  mvp_beta1 target (mvp_beta_spec k q dc.(decl_type)) = Some t'.
Proof.
  rw /mvp_beta_fieldb => h e. rw e in h. move/andP: h => [/andP [h _] _]. cbn [mvp_beta_single] in h.
  destruct (mvp_beta1 target _) as [t1|] eqn:e1; [|discriminate]. rw (mvp_beta_of1 _ _ _ e1) in e. exact e.
Qed.

(** ** G7c-3 invariance of the β-field checks

    The checks before G7c-3 ([mvp_beta1], [mvp_beta_okb1]) are kept as the
    [..1] definitions below.  [mvp_beta_agree1 k q dc] says that the two
    reductions agree on the key-specialised field.  Under it every check is
    equal to the old one ([mvp_beta_fieldb_eq1], [mvp_is_betab_eq1],
    [mvp_beta_fdom_eq1], [mvp_no_betab_eq1], [mvp_beta_fieldsb_eq1]).  It holds
    - on every field whose old view is valid ([mvp_beta_or_valid1], above:
      a block accepted before G7c-3 passes [mvp_copies_validb]), and
    - on every field passing the closed check ([mvp_beta_fieldb_agree]),
      so the closed field check implies the old one
      ([mvp_beta_fieldsb_closed1]). *)
Definition mvp_fdom1 (kc : kername) (t X : term) : term :=
  if no_ind_occ kc t && match mvp_beta1 target X with Some _ => false | None => true end then X else tRel 0.
Definition mvp_beta_fdom1 (k : mvp_key) (q : nat) (dc : context_decl) : term :=
  mvp_fdom1 k.1.1 dc.(decl_type) (mvp_beta_spec k q dc.(decl_type)).

Definition mvp_beta_fieldb1 (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  let X := mvp_beta_spec k q dc.(decl_type) in
  match mvp_beta1 target X with
  | None => true
  | Some t' => mvp_beta_okb1 (mvp_wf 0) (fun _ _ => false) (mvp_beta_fdoms fd cd q) X &&
               (mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
                alt q X (subst_instance k.1.2 dc.(decl_sort)))
  end.

Definition mvp_is_betab1 (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  no_ind_occ k.1.1 dc.(decl_type) &&
  match mvp_beta1 target (mvp_beta_spec k q dc.(decl_type)) with Some _ => true | None => false end.

Fixpoint mvp_no_betab1 (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T => negb (mvp_is_betab1 k q dc) && mvp_no_betab1 k (S q) T
  end.

Fixpoint mvp_beta_fieldsb1 (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    mvp_beta_fieldb1 alt fd m cd k q dc &&
    (negb (no_ind_occ k.1.1 dc.(decl_type)) || mvp_is_betab1 k q dc || negb seen || mvp_copy_late_fieldb Σ cmd q dc) &&
    mvp_beta_fieldsb1 alt (option_map (cons (mvp_beta_fdom1 k q dc)) fd) m cd k cmd (seen || mvp_is_betab1 k q dc) (S q) T
  end.

Definition mvp_beta_agree1 (k : mvp_key) (q : nat) (dc : context_decl) : Prop :=
  mvp_beta target (mvp_beta_spec k q dc.(decl_type)) = mvp_beta1 target (mvp_beta_spec k q dc.(decl_type)).

Fixpoint mvp_beta_agree (k : mvp_key) (q : nat) (T : context) : Prop :=
  match T with
  | [] => True
  | dc :: T => mvp_beta_agree1 k q dc /\ mvp_beta_agree k (S q) T
  end.

(** E2 stage 3 (K1): a pre-G7c-3 β-field carries no lift. *)
Lemma mvp_beta_src_none1 X t' : mvp_beta1 target X = Some t' -> mvp_beta_src target X = None.
Proof.
  intros e1. destruct (mvp_beta_src target X) as [b|] eqn:es; [|reflexivity].
  destruct (mvp_beta_src_some _ _ _ es) as [e2 _]. rw (mvp_beta_s2_of1 _ _ _ e1) in e2. discriminate.
Qed.

Lemma mvp_beta_fieldb_eq1 alt m cd k q dc : mvp_beta_agree1 k q dc ->
  mvp_beta_fieldb alt None m cd k q dc = mvp_beta_fieldb1 alt None m cd k q dc.
Proof.
  rw /mvp_beta_agree1 /mvp_beta_fieldb /mvp_beta_fieldb1. cbv zeta. cbn [mvp_beta_aok]. move=> ->.
  destruct (mvp_beta1 target _) as [t'|] eqn:e1; [|reflexivity].
  rw (mvp_beta_okb_of1 _ _ _ _ _ _ e1) (mvp_beta_src_none1 _ _ e1). cbn [isSome negb andb].
  have -> : mvp_beta_single None (mvp_beta_spec k q (decl_type dc)) = true; [|reflexivity].
  by rw /mvp_beta_single e1.
Qed.

Lemma mvp_beta_fieldb_agree alt m cd k q dc : mvp_beta_fieldb alt None m cd k q dc = true -> mvp_beta_agree1 k q dc.
Proof.
  intros h. rw /mvp_beta_agree1. destruct (mvp_beta target _) as [t'|] eqn:e.
  - symmetry. exact (mvp_beta_fieldb_some1 alt m cd k q dc t' h e).
  - destruct (mvp_beta1 target _) as [t1|] eqn:e1; [|reflexivity]. rw (mvp_beta_of1 _ _ _ e1) in e. discriminate.
Qed.

Lemma mvp_is_betab_eq1 k q dc : mvp_beta_agree1 k q dc -> mvp_is_betab k q dc = mvp_is_betab1 k q dc.
Proof. rw /mvp_beta_agree1 /mvp_is_betab /mvp_is_betab1. by move=> ->. Qed.

Lemma mvp_beta_fdom_eq1 k q dc : mvp_beta_agree1 k q dc -> mvp_beta_fdom k q dc = mvp_beta_fdom1 k q dc.
Proof. rw /mvp_beta_agree1 /mvp_beta_fdom /mvp_beta_fdom1 /mvp_fdom /mvp_fdom1. by move=> ->. Qed.

Lemma mvp_no_betab_eq1 k T : forall q, mvp_beta_agree k q T -> mvp_no_betab k q T = mvp_no_betab1 k q T.
Proof.
  induction T as [|dc T IH]; intros q; cbn [mvp_beta_agree mvp_no_betab mvp_no_betab1]; [reflexivity|].
  intros [h1 h2]. by rw (mvp_is_betab_eq1 _ _ _ h1) (IH _ h2).
Qed.

Lemma mvp_beta_fieldsb_eq1 alt m cd k cmd T : forall seen q, mvp_beta_agree k q T ->
  mvp_beta_fieldsb alt None m cd k cmd seen q T = mvp_beta_fieldsb1 alt None m cd k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros seen q; cbn [mvp_beta_agree mvp_beta_fieldsb mvp_beta_fieldsb1 option_map]; [reflexivity|].
  intros [h1 h2].
  by rw (mvp_beta_fieldb_eq1 alt m cd _ _ _ h1) (mvp_is_betab_eq1 _ _ _ h1) (IH _ _ h2).
Qed.

Lemma mvp_beta_fieldsb_agree alt m cd k cmd T : forall seen q,
  mvp_beta_fieldsb alt None m cd k cmd seen q T = true -> mvp_beta_agree k q T.
Proof.
  induction T as [|dc T IH]; intros seen q; cbn [mvp_beta_agree mvp_beta_fieldsb option_map]; [done|].
  move=> /andP [/andP [h1 _] h2]. split; [exact (mvp_beta_fieldb_agree _ _ _ _ _ _ h1)|exact (IH _ _ h2)].
Qed.

(** The closed field check implies the pre-G7c-3 one. *)
Lemma mvp_beta_fieldsb_closed1 alt m cd k cmd seen q T :
  mvp_beta_fieldsb alt None m cd k cmd seen q T = true ->
  mvp_beta_fieldsb1 alt None m cd k cmd seen q T = true /\ mvp_beta_agree k q T.
Proof.
  intros h. have ha := mvp_beta_fieldsb_agree alt m cd k cmd T seen q h. split; [|exact ha].
  by rw -(mvp_beta_fieldsb_eq1 alt m cd k cmd T seen q ha).
Qed.

(** E2 stage 3 (K1): the closed field check accepts no lifted β-field. *)
Lemma mvp_beta_fieldb_closed_noup alt m cd k q dc : mvp_beta_fieldb alt None m cd k q dc = true ->
  mvp_beta_src target (mvp_beta_spec k q dc.(decl_type)) = None.
Proof.
  rw /mvp_beta_fieldb. cbv zeta. intros h.
  destruct (mvp_beta_src target _) as [b|] eqn:es; [|reflexivity].
  destruct (mvp_beta_src_some _ _ _ es) as [e2 [t' et]]. rw et in h.
  move/andP: h => [/andP [h _] _]. rw /mvp_beta_single in h.
  destruct (mvp_beta1 target _) as [t1|] eqn:e1; [|discriminate].
  rw (mvp_beta_s2_of1 _ _ _ e1) in e2. discriminate.
Qed.

Lemma mvp_beta_fieldsb_closed_noup alt m cd k cmd T : forall seen q,
  mvp_beta_fieldsb alt None m cd k cmd seen q T = true -> mvp_fields_noupb target k q T = true.
Proof.
  induction T as [|dc T IH]; intros seen q; cbn [mvp_beta_fieldsb mvp_fields_noupb option_map]; [done|].
  move=> /andP [/andP [h1 _] h2].
  move: (mvp_beta_fieldb_closed_noup _ _ _ _ _ _ h1). rw /mvp_beta_spec. move=> -> /=. exact (IH _ _ h2).
Qed.

Lemma mvp_beta_key_okb_closed_noup alt m cd k cmd :
  mvp_beta_key_okb alt None m cd k cmd = true -> mvp_key_noupb target k cmd = true.
Proof.
  move=> /andP [h _]. rw /mvp_key_noupb. apply forallb_forall => b hb. apply forallb_forall => c hc.
  exact (mvp_beta_fieldsb_closed_noup _ _ _ _ _ _ _ _ (proj1 (mvp_ctors_allb_spec _ _) h b c hb hc)).
Qed.

Lemma mvp_beta_fieldb_some_old m cd k q dc t' : mvp_beta_fieldb mvp_beta_noalt None m cd k q dc ->
  mvp_beta target (mvp_beta_spec k q dc.(decl_type)) = Some t' ->
  mvp_beta_okb (mvp_wf 0) (fun _ _ => false) (mvp_beta_doms cd q) (mvp_beta_spec k q dc.(decl_type)) = true /\
  mvp_beta_redb (m + q) t' (subst_instance k.1.2 dc.(decl_sort)).
Proof.
  intros h e. destruct (mvp_beta_fieldb_some _ _ _ _ _ _ _ _ h e) as [h1 h2]. split; [exact h1|].
  move: h2. rw /mvp_beta_noalt orb_false_r. by move=> /andP [_ h2].
Qed.

(** Run 17 (M3a): the per-field check of the copy-field table.  It walks the
    fields of every container constructor of every key as
    [mvp_beta_fieldsb] does (the same [fd]), and asks, for a fixed field the
    β recogniser leaves alone and the table reduces, the replay
    [mvp_nokdb] with the domain entries [fd ++ cd] of that field.  It
    replaces the per-table [mvp_tbl_okb], which implies it
    ([mvp_tbl_fok_of_okb]). *)
Definition mvp_tbl_fieldb (Dl : list term) (X : term) : bool :=
  match mvp_beta target X with
  | Some _ => true
  | None =>
    match mvp_ftcert X with
    | Some c => match NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) (lookup_global Σ) c X with
                | Some t' => mvp_nokdb Σ target md Dl X t'
                | None => true end
    | None => true
    end
  end.

Fixpoint mvp_tbl_fieldsb (k : mvp_key) (cd fd : list term) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T => mvp_tbl_fieldb (fd ++ cd) (mvp_beta_spec k q dc.(decl_type)) &&
      mvp_tbl_fieldsb k cd (mvp_beta_fdom k q dc :: fd) (S q) T
  end.

Definition mvp_tbl_fok : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_ctors_allb cmd (mvp_tbl_fieldsb k (mvp_cap_doms (mvp_key_caps Σ kn target md k)) [] 0)
    | None => true end) (mvp_keys Σ kn target md).

Lemma mvp_tbl_fieldb_of_okb Dl X : mvp_tbl_okb Σ target md -> mvp_tbl_fieldb Dl X.
Proof.
  intros hok. rw /mvp_tbl_fieldb. destruct (mvp_beta target X); [done|].
  destruct (mvp_ftcert X) as [c|] eqn:hc; [|done].
  destruct (NestedMvpNorm.mvp_nred (nfl := mvp_ft_nfl) _ c X) as [t'|] eqn:hr; [|done].
  exact (mvp_nokdb_of_nokb _ _ _ _ _ _ (mvp_tbl_okb_nokb _ _ _ _ _ _ hok hc hr)).
Qed.

Lemma mvp_tbl_fieldsb_of_okb k cd T : forall fd q, mvp_tbl_okb Σ target md -> mvp_tbl_fieldsb k cd fd q T.
Proof.
  induction T as [|dc T IH]; intros fd q hok; cbn [mvp_tbl_fieldsb]; [done|].
  by rw (mvp_tbl_fieldb_of_okb _ _ hok) IH.
Qed.

Lemma mvp_tbl_fok_of_okb : mvp_tbl_okb Σ target md -> mvp_tbl_fok.
Proof.
  intros hok. apply forallb_forall. intros k _. destruct (mvp_container Σ k) as [cmd|]; [|done].
  apply mvp_ctors_allb_spec. intros. by apply mvp_tbl_fieldsb_of_okb.
Qed.

Lemma mvp_tbl_fok_nil (hft : mvp_ftl = []) : mvp_tbl_fok.
Proof. apply mvp_tbl_fok_of_okb. exact (mvp_tbl_okb_nil _ _ _ hft). Qed.

Lemma mvp_tbl_fok_key k cmd : mvp_tbl_fok -> In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  mvp_ctors_allb cmd (mvp_tbl_fieldsb k (mvp_cap_doms (mvp_key_caps Σ kn target md k)) [] 0).
Proof. intros h hin hc. have := proj1 (forallb_forall _ _) h k hin. by rw hc. Qed.

(** ** Run 30 (S2): fields that are lifted references to the block

    Under the switch [b] (the callers pass [mvp_ssw]) the compiler replaces
    a fixed field whose key-specialised type is a lifted reference to the
    block, [tUp s1 s2 (tInd target ..)], by the reference itself at the
    source sort of the lift ([mvp_beta_or_b], [mvp_beta_src_b]).  Such a
    field ends the lead: the fields after it are typed in a context whose
    entry for it is the stripped type, so a later fixed field has to pass
    the late-field check [mvp_copy_late_fieldb] (its type does not depend
    on the earlier fields), and the container has to be free of indices.
    The relevance test [mvp_s2_relb] is redundant in a typed block (the
    lift preserves relevance); it is asked so that the typing proof does
    not need the uniqueness of the sort of a lift. *)
Definition mvp_s2_fb (b : bool) (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  if b then no_ind_occ k.1.1 dc.(decl_type) && mvp_up_ref target (mvp_beta_spec k q dc.(decl_type)) else false.

Lemma mvp_s2_fb_eq b k q dc : no_ind_occ k.1.1 dc.(decl_type) ->
  mvp_s2_fb b k q dc = mvp_s2b target b (mvp_beta_spec k q dc.(decl_type)).
Proof. rw /mvp_s2_fb /mvp_s2b. by move=> ->. Qed.

Lemma mvp_s2_fb_false k q dc : mvp_s2_fb false k q dc = false.
Proof. reflexivity. Qed.

Fixpoint mvp_no_s2b (b : bool) (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T => if mvp_s2_fb b k q dc then false else mvp_no_s2b b k (S q) T
  end.

Lemma mvp_no_s2b_false k T : forall q, mvp_no_s2b false k q T = true.
Proof. induction T as [|d T IH]; intros q; [reflexivity|exact (IH _)]. Qed.

Lemma mvp_no_s2b_spec b k T : forall q, mvp_no_s2b b k q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 -> mvp_s2_fb b k (q + #|Ξ1|) dc = false /\ mvp_no_s2b b k q Ξ1 = true.
Proof.
  induction T as [|d0 T IH]; intros q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_no_s2b] in h. destruct (mvp_s2_fb b k q d0) eqn:hs; [discriminate|].
  destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split; [exact hs|reflexivity].
  - injection e as -> e. cbn [length mvp_no_s2b]. rw -Nat.add_succ_comm hs. exact (IH _ h Ξ1 dc Ξ2 e).
Qed.

(** The leading fields up to the first non-fixed field, β-field or lifted
    reference to the block. *)
Fixpoint mvp_slead (b : bool) (k : mvp_key) (q : nat) (A : context) : nat :=
  match A with
  | [] => 0
  | dc :: A =>
    if no_ind_occ k.1.1 dc.(decl_type) && negb (mvp_is_betab k q dc) then
      (if mvp_s2_fb b k q dc then 0 else S (mvp_slead b k (S q) A))
    else 0
  end.

Definition mvp_s2_relb (X : term) (dc : context_decl) : bool :=
  match mvp_up_src X with
  | Some s0 => relevance_of_sort s0 == relevance_of_sort dc.(decl_sort)
  | None => false
  end.

Fixpoint mvp_s2_fieldsb (b : bool) (k : mvp_key) (cmd : mutual_inductive_body) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    (if mvp_s2_fb b k q dc then mvp_s2_relb (mvp_beta_spec k q dc.(decl_type)) dc else true) &&
    (if seen then
       (if no_ind_occ k.1.1 dc.(decl_type) then
          (if mvp_is_betab k q dc then true else mvp_copy_late_fieldb Σ cmd q dc)
        else true)
     else true) &&
    mvp_s2_fieldsb b k cmd (if seen then true else mvp_s2_fb b k q dc) (S q) T
  end.

(** The lifts of a lifted reference form a chain of accepted lifts from
    the source sort of the innermost one up to [s] (the sort of the
    container field): the copy field, read at the source sort, is below
    the sort of the container field. *)
Fixpoint mvp_up_chainb (X : term) (s : sort) : bool :=
  match X with
  | tUp s1 s2 A => (s2 == s) && mvp_upb s1 s2 && (if mvp_noup A then true else mvp_up_chainb A s1)
  | _ => false
  end.

Lemma mvp_up_chainb_spec X : forall zt zs, mvp_up_chainb X zt = true -> mvp_up_src X = Some zs -> mvp_up_chain zs zt.
Proof.
  induction X; intros zt zs; cbn [mvp_up_chainb mvp_up_src]; try discriminate.
  move=> /andP [/andP [e hu] h]. apply eqb_eq in e. subst zt.
  destruct (mvp_up_src X) as [b0|] eqn:eX.
  - intros e. injection e as <-.
    have hn : mvp_noup X = false by (destruct X; try discriminate eX; reflexivity).
    rw hn in h. exact (mvp_up_chain_step _ _ _ (IHX _ _ h eq_refl) hu).
  - intros e. injection e as <-. exact (mvp_up_chain_step _ _ _ (mvp_up_chain_refl _) hu).
Qed.

Fixpoint mvp_s2_sortsb (b : bool) (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    (if mvp_s2b target b (mvp_beta_spec k q dc.(decl_type)) then
       mvp_up_chainb (mvp_beta_spec k q dc.(decl_type)) dc.(decl_sort)@[k.1.2]
     else true) && mvp_s2_sortsb b k (S q) T
  end.

Lemma mvp_s2_sortsb_spec b k T : forall q, mvp_s2_sortsb b k q T = true ->
  forall i d, nth_error T i = Some d -> mvp_s2b target b (mvp_beta_spec k (q + i) d.(decl_type)) = true ->
  mvp_up_chainb (mvp_beta_spec k (q + i) d.(decl_type)) d.(decl_sort)@[k.1.2] = true.
Proof.
  induction T as [|d0 T IH]; intros q h i d hn hs; [destruct i; discriminate|].
  cbn [mvp_s2_sortsb] in h. move/andP: h => [h0 h1]. destruct i as [|i]; cbn in hn.
  - injection hn as ->. rw Nat.add_0_r in hs |- *. rw hs in h0. exact h0.
  - rw -Nat.add_succ_comm in hs |- *. exact (IH _ h1 i d hn hs).
Qed.

(** The per-key check: the lifts of every lifted-reference field are
    accepted up to the sort of the field, and either no constructor has
    such a field, or the container is free of indices and the fields pass
    [mvp_s2_fieldsb]. *)
Definition mvp_s2_key_okb (b : bool) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if b then
    (if mvp_ctors_allb cmd (mvp_s2_sortsb b k 0) then
       (if mvp_ctors_allb cmd (mvp_no_s2b b k 0) then true
        else if mvp_cmd_index_freeb cmd then mvp_ctors_allb cmd (mvp_s2_fieldsb b k cmd false 0) else false)
     else false)
  else true.

Lemma mvp_s2_key_okb_false k cmd : mvp_s2_key_okb false k cmd = true.
Proof. reflexivity. Qed.

(** The copy sort of a lifted-reference field is below the sort of the
    container field (the analogue of [mvp_beta_key_okb_up]). *)
Lemma mvp_s2_key_okb_up b k cmd : mvp_s2_key_okb b k cmd = true ->
  forall bd c i d s0, In bd cmd.(ind_bodies) -> In c bd.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_s2b target b (mvp_beta_spec k i d.(decl_type)) = true ->
  mvp_up_src (mvp_beta_spec k i d.(decl_type)) = Some s0 -> mvp_up_chain s0 d.(decl_sort)@[k.1.2].
Proof.
  rw /mvp_s2_key_okb. intros h bd c i d s0 hbd hc hn hs he.
  destruct b; [|discriminate hs].
  destruct (mvp_ctors_allb cmd (mvp_s2_sortsb true k 0)) eqn:hso; [|discriminate h].
  have hf := proj1 (mvp_ctors_allb_spec cmd _) hso bd c hbd hc.
  exact (mvp_up_chainb_spec _ _ _ (mvp_s2_sortsb_spec _ _ _ 0 hf i d hn hs) he).
Qed.

Lemma mvp_s2_fieldsb_spec b k cmd T : forall seen q, mvp_s2_fieldsb b k cmd seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  (mvp_s2_fb b k (q + #|Ξ1|) dc -> mvp_s2_relb (mvp_beta_spec k (q + #|Ξ1|) dc.(decl_type)) dc) /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_s2b b k q Ξ1) -> mvp_copy_late_fieldb Σ cmd (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_s2_fieldsb] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split.
    + intros hs. move: hf. by rw hs.
    + intros hno hb hs. cbn in hs. rw orb_false_r in hs. move: h0. by rw hs hno hb.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm.
    destruct (IH _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [exact IH1|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_s2b].
    destruct seen, (mvp_s2_fb b k q e0); cbn; auto.
Qed.

Lemma mvp_slead_blead b k q A : mvp_slead b k q A <= mvp_blead k q A.
Proof.
  induction A as [|d A IH] in q |- *; cbn; [lia|]. destruct (_ && _); [|lia].
  destruct (mvp_s2_fb b k q d); [lia|]. have := IH (S q). lia.
Qed.

Lemma mvp_slead_le b k q A : mvp_slead b k q A <= #|A|.
Proof. have := mvp_slead_blead b k q A. have := mvp_blead_le k q A. lia. Qed.

Lemma mvp_slead_lead b k q A : mvp_slead b k q A <= mvp_lead k.1.1 A.
Proof. have := mvp_slead_blead b k q A. have := mvp_blead_lead k q A. lia. Qed.

Lemma mvp_slead_spec b k A : forall q i d, nth_error A i = Some d -> i < mvp_slead b k q A ->
  no_ind_occ k.1.1 d.(decl_type) /\ mvp_is_betab k (q + i) d = false /\ mvp_s2_fb b k (q + i) d = false.
Proof.
  induction A as [|d' A IH]; intros q [|i] d hd; cbn in *; try discriminate.
  - injection hd as ->. rw Nat.add_0_r. destruct (no_ind_occ _ _); cbn; [|lia].
    destruct (mvp_is_betab k q d); cbn; [lia|]. destruct (mvp_s2_fb b k q d); [lia|]. easy.
  - destruct (_ && _); [|lia]. destruct (mvp_s2_fb b k q d'); [lia|].
    intros h. rw -Nat.add_succ_comm. apply (IH (S q) i d hd). lia.
Qed.

(** A fixed non-β field at or after this lead is the lifted reference at
    the lead itself, or is preceded by a non-fixed field, a β-field or a
    lifted reference. *)
Lemma mvp_slead_stop b k q Ξ1 d T : mvp_slead b k q (Ξ1 ++ d :: T) <= #|Ξ1| ->
  no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab k (q + #|Ξ1|) d = false ->
  mvp_s2_fb b k (q + #|Ξ1|) d = false \/ mvp_slead b k q (Ξ1 ++ d :: T) < #|Ξ1| ->
  forallb (fun e => no_ind_occ k.1.1 e.(decl_type)) Ξ1 = false \/ mvp_no_betab k q Ξ1 = false \/
  mvp_no_s2b b k q Ξ1 = false.
Proof.
  induction Ξ1 as [|e Ξ1 IH] in q |- *; cbn [app mvp_slead length forallb mvp_no_betab mvp_no_s2b].
  - rw Nat.add_0_r. intros h hno hb hs. rw hno hb /= in h hs.
    destruct (mvp_s2_fb b k q d); destruct hs as [hs|hs]; try discriminate; lia.
  - destruct (no_ind_occ k.1.1 e.(decl_type)) eqn:he; cbn; [|now left].
    destruct (mvp_is_betab k q e) eqn:hb; cbn; [now right; left|].
    destruct (mvp_s2_fb b k q e) eqn:hs; [now right; right|].
    intros h hno hb' hs'. rw -Nat.add_succ_comm in hb' hs'.
    apply (IH (S q)); [lia|exact hno|exact hb'|]. destruct hs' as [hs'|hs']; [now left|right; lia].
Qed.

Lemma mvp_slead_no_s2 b k q A : mvp_no_s2b b k q A -> mvp_slead b k q A = mvp_blead k q A.
Proof.
  induction A as [|d A IH] in q |- *; cbn; [reflexivity|].
  destruct (mvp_s2_fb b k q d); [discriminate|]. intros h. destruct (_ && _); [|reflexivity]. now rw IH.
Qed.

Lemma mvp_slead_false k q A : mvp_slead false k q A = mvp_blead k q A.
Proof. apply mvp_slead_no_s2. apply mvp_no_s2b_false. Qed.

(** What the typing of the copies uses of the per-key check. *)
Lemma mvp_s2_key_okb_spec b k cmd : mvp_s2_key_okb b k cmd = true ->
  forall bd c, In bd cmd.(ind_bodies) -> In c bd.(ind_ctors) ->
  (mvp_cmd_index_freeb cmd = true \/
   mvp_slead b k 0 (List.rev c.(cstr_args)) = mvp_blead k 0 (List.rev c.(cstr_args))) /\
  forall Ξ1 dc Ξ2, List.rev c.(cstr_args) = Ξ1 ++ dc :: Ξ2 ->
  (mvp_s2_fb b k #|Ξ1| dc = true -> mvp_s2_relb (mvp_beta_spec k #|Ξ1| dc.(decl_type)) dc = true) /\
  (no_ind_occ k.1.1 dc.(decl_type) = true -> mvp_is_betab k #|Ξ1| dc = false ->
   mvp_no_s2b b k 0 Ξ1 = false -> mvp_copy_late_fieldb Σ cmd #|Ξ1| dc = true).
Proof.
  rw /mvp_s2_key_okb. intros h0 bd c hbd hc.
  have h : (if b then (if mvp_ctors_allb cmd (mvp_no_s2b b k 0) then true
     else if mvp_cmd_index_freeb cmd then mvp_ctors_allb cmd (mvp_s2_fieldsb b k cmd false 0) else false)
    else true) = true.
  { destruct b; [|reflexivity]. destruct (mvp_ctors_allb cmd (mvp_s2_sortsb true k 0)); [exact h0|discriminate h0]. }
  clear h0.
  have [hno|[eb hno]] : mvp_ctors_allb cmd (mvp_no_s2b b k 0) = true \/
    (b = true /\ mvp_ctors_allb cmd (mvp_no_s2b b k 0) = false).
  { destruct b.
    - destruct (mvp_ctors_allb _ _); [now left|now right].
    - left. apply (proj2 (mvp_ctors_allb_spec cmd _)). intros b0 c0 _ _. apply mvp_no_s2b_false. }
  - have hn := proj1 (mvp_ctors_allb_spec cmd _) hno bd c hbd hc. split.
    + right. exact (mvp_slead_no_s2 _ _ _ _ hn).
    + intros Ξ1 dc Ξ2 e. destruct (mvp_no_s2b_spec _ _ _ _ hn Ξ1 dc Ξ2 e) as [h1 h2]. cbn in h1. split.
      * rw h1. discriminate.
      * intros _ _ h3. rw h2 in h3. discriminate.
  - subst b. rw hno in h. destruct (mvp_cmd_index_freeb cmd) eqn:hfr; [|discriminate]. split; [now left|].
    have hf := proj1 (mvp_ctors_allb_spec cmd _) h bd c hbd hc.
    intros Ξ1 dc Ξ2 e. destruct (mvp_s2_fieldsb_spec _ _ _ _ _ _ hf Ξ1 dc Ξ2 e) as [h1 h2]. cbn in h1, h2. split.
    + exact h1.
    + intros a1 a2 a3. apply (h2 a1 a2). by rw a3.
Qed.

(** ** Run 58 (option C): late fields of the copies in the leading context

    The late-field conjunct of the open β-field check is read through a
    test [lt].  [mvp_copy_late_lt] is the run 18 test [mvp_copy_late_fieldb]
    with the twenty-first switch [mvp_fx] off; with it on, a field refused
    by it is retried by [mvp_copy_late_field1b] in the parameters and the
    first [mvp_slead true k 0 A] fields of the constructor (fields kept by
    the copy, since that lead is at most the one of the copy typing,
    [mvp_slead_true_le]). *)
Lemma mvp_slead_true_le b k q A : mvp_slead true k q A <= mvp_slead b k q A.
Proof.
  induction A as [|d A IH] in q |- *; cbn [mvp_slead]; [lia|].
  destruct (_ && _); [|lia]. rw /mvp_s2_fb. destruct b; [lia|].
  destruct (no_ind_occ _ _ && _); [lia|]. have := IH (S q). lia.
Qed.

Definition mvp_copy_late_lt (cmd : mutual_inductive_body) (k : mvp_key) (A : context) : nat -> context_decl -> bool :=
  if mvp_fx then
    match ue with
    | Some _ =>
      let g := mvp_slead true k 0 A in
      let Λ := List.rev (firstn g A) in
      fun q d => if mvp_copy_late_fieldb Σ cmd q d then true else mvp_copy_late_field1b Σ cmd Λ g q d
    | None => mvp_copy_late_fieldb Σ cmd
    end
  else mvp_copy_late_fieldb Σ cmd.

Lemma mvp_copy_late_lt_spec cmd k A q d : mvp_copy_late_lt cmd k A q d ->
  mvp_copy_late_fieldb Σ cmd q d \/
  mvp_copy_late_field1b Σ cmd (List.rev (firstn (mvp_slead true k 0 A) A)) (mvp_slead true k 0 A) q d.
Proof.
  rw /mvp_copy_late_lt. destruct mvp_fx, ue; cbv zeta; intros h; try (left; exact h).
  move: h. destruct (mvp_copy_late_fieldb Σ cmd q d); intros h; [left; reflexivity|right; exact h].
Qed.

Lemma mvp_copy_late_lt_none cmd k A : ue = None -> mvp_copy_late_lt cmd k A = mvp_copy_late_fieldb Σ cmd.
Proof. intros e. rw /mvp_copy_late_lt e. by destruct mvp_fx. Qed.

Lemma mvp_copy_late_lt_of cmd k A q d : mvp_copy_late_fieldb Σ cmd q d -> mvp_copy_late_lt cmd k A q d.
Proof. rw /mvp_copy_late_lt. destruct mvp_fx, ue; cbv zeta; try exact id. by move=> ->. Qed.

Fixpoint mvp_beta_fieldsb_wl (lt : nat -> context_decl -> bool) (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    mvp_beta_fieldb_w alt fd m cd k q dc &&
    (negb (no_ind_occ k.1.1 dc.(decl_type)) || mvp_is_betab k q dc || negb seen || lt q dc) &&
    mvp_beta_fieldsb_wl lt alt (option_map (cons (mvp_beta_fdom k q dc)) fd) m cd k (seen || mvp_is_betab k q dc) (S q) T
  end.

Lemma mvp_beta_fieldsb_wl_mono (lt lt' : nat -> context_decl -> bool) (hl : forall q d, lt q d -> lt' q d) alt m cd k T :
  forall fd seen q, mvp_beta_fieldsb_wl lt alt fd m cd k seen q T -> mvp_beta_fieldsb_wl lt' alt fd m cd k seen q T.
Proof.
  induction T as [|dc T IH]; intros fd seen q; cbn [mvp_beta_fieldsb_wl]; [done|].
  move/andP => [/andP [hf h0] h1]. rw hf /=. apply/andP; split; [|exact (IH _ _ _ h1)].
  move: h0. destruct (negb _ || _ || _); [done|]. exact (hl _ _).
Qed.

Lemma mvp_beta_fieldsb_w_wl alt m cd k cmd T : forall fd seen q,
  mvp_beta_fieldsb_w alt fd m cd k cmd seen q T -> mvp_beta_fieldsb_wl (mvp_copy_late_fieldb Σ cmd) alt fd m cd k seen q T.
Proof.
  induction T as [|dc T IH]; intros fd seen q; cbn [mvp_beta_fieldsb_w mvp_beta_fieldsb_wl]; [done|].
  move/andP => [h0 h1]. rw h0 /=. exact (IH _ _ _ h1).
Qed.

Lemma mvp_beta_fieldsb_wl_spec lt alt m cd k T : forall fd seen q, mvp_beta_fieldsb_wl lt alt fd m cd k seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  mvp_beta_fieldb_w alt (option_map (mvp_beta_fdl k q Ξ1) fd) m cd k (q + #|Ξ1|) dc /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_betab k q Ξ1) -> lt (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros fd seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_beta_fieldsb_wl] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split; [by destruct fd|]. intros hno hb hs. cbn in hs. rw orb_false_r in hs.
    move: h0. by rw hno hb hs.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm.
    destruct (IH _ _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [by destruct fd|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_betab].
    destruct seen, (mvp_is_betab k q e0); cbn; auto.
Qed.

(** The third β arm of the gate (run 44 [mvp_beta_key_okb_w], run 53 index
    side) with the late-field test [mvp_copy_late_lt]. *)
Definition mvp_beta_key_okb_wyl (yx : bool) (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl (mvp_copy_late_lt cmd k A) alt fd m cd k false 0 A) &&
  mvp_beta_idx_okb_y yx fd k cmd.

Lemma mvp_beta_key_okb_wyl_of yx alt fd m cd k cmd :
  mvp_beta_key_okb_wy yx alt fd m cd k cmd -> mvp_beta_key_okb_wyl yx alt fd m cd k cmd.
Proof.
  rw /mvp_beta_key_okb_wy /mvp_beta_key_okb_wyl. move/andP => [h1 ->]. rw andb_true_r.
  apply/(mvp_ctors_allb_spec cmd _) => bc c hb hc.
  have h := mvp_beta_fieldsb_w_wl _ _ _ _ _ _ _ _ _ (proj1 (mvp_ctors_allb_spec cmd _) h1 bc c hb hc).
  exact (mvp_beta_fieldsb_wl_mono _ _ (mvp_copy_late_lt_of cmd k _) _ _ _ _ _ _ _ _ h).
Qed.

Lemma mvp_beta_fieldsb_wl_w alt m cd k cmd T : forall fd seen q,
  mvp_beta_fieldsb_wl (mvp_copy_late_fieldb Σ cmd) alt fd m cd k seen q T -> mvp_beta_fieldsb_w alt fd m cd k cmd seen q T.
Proof.
  induction T as [|dc T IH]; intros fd seen q; cbn [mvp_beta_fieldsb_w mvp_beta_fieldsb_wl]; [done|].
  move/andP => [h0 h1]. rw h0 /=. exact (IH _ _ _ h1).
Qed.

(** In closed mode ([ue = None]) the arm is the run 53 one. *)
Lemma mvp_beta_key_okb_wyl_none_eq yx alt fd m cd k cmd : ue = None ->
  mvp_beta_key_okb_wyl yx alt fd m cd k cmd = mvp_beta_key_okb_wy yx alt fd m cd k cmd.
Proof.
  intros e. rw /mvp_beta_key_okb_wyl /mvp_beta_key_okb_wy. f_equal.
  apply eq_iff_eq_true. rw !mvp_ctors_allb_spec. split => h bc c hb hc; have := h bc c hb hc.
  - rw (mvp_copy_late_lt_none _ _ _ e). exact (mvp_beta_fieldsb_wl_w _ _ _ _ _ _ _ _ _).
  - rw (mvp_copy_late_lt_none _ _ _ e). exact (mvp_beta_fieldsb_w_wl _ _ _ _ _ _ _ _ _).
Qed.

Lemma mvp_beta_key_okb_wyl_mono alt fd m cd k cmd : mvp_beta_key_okb_wyl false alt fd m cd k cmd -> mvp_beta_key_okb_wyl true alt fd m cd k cmd.
Proof. rw /mvp_beta_key_okb_wyl. move/andP => [-> h]. exact (mvp_beta_idx_okb_y_mono _ _ _ h). Qed.

Lemma mvp_beta_key_okb_wyl_up yx caps fd m cd k cmd :
  mvp_beta_key_okb_wyl yx (mvp_beta_alt caps k cmd) fd m cd k cmd = true ->
  forall bc c i d b, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_beta_src target (mvp_beta_spec k i d.(decl_type)) = Some b -> mvp_up_chain b d.(decl_sort)@[k.1.2].
Proof.
  rw /mvp_beta_key_okb_wyl => /andP [h _] bc c i d b hb hc hn hs.
  have hf := proj1 (mvp_ctors_allb_spec cmd _) h bc c hb hc.
  apply nth_error_split in hn as (Ξ1 & Ξ2 & e & <-).
  have [hfb _] := mvp_beta_fieldsb_wl_spec _ _ _ _ _ _ _ _ _ hf Ξ1 d Ξ2 e. cbn [Nat.add] in hfb.
  destruct (mvp_beta_src_some _ _ _ hs) as [_ [t' et]].
  have [_ hr] := mvp_beta_fieldb_w_some _ _ _ _ _ _ _ _ hfb et.
  move: hr. rw hs /= => hr. exact (mvp_beta_alt_up _ _ _ _ _ _ _ hr hs).
Qed.

(** ** Run 31 (D3): the β alternatives reading a compiled block given as a VALUE

    Same device as [mvp_args_capb_mt]: the texts of [mvp_beta_redcb],
    [mvp_beta_redccb], [mvp_beta_redlc_indb] and of what is built on them,
    with the compiled block [mt] as an argument. *)
Section BetaChecksIn.
Context (mt : mutual_inductive_body).

Fixpoint mvp_beta_redcb_mt (d : nat) (t : term) (s : sort) : bool :=
  match t with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) && mvp_beta_redcb_mt (S d) T s2
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (pars == mvp_params_at #|md.(ind_params)| d) && (#|md.(ind_bodies)| <=? ind.(inductive_ind)) &&
    mvp_ufreeb ue (tSort s) &&
    match nth_error mt.(ind_bodies) ind.(inductive_ind) with
    | Some b => (b.(ind_sort) == s) && is_nil b.(ind_indices)
    | None => false
    end
  | _ => false
  end.

Definition mvp_beta_copyb_mt (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  negb (isSome (mvp_beta_src target X)) &&
  match mvp_beta target X with Some t' => mvp_beta_redcb_mt (#|caps| + q) t' s | None => false end.

Fixpoint mvp_beta_redccb_mt (caps : list nested_binder) (o : nat) (t : term) (s : sort) : bool :=
  match t with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) && mvp_beta_redccb_mt caps (S o) T s2
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) && mvp_ufreeb ue (tSort s) &&
    match nth_error mt.(ind_bodies) ind.(inductive_ind) with
    | Some b =>
      let rs := skipn #|md.(ind_params)| pars in
      (b.(ind_sort) == s) &&
      (pars == mvp_params_at #|md.(ind_params)| (o + #|caps|) ++ rs) &&
      mvp_rel_inst_check_at o (md.(ind_params) ,,, nested_binders_context caps) rs
        (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (o + #|caps|))) 0
          (List.rev (subst_instance (mvp_instance md) b.(ind_indices))))
    | None => false
    end
  | _ => false
  end.

Definition mvp_beta_ccopyb_mt (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  negb (isSome (mvp_beta_src target X)) &&
  match mvp_beta target X with Some t' => mvp_beta_redccb_mt caps q t' s | None => false end.

Definition mvp_beta_redlc_indb_mt (caps : list nested_binder) (loc : nat -> term -> bool) (o : nat) (t : term) (s : sort) : bool :=
  match t with
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    (#|md.(ind_bodies)| <=? ind.(inductive_ind)) && mvp_ufreeb ue (tSort s) &&
    match nth_error mt.(ind_bodies) ind.(inductive_ind) with
    | Some b =>
      let rs := skipn #|md.(ind_params)| pars in
      (b.(ind_sort) == s) &&
      (pars == mvp_params_at #|md.(ind_params)| (o + #|caps|) ++ rs) &&
      mvp_rel_inst_check_loc loc o (md.(ind_params) ,,, nested_binders_context caps) rs
        (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (o + #|caps|))) 0
          (List.rev (subst_instance (mvp_instance md) b.(ind_indices))))
    | None => false
    end
  | _ => false
  end.

Fixpoint mvp_beta_redlcb_mt (caps : list nested_binder) (o : nat) (X : term) (s : sort) : bool :=
  match X with
  | tProd na s1 s2 B T =>
    closedu 0 B && mvp_ufreeb ue B && closedn 0 B &&
    mvp_check (lookup_global Σ) mvp_mono_inst [] B (tSort s1) &&
    (relevance_of_sort s1 == na.(binder_relevance)) &&
    (s == Sort.sort_of_product s1 s2) && mvp_beta_redlcb_mt caps (S o) T s2
  | tApp _ _ _ _ _ _ _ =>
    match mvp_beta_leaf target X with
    | Some t' => mvp_beta_redlc_indb_mt caps (mvp_loc_argb (mvp_args X)) o t' s
    | None => false
    end
  | _ => false
  end.

Definition mvp_beta_lccopyb_mt (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  mvp_cx && negb (isSome (mvp_beta_src target X)) && mvp_beta_redlcb_mt caps q X s.

Definition mvp_beta_alt_r10_mt (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  mvp_beta_alt_r9 caps k cmd q X s || mvp_beta_copyb_mt caps q X s.

Definition mvp_beta_alt_r26_mt (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  mvp_beta_alt_r10_mt caps k cmd q X s || mvp_beta_ccopyb_mt caps q X s.

Definition mvp_beta_lcupb_mt (caps : list nested_binder) (q : nat) (X : term) (s : sort) : bool :=
  if mvp_cx then
    match mvp_beta_src target X with
    | Some b =>
      match mvp_lam_body #|mvp_args X| (mvp_head X) with
      | Some bdy =>
        match mvp_upc ue bdy s with
        | Some (b', _) => if b' == b then mvp_beta_redlcb_mt caps q X b else false
        | None => false
        end
      | None => false
      end
    | None => false
    end
  else false.

Definition mvp_beta_alt_mt (caps : list nested_binder) (k : mvp_key) (cmd : mutual_inductive_body) (q : nat) (X : term) (s : sort) : bool :=
  if mvp_beta_alt_r26_mt caps k cmd q X s || mvp_beta_lccopyb_mt caps q X s then true
  else if mvp_gx then mvp_beta_lcupb_mt caps q X s else false.

End BetaChecksIn.

Lemma mvp_beta_lcupb_mt_eq caps q X s :
  mvp_beta_lcupb_mt (mvp_compile Σ kn target md) caps q X s = mvp_beta_lcupb caps q X s.
Proof. reflexivity. Qed.

Lemma mvp_beta_alt_mt_eq caps k cmd q X s :
  mvp_beta_alt_mt (mvp_compile Σ kn target md) caps k cmd q X s = mvp_beta_alt caps k cmd q X s.
Proof. reflexivity. Qed.

End BetaChecks.

(** Run 30 (S2): the per-key check over the keys of the block, behind the
    switch [mvp_ssw].  With the switch off it is [true] without any
    computation. *)
Definition mvp_s2_keys_okb (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : bool :=
  if mvp_ssw then
    forallb (fun k => match mvp_container Σ k with
                      | Some cmd => mvp_s2_key_okb Σ target true k cmd
                      | None => true
                      end) (mvp_keys Σ kn target md)
  else true.

Lemma mvp_s2_keys_okb_off Σ kn target md : mvp_ssw = false -> mvp_s2_keys_okb Σ kn target md = true.
Proof. rw /mvp_s2_keys_okb. by move=> ->. Qed.

Lemma mvp_s2_keys_okb_spec Σ kn target md : mvp_s2_keys_okb Σ kn target md = true ->
  forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  mvp_s2_key_okb Σ target mvp_ssw k cmd = true.
Proof.
  rw /mvp_s2_keys_okb. destruct mvp_ssw; [|reflexivity].
  move=> /forallb_forall h k cmd hk e. move: (h k hk). by rw e.
Qed.

(** G5: besides the G1 checks, the container's index telescope and the
    index arguments of its recursive fields and constructor results must
    pass the leading-field instantiation checks of [NestedMvpILead]
    ([mvp_copy_indices_okb], [mvp_copy_lead_okb]); both hold for index-free
    containers ([mvp_copy_indices_okb_of_free], [mvp_copy_lead_okb_of_free]). *)
Definition mvp_container_okb (Σ : global_declarations) (k : mvp_key) (cmd : mutual_inductive_body) (target : kername)
  (md : mutual_inductive_body) : bool :=
  closedu_instance 0 k.1.2 && mvp_args_okb None Σ target md k cmd &&
  mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) &&
  mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) &&
  mvp_copy_lead_okb false Σ k.1.1 cmd && mvp_copy_indices_okb Σ cmd &&
  mvp_beta_key_okb None Σ target md mvp_beta_noalt None 0 [] k cmd.

(** G5: the compiled copies satisfy the target restriction of the originals
    (assumption fields, [rec_args_ok], informative sort). This is a
    decidable runtime check on the compiled block: [rec_args_ok] (no later
    field mentions a recursive field) is not implied by the container
    checks once copies may have dependent fields. It holds for every
    index-free non-dependent container ([nested_mvp_targetb_itargetb]). *)
Definition mvp_copies_recb Σ kn target md : bool :=
  forallb (nested_mvp_orig_bodyb target (Instance.of_level_instance (abstract_instance md.(ind_universes)))
    #|mvp_originals Σ kn target md| (mvp_params md)) (mvp_copies Σ kn target md).

Definition mvp_copy_okb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_container_okb Σ k cmd target md
    | None => true end) (mvp_keys Σ kn target md) &&
  mvp_copies_recb Σ kn target md.

Lemma mvp_copy_okb_spec Σ kn target md : mvp_copy_okb Σ kn target md = true <->
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
    closedu_instance 0 k.1.2 /\ Forall2 (mvp_arg_ok None Σ target md k.1.2) k.2 (List.rev cmd.(ind_params)) /\
    mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) = true /\
    mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true /\
    mvp_copy_lead_okb false Σ k.1.1 cmd = true /\ mvp_copy_indices_okb Σ cmd = true /\
    mvp_beta_key_okb None Σ target md mvp_beta_noalt None 0 [] k cmd = true) /\
  mvp_copies_recb Σ kn target md = true.
Proof.
  rw /mvp_copy_okb /mvp_container_okb. split.
  - move=> /andP [/forallb_forall h hr]. split; [|exact hr]. move=> k cmd hk e. move: (h k hk). rw e.
    move/andP => [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7]. repeat split; try assumption. by apply/mvp_args_okb_spec.
  - intros [h hr]. apply/andP; split; [|exact hr].
    apply/forallb_forall => k hk. destruct (mvp_container Σ k) as [cmd|] eqn:e; [|reflexivity].
    destruct (h k cmd hk e) as (h1 & h2 & h3 & h4 & h5 & h6 & h7).
    rw h1 h3 h4 h5 h6 h7 /= !andb_true_r. now apply/mvp_args_okb_spec.
Qed.

(** G6b (v1 gate): accepted keys have no capture telescope. *)
Lemma mvp_copy_okb_key_caps_nil Σ kn target md k cmd : mvp_cx = false -> mvp_copy_okb Σ kn target md ->
  mvp_deps_okb Σ kn target md ->
  In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd -> mvp_key_caps Σ kn target md k = [].
Proof.
  move=> hcx /andP [/forallb_forall h _] hdeps hk e. move: (h k hk). rw e /mvp_container_okb.
  move/andP => [/andP [/andP [/andP [/andP [/andP [_ ha] _] _] _] _] _].
  apply mvp_key_caps_nil; [exact hcx|exact (mvp_deps_okb_simple _ _ _ _ hdeps)|]. exact (mvp_args_okb_rel_free _ _ _ _ _ _ ha).
Qed.

(** G6b (v1 gate): an accepted occurrence has no captures. *)
Lemma mvp_copy_okb_capfree Σ kn target md g q t ind k : mvp_cx = false -> mvp_copy_okb Σ kn target md ->
  mvp_deps_okb Σ kn target md ->
  In k (mvp_keys Σ kn target md) -> mvp_occurrence Σ kn target md g q t = Some (ind, k) ->
  mvp_occ_simpleb Σ q t ->
  mvp_occ_captures Σ q t = [] /\ mvp_key_caps Σ kn target md k = [].
Proof.
  intros hcx hok hdeps hk ho hsimp. have [args [et [em hne]]] := mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho.
  have [hio _] := mvp_occurrence_some _ _ _ _ _ _ _ ho. rw et in hio.
  have hlu := mvp_iocc_lookup _ _ _ _ _ hio. rw em in hlu.
  destruct (lookup_global Σ k.1.1) as [[|cmd]|] eqn:hlk; try contradiction.
  have hc : mvp_container Σ k = Some cmd by exact (mvp_occurrence_container _ _ _ _ _ _ _ _ _ _ ho hlk).
  move/andP: hok => [/forallb_forall h _]. move: (h k hk). rw hc /mvp_container_okb.
  move/andP => [/andP [/andP [/andP [/andP [/andP [_ ha] _] _] _] _] _].
  have hno := mvp_args_okb_rel_free _ _ _ _ _ _ ha.
  split; [exact (mvp_occurrence_rel_free _ _ _ _ _ _ _ _ _ ho hsimp hno)|].
  exact (mvp_key_caps_nil _ _ _ _ _ hcx (mvp_deps_okb_simple _ _ _ _ hdeps) hno).
Qed.

(** ** G6b: the capture-aware container checks

    [mvp_copy_capb] is [mvp_copy_okb] with the argument check under the key's
    capture telescope ([mvp_args_capb]), the β check at the capture depth,
    and the closedness of the captured fields' types ([mvp_caps_closedb], the
    v1 restriction "captured field types are closed" on the source field).
    It is implied by [mvp_copy_okb] ([mvp_copy_okb_capb]); the typing of the
    compiled block only needs [mvp_copy_capb]. *)
(** G6b: the capture sort. A capture becomes a field of every constructor
    of every copy of its key, so [check_ind_sorts] of the compiled block
    asks [constructor_arg_smaller nb_sort bc.(ind_sort)@[ui]] for every
    capture and every body of the container (the container bodies are
    informative: [mvp_source_okb] and the key checks reject propositional
    ones, so the propositional branches of [check_ind_sorts] never apply).
    Sufficient, graph-free: the capture sort is propositional, or [Set], or
    the body's own sort. *)
(* G7e (E4): [mvp_cap_sort_okb] and [mvp_cap_sorts_okb] now live in
   NestedMvpCompile.v, where they select the sort of a copy. *)

Lemma mvp_cap_sort_okb_smaller φ s nb : Sort.is_propositional s = false -> mvp_cap_sort_okb s nb ->
  constructor_arg_smaller φ nb.(nb_sort) s.
Proof.
  intros hs. rw /mvp_cap_sort_okb. move/orP => [/orP [h|h]|h].
  - now left.
  - right. destruct (eqb_spec nb.(nb_sort) Sort.type0) as [->|]; [|discriminate].
    destruct s as [| |l]; try discriminate. cbn.
    intros v _. change (0 <= val v l)%nat. apply Nat.le_0_l.
  - right. destruct (eqb_spec nb.(nb_sort) s) as [->|]; [|discriminate].
    destruct s as [| |l]; try discriminate. cbn. intros v _. reflexivity.
Qed.

Definition mvp_container_e1c_capb_at (ue : option LevelSet.t) (Σ : global_declarations) kn (k : mvp_key)
  (cmd : mutual_inductive_body) (target : kername) (md : mutual_inductive_body) : bool :=
  closedu_instance 0 k.1.2 && mvp_args_capb ue Σ target md kn (mvp_key_caps Σ kn target md k) k cmd &&
  mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) &&
  mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) &&
  mvp_copy_lead_okb true Σ k.1.1 cmd && mvp_copy_indices_keyb ue Σ k cmd &&
  mvp_beta_key_okb ue Σ target md (mvp_beta_alt ue Σ target md kn (mvp_key_caps Σ kn target md k) k cmd) (Some [])
    #|mvp_key_caps Σ kn target md k| (mvp_cap_doms (mvp_key_caps Σ kn target md k)) k cmd.

(** Item 6: until G7e-2 the capture check of a key asked the container's
    index contexts to be closed and checked alone ([mvp_copy_indices_capb]).
    It is now [mvp_copy_indices_keyb] ([old || new] body by body).  The
    former check, kept literally, implies the current one. *)
Definition mvp_container_g7e2_capb_at (ue : option LevelSet.t) (Σ : global_declarations) kn (k : mvp_key)
  (cmd : mutual_inductive_body) (target : kername) (md : mutual_inductive_body) : bool :=
  closedu_instance 0 k.1.2 && mvp_args_capb ue Σ target md kn (mvp_key_caps Σ kn target md k) k cmd &&
  mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) &&
  mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) &&
  mvp_copy_lead_okb true Σ k.1.1 cmd && mvp_copy_indices_capb Σ cmd &&
  mvp_beta_key_okb ue Σ target md (mvp_beta_alt ue Σ target md kn (mvp_key_caps Σ kn target md k) k cmd) (Some [])
    #|mvp_key_caps Σ kn target md k| (mvp_cap_doms (mvp_key_caps Σ kn target md k)) k cmd.

Lemma mvp_container_e1c_capb_at_of_g7e2 ue Σ kn k cmd target md :
  mvp_container_g7e2_capb_at ue Σ kn k cmd target md -> mvp_container_e1c_capb_at ue Σ kn k cmd target md.
Proof.
  rw /mvp_container_g7e2_capb_at /mvp_container_e1c_capb_at.
  move/andP => [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->].
  by rw (mvp_copy_indices_keyb_of_capb ue Σ k cmd h6).
Qed.

Lemma mvp_container_g7e2_capb_at_indices ue Σ kn k cmd target md :
  mvp_container_g7e2_capb_at ue Σ kn k cmd target md -> mvp_copy_indices_capb Σ cmd.
Proof. rw /mvp_container_g7e2_capb_at. by move/andP => [/andP [_ h6] _]. Qed.

(** E1 step 3: [mvp_container_e1c_capb_at] above is the capture check of a
    key as it was until E1 step 2, kept literally.  The present check reads
    the lead restriction and the index contexts up to conversion, with the
    copy-side oracle [mvp_copy_cv]: [mvp_copy_lead_cvb] is implied by
    [mvp_copy_lead_okb true] and [mvp_copy_indices_cvb] is [old || new]. *)
Definition mvp_container_capb_at (ue : option LevelSet.t) (Σ : global_declarations) kn (k : mvp_key)
  (cmd : mutual_inductive_body) (target : kername) (md : mutual_inductive_body) : bool :=
  closedu_instance 0 k.1.2 && mvp_args_capb ue Σ target md kn (mvp_key_caps Σ kn target md k) k cmd &&
  mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) &&
  mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) &&
  mvp_lead_yb mvp_yx Σ k.1.1 cmd && mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd &&
  (* Run 44 (B'): behind [mvp_bx], after the β-field check has refused, the
     same check with open arguments ([mvp_beta_key_okb_w]) *)
  (if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt ue Σ target md kn (mvp_key_caps Σ kn target md k) k cmd) (Some [])
        #|mvp_key_caps Σ kn target md k| (mvp_cap_doms (mvp_key_caps Σ kn target md k)) k cmd then true
   else if mvp_bx then
     mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt ue Σ target md kn (mvp_key_caps Σ kn target md k) k cmd) (Some [])
        #|mvp_key_caps Σ kn target md k| (mvp_cap_doms (mvp_key_caps Σ kn target md k)) k cmd
   else false).

Lemma mvp_container_capb_at_of_e1c ue Σ kn k cmd target md :
  mvp_container_e1c_capb_at ue Σ kn k cmd target md -> mvp_container_capb_at ue Σ kn k cmd target md.
Proof.
  rw /mvp_container_e1c_capb_at /mvp_container_capb_at.
  move/andP => [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] h5] h6] hb].
  rw (mvp_lead_yb_of_cvb _ _ _ _ (mvp_copy_lead_cvb_of_app _ _ _ _ h5)) (mvp_copy_indices_wb_of_cvb _ _ _ _ _ _ (mvp_copy_indices_cvb_of_keyb _ _ _ _ _ h6)).
  by rw (mvp_beta_key_okb_y_of _ _ _ _ mvp_yx _ _ _ _ _ _ hb).
Qed.

Lemma mvp_container_capb_at_of_g7e2 ue Σ kn k cmd target md :
  mvp_container_g7e2_capb_at ue Σ kn k cmd target md -> mvp_container_capb_at ue Σ kn k cmd target md.
Proof. intros h. exact (mvp_container_capb_at_of_e1c _ _ _ _ _ _ _ (mvp_container_e1c_capb_at_of_g7e2 _ _ _ _ _ _ _ h)). Qed.

(** G7e (E4): until G7e-1 the capture check of a key also asked
    [mvp_cap_sorts_okb].  That test is no longer a condition of acceptance:
    it is the switch of the compiler ([mvp_key_sort]), which keeps the
    copy at the container's sort when the test holds and otherwise raises
    it to the supremum with the capture sorts.  The former check implies
    the current one. *)
Definition mvp_container_g7e1_capb_at (ue : option LevelSet.t) (Σ : global_declarations) kn (k : mvp_key)
  (cmd : mutual_inductive_body) (target : kername) (md : mutual_inductive_body) : bool :=
  mvp_container_g7e2_capb_at ue Σ kn k cmd target md && mvp_cap_sorts_okb (mvp_key_caps Σ kn target md k) k.1.2 cmd.

Lemma mvp_container_g7e2_capb_at_of_g7e1 ue Σ kn k cmd target md :
  mvp_container_g7e1_capb_at ue Σ kn k cmd target md -> mvp_container_g7e2_capb_at ue Σ kn k cmd target md.
Proof. by move/andP => [h _]. Qed.

Lemma mvp_container_capb_at_of_g7e1 ue Σ kn k cmd target md :
  mvp_container_g7e1_capb_at ue Σ kn k cmd target md -> mvp_container_capb_at ue Σ kn k cmd target md.
Proof. move/andP => [h _]. exact (mvp_container_capb_at_of_g7e2 _ _ _ _ _ _ _ h). Qed.

(** G7e (E3): the capture checks of a key are tried with the old
    universe-free test first ([None]); only when that fails are they run
    again with the declared-levels test at the levels of the block and of
    the container ([mvp_levels]).  So a key accepted before is accepted by
    the very same computation, and [mvp_key_ue] names the mode that the
    accepted key was checked in. *)
(** Run 19 (perf): the same check evaluated lazily.  [vm_compute] is
    call-by-value, so the [&&] chain of [mvp_container_capb_at] computes
    every conjunct (the β-key check costs about 100 s per key on the real
    block) even when an earlier one is already false, and recomputes the
    captures of the key four times.  [mvp_container_capb_atl] binds the
    captures once and tests the conjuncts in the same order with [if];
    [mvp_container_capb_atl_eq] says it is the same boolean. *)
Definition mvp_container_capb_atl (ue : option LevelSet.t) (Σ : global_declarations) kn (k : mvp_key)
  (cmd : mutual_inductive_body) (target : kername) (md : mutual_inductive_body) : bool :=
  let caps := mvp_key_caps Σ kn target md k in
  if closedu_instance 0 k.1.2 then
  if mvp_args_capb ue Σ target md kn caps k cmd then
  if mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt ue Σ target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt ue Σ target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Lemma mvp_container_capb_atl_eq ue Σ kn k cmd target md :
  mvp_container_capb_atl ue Σ kn k cmd target md = mvp_container_capb_at ue Σ kn k cmd target md.
Proof.
  rw /mvp_container_capb_atl /mvp_container_capb_at.
  case: (closedu_instance _ _); case: (mvp_args_capb _ _ _ _ _ _ _ _); case: (mvp_ctors_allb _ (mvp_rec_fields_okb _ _ _));
    case: (mvp_ctors_allb _ (mvp_rec_sorts_okb _ _ _)); case: (mvp_lead_yb _ _ _ _); case: (mvp_copy_indices_wb _ _ _ _ _ _); done.
Qed.

Definition mvp_key_ue (Σ : global_declarations) kn (k : mvp_key) (cmd : mutual_inductive_body) (target : kername)
  (md : mutual_inductive_body) : option LevelSet.t :=
  if mvp_container_capb_atl None Σ kn k cmd target md then None else Some (mvp_levels md cmd).

Definition mvp_container_capb (Σ : global_declarations) kn (k : mvp_key) (cmd : mutual_inductive_body) (target : kername)
  (md : mutual_inductive_body) : bool :=
  if mvp_container_capb_atl None Σ kn k cmd target md then true
  else mvp_container_capb_atl (Some (mvp_levels md cmd)) Σ kn k cmd target md.

Lemma mvp_key_ue_eq Σ kn k cmd target md : mvp_key_ue Σ kn k cmd target md =
  if mvp_container_capb_at None Σ kn k cmd target md then None else Some (mvp_levels md cmd).
Proof. by rw /mvp_key_ue mvp_container_capb_atl_eq. Qed.

Lemma mvp_container_capb_eq Σ kn k cmd target md : mvp_container_capb Σ kn k cmd target md =
  if mvp_container_capb_at None Σ kn k cmd target md then true
  else mvp_container_capb_at (Some (mvp_levels md cmd)) Σ kn k cmd target md.
Proof. by rw /mvp_container_capb !mvp_container_capb_atl_eq. Qed.

Lemma mvp_container_capb_of_old Σ kn k cmd target md :
  mvp_container_capb_at None Σ kn k cmd target md -> mvp_container_capb Σ kn k cmd target md.
Proof. rw mvp_container_capb_eq. by move=> ->. Qed.

Lemma mvp_container_capb_ue Σ kn k cmd target md : mvp_container_capb Σ kn k cmd target md ->
  mvp_container_capb_at (mvp_key_ue Σ kn k cmd target md) Σ kn k cmd target md.
Proof.
  rw mvp_container_capb_eq mvp_key_ue_eq.
  destruct (mvp_container_capb_at None Σ kn k cmd target md) eqn:e; [by rw e|done].
Qed.

Lemma mvp_key_ue_ok Σ kn k cmd target md G : LevelSet.Subset (mvp_levels md cmd) G ->
  mvp_ue_ok (mvp_key_ue Σ kn k cmd target md) G.
Proof. rw mvp_key_ue_eq. by case: (mvp_container_capb_at None Σ kn k cmd target md). Qed.

Fixpoint mvp_fields_caps_closedb Σ kn target md (Tc : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence Σ kn target md g q d.(decl_type) with
    | Some _ => forallb (fun i => match nth_error Tc (q - S i) with Some e => closedn 0 e.(decl_type) | None => false end)
        (mvp_occ_captures Σ q d.(decl_type))
    | None => true
    end && mvp_fields_caps_closedb Σ kn target md Tc g (S q) T
  end.

Definition mvp_caps_closedb Σ kn target md : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
    mvp_fields_caps_closedb Σ kn target md Tc (mvp_first_occ Σ kn Tc) 0 Tc) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_caps_closedb_nth Σ kn target {md} Tc g q T i d ik : mvp_fields_caps_closedb Σ kn target md Tc g q T ->
  nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
  forall j, In j (mvp_occ_captures Σ (q + i) d.(decl_type)) ->
  exists e, nth_error Tc (q + i - S j) = Some e /\ closedn 0 e.(decl_type).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rw Nat.add_0_r in ho |- *. rw ho in h.
    intros j hj. move: (proj1 (forallb_forall _ _) h j hj).
    destruct (nth_error Tc (q - S j)) as [e|]; [|discriminate]. intros hc. now exists e.
  - cbn in h. move/andP: h => [_ h]. have e : q + S i = S q + i by lia. rw e in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_fields_caps_closedb_free Σ kn target {md} Tc g q T :
  (forall i d ik, nth_error T i = Some d -> mvp_occurrence Σ kn target md g (q + i) d.(decl_type) = Some ik ->
     mvp_occ_captures Σ (q + i) d.(decl_type) = []) ->
  mvp_fields_caps_closedb Σ kn target md Tc g q T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; cbn; [reflexivity|]. apply/andP; split.
  - destruct (mvp_occurrence Σ kn target md g q d.(decl_type)) as [ik|] eqn:ho; [|reflexivity].
    have e := h 0 d ik eq_refl. rw Nat.add_0_r in e. by rw (e ho).
  - apply IH. intros i d' ik hi ho. have e : S q + i = q + S i by lia. rw e in ho |- *. exact (h (S i) d' ik hi ho).
Qed.

Lemma mvp_caps_closedb_spec Σ kn target md b c i d ik : mvp_caps_closedb Σ kn target md ->
  In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence Σ kn target md (mvp_first_occ Σ kn (List.rev c.(cstr_args))) i d.(decl_type) = Some ik ->
  forall j, In j (mvp_occ_captures Σ i d.(decl_type)) ->
  exists e, nth_error (List.rev c.(cstr_args)) (i - S j) = Some e /\ closedn 0 e.(decl_type).
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  exact (mvp_fields_caps_closedb_nth _ _ _ _ _ 0 _ i d ik hcc hi ho).
Qed.

Definition mvp_copy_capb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_container_capb Σ kn k cmd target md
    | None => true end) (mvp_keys Σ kn target md) &&
  mvp_copies_recb Σ kn target md && mvp_caps_closedb Σ kn target md.

(** E1 step 3: the capture copy check as it was until E1 step 2 (the lead
    restriction and the index contexts compared syntactically), kept
    literally; it implies the present one. *)
Definition mvp_container_e1c_capb (Σ : global_declarations) kn (k : mvp_key) (cmd : mutual_inductive_body)
  (target : kername) (md : mutual_inductive_body) : bool :=
  if mvp_container_e1c_capb_at None Σ kn k cmd target md then true
  else mvp_container_e1c_capb_at (Some (mvp_levels md cmd)) Σ kn k cmd target md.

Definition mvp_copy_e1c_capb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_container_e1c_capb Σ kn k cmd target md
    | None => true end) (mvp_keys Σ kn target md) &&
  mvp_copies_recb Σ kn target md && mvp_caps_closedb Σ kn target md.

Lemma mvp_container_e1c_capb_capb Σ kn k cmd target md :
  mvp_container_e1c_capb Σ kn k cmd target md -> mvp_container_capb Σ kn k cmd target md.
Proof.
  rw /mvp_container_e1c_capb mvp_container_capb_eq.
  destruct (mvp_container_e1c_capb_at None Σ kn k cmd target md) eqn:e.
  - by rw (mvp_container_capb_at_of_e1c _ _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_capb_at_of_e1c _ _ _ _ _ _ _ h).
    by case: (mvp_container_capb_at None Σ kn k cmd target md).
Qed.

Lemma mvp_copy_e1c_capb_capb Σ kn target md :
  mvp_copy_e1c_capb Σ kn target md -> mvp_copy_capb Σ kn target md.
Proof.
  move/andP => [/andP [h1 h2] h3]. rw /mvp_copy_capb h2 h3 !andb_true_r.
  apply forallb_forall. intros k hk. move: (proj1 (forallb_forall _ _) h1 k hk).
  destruct (mvp_container Σ k) as [cmd|]; [|done]. apply mvp_container_e1c_capb_capb.
Qed.

(** G7e (E4): the capture copy check as it was before E4 (with the capture
    sort test [mvp_cap_sorts_okb] of every key).  It is kept as a
    reference: it implies the present check, and on the blocks it accepts
    the compiler output is the output of the previous compiler
    ([mvp_compile_ref]), so no accepted block changed its target. *)
Definition mvp_container_g7e1_capb (Σ : global_declarations) kn (k : mvp_key) (cmd : mutual_inductive_body)
  (target : kername) (md : mutual_inductive_body) : bool :=
  if mvp_container_g7e1_capb_at None Σ kn k cmd target md then true
  else mvp_container_g7e1_capb_at (Some (mvp_levels md cmd)) Σ kn k cmd target md.
Definition mvp_copy_g7e1_capb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_container_g7e1_capb Σ kn k cmd target md
    | None => true end) (mvp_keys Σ kn target md) &&
  mvp_copies_recb Σ kn target md && mvp_caps_closedb Σ kn target md.

(** Item 6: the capture copy check as it was before item 6 (the
    container's index contexts closed and checked alone).  It is kept as a
    reference: it implies the present check.  The compiler was not changed
    by item 6. *)
Definition mvp_container_g7e2_capb (Σ : global_declarations) kn (k : mvp_key) (cmd : mutual_inductive_body)
  (target : kername) (md : mutual_inductive_body) : bool :=
  if mvp_container_g7e2_capb_at None Σ kn k cmd target md then true
  else mvp_container_g7e2_capb_at (Some (mvp_levels md cmd)) Σ kn k cmd target md.
Definition mvp_copy_g7e2_capb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_container_g7e2_capb Σ kn k cmd target md
    | None => true end) (mvp_keys Σ kn target md) &&
  mvp_copies_recb Σ kn target md && mvp_caps_closedb Σ kn target md.

Lemma mvp_container_g7e2_capb_capb Σ kn k cmd target md :
  mvp_container_g7e2_capb Σ kn k cmd target md -> mvp_container_capb Σ kn k cmd target md.
Proof.
  rw /mvp_container_g7e2_capb mvp_container_capb_eq.
  destruct (mvp_container_g7e2_capb_at None Σ kn k cmd target md) eqn:e.
  - by rw (mvp_container_capb_at_of_g7e2 _ _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_capb_at_of_g7e2 _ _ _ _ _ _ _ h).
    by case: (mvp_container_capb_at None Σ kn k cmd target md).
Qed.

Lemma mvp_container_g7e2_capb_indices Σ kn k cmd target md :
  mvp_container_g7e2_capb Σ kn k cmd target md -> mvp_copy_indices_capb Σ cmd.
Proof.
  rw /mvp_container_g7e2_capb.
  destruct (mvp_container_g7e2_capb_at None Σ kn k cmd target md) eqn:e.
  - intros _. exact (mvp_container_g7e2_capb_at_indices _ _ _ _ _ _ _ e).
  - exact (mvp_container_g7e2_capb_at_indices _ _ _ _ _ _ _).
Qed.

Lemma mvp_copy_g7e2_capb_capb Σ kn target md :
  mvp_copy_g7e2_capb Σ kn target md -> mvp_copy_capb Σ kn target md.
Proof.
  move/andP => [/andP [h1 h2] h3]. rw /mvp_copy_capb h2 h3 !andb_true_r.
  apply forallb_forall. intros k hk. move: (proj1 (forallb_forall _ _) h1 k hk).
  destruct (mvp_container Σ k) as [cmd|]; [|done]. apply mvp_container_g7e2_capb_capb.
Qed.

Lemma mvp_copy_g7e2_capb_indices Σ kn target md : mvp_copy_g7e2_capb Σ kn target md ->
  forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd -> mvp_copy_indices_capb Σ cmd.
Proof.
  move/andP => [/andP [h1 _] _] k cmd hk hc. move: (proj1 (forallb_forall _ _) h1 k hk). rw hc.
  apply mvp_container_g7e2_capb_indices.
Qed.

(** No block accepted by the former capture checks (copy and order) is
    rejected by the present ones. *)
Lemma mvp_order_capb_of_g7e2 Σ kn target md :
  mvp_copy_g7e2_capb Σ kn target md -> mvp_order_okb true Σ kn target md -> mvp_order_capb Σ kn target md.
Proof. intros h. exact (mvp_order_capb_of_old Σ kn target md (mvp_copy_g7e2_capb_indices Σ kn target md h)). Qed.

Lemma mvp_order_e1c_capb_of_g7e2 Σ kn target md :
  mvp_copy_g7e2_capb Σ kn target md -> mvp_order_okb true Σ kn target md -> mvp_order_e1c_capb Σ kn target md.
Proof. intros h. exact (mvp_order_e1c_capb_of_old Σ kn target md (mvp_copy_g7e2_capb_indices Σ kn target md h)). Qed.

Lemma mvp_container_g7e2_capb_e1c Σ kn k cmd target md :
  mvp_container_g7e2_capb Σ kn k cmd target md -> mvp_container_e1c_capb Σ kn k cmd target md.
Proof.
  rw /mvp_container_g7e2_capb /mvp_container_e1c_capb.
  destruct (mvp_container_g7e2_capb_at None Σ kn k cmd target md) eqn:e.
  - by rw (mvp_container_e1c_capb_at_of_g7e2 _ _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_e1c_capb_at_of_g7e2 _ _ _ _ _ _ _ h).
    by case: (mvp_container_e1c_capb_at None Σ kn k cmd target md).
Qed.

Lemma mvp_copy_g7e2_capb_e1c Σ kn target md :
  mvp_copy_g7e2_capb Σ kn target md -> mvp_copy_e1c_capb Σ kn target md.
Proof.
  move/andP => [/andP [h1 h2] h3]. rw /mvp_copy_e1c_capb h2 h3 !andb_true_r.
  apply forallb_forall. intros k hk. move: (proj1 (forallb_forall _ _) h1 k hk).
  destruct (mvp_container Σ k) as [cmd|]; [|done]. apply mvp_container_g7e2_capb_e1c.
Qed.

(** The closed-mode checks give the capture order check. *)
Lemma mvp_order_capb_of_closed Σ kn target md :
  mvp_copy_okb Σ kn target md -> mvp_order_okb false Σ kn target md -> mvp_order_capb Σ kn target md.
Proof.
  intros hcopy hord. apply mvp_order_capb_of_old; [|exact (mvp_order_okb_app _ _ _ _ hord)].
  intros k cmd hk hcm.
  destruct (proj1 (proj1 (mvp_copy_okb_spec Σ kn target md) hcopy) k cmd hk hcm) as (_ & _ & _ & _ & _ & h6 & _).
  exact (mvp_copy_indices_capb_of_okb _ _ h6).
Qed.

Lemma mvp_container_g7e1_capb_g7e2 Σ kn k cmd target md :
  mvp_container_g7e1_capb Σ kn k cmd target md -> mvp_container_g7e2_capb Σ kn k cmd target md.
Proof.
  rw /mvp_container_g7e1_capb /mvp_container_g7e2_capb /mvp_container_g7e1_capb_at.
  destruct (mvp_container_g7e2_capb_at None Σ kn k cmd target md); [done|]. cbn. by move/andP => [h _].
Qed.

Lemma mvp_copy_g7e1_capb_g7e2 Σ kn target md :
  mvp_copy_g7e1_capb Σ kn target md -> mvp_copy_g7e2_capb Σ kn target md.
Proof.
  move/andP => [/andP [h1 h2] h3]. rw /mvp_copy_g7e2_capb h2 h3 !andb_true_r.
  apply forallb_forall. intros k hk. move: (proj1 (forallb_forall _ _) h1 k hk).
  destruct (mvp_container Σ k) as [cmd|]; [|done]. apply mvp_container_g7e1_capb_g7e2.
Qed.

Lemma mvp_container_g7e1_capb_capb Σ kn k cmd target md :
  mvp_container_g7e1_capb Σ kn k cmd target md -> mvp_container_capb Σ kn k cmd target md.
Proof. intros h. exact (mvp_container_g7e2_capb_capb _ _ _ _ _ _ (mvp_container_g7e1_capb_g7e2 _ _ _ _ _ _ h)). Qed.

Lemma mvp_container_g7e1_capb_sorts Σ kn k cmd target md :
  mvp_container_g7e1_capb Σ kn k cmd target md ->
  mvp_cap_sorts_okb (mvp_key_caps Σ kn target md k) k.1.2 cmd = true.
Proof.
  rw /mvp_container_g7e1_capb /mvp_container_g7e1_capb_at.
  destruct (mvp_container_g7e2_capb_at None Σ kn k cmd target md); cbn.
  - by destruct mvp_cap_sorts_okb; [|move/andP => [_ h]].
  - by move/andP => [_ h].
Qed.

Lemma mvp_copy_g7e1_capb_capb Σ kn target md :
  mvp_copy_g7e1_capb Σ kn target md -> mvp_copy_capb Σ kn target md.
Proof.
  move/andP => [/andP [h1 h2] h3]. rw /mvp_copy_capb h2 h3 !andb_true_r.
  apply forallb_forall. intros k hk. move: (proj1 (forallb_forall _ _) h1 k hk).
  destruct (mvp_container Σ k) as [cmd|]; [|done]. apply mvp_container_g7e1_capb_capb.
Qed.

Lemma mvp_copy_g7e1_capb_sorts Σ kn target md : mvp_copy_g7e1_capb Σ kn target md ->
  forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  mvp_cap_sorts_okb (mvp_key_caps Σ kn target md k) k.1.2 cmd = true.
Proof.
  move/andP => [/andP [h1 _] _] k cmd hk hc. move: (proj1 (forallb_forall _ _) h1 k hk). rw hc.
  apply mvp_container_g7e1_capb_sorts.
Qed.

(** The compiled target is the one of the previous compiler when every
    key passes the capture sort test. *)
Theorem mvp_compile_ref_eq Σ kn target md :
  (* run 30: the S2 switch is off (a lifted direct occurrence as a fixed
     copy field is stripped only under the switch) *)
  mvp_ssw = false ->
  (* run 9: and the block has no inner key (no container occurrence as a
     key argument); see [mvp_compile_eq_r9] for the invariance of run 9 *)
  mvp_inner_keys Σ kn target md = [] ->
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
     mvp_cap_sorts_okb (mvp_key_caps Σ kn target md k) k.1.2 cmd = true) ->
  (* E2 stage 3 (K1): and no key has a lifted β-field (their copy sort is
     the sort of the reduct) *)
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
     mvp_key_noupb target k cmd = true) ->
  mvp_compile Σ kn target md = mvp_compile_ref Σ kn target md.
Proof.
  intros hsw hin h hn. rw /mvp_compile /mvp_compile_ref (mvp_copies_ref Σ kn target md hsw hin h hn). f_equal.
  rw /mvp_originals /mvp_ref_originals. apply map_ext_in. intros b hb.
  rw /mvp_original_body /mvp_ref_original_body. f_equal. apply map_ext_in. intros c hc.
  rw /mvp_original_constructor /mvp_ref_original_constructor. f_equal. f_equal.
  apply mvp_orig_sorts_id. intros i d ind k cmd hi ho hcm.
  exact (h k cmd (mvp_keys_complete Σ kn target md b c i d ind k hb hc hi ho) hcm).
Qed.

(** In particular the target of every block that passed the capture copy
    check before E4 is unchanged.  E2 stage 3 (K1): [mvp_copy_g7e1_capb]
    is built on the current key checks, which now accept lifted lambda
    keys; those did not exist before E4, hence the second hypothesis (the
    statement about the blocks accepted before stage 3 is
    [NestedMvpK1Invariance]). *)
Corollary mvp_compile_g7e1_unchanged Σ kn target md : mvp_ssw = false -> mvp_inner_keys Σ kn target md = [] ->
  mvp_copy_g7e1_capb Σ kn target md ->
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
     mvp_key_noupb target k cmd = true) ->
  mvp_compile Σ kn target md = mvp_compile_ref Σ kn target md.
Proof. intros hsw hin h hn. exact (mvp_compile_ref_eq Σ kn target md hsw hin (mvp_copy_g7e1_capb_sorts Σ kn target md h) hn). Qed.

(** E2 stage 3 (K1): the closed gate accepts no lifted β-field. *)
Lemma mvp_copy_okb_noup Σ kn target md : mvp_copy_okb Σ kn target md ->
  forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  mvp_key_noupb target k cmd = true.
Proof.
  intros copy k cmd hk hcm.
  destruct (proj1 (mvp_copy_okb_spec Σ kn target md) copy) as [h _].
  destruct (h k cmd hk hcm) as (_ & _ & _ & _ & _ & _ & h7).
  exact (mvp_beta_key_okb_closed_noup _ _ _ _ _ _ _ _ _ h7).
Qed.

(** Likewise for the blocks of the closed gate (they have no captures). *)
Corollary mvp_compile_closed_unchanged Σ kn target md : mvp_ssw = false -> mvp_cx = false -> mvp_inner_keys Σ kn target md = [] ->
  mvp_copy_okb Σ kn target md -> mvp_deps_okb Σ kn target md ->
  mvp_compile Σ kn target md = mvp_compile_ref Σ kn target md.
Proof.
  intros hsw hcx hin copy deps. apply mvp_compile_ref_eq; [exact hsw|exact hin| |exact (mvp_copy_okb_noup Σ kn target md copy)]. intros k cmd hk hcm.
  rw (mvp_copy_okb_key_caps_nil Σ kn target md k cmd hcx copy deps hk hcm). apply mvp_cap_sorts_okb_nil.
Qed.

Lemma mvp_copy_capb_spec Σ kn target md : mvp_copy_capb Σ kn target md = true ->
  (forall k cmd, In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
    closedu_instance 0 k.1.2 = true /\
    mvp_args_capb (mvp_key_ue Σ kn k cmd target md) Σ target md kn (mvp_key_caps Σ kn target md k) k cmd = true /\
    mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) = true /\
    mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true /\
    mvp_lead_yb mvp_yx Σ k.1.1 cmd = true /\
    mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) (mvp_key_ue Σ kn k cmd target md) Σ k cmd = true /\
    mvp_beta_key_okb_wyl (mvp_key_ue Σ kn k cmd target md) Σ target md mvp_yx
      (mvp_beta_alt (mvp_key_ue Σ kn k cmd target md) Σ target md kn (mvp_key_caps Σ kn target md k) k cmd) (Some [])
    #|mvp_key_caps Σ kn target md k| (mvp_cap_doms (mvp_key_caps Σ kn target md k)) k cmd = true) /\
  mvp_copies_recb Σ kn target md = true /\ mvp_caps_closedb Σ kn target md = true.
Proof.
  rw /mvp_copy_capb.
  move=> /andP [/andP [/forallb_forall h hr] hcc]. split; [|split; [exact hr|exact hcc]]. move=> k cmd hk e. move: (h k hk). rw e.
  move/mvp_container_capb_ue. rw /mvp_container_capb_at.
  move/andP => [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7]. repeat split; try assumption.
  destruct (mvp_beta_key_okb_y _ _ _ _ _ _ _ _ _ _ _) eqn:hb in h7; [apply mvp_beta_key_okb_wyl_of; exact (mvp_beta_key_okb_wy_of _ _ _ _ _ _ _ _ _ _ _ hb)|].
  destruct mvp_bx; [exact h7|discriminate h7].
Qed.

(** The closed gate implies the capture-aware checks (with no capture). *)
Lemma mvp_copy_okb_capb Σ kn target md : mvp_cx = false -> mvp_copy_okb Σ kn target md -> mvp_deps_okb Σ kn target md ->
  mvp_copy_capb Σ kn target md.
Proof.
  intros hcx hok hdeps. rw /mvp_copy_capb. apply/andP; split; [apply/andP; split|].
  - apply/forallb_forall => k hk. destruct (mvp_container Σ k) as [cmd|] eqn:e; [|reflexivity].
    apply mvp_container_capb_of_old.
    rw /mvp_container_capb_at (mvp_copy_okb_key_caps_nil _ _ _ _ _ _ hcx hok hdeps hk e).
    move/andP: hok => [/forallb_forall h _]. move: (h k hk). rw e /mvp_container_okb.
    move/andP => [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7].
    have h7' := mvp_beta_key_okb_of_none None Σ target md _ _ _ _ _ (mvp_beta_key_okb_of_old None Σ target md (mvp_beta_alt None Σ target md kn [] k cmd) _ _ _ _ _ h7).
    rw h1 (mvp_args_okb_capb _ _ _ _ _ _ _ h2) h3 h4 (mvp_lead_yb_of_cvb _ _ _ _ (mvp_copy_lead_cvb_of_app _ _ _ _ (mvp_copy_lead_okb_app _ _ _ h5)))
      (mvp_copy_indices_wb_of_cvb _ _ _ _ _ _ (mvp_copy_indices_cvb_of_keyb _ _ _ _ _ (mvp_copy_indices_keyb_of_capb None _ k _ (mvp_copy_indices_capb_of_okb _ _ h6)))) (mvp_beta_key_okb_y_of _ _ _ _ mvp_yx _ _ _ _ _ _ h7'). reflexivity.
  - by move/andP: hok => [_ hr].
  - apply/forallb_forall => b hb. apply/forallb_forall => c hc. cbv zeta.
    apply mvp_fields_caps_closedb_free. intros i d [ind k] hi ho. cbn in ho |- *.
    have hk := mvp_keys_complete Σ kn target md b c i d ind k hb hc hi ho.
    have hsimp := mvp_keys_simpleb_spec _ _ _ _ b c i d (ind, k) (mvp_deps_okb_simple _ _ _ _ hdeps) hb hc hi ho.
    exact (proj1 (mvp_copy_okb_capfree _ _ _ _ _ _ _ _ _ hcx hok hdeps hk ho hsimp)).
Qed.

(** ** The former G0 checks imply the current ones (G1) *)

Definition mvp_containers_direct_okb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => mvp_ctors_allb cmd (mvp_rec_fields_direct_okb k.1.1 cmd 0)
    | None => true end) (mvp_keys Σ kn target md).

Lemma mvp_containers_orderb_of_rec Σ kn target md :
  mvp_containers_rec_orderb Σ kn target md -> mvp_containers_direct_okb Σ kn target md ->
  mvp_containers_orderb Σ kn target md.
Proof.
  move/forallb_forall=> h /forallb_forall hd. apply/forallb_forall => k hk. move: (h k hk) (hd k hk).
  destruct (mvp_container Σ k) as [cmd|]; [|done]. intros h1 h2.
  apply (mvp_copy_orderb_of_rec_orderb _ _ _ h1). intros b c hb hc i d na s1 s2 X b' hi.
  have := mvp_rec_fields_direct_no_pi k.1.1 cmd 0 _ (proj1 (mvp_ctors_allb_spec cmd _) h2 b c hb hc) i d na s1 s2 X b' hi.
  done.
Qed.

Lemma mvp_order_okb_of_old Σ kn target md :
  mvp_occ_orderb Σ kn md -> mvp_containers_rec_orderb Σ kn target md -> mvp_containers_direct_okb Σ kn target md ->
  mvp_orig_lead_okb false Σ kn target md -> mvp_order_okb false Σ kn target md.
Proof.
  move=> h1 h2 h3 h4. rw /mvp_order_okb mvp_late_okb_of_occ_orderb //= h4 andb_true_r.
  exact (mvp_containers_orderb_of_rec _ _ _ _ h2 h3).
Qed.

Lemma mvp_copy_okb_of_direct Σ kn target md (cmd_ok : forall k cmd, In k (mvp_keys Σ kn target md) ->
    mvp_container Σ k = Some cmd ->
    closedu_instance 0 k.1.2 && mvp_args_okb None Σ target md k cmd &&
    mvp_ctors_allb cmd (mvp_rec_fields_direct_okb k.1.1 cmd 0) &&
    mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) &&
    mvp_copy_lead_okb false Σ k.1.1 cmd && mvp_copy_indices_okb Σ cmd && mvp_beta_key_okb None Σ target md mvp_beta_noalt None 0 [] k cmd)
  (hr : mvp_copies_recb Σ kn target md) :
  mvp_copy_okb Σ kn target md.
Proof.
  apply/andP; split; [|exact hr].
  apply/forallb_forall => k hk. destruct (mvp_container Σ k) as [cmd|] eqn:e; [|done].
  move: (cmd_ok k cmd hk e) => /andP [/andP [/andP [/andP [/andP [h12 h3] h4] h5] h6] h7].
  rw /mvp_container_okb h12 h4 h5 h6 h7 /= !andb_true_r.
  apply/mvp_ctors_allb_spec => b c hb hc. apply mvp_rec_fields_okb_of_direct.
  exact (proj1 (mvp_ctors_allb_spec cmd _) h3 b c hb hc).
Qed.


(** ** The compiled block satisfies the MVP target restriction

    G3: the compiled originals may have dependent fields; [rec_args_ok] on
    the target follows from [mvp_depsb] (fixed fields, compiled in place, do
    not mention the target and avoid the non-fixed positions, which contain
    the target's recursive positions). *)

Lemma mvp_fields_assumption_ctx tg u o f q L res :
  forallb is_assumption (nested_constructor_fields tg u o (mvp_fields f q L res)).
Proof. induction L in q |- *; cbn; [reflexivity|]. exact (IHL _). Qed.

(** G7e (E4): [rec_args_ok] on compiled fields reads only the field types,
    not the sort annotations of the source context. *)
Lemma mvp_fields_rec_args_types tg u o f res : forall T T' q recs, map decl_type T = map decl_type T' ->
  rec_args_ok tg recs (nested_constructor_fields tg u o (mvp_fields f q T res)) =
  rec_args_ok tg recs (nested_constructor_fields tg u o (mvp_fields f q T' res)).
Proof.
  induction T as [|d T IH]; intros [|d' T'] q recs e; try discriminate; [reflexivity|].
  cbn in e. injection e as e1 e2.
  cbn [mvp_fields nested_constructor_fields rec_args_ok vass decl_type decl_body option_default].
  rw e1. now rw (IH T' _ _ e2).
Qed.

Lemma mvp_original_fields_rec_args {w} Σ kn target md g res : forall T q nf recs,
  mvp_depsgb w Σ kn target md g nf q T ->
  (forall d, In d T -> no_ind_occ target d.(decl_type)) ->
  (forall i, In i nf -> i < q) -> (forall i, In i recs -> In i nf) ->
  rec_args_ok target recs (nested_constructor_fields target (mvp_instance md) #|mvp_originals Σ kn target md|
    (mvp_fields (mvp_original_field Σ kn target md g) q T res)).
Proof.
  induction T as [|d T IH]; intros q nf recs hd htg hnf hrec; [reflexivity|].
  cbn in hd. move/andP: hd => [/andP [_ h1] h2].
  cbn [mvp_fields nested_constructor_fields rec_args_ok vass decl_type decl_body option_default].
  set t' := nested_field_target _ _ _ _.
  have htd : no_ind_occ target d.(decl_type) by apply htg; now left.
  have htg' : forall d', In d' T -> no_ind_occ target d'.(decl_type) by intros; apply htg; now right.
  destruct (mvp_fixedb Σ kn target md g q d.(decl_type)) eqn:hf.
  - move: hf => /andP [hkn hnone].
    have et : t' = nested_map_names (mvp_rename kn target) d.(decl_type).
    { rw /t' /mvp_original_field. destruct (mvp_occurrence _ _ _ _ _ _); [discriminate|].
      exact (mvp_view_of_term_target _ _ _ _). }
    have hnt : no_ind_occ target t' by rw et; exact (no_ind_occ_mvp_rename_target _ _ _ hkn htd).
    apply/andP; split.
    + apply forallb_forall. intros i hi. rw et noccur_between_nested_map_names andb_true_r.
      exact (proj1 (forallb_forall _ _) h1 i (hrec i hi)).
    + rw hnt /=. apply (IH _ _ _ h2 htg').
      * intros i hi. apply in_map_iff in hi as [j [<- hj]]. have := hnf j hj. lia.
      * intros i hi. apply in_map_iff in hi as [j [<- hj]]. apply in_map_iff. exists j. split; [done|exact (hrec j hj)].
  - have hfr : forall i, In i nf -> noccur_between i 1 t'.
    { move: h1. case: (Nat.ltb_spec q g) => hqg h1.
      - have et : t' = nested_map_names (mvp_rename kn target) d.(decl_type).
        { rw /t' /mvp_original_field. destruct (mvp_occurrence _ _ _ _ _ _) eqn:ho; [|exact (mvp_view_of_term_target _ _ _ _)].
          exfalso. have := proj2 (mvp_occurrence_some _ _ _ _ _ _ _ ho). lia. }
        intros i hi. rw et noccur_between_nested_map_names. exact (proj1 (forallb_forall _ _) h1 i hi).
      - destruct (mvp_occurrence Σ kn target md g q d.(decl_type)) as [[ind k]|] eqn:ho; cbn [isSome] in h1.
        + (* G5: an occurrence; its index arguments avoid the non-fixed fields *)
          intros i hi. have lt := hnf i hi. rw /t' /mvp_original_field ho /=.
          rw forallb_app mvp_params_at_noccur /=; [lia|].
          destruct (decl_type d) as [| | | | | | | | | | ind' u' args| | | | | | | | literal_family literal_payload | ]; cbn in h1; try discriminate.
          move/andP: h1 => [hk h1]. rw forallb_app. apply/andP; split.
          { rw forallb_map. apply forallb_forall. intros c hc. apply (in_rev _ _) in hc.
            have [hlt hnin] := mvp_occ_depsgb_capture _ _ _ _ _ _ _ _ hk hc.
            cbn. destruct (Nat.ltb_spec c i) as [hl|hl]; [reflexivity|]. cbn. apply Nat.leb_le.
            destruct (Nat.eqb_spec c i) as [e|e]; [|lia]. exfalso. subst c. exact (hnin hi). }
          rw /mvp_occ_indices forallb_map. apply forallb_forall. intros a ha.
          rw noccur_between_nested_map_names. exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h1 a ha) i hi).
        + have et : t' = nested_map_names (mvp_rename kn target) d.(decl_type).
          { rw /t' /mvp_original_field ho. exact (mvp_view_of_term_target _ _ _ _). }
          intros i hi. rw et noccur_between_nested_map_names.
          move/orP: h1 => [h1|h1]; [|exact (proj1 (forallb_forall _ _) h1 i hi)].
          have := hnf i hi. intros lt. exact (noccur_between_sub _ 0 q i 1 h1 ltac:(lia) ltac:(lia)). }
    apply/andP; split.
    + apply forallb_forall. intros i hi. rw andb_true_r. exact (hfr i (hrec i hi)).
    + apply (IH _ _ _ h2 htg').
      * intros [|i] hi; [lia|]. destruct hi as [hi|hi]; [discriminate|].
        apply in_map_iff in hi as [j [[= <-] hj]]. have := hnf j hj. lia.
      * intros i hi. destruct (negb (no_ind_occ target t')).
        -- destruct hi as [<-|hi]; [now left|right]. apply in_map_iff in hi as [j [<- hj]].
           apply in_map_iff. exists j. split; [done|exact (hrec j hj)].
        -- right. apply in_map_iff in hi as [j [<- hj]]. apply in_map_iff. exists j. split; [done|exact (hrec j hj)].
Qed.

(** G5: the indexed target restriction of the compiled block: the
    originals as in the former (deleted) [mvp_compile_targetb], the copies by the runtime check
    [mvp_copies_recb] (part of [mvp_copy_okb]). *)
Theorem mvp_compile_itargetb {w} Σ kn target md : mvp_source_okb md -> mvp_deps_gokb w Σ kn target md ->
  mvp_fields_okb Σ kn target md -> mvp_copy_capb Σ kn target md ->
  nested_mvp_itargetb target md.(ind_universes) (mvp_params md) (mvp_originals Σ kn target md) (mvp_copies Σ kn target md).
Proof.
  intros hs hdeps hfo hcopy. rw /nested_mvp_itargetb forallb_app. apply/andP; split.
  - rw /mvp_originals forallb_map. apply forallb_forall. intros b hb.
    move: (hs) => /forallb_forall /(_ b hb) /andP [hsort hcs].
    rw /nested_mvp_orig_bodyb /mvp_original_body /=. rw hsort /= forallb_map.
    apply forallb_forall. intros c hc.
    move: hdeps => /forallb_forall /(_ b hb) /forallb_forall /(_ c hc) hd.
    rw /nested_mvp_orig_constructorb /mvp_original_constructor /=. apply/andP; split.
    + exact (mvp_fields_assumption_ctx _ _ _ _ _ _ _).
    + rw (mvp_fields_rec_args_types _ _ _ _ _ _ (List.rev (cstr_args c)));
        [exact (mvp_orig_sorts_types _ _ _ _ _ _ _)|].
      apply (mvp_original_fields_rec_args _ _ _ _ _ _ _ _ [] [] hd); [|intros ? []|intros ? []].
      intros d hd'. apply In_rev in hd'.
      move: hfo => /forallb_forall /(_ b hb) /forallb_forall /(_ c hc) /forallb_forall /(_ d hd') /andP [h _]. exact h.
  - exact (proj1 (proj2 (mvp_copy_capb_spec Σ kn target md hcopy))).
Qed.



End WithOrc2.

(* run 35: the monotonicity of the capture checks in [mvp_ox] is in
   NestedMvpOxMono.v. *)

(** E2 stage 1b: with the inputs that refuse every lift, the lifted closed
    key argument is a closed key argument, so [mvp_arg_capb] is then
    extensionally the check it was before E2. *)
Lemma mvp_up_arg_okb_none ue D ui a p :
  mvp_up_arg_okb (orc := mvp_orc_none) ue D ui a p -> mvp_closed_arg_okb ue D ui a p.
Proof.
  rw /mvp_up_arg_okb /mvp_closed_arg_okb. destruct ue as [L|]; [|discriminate].
  rw mvp_check_up_none /mvp_ufreeb.
  move=> /andP [/andP [/andP [/andP [-> h] ->] ->] ->].
  change (is_true (mvp_levels_okb L a)) in h. rw h orb_true_r. reflexivity.
Qed.

(** E2 stage 3 (K1): likewise the telescope check is then the one before
    stage 3. *)
Lemma mvp_clamn_mb_none ue D target md caps a : forall Δ T,
  mvp_clamn_mb (orc := mvp_orc_none) ue D target md caps Δ a T = mvp_clamn_mb_s2 ue D target md caps Δ a T.
Proof.
  induction a; intros Δ T; destruct T; cbn [mvp_clamn_mb_s2 mvp_clamn_mb]; try reflexivity.
  - cbn. by rw andb_false_r.
  - by rw IHa3.
Qed.

Lemma mvp_arg_capb_none ue D target md caps ui a p :
  mvp_arg_r9_capb (orc := mvp_orc_none) ue D target md caps ui a p ->
  mvp_arg_g7c3_capb ue D target md caps ui a p.
Proof.
  rw /mvp_arg_r9_capb /mvp_arg_g7c3_capb /mvp_clamn_arg_mb /mvp_clamn_arg_mb_s2 mvp_clamn_mb_none.
  change (mvp_par_arg_okb (orc := mvp_orc_none) ue D md caps ui a p) with false. rw orb_false_r.
  move=> /orP [h|h]; [exact h|].
  rw (mvp_up_arg_okb_none _ _ _ _ _ h). by rw !orb_true_r.
Qed.

(** Gate gap (c-idx): at the trivial inputs the index side of the β-key
    check is the previous one. *)
Lemma mvp_beta_idx_okb_none_e2 Σ target fd k cmd :
  mvp_beta_idx_okb (orc := mvp_orc_none) Σ target fd k cmd = mvp_beta_idx_okb_e2 (orc := mvp_orc_none) Σ target fd k cmd.
Proof. rw /mvp_beta_idx_okb /mvp_beta_idx_okb_e2. destruct fd; [|reflexivity]. by rw orb_false_r. Qed.

(** Step 1c (c1): without external inputs the field check is the previous one.
    Run 14 (X): restated on the frozen [mvp_beta_fieldb_r13]; the current
    check adds the closed-argument oracle [mvp_xokb], which does not depend
    on the external inputs (unused lemma). *)
Lemma mvp_beta_fieldb_none_e2 ue Σ target md alt fd m cd k q dc :
  mvp_beta_fieldb_r13 (orc := mvp_orc_none) ue Σ target md alt fd m cd k q dc = mvp_beta_fieldb_e2 ue Σ target md alt fd m cd k q dc.
Proof. rw /mvp_beta_fieldb_r13 /mvp_beta_fieldb_e2. by destruct fd. Qed.
