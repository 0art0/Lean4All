(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive SupportedDec.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations NestedMvpCompile NestedMvpTarget NestedSupportedTarget ModelNestedGenv ModelNestedEnvCons.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedNewInd ModelTypedOccurrences ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpBodyCheck ModelNestedMvpCorr ModelNestedTau ModelNestedTauCert.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpStripPass.
From MetaRocq.SetModel Require Import NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require NestedMvpCtorTyping.

(** ** G6b: the capture counts of the compiled target block

    [mvp_caps_fn Σ kn tg md j] is the number of captured binders of the body
    [j] of the compiled target [mvp_compile Σ kn tg md]: [0] on the original
    bodies, [#|mvp_key_caps k|] on the copies of the key [k] (which occupy
    the positions [#|bodies| + mvp_base k + b], [b < mvp_width k]). *)
Fixpoint mvp_caps_in (width capsof : mvp_key -> nat) (keys : list mvp_key) (i : nat) : nat :=
  match keys with
  | [] => 0
  | k :: keys => if i <? width k then capsof k else mvp_caps_in width capsof keys (i - width k)
  end.

Section CapsFnX.
Context {hxf : NestedMvpIContainer.mvp_hxf}.
Definition mvp_caps_fn (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (j : nat) : nat :=
  if j <? #|md.(ind_bodies)| then 0
  else mvp_caps_in (mvp_width Σ) (fun k => #|mvp_key_caps Σ kn tg md k|) (mvp_keys Σ kn tg md) (j - #|md.(ind_bodies)|).

(** Run 21: the compiled target and the capture counts read the flag record
    only through [mvp_kx] (the run 19 flag [mvp_hx] is read by the checks
    alone). *)
Lemma mvp_compile_kx {ft : NestedMvpCompile.mvp_ftab} (h1 h2 : NestedMvpIContainer.mvp_hxf) Σ kn tg md :
  @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h2 ->
  @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h2 ->
  mvp_compile (hxf := h1) Σ kn tg md = mvp_compile (hxf := h2) Σ kn tg md.
Proof. destruct h1 as [a k c], h2 as [b k' c']. cbn. intros -> ->. reflexivity. Qed.



Lemma mvp_caps_in_base Σ (capsof : mvp_key -> nat) keys k b :
  In k keys -> b < mvp_width Σ k ->
  mvp_caps_in (mvp_width Σ) capsof keys (mvp_base_in Σ keys k + b) = capsof k.
Proof.
  induction keys as [|k' keys IH]; cbn; [intros []|]. intros hin hb.
  destruct (eqb_spec k k') as [<-|ne].
  - cbn. now rw (proj2 (Nat.ltb_lt _ _) hb).
  - destruct hin as [e|hin]; [congruence|].
    have -> : (mvp_width Σ k' + mvp_base_in Σ keys k + b <? mvp_width Σ k') = false by apply Nat.ltb_ge; lia.
    replace (mvp_width Σ k' + mvp_base_in Σ keys k + b - mvp_width Σ k') with (mvp_base_in Σ keys k + b) by lia.
    exact (IH hin hb).
Qed.

Lemma mvp_caps_fn_original Σ kn tg md i : i < #|md.(ind_bodies)| -> mvp_caps_fn Σ kn tg md i = 0.
Proof. intros h. rw /mvp_caps_fn. now rw (proj2 (Nat.ltb_lt _ _) h). Qed.
End CapsFnX.

Lemma mvp_caps_fn_kx (h1 h2 : NestedMvpIContainer.mvp_hxf) Σ kn tg md :
  @NestedMvpIContainer.mvp_kx h1 = @NestedMvpIContainer.mvp_kx h2 ->
  @NestedMvpIContainer.mvp_cx h1 = @NestedMvpIContainer.mvp_cx h2 ->
  mvp_caps_fn (hxf := h1) Σ kn tg md = mvp_caps_fn (hxf := h2) Σ kn tg md.
Proof. destruct h1 as [a k c], h2 as [b k' c']. cbn. intros -> ->. reflexivity. Qed.

(** ** Task 4: spine facts for the occurrence certificate *)

Lemma ind_occ_ok_spine (p : inductive -> bool) X o t :
  (forall i, p i -> negb (i.(inductive_mind) == X) || (i.(inductive_ind) <? o)) ->
  ind_occ_ok p t -> mvp_spine_below X o t.
Proof.
  intros hp. induction t; cbn; try reflexivity; intros h; rtoProp; auto.
Qed.

Lemma no_ind_occ_spine X o t : no_ind_occ X t -> mvp_spine_below X o t.
Proof.
  induction t; cbn; try reflexivity; intros h; rtoProp; auto.
  destruct (eqb_spec (inductive_mind ind) X) as [e|]; [|reflexivity].
  subst. now rw eqb_refl in H.
Qed.

Lemma spine_below_lower X o q k t : mvp_spine_below X o t ->
  mvp_spine_below X o (subst (repeat (tRel 0) q) k t).
Proof.
  induction t in k |- *; cbn; try reflexivity; auto.
  destruct (k <=? n); [|reflexivity].
  destruct (nth_error _ _) as [t'|] eqn:e; [|reflexivity].
  intros _. rw mvp_spine_below_lift. apply nth_error_In, repeat_spec in e. now subst.
Qed.

(** G6b: abstracting captured fields substitutes variables for variables. *)
Lemma spine_below_subst_rels X o s k t : (forall x, In x s -> exists i, x = tRel i) ->
  mvp_spine_below X o t -> mvp_spine_below X o (subst s k t).
Proof.
  intros hs. induction t in k |- *; cbn; try reflexivity; auto.
  destruct (k <=? n); [|reflexivity].
  destruct (nth_error _ _) as [t'|] eqn:e; [|reflexivity].
  intros _. rw mvp_spine_below_lift. apply nth_error_In in e. destruct (hs _ e) as [i ->]. reflexivity.
Qed.

Lemma spine_below_abstract X o cs q t : mvp_spine_below X o t ->
  mvp_spine_below X o (mvp_abstract cs q t).
Proof.
  intros h. rw /mvp_abstract. apply spine_below_subst_rels.
  - intros x hx. apply in_map_iff in hx as [i [<- _]]. destruct (existsb _ _); eexists; reflexivity.
  - now rw mvp_spine_below_lift.
Qed.

Lemma spine_below_map_names X kn o t :
  mvp_spine_below kn o t -> mvp_spine_below X 0 t ->
  mvp_spine_below X o (nested_map_names (fun k => if k == kn then X else k) t).
Proof.
  induction t; cbn; try reflexivity; auto.
  destruct (eqb_spec (inductive_mind ind) kn) as [e|ne]; cbn.
  - now rw eqb_refl.
  - intros _ h. destruct (inductive_mind ind == X); [|reflexivity]. cbn in h. now destruct (inductive_ind ind).
Qed.

Lemma lookup_global_In_decl (Σ : global_declarations) c d :
  lookup_global Σ c = Some d -> In (c, d) Σ.
Proof.
  induction Σ as [|[c' d'] Σ IH]; cbn; [discriminate|].
  destruct (eqb_spec c c') as [->|]; [intros [= ->]; now left|intros h; right; exact (IH h)].
Qed.

Lemma mvp_field_keys_inv Σ kn target {md} g q T k : In k (mvp_field_keys Σ kn target md g q T) ->
  exists d q' ind, In d T /\ mvp_occurrence Σ kn target md g q' d.(decl_type) = Some (ind, k).
Proof.
  induction T as [|d T IH] in q |- *; cbn; [intros []|].
  destruct (mvp_occurrence Σ kn target md g q (decl_type d)) as [[ind k']|] eqn:e.
  - intros [<-|h]; [now exists d, q, ind; split; [left|]|].
    destruct (IH _ h) as [d' [q' [ind' [hi ho]]]]. exists d', q', ind'. split; [right|]; assumption.
  - intros h. destruct (IH _ h) as [d' [q' [ind' [hi ho]]]]. exists d', q', ind'. split; [right|]; assumption.
Qed.


Module ModelNestedEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedZetaBlock.ModelNestedZetaBlock Z C.
Import Tau. Import TauCopy. Import TauGenv. Import TauCorr. Import TauSource. Import TauNewInd. Import TauCert.

Lemma mvp_container_fields_ok_of P C X w n q T :
  tclosed P (q + n) T ->
  forallb (fun d => no_ind_occ X d.(decl_type) && ind_occ_ok (kn_bounded C w) d.(decl_type)) T ->
  mvp_container_fields_ok C X w n q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn; [reflexivity|].
  move=> /andP [/andP [hw _] hT] /andP [/andP [hn hb] hall].
  rw (wfm_impl _ _ _ _ (fun _ _ => eq_refl) hw) hn (IH (S q) hT hall) /= andb_true_r.
  exact (ind_occ_ok_spine _ _ _ _ (fun i h => h) hb).
Qed.

(** * B4: the nested interpretation of a checked environment is a realized model

    [mvp_env_okb decls] is the decidable restriction under which the nested
    set model is built: every inductive block of [decls] is either plain and
    supported ([plain_blockb], interpreted by [block_step] as in [genv_of]),
    or passes [mvp_nested_okb] against the declarations before it
    (interpreted by [nested_step] through the compiled target, see
    [ModelNestedNewInd.v]).  [mvp_nested_okb] bundles every per-block check
    used by [nested_env_model_cons]:
    - [mvp_nested_block_checksb] (source shape, fields, copies, order, copy
      sorts, copy restriction: [mvp_block_checksb] of [ModelNestedStep.v]
      without the closedness conjunct of [mvp_source_okb], plus the G4
      index checks [mvp_indexed_okb] and [mvp_indices_okb]);
    - [mvp_nested_transfer_okb] (monomorphic source; since G2 the key
      instances are arbitrary, their consistency is derived from typing by
      [mvp_key_consistent] and their closedness is checked by [mvp_copy_okb]:
      [mvp_transfer_okb] of [ModelNestedSourceTransfer.v] without the
      occurrence certificate);
    - [closedu_mindb] of the source and of the compiled target and
      [no_projsb] ([ModelNestedNewInd.v]).
    [mvp_params_noocb] (parameter types mention neither the block nor its
    target) and [mvp_bounded_okb] (decision (a): block references in
    constructor arguments are in range) are no longer checked: they follow
    from the typing of the block ([mvp_params_noocb_typed] and
    [mvp_bounded_okb_typed], [ModelTypedOccurrences.v]).  Neither is the
    scope closedness [mvp_closedb], derived as on the plain path
    ([mvp_closedb_typed] below, from [ind_closed_typed]), nor the closedness
    conjunct [mvp_source_closedb] of [mvp_source_okb]
    ([mvp_fields_closed_typed]), nor the occurrence certificate
    [mvp_occurrences_okb] ([mvp_occurrences_okb_typed] below, from the
    typing of the containers and the target freeness checked by
    [mvp_fields_okb]).
    Every check is computed on the syntax of the environment. Chained
    nesting such as Rose (a container that is itself nested) is rejected by
    [mvp_copy_okb] (see the tests at the end). *)

Section WithOrc1.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (hftnil : NestedMvpCompile.mvp_ftl = []).

(** [mvp_block_checksb] without the closedness conjunct of [mvp_source_okb]
    ([mvp_source_closedb], derived from typing by [mvp_fields_closed_typed]). *)
Definition mvp_nested_block_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_okb false rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_okb rest kn tg md &&
  mvp_deps_okb rest kn tg md && mvp_indexed_okb rest kn tg md && mvp_indices_okb kn tg md.

Lemma mvp_block_checksb_of rest kn md :
  mvp_nested_block_checksb rest kn md -> mvp_source_closedb md -> mvp_block_checksb rest kn md.
Proof.
  rw /mvp_nested_block_checksb /mvp_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7] h8] h9] h10] _] hc.
  rw (mvp_source_okb_of_shape md h1 hc). now rw h2 h3 h4 h5 h6 h7 h8 h9 h10.
Qed.

(** [mvp_transfer_okb] without the occurrence certificate
    [mvp_occurrences_okb] (derived from typing by [mvp_occurrences_okb_typed]). *)
Definition mvp_nested_transfer_okb (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) : bool :=
  mvp_monomorphicb md && mvp_counts_okb rest kn tg md.

Lemma mvp_transfer_okb_of rest kn tg md :
  mvp_occurrences_okb rest kn tg md -> mvp_nested_transfer_okb rest kn tg md -> mvp_transfer_okb rest kn tg md.
Proof. rw /mvp_nested_transfer_okb /mvp_transfer_okb. move=> -> /andP [-> ->]. reflexivity. Qed.

Definition mvp_nested_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_block_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md.

(** G6b, capture mode.  [mvp_nested_cap_okb] is [mvp_nested_okb] with the
    closed-arguments copy restriction [mvp_copy_okb] replaced by its capture
    form [mvp_copy_capb] (key arguments may mention earlier fields of the
    constructor, which the copies then capture as leading parameters), plus
    [tau_block_okb] on the compiled target (no function-typed recursive
    field in the target, and the checked field shape of the value
    translation, [ModelNestedTauCorr.v]).  Such a block is interpreted by
    [nested_tau_step]: its sets are the images of the compiled target sets
    under the value translation ([ModelNestedTauGenv.v]). *)
Definition mvp_nested_cap_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

(** A block accepted by the capture gate carries no variance ([mvp_block_okb]). *)
Lemma mvp_nested_cap_okb_novar rest kn md : mvp_nested_cap_okb rest kn md -> md.(ind_variance) = None.
Proof.
  rw /mvp_nested_cap_okb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [hchk _] _] _] _] _].
  move: hchk => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [_ hblk] _] _] _] _] _] _] _] _] _].
  exact (proj1 (proj2 (proj1 (mvp_block_okb_spec md) hblk))).
Qed.

(** Item 6 (index contexts over the container parameters, scoped).  The
    capture gate as it was before item 6: the index contexts of every
    container closed and checked alone ([mvp_copy_g7e2_capb]), and the
    index arguments of the original occurrences checked against the
    container's index telescope ([mvp_order_okb true]).  It is kept as a
    reference (its result-index check is the literal [mvp_indexed_i6_capb]
    of that time): it implies the present gate ([mvp_nested_cap_okb_of_g7e2]),
    so no block accepted before item 6 is rejected, and the compiler
    [mvp_compile] was not changed, so its target is the same. *)
Definition mvp_nested_cap_g7e2_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_okb true rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_g7e2_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_i6_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_g7e2_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_g7e2_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_g7e2 rest kn md : mvp_nested_cap_g7e2_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_g7e2_okb /mvp_nested_cap_okb /mvp_nested_cap_g7e2_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_g7e2 _ _ _ _ h8 h6) (mvp_copy_g7e2_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_i6 _ _ _ _ h10).
Qed.

(** E1, smallest instance (conversion certificates at result indices).  The
    capture gate as it was after item 6 and before E1: the result indices of
    the block's constructors compared syntactically
    ([mvp_indexed_i6_capb]).  It implies the present gate
    ([mvp_nested_cap_okb_of_i6]), and [mvp_compile] was not changed. *)
Definition mvp_nested_cap_i6_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_i6_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_i6_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_i6_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_i6 rest kn md : mvp_nested_cap_i6_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_i6_okb /mvp_nested_cap_okb /mvp_nested_cap_i6_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_i6 _ _ _ _ h10).
Qed.

(** E1 step 1 (conversion inside the inference).  The capture gate as it
    was after the smallest instance of E1: the oracle used at the top
    comparison of a result index only ([mvp_indexed_e1a_capb]).  It implies
    the present gate ([mvp_nested_cap_okb_of_e1a]), and [mvp_compile] was
    not changed. *)
Definition mvp_nested_cap_e1a_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_e1a_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_e1a_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_e1a_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_e1a rest kn md : mvp_nested_cap_e1a_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1a_okb /mvp_nested_cap_okb /mvp_nested_cap_e1a_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_e1a _ _ _ _ h10).
Qed.

(** E1 step 2 (congruence steps).  The capture gate as it was with the
    head-δ oracle ([mvp_indexed_e1b_capb]); it implies the present gate
    ([mvp_nested_cap_okb_of_e1b]), and [mvp_compile] was not changed. *)
Definition mvp_nested_cap_e1b_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_e1b_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_e1b_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_e1b_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_e1b rest kn md : mvp_nested_cap_e1b_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1b_okb /mvp_nested_cap_okb /mvp_nested_cap_e1b_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8) (mvp_indexed_capb_of_e1b _ _ _ _ h10).
Qed.

Lemma mvp_nested_cap_e1b_okb_of_e1a rest kn md : mvp_nested_cap_e1a_okb rest kn md -> mvp_nested_cap_e1b_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1a_okb /mvp_nested_cap_e1b_okb /mvp_nested_cap_e1a_checksb /mvp_nested_cap_e1b_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] ->] ->] ->] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_indexed_e1b_capb_of_e1a _ _ _ _ h10).
Qed.

(** E1 step 3 (copy-side and occurrence telescopes).  The capture gate as
    it was after E1 step 2: the lead restriction of the copies, the index
    contexts of the containers and the index arguments of the original
    occurrences compared syntactically ([mvp_order_e1c_capb],
    [mvp_copy_e1c_capb]).  It implies the present gate
    ([mvp_nested_cap_okb_of_e1c]), and [mvp_compile] was not changed.  The
    earlier reference gates above ([i6], [e1a], [e1b]) are stated with these
    literal order and copy checks. *)
Definition mvp_nested_cap_e1c_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_e1c_capb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_e1c_capb rest kn tg md &&
  mvp_deps_capb rest kn tg md && mvp_indexed_capb rest kn tg md && mvp_indices_okb kn tg md.

Definition mvp_nested_cap_e1c_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_cap_e1c_checksb rest kn md && mvp_nested_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md && tau_block_okb tg mt.

Lemma mvp_nested_cap_okb_of_e1c rest kn md : mvp_nested_cap_e1c_okb rest kn md -> mvp_nested_cap_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1c_okb /mvp_nested_cap_okb /mvp_nested_cap_e1c_checksb /mvp_nested_cap_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] ->] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_capb_of_e1c _ _ _ _ h6) (mvp_copy_e1c_capb_capb _ _ _ _ h8).
Qed.

Lemma mvp_nested_cap_e1c_okb_of_e1b rest kn md : mvp_nested_cap_e1b_okb rest kn md -> mvp_nested_cap_e1c_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_e1b_okb /mvp_nested_cap_e1c_okb /mvp_nested_cap_e1b_checksb /mvp_nested_cap_e1c_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] ->] ->] ->] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_indexed_capb_of_e1b _ _ _ _ h10).
Qed.

Lemma mvp_nested_cap_e1a_okb_of_i6 rest kn md : mvp_nested_cap_i6_okb rest kn md -> mvp_nested_cap_e1a_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_i6_okb /mvp_nested_cap_e1a_okb /mvp_nested_cap_i6_checksb /mvp_nested_cap_e1a_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] ->] ->] ->] ->] h10] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_indexed_e1a_capb_of_i6 _ _ _ _ h10).
Qed.

Lemma mvp_nested_cap_i6_okb_of_g7e2 rest kn md : mvp_nested_cap_g7e2_okb rest kn md -> mvp_nested_cap_i6_okb rest kn md.
Proof.
  rewrite /mvp_nested_cap_g7e2_okb /mvp_nested_cap_i6_okb /mvp_nested_cap_g7e2_checksb /mvp_nested_cap_i6_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] ->] h6] ->] h8] ->] ->] ->] ->] ->] ->] ->] ->].
  by rewrite (mvp_order_e1c_capb_of_g7e2 _ _ _ _ h8 h6) (mvp_copy_g7e2_capb_e1c _ _ _ _ h8).
Qed.

Lemma mvp_nested_okb_copy rest kn md :
  mvp_nested_okb rest kn md -> mvp_copy_okb rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _] _] _]. exact h.
Qed.

(** Capture mode only extends the closed mode: a block passing the capture
    checks whose copy restriction holds in its closed form already passes
    [mvp_nested_okb]. *)
Lemma mvp_nested_okb_deps rest kn md :
  mvp_nested_okb rest kn md -> mvp_deps_okb rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _] _]. exact h.
Qed.

(** G7b-2: the capture gate uses the weak dependency check
    [mvp_deps_capb]; the closed gate keeps the strict one, from which the
    absence of captures is derived ([mvp_deps_okb_simple]).  So the closed
    form of the copy restriction alone no longer brings a capture-mode
    block back to the closed gate: the strict dependency check is needed
    too. *)
Lemma mvp_nested_okb_indexed rest kn md :
  mvp_nested_okb rest kn md -> mvp_indexed_okb rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _]. exact h.
Qed.

Lemma mvp_nested_okb_order rest kn md :
  mvp_nested_okb rest kn md -> mvp_order_okb false rest kn (mvp_target_name rest kn) md.
Proof.
  rw /mvp_nested_okb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [_ h] _] _] _] _] _] _] _] _] _]. exact h.
Qed.

(** G7d: the capture gate reads the result indices with the
    application-aware check [mvp_indexed_capb]; the closed gate keeps
    [mvp_indexed_okb].  So coming back to the closed gate also needs the
    closed form of that check.  G7d-2: likewise for the order checks
    ([mvp_order_okb true] in the capture gate, [mvp_order_okb false] in the
    closed gate; since item 6 the capture gate has [mvp_order_capb]). *)
Lemma mvp_nested_okb_of_cap rest kn md :
  mvp_nested_cap_okb rest kn md -> mvp_copy_okb rest kn (mvp_target_name rest kn) md ->
  mvp_deps_okb rest kn (mvp_target_name rest kn) md ->
  mvp_indexed_okb rest kn (mvp_target_name rest kn) md ->
  mvp_order_okb false rest kn (mvp_target_name rest kn) md -> mvp_nested_okb rest kn md.
Proof.
  rw /mvp_nested_cap_okb /mvp_nested_okb /mvp_nested_cap_checksb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] _] h7] _] _] _] h11] h12] h13] h14] h15] _] hc hd hi h6.
  now rw h1 h2 h3 h4 h5 h6 h7 hc hd hi h11 h12 h13 h14 h15.
Qed.

End WithOrc1.

Section AtNone1.
(* The gate of the checked environments as it was before E2: every check at
   the external inputs that refuse every lift and carry no trace
   ([mvp_orc_none]). *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

Fixpoint mvp_env_okb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb rest
  | (kn, InductiveDecl md) :: rest =>
    (plain_blockb kn md || mvp_nested_okb rest kn md || mvp_nested_cap_okb rest kn md) && mvp_env_okb rest
  end.

(** The nested interpretation of a checked environment: plain blocks by
    [block_step], closed-mode nested blocks ([mvp_copy_okb] and the strict
    dependency check [mvp_deps_okb]) by [nested_step], capture-mode nested
    blocks by [nested_tau_step].  (Before G7b-2 the discriminator was
    [mvp_copy_okb] alone; both gates then contained [mvp_deps_okb], so the
    branch taken on a block accepted then is unchanged.  G7d adds
    [mvp_indexed_okb] to the discriminator: both gates contained it before
    G7d, so the branch taken on a block accepted then is again unchanged;
    a block whose result indices pass only the application-aware check
    [mvp_indexed_capb] is a capture-mode block.  G7d-2 adds
    [mvp_order_okb false] in the same way: both gates contained the order
    check in that (then only) form.) *)
Fixpoint genv_checked (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, d) :: rest =>
    let g := genv_checked rest in
    match d with
    | ConstantDecl cb => mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
    | InductiveDecl mdecl =>
      if plain_blockb kn mdecl then block_step g kn mdecl
      else
        let tg := mvp_target_name rest kn in
        let mt := mvp_compile rest kn tg mdecl in
        if mvp_copy_okb rest kn tg mdecl && mvp_deps_okb rest kn tg mdecl && mvp_indexed_okb rest kn tg mdecl &&
           mvp_order_okb false rest kn tg mdecl
        then nested_step g kn tg mt #|mdecl.(ind_bodies)|
        else nested_tau_step g kn tg mt (mvp_caps_fn rest kn tg mdecl) #|mdecl.(ind_bodies)|
    end
  end.

(** The propositional reading of [mvp_env_okb]. *)
Fixpoint mvp_env_ok (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => mvp_env_ok rest
  | (kn, InductiveDecl md) :: rest =>
    ((supported_decl kn md /\ plain_decl kn md) \/ mvp_nested_okb rest kn md \/ mvp_nested_cap_okb rest kn md) /\
    mvp_env_ok rest
  end.

Lemma plain_blockb_spec kn md : plain_blockb kn md <-> supported_decl kn md /\ plain_decl kn md.
Proof.
  rewrite /plain_blockb -supported_declb_spec -plain_declb_spec.
  split; [move/andP; tauto|intros [-> ->]; reflexivity].
Qed.

Lemma mvp_env_okbP decls : reflect (mvp_env_ok decls) (mvp_env_okb decls).
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [now constructor|exact IH|].
  destruct IH as [h|h].
  - rewrite andb_true_r. destruct (plain_blockb kn md) eqn:hp; cbn.
    + constructor. split; [left; exact (proj1 (plain_blockb_spec kn md) hp)|exact h].
    + destruct (mvp_nested_okb rest kn md) eqn:hn; cbn; [constructor; split; [right; left; reflexivity|exact h]|].
      destruct (mvp_nested_cap_okb rest kn md) eqn:hn2; constructor; [split; [right; right; reflexivity|exact h]|].
      intros [[hpl|[hn'|hn']] _]; [|discriminate|discriminate].
      rewrite (proj2 (plain_blockb_spec kn md) hpl) in hp. discriminate.
  - rewrite andb_false_r. constructor. intros [_ h']. exact (h h').
Qed.

End AtNone1.

Section WithOrc2.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (hftnil : NestedMvpCompile.mvp_ftl = []).

Lemma mvp_nested_okb_spec rest kn md : mvp_nested_okb rest kn md ->
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_block_checksb rest kn md /\ mvp_nested_transfer_okb rest kn tg md /\
  closedu_mindb md /\ closedu_mindb mt /\ no_projsb md.
Proof. unfold mvp_nested_okb; cbv zeta. move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  repeat split; assumption.
Qed.

Lemma assumptions_context_length (Γ : context) : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof.
  induction Γ as [|d Γ IH]; cbn; [reflexivity|]. rewrite /is_assumption.
  destruct (decl_body d); cbn; [discriminate|]. intros h. now rewrite IH.
Qed.

(** The scope closedness of a typed nested source: [mvp_closedb] follows from
    the typing of the block, as [bo_closed] on the plain path. *)
Lemma mvp_closedb_typed {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md.
Proof.
  intros wfr hfresh IH hud hon. rw /mvp_closedb. apply forallb_forall. intros b hin.
  destruct (In_nth_error _ _ hin) as [i hi]. apply/andP; split; cycle 1.
  { destruct (realized_sound_in _ _ (ind_universes md) _ IH wfr eq_refl) as [sndr _].
    eapply tclosed_impl; [|exact (ind_indices_closed _ _ sndr _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hon) hi))].
    intros c h. exact (declared_name_cons _ _ _ _ _ _ h). }
  apply ind_closedb_complete.
  eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
  intros c h. exact h.
Qed.

(** Run 9 (O2): the certificate of ONE occurrence with the previous
    (source) key arguments, and the container half of the certificate for
    every key (inner keys included), which is all the tau route uses. *)
Lemma mvp_occ_key_certb {cf : checker_flags} univs retro rest kn md (g : genv) ind' ui args cs q :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  mvp_iocc rest kn (tInd ind' ui args) = true ->
  ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) (tInd ind' ui args) ->
  no_ind_occ (mvp_target_name rest kn) (tInd ind' ui args) ->
  mvp_key_certb rest (mvp_target_name rest kn) md
    (inductive_mind ind', ui, map (fun a => nested_map_names (mvp_rename kn (mvp_target_name rest kn)) (mvp_abstract cs q a))
       (firstn (mvp_ind_npars rest ind' args) args)).
Proof.
  intros wfr IH hn hbd htg. set (tg := mvp_target_name rest kn) in *.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hl & hbody & hic & hnp' & hlen' & _).
  have hics := proj1 (mvp_icontainer_spec _) hic.
  rewrite hnp'.
  rw /mvp_key_certb /mvp_container /= hl. apply/andP; split.
  - cbn in hbd, htg. move/andP: hbd => [_ hbd]. move/andP: htg => [_ htg].
    rw forallb_map. apply forallb_forall. intros a ha.
    have {}ha : In a args by rewrite -(firstn_skipn (ind_npars cdecl) args); apply in_or_app; left.
    move: hbd => /forallb_forall /(_ a ha) hba. move: htg => /forallb_forall /(_ a ha) hta.
    rw /mvp_rename. apply spine_below_map_names.
    + apply spine_below_abstract. exact (ind_occ_ok_spine _ _ _ _ (fun i h => h) hba).
    + apply spine_below_abstract. exact (no_ind_occ_spine _ _ _ hta).
  - have hcf := container_fields_typed univs retro rest tg _ cdecl wfr (mvp_target_name_fresh rest kn) hl.
    rw /mvp_container_ok. apply forallb_forall. intros bc hbc. apply forallb_forall. intros ct hct.
    destruct (In_nth_error _ _ hbc) as [i hi].
    have hcl := rm_closed _ _ IH (mkInd (inductive_mind ind') i) cdecl bc (conj (lookup_global_In_decl _ _ _ hl) hi).
    destruct hcl as [_ _ hctors]. move: (proj1 (Forall_forall _ _) hctors ct hct) => [hta _].
    move: hcf => /forallb_forall /(_ bc hbc) /forallb_forall /(_ ct hct) hcf.
    cbn. apply (mvp_container_fields_ok_of (declared_name (mk_global_env univs rest retro))).
    + rw Nat.add_0_l -(ics_count _ hics). exact hta.
    + rw forallb_rev. exact hcf.
Qed.

Lemma mvp_keys_container_ok {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  mvp_source_okb md ->
  forall k cmd, In k (mvp_keys rest kn (mvp_target_name rest kn) md) -> mvp_container rest k = Some cmd ->
  mvp_container_ok (mvp_target_name rest kn) k cmd.
Proof.
  intros wfr IH hsrc k cmd hk hcm. set (tg := mvp_target_name rest kn) in *.
  destruct (mvp_keys_ok rest kn tg md hsrc k hk) as [[cmd' [e [hic _]]] _]. rw hcm in e. injection e as <-.
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have hl : lookup_global rest k.1.1 = Some (InductiveDecl cmd).
  { move: hcm. rw /mvp_container. destruct (lookup_global rest k.1.1) as [[|cd]|]; try discriminate. now intros [= ->]. }
  have hcf := container_fields_typed univs retro rest tg _ cmd wfr (mvp_target_name_fresh rest kn) hl.
  rw /mvp_container_ok. apply forallb_forall. intros bc hbc. apply forallb_forall. intros ct hct.
  destruct (In_nth_error _ _ hbc) as [i hi].
  have hcl := rm_closed _ _ IH (mkInd k.1.1 i) cmd bc (conj (lookup_global_In_decl _ _ _ hl) hi).
  destruct hcl as [_ _ hctors]. move: (proj1 (Forall_forall _ _) hctors ct hct) => [hta _].
  move: hcf => /forallb_forall /(_ bc hbc) /forallb_forall /(_ ct hct) hcf.
  cbn. apply (mvp_container_fields_ok_of (declared_name (mk_global_env univs rest retro))).
  + rw Nat.add_0_l -(ics_count _ hics). exact hta.
  + rw forallb_rev. exact hcf.
Qed.

Lemma mvp_icontainer_ok_of_count target k cmd :
  mvp_container_ok target k cmd -> mvp_container_countb k.1.1 cmd -> mvp_icontainer_ok target k cmd.
Proof.
  rewrite /mvp_container_ok /mvp_container_countb /mvp_icontainer_ok.
  move=> /forallb_forall hok /forallb_forall hcnt. apply forallb_forall. intros bc hbc.
  move: (hok bc hbc) (hcnt bc hbc) => /forallb_forall hok' /forallb_forall hcnt'.
  apply forallb_forall. intros c hc. move: (hok' c hc) (hcnt' c hc) => hf /andP [hfc ->].
  by rewrite (mvp_icontainer_fields_ok_of _ _ _ _ _ _ _ _ hf hfc).
Qed.

(** Task 4: the occurrence certificate [mvp_occurrences_okb] follows from
    the typing of the block and of the containers ([container_fields_typed]),
    the scope closedness of the containers ([rm_closed]) and the target
    freeness of the source fields (checked by [mvp_fields_okb]).  Run 9:
    the certificate bounds the heads of the key arguments below the
    originals, which fails for a reference to an earlier copy; the closed
    gate refuses such a key ([mvp_args_okb_arg_c]), hence the hypothesis
    [mvp_copy_okb]. *)
Lemma mvp_occurrences_okb_bounded {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  mvp_bounded_okb kn md ->
  mvp_fields_okb rest kn (mvp_target_name rest kn) md ->
  mvp_copy_okb rest kn (mvp_target_name rest kn) md ->
  mvp_occurrences_okb rest kn (mvp_target_name rest kn) md.
Proof.
  intros wfr IH hbd hfo copy. set (tg := mvp_target_name rest kn) in *.
  rw /mvp_occurrences_okb. apply forallb_forall. intros k hk. have hk0 := hk.
  (* run 9 stage 4: the key of an occurrence reachable from a field *)
  destruct (mvp_keys_inv_reach rest kn tg md k hk) as (b & c & Ξ1 & d & Ξ2 & q & t & ind & args & hb & hc & e & hr & ho & et & _ & _).
  have hdin : In d (cstr_args c) by apply in_rev; rewrite e; apply in_or_app; right; left.
  move: hbd => /forallb_forall /(_ b hb) /forallb_forall /(_ c hc) /forallb_forall /(_ d hdin) hbd.
  move: hfo => /forallb_forall /(_ b hb) /forallb_forall /(_ c hc) /forallb_forall /(_ d hdin) /andP [htg _].
  have [hbt htt] : ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) t /\ no_ind_occ tg t.
  { refine (mvp_reach_pres rest kn (fun t => ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) t /\ no_ind_occ tg t) _ _ _ _ _ _ _ hr (conj hbd htg)).
    - intros ind0 u0 args0 a0 [h1 h2] ha0. cbn in h1, h2. move/andP: h1 => [_ h1]. move/andP: h2 => [_ h2].
      split; [exact (proj1 (forallb_forall _ _) h1 a0 ha0)|exact (proj1 (forallb_forall _ _) h2 a0 ha0)].
    - intros na sA sS A B b0 [h1 h2]. cbn in h1, h2. move/andP: h1 => [_ h1]. move/andP: h2 => [_ h2]. by split. }
  clear hr hbd htg. subst t. destruct k as [[km ui] kargs]. cbn in hbt, htt.
  set (g0 := mvp_first_occ rest kn (List.rev (cstr_args c))) in *.
  have [hn hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
  move: ho. rewrite /mvp_occurrence hn (proj2 (Nat.leb_le _ _) hle) /=.
  intros e0. injection e0 as ekm ekargs. subst km kargs.
  set (cs := mvp_occ_captures rest q (tInd ind ui args)) in *.
  have ekc : map (fun a => mvp_arg_c rest kn tg md g0 q cs a) (firstn (mvp_ind_npars rest ind args) args)
    = map (fun a => nested_map_names (mvp_rename kn tg) (mvp_abstract cs q a)) (firstn (mvp_ind_npars rest ind args) args).
  { destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & _).
    have hcmd0 : mvp_container rest (inductive_mind ind, ui,
        map (fun a => mvp_arg_c rest kn tg md g0 q cs a) (firstn (mvp_ind_npars rest ind args) args)) = Some cdecl
      by rw /mvp_container /= hlk.
    destruct (proj1 (proj1 (mvp_copy_okb_spec rest kn tg md) copy) _ _ hk0 hcmd0) as (_ & hargs0 & _).
    refine (mvp_args_okb_arg_c None rest tg md kn _ q _ _ (inductive_mind ind) ui cdecl _ _).
    - move: (mvp_target_name_fresh rest kn) => /fresh_global_iff_lookup_global_None. exact.
    - apply/mvp_args_okb_spec. exact hargs0. }
  rewrite ekc.
  have hbt' : ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) (tInd ind ui args) by exact hbt.
  have htt' : no_ind_occ tg (tInd ind ui args) by exact htt.
  exact (mvp_occ_key_certb univs retro rest kn md g _ _ _ _ _ wfr IH hn hbt' htt').
Qed.

Theorem mvp_occurrences_okb_typed {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_fields_okb rest kn (mvp_target_name rest kn) md ->
  mvp_copy_okb rest kn (mvp_target_name rest kn) md ->
  mvp_occurrences_okb rest kn (mvp_target_name rest kn) md.
Proof.
  intros wfr hfresh IH hud hon hfo copy.
  exact (mvp_occurrences_okb_bounded univs retro rest kn md g wfr IH
    (mvp_bounded_okb_typed univs retro rest kn md wfr hfresh hud hon) hfo copy).
Qed.

(** One nested step, from the checks and the typing of the source block. *)
Theorem nested_cons_checked {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  NestedMvpIContainer.mvp_cx = false ->
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_nested_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros hcx wfr hfresh IH hud hon hck.
  destruct (mvp_nested_okb_spec rest kn md hck) as [hb0 [htr0 [cls [clt nop]]]].
  have hind : mvp_indices_okb kn (mvp_target_name rest kn) md by move: (hb0) => /andP [_ ->].
  have hb := mvp_block_checksb_of rest kn md hb0 (mvp_fields_closed_typed univs retro rest kn md wfr hfresh hud hon).
  have clo := mvp_closedb_typed univs retro rest kn md g wfr hfresh IH hud hon.
  have hpn : mvp_params_noocb kn (mvp_target_name rest kn) md
    := mvp_params_noocb_typed univs retro rest kn md wfr hfresh hon.
  have hbd : mvp_bounded_okb kn md := mvp_bounded_okb_typed univs retro rest kn md wfr hfresh hud hon.
  pose proof hb as hb'.
  unfold mvp_block_checksb in hb'.
  move: hb' => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hsrc hblk] hpa] hfo] _] _] _] hcopy] hdeps] _].
  have htr := mvp_transfer_okb_of rest kn _ md
    (mvp_occurrences_okb_typed univs retro rest kn md g wfr hfresh IH hud hon hfo hcopy) htr0.
  have hkc : forall k cmd, In k (mvp_keys rest kn (mvp_target_name rest kn) md) -> mvp_container rest k = Some cmd ->
      consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2.
  { intros k cmd hk hcm.
    exact (NestedMvpCtorTyping.mvp_key_consistent (mk_global_env univs rest retro) kn (mvp_target_name rest kn) md
      wfr hon hsrc k cmd hk hcm). }
  destruct (nested_target_step univs retro rest kn md g hcx wfr IH hud hfresh hon hb) as [wft modeled].
  have hnp : md.(ind_npars) = #|md.(ind_params)|.
  { rewrite -(onNpars hon). exact (assumptions_context_length _ hpa). }
  exact (nested_env_model_cons univs retro rest kn md g hftnil wft modeled (rm_ok _ _ IH) hfresh
    (fun sel => nested_compiled_target_iblock_shape _ _ _ _ _ sel
                  (mvp_compile_itargetb rest kn (mvp_target_name rest kn) md hsrc hdeps hfo (mvp_copy_okb_capb _ _ _ _ hcx hcopy hdeps)))
    htr hcx hcopy hkc hsrc hdeps hfo hbd hind hpn hpa hnp cls clt nop hud
    (proj1 (proj2 (proj1 (mvp_block_okb_spec md) hblk))) clo IH).
Qed.

(** ** G6b: one capture-mode nested step *)

(** The target step from the capture form of the copy restriction, with the
    indexed block shape of the compiled target. *)
Lemma nested_target_step_cap_gen {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc -> realized_env_model Σ0 g -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn tg md ->
  mvp_fields_okb rest kn tg md -> mvp_copies_validb rest kn tg md ->
  mvp_order_capb rest kn tg md -> mvp_copy_sorts_okb rest kn tg md -> mvp_copy_capb rest kn tg md ->
  mvp_deps_capb rest kn tg md ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g tg mt) ×
  (forall sel, ModelNestedBlockRealization.iblock_shape mt sel).
Proof.
  intros Σ0 tg mt wfr acc IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq rest kn (eq_sym e))).
  destruct (mvp_compiled_target_environment_gen (gcc := structural_guard_checker_correct)
              univs retro rest kn tg md wfr acc hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps)
    as [wft [onT [[hsup hpl] hsh]]].
  split; [exact wft|]. split; [|exact hsh].
  exact (G.realized_cons_block univs retro tg mt rest g wfr ftg IH hud onT hsup hpl).
Qed.

Lemma nested_target_step_cap {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  let Σ0 := mk_global_env univs rest retro in
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  wf Σ0 -> realized_env_model Σ0 g -> on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn tg md ->
  mvp_fields_okb rest kn tg md -> mvp_copies_validb rest kn tg md ->
  mvp_order_capb rest kn tg md -> mvp_copy_sorts_okb rest kn tg md -> mvp_copy_capb rest kn tg md ->
  mvp_deps_capb rest kn tg md ->
  wf (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) (block_step g tg mt) ×
  (forall sel, ModelNestedBlockRealization.iblock_shape mt sel).
Proof.
  intros Σ0 tg mt wfr IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps.
  exact (nested_target_step_cap_gen
    (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct))
    univs retro rest kn md g wfr (fun _ _ _ _ _ h => h) IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps).
Qed.

Lemma tau_cfields_free_of (P : kername -> bool) tg n q (T : context) :
  (forall c, P c -> negb (c == tg)) -> tclosed P (q + n) T -> tau_cfields_freeb tg n q T.
Proof.
  intros hP. induction T as [|d T IH] in q |- *; cbn; [reflexivity|].
  move=> /andP [/andP [hw _] hT].
  apply/andP; split; [exact (wfm_impl _ _ _ _ hP hw)|exact (IH (S q) hT)].
Qed.

(** The containers of a realized environment do not mention the fresh
    target name ([rm_closed]). *)
Lemma tau_container_free_typed {cf : checker_flags} univs retro rest tg (g : genv) (k : mvp_key) cmd :
  realized_env_model (mk_global_env univs rest retro) g -> fresh_global tg rest ->
  mvp_container rest k = Some cmd -> #|cmd.(ind_params)| = cmd.(ind_npars) ->
  tau_container_freeb tg cmd.
Proof.
  intros IH ftg hc hnp. rw /tau_container_freeb.
  have hl : lookup_global rest k.1.1 = Some (InductiveDecl cmd).
  { move: hc. rw /mvp_container. destruct (lookup_global rest k.1.1) as [[?|c]|]; try discriminate. now intros [= ->]. }
  have hP : forall c, declared_name (mk_global_env univs rest retro) c -> negb (c == tg).
  { intros c hc'. destruct (eqb_spec c tg) as [e|]; [|reflexivity]. exfalso.
    exact (declared_name_fresh univs retro tg rest c ftg hc' e). }
  apply forallb_forall. intros bc hbc. destruct (In_nth_error _ _ hbc) as [i hi].
  have hcl := rm_closed _ _ IH (mkInd k.1.1 i) cmd bc (conj (lookup_global_In_decl _ _ _ hl) hi).
  destruct hcl as [_ _ hctors].
  apply forallb_forall. intros ct hct.
  move: (proj1 (Forall_forall _ _) hctors ct hct) => [hta [hidx _]].
  rw -hnp. apply/andP; split.
  - exact (tau_cfields_free_of _ tg _ 0 _ hP hta).
  - apply forallb_forall. intros t ht.
    exact (wfm_impl _ _ _ _ hP (proj1 (forallb_forall _ _) hidx t ht)).
Qed.

(** One capture-mode nested step, from the checks and the typing of the
    source block. *)
Theorem nested_tau_cons_checked_gen {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  NestedMvpIContainer.mvp_cx = false -> 
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro) -> accepts_production_positivity pc -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md ->
  mvp_tbl_fok rest (mvp_target_name rest kn) md kn -> mvp_nested_cap_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md)
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros hcx wfr acc hfresh IH hud hon clo htbl hck.
  have wfg : wf (positivity_criterion := pc) (mk_global_env univs rest retro) := wf_production_transfer acc _ wfr.
  set (tg := mvp_target_name rest kn) in *.
  move: hck. rw /mvp_nested_cap_okb /mvp_nested_cap_checksb /mvp_nested_transfer_okb -/tg.
  move=> /andP [/andP [/andP [/andP [/andP [hchk /andP [hmono hcnt]] cls] clt] nop] blk].
  move: hchk => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hshape hblk] hpa] hfo] hcv] hord] hsorts] hcopy] hdeps] hidx] hind].
  have hsrc : mvp_source_okb md
    := mvp_source_okb_of_shape md hshape (mvp_fields_closed_typed univs retro rest kn md wfg hfresh hud hon).
  have hpn : mvp_params_noocb kn tg md := mvp_params_noocb_typed univs retro rest kn md wfg hfresh hon.
  have hbd : mvp_bounded_okb kn md := mvp_bounded_okb_typed univs retro rest kn md wfg hfresh hud hon.
  have inoc := mvp_indices_nooc_typed univs retro rest kn md wfg hfresh hon.
  have mono : ind_universes md = Monomorphic_ctx by apply/mvp_monomorphicb_spec.
  have hcaps : mvp_caps_okb rest kn tg md by move: (hcv) => /andP [-> _].
  have nopi : tau_nopib tg (mvp_compile rest kn tg md) xpredT by move: (blk) => /andP [-> _].
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have hkc : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2.
  { intros k cmd hk hcm.
    exact (NestedMvpCtorTyping.mvp_key_consistent (mk_global_env univs rest retro) kn tg md wfg hon hsrc k cmd hk hcm). }
  have hkl : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      LevelSet.Subset (NestedMvpInfer.mvp_levels md cmd) (global_levels univs).
  { intros k cmd _ hcm.
    exact (@NestedMvpCtorTyping.mvp_key_levels _ _ _ pst _ (mk_global_env univs rest retro) kn md wfg hud hfresh hon k cmd hcm). }
  destruct (nested_target_step_cap_gen univs retro rest kn md g wfr acc IH hud hfresh hon
              hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps) as [wft [modeled hsh]].
  have hnp : md.(ind_npars) = #|md.(ind_params)|.
  { rewrite -(onNpars hon). exact (assumptions_context_length _ hpa). }
  have certs : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      tau_icopies_certb tg (mvp_compile rest kn tg md) k.1.1 cmd (fun _ => true) k.1.2
        (mvp_copy_indices rest kn tg md k cmd) #|mvp_key_caps rest kn tg md k| k.2
        (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_xokb (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true.
  { intros k cmd hk hcm.
    have hok : mvp_icontainer_ok tg k cmd.
    { apply mvp_icontainer_ok_of_count.
      - exact (mvp_keys_container_ok univs retro rest kn md g wfr IH hsrc k cmd hk hcm).
      - move: (proj1 (forallb_forall _ _) hcnt k hk). now rw hcm. }
    have hcnt' : #|cmd.(ind_params)| = cmd.(ind_npars).
    { destruct (mvp_keys_ok rest kn tg md hsrc k hk) as [[cmd' [e [hic _]]] _]. rw hcm in e. injection e as <-.
      exact (ics_count _ (proj1 (mvp_icontainer_spec _) hic)). }
    have hfree := tau_container_free_typed univs retro rest tg g k cmd IH ftg hcm hcnt'.
    destruct (mvp_copy_capb_spec rest kn tg md hcopy) as [hkeys _].
    destruct (hkeys k cmd hk hcm) as (_ & _ & _ & _ & _ & _ & hbk).
    exact (tau_compile_icopies_certb rest kn tg md k cmd htbl hk hcm hok hfree hbk nopi). }
  have capsc : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
      nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j ->
      mvp_caps_fn rest kn tg md j = #|mvp_key_caps rest kn tg md k|.
  { intros k cmd b j hk hcm. rw /mvp_copy_indices nth_error_map.
    destruct (nth_error (seq 0 #|ind_bodies cmd|) b) as [b'|] eqn:hb; [|discriminate]. cbn. intros [= <-].
    have hlt := nth_error_Some_length hb. rw length_seq in hlt.
    have e' : b' = b by (move: hb; rw nth_error_seq (proj2 (Nat.ltb_lt _ _) hlt); now intros [= <-]).
    subst b'. rw /mvp_caps_fn.
    have -> : (#|ind_bodies md| + mvp_base rest kn tg md k + b <? #|ind_bodies md|) = false by apply Nat.ltb_ge; lia.
    replace (#|ind_bodies md| + mvp_base rest kn tg md k + b - #|ind_bodies md|) with (mvp_base rest kn tg md k + b) by lia.
    apply (mvp_caps_in_base rest (fun k => #|mvp_key_caps rest kn tg md k|) _ k b hk).
    now rw /mvp_width hcm. }
  exact (tau_env_model_cons univs retro rest kn md g (block_step g tg (mvp_compile rest kn tg md)) (mvp_caps_fn rest kn tg md) hcx
    modeled (rm_ok _ _ IH) (block_step_ok g tg _ (rm_ok _ _ IH)) (block_step_target_of g tg _) wfr IH hfresh
    (hsh (fun _ => true)) mono hcopy hkc hkl blk certs capsc (mvp_caps_fn_original rest kn tg md)
    hsrc hdeps hfo hbd hcaps hind hpn hpa hnp cls clt nop hud (proj1 (proj2 (proj1 (mvp_block_okb_spec md) hblk))) inoc clo).
Qed.

Theorem nested_tau_cons_checked {cf : checker_flags} univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  NestedMvpIContainer.mvp_cx = false -> 
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_tbl_fok rest (mvp_target_name rest kn) md kn -> mvp_nested_cap_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md)
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros hcx wfr hfresh IH hud hon htbl hck.
  exact (nested_tau_cons_checked_gen
    (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := structural_guard_checker_correct))
    univs retro rest kn md g hcx wfr (fun _ _ _ _ _ h => h) hfresh IH hud hon
    (mvp_closedb_typed univs retro rest kn md g wfr hfresh IH hud hon) htbl hck).
Qed.

End WithOrc2.

Section AtNone2.
(* The gate of the checked environments as it was before E2: every check at
   the external inputs that refuse every lift and carry no trace
   ([mvp_orc_none]). *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

(** B4: environment induction. *)
Theorem nested_env_model {cf : checker_flags} univs retro decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (plain_blockb kn md) eqn:hp.
    + destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
      exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
    + cbn in hblk.
      destruct (mvp_copy_okb rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                mvp_order_okb false rest kn (mvp_target_name rest kn) md) eqn:hco.
      * apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (ft := mvp_ft_nil) eq_refl univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon).
        destruct (mvp_nested_okb rest kn md) eqn:hn; [reflexivity|].
        rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor]. exact (mvp_nested_okb_of_cap rest kn md hblk hco hde hix hor).
      * destruct (mvp_nested_okb rest kn md) eqn:hn.
        { exfalso. have h' := mvp_nested_okb_copy rest kn md hn. have h'' := mvp_nested_okb_deps rest kn md hn.
          have h3 := mvp_nested_okb_indexed rest kn md hn. have h4 := mvp_nested_okb_order rest kn md hn.
          rw h' h'' h3 h4 in hco. discriminate. }
        exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
Qed.

End AtNone2.
(** * E2 stage 1: the extended gate

    [mvp_env_okb_x] is [mvp_env_okb] with one more alternative per block: the
    capture gate [mvp_nested_cap_okb] at the external inputs [orc] (the lift
    oracle [mvp_upb], [NestedMvpInfer.v]).  The closed gate and the capture
    gate of [mvp_env_okb] are kept at the inputs that refuse every lift
    ([mvp_orc_none]), so the extension is of the [old || new] form:
    [mvp_env_okb_x_of] below, with no monotonicity argument.  The
    interpretation is the same [genv_checked]: its discriminator between
    [nested_step] and [nested_tau_step] is unchanged (closed-mode checks at
    [mvp_orc_none]) and neither [mvp_compile] nor [mvp_caps_fn] reads the
    inputs.  The oracle is trusted only through [mvp_up_sound]: every
    accepted lift pair is a [leq_sort] of the global constraints. *)
Section Extended.
Context {orc : NestedMvpInfer.mvp_orc}.
Local Notation o0 := NestedMvpInfer.mvp_orc_none.

(** Run 19: the run 18 form (four alternatives, every one at the default
    [mvp_hx_off]: the run 18 parameter-open hole arm and the replay of
    declared predecessors are not reached), kept under its own name. *)
Fixpoint mvp_env_okb_x_r18 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_x_r18 rest
  | (kn, InductiveDecl md) :: rest =>
    (plain_blockb kn md || mvp_nested_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := orc) rest kn md) && mvp_env_okb_x_r18 rest
  end.

(** Run 19: the extended gate has a fifth alternative, the capture gate at
    [orc] with the run 18 arms switched on ([mvp_hx_on]); the four earlier
    alternatives are those of [mvp_env_okb_x_r18], untouched. *)
Fixpoint mvp_env_okb_x (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_x rest
  | (kn, InductiveDecl md) :: rest =>
    (plain_blockb kn md || mvp_nested_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := NestedMvpInfer.mvp_orc_none) rest kn md ||
     mvp_nested_cap_okb (orc := orc) rest kn md ||
     mvp_nested_cap_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md) && mvp_env_okb_x rest
  end.

Lemma mvp_env_okb_x_of_r18 decls : mvp_env_okb_x_r18 decls -> mvp_env_okb_x decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [-> h]. now rw (IH h).
Qed.

(** Everything accepted by [mvp_env_okb] is accepted by the run 18
    extended gate, whatever the inputs. *)
Lemma mvp_env_okb_x_r18_of decls : mvp_env_okb decls -> mvp_env_okb_x_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [-> h]. now rw (IH h).
Qed.

(** Everything accepted by [mvp_env_okb] is accepted by the extended gate,
    whatever the inputs. *)
Lemma mvp_env_okb_x_of decls : mvp_env_okb decls -> mvp_env_okb_x decls.
Proof. intros h. exact (mvp_env_okb_x_of_r18 _ (mvp_env_okb_x_r18_of _ h)). Qed.

(** [mvp_nested_okb_of_cap] from the capture gate at [orc]: the conjuncts
    that the closed gate does not replace do not read the inputs. *)
Lemma mvp_nested_okb_of_cap_x (hxf : NestedMvpIContainer.mvp_hxf) rest kn md :
  mvp_nested_cap_okb (orc := orc) (hxf := hxf) rest kn md ->
  mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md ->
  mvp_deps_okb rest kn (mvp_target_name rest kn) md ->
  mvp_indexed_okb rest kn (mvp_target_name rest kn) md ->
  mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md -> mvp_nested_okb (orc := o0) rest kn md.
Proof.
  rw /mvp_nested_cap_okb /mvp_nested_okb /mvp_nested_cap_checksb /mvp_nested_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] _] h7] _] _] _] h11] h12] h13] h14] h15] _] hc hd hi h6.
  now rw h1 h2 h3 h4 h5 h6 h7 hc hd hi h11 h12 h13 h14 h15.
Qed.

(** B4 for the extended gate: the same interpretation [genv_checked]. *)
Theorem nested_env_model_x {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_x decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (plain_blockb kn md) eqn:hp.
    + destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
      exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
    + cbn in hblk.
      destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
      * apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
                 univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon).
        destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn; [reflexivity|].
        rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor].
        destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
        { exact (mvp_nested_okb_of_cap (orc := o0) rest kn md hc0 hco hde hix hor). }
        destruct (mvp_nested_cap_okb (orc := orc) rest kn md) eqn:hc1.
        { exact (mvp_nested_okb_of_cap_x _ rest kn md hc1 hco hde hix hor). }
        exact (mvp_nested_okb_of_cap_x _ rest kn md hblk hco hde hix hor).
      * destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn.
        { exfalso. have h' := mvp_nested_okb_copy (orc := o0) rest kn md hn.
          have h'' := mvp_nested_okb_deps (orc := o0) rest kn md hn.
          have h3 := mvp_nested_okb_indexed (orc := o0) rest kn md hn.
          have h4 := mvp_nested_okb_order (orc := o0) rest kn md hn.
          rw h' h'' h3 h4 in hco. discriminate. }
        destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
        { exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _)
                   univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc0). }
        destruct (mvp_nested_cap_okb (orc := orc) rest kn md) eqn:hc1.
        { exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (hup := hup)
                 univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc1). }
        exact (nested_tau_cons_checked (orc := orc) (hup := hup) (hxf := NestedMvpIContainer.mvp_hx_on)
                 univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
Qed.

End Extended.

(** The decidable instance.  The lift oracle is the universe checker
    [leq0_universe_check] on the global constraints of the environment,
    run once on each of the candidate [pairs] ([mvp_orc_memo], sound
    without hypothesis by [mvp_up_memo_sound]); [tbl] is the external trace
    table.  Both [pairs] and [tbl] are untrusted: a pair that the checker
    refuses is dropped, a trace is checked where it is used.  With
    [pairs := []] and [tbl := []] this is the gate at [mvp_orc_none]. *)
Definition mvp_env_okb_u (Σ : global_env) (pairs : list (Sort.t × Sort.t))
  (tbl : list (term × term × NestedMvpInfer.mvp_ctrace)) : bool :=
  mvp_env_okb_x (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) Σ.(declarations).

(** Everything accepted by [mvp_env_okb] is accepted by [mvp_env_okb_u]. *)
Lemma mvp_env_okb_u_of Σ pairs tbl : mvp_env_okb Σ.(declarations) -> mvp_env_okb_u Σ pairs tbl.
Proof. exact (mvp_env_okb_x_of _). Qed.

(** ** The normalizing gate (item 3, option N-B)

    A block refused by every alternative of [mvp_env_okb_x] is accepted when
    the pass [mvp_norm_block] of [NestedMvpNormPass.v], replaying the
    certificates of the untrusted table [ncs] (keyed by field type) with the
    lookup of the declarations below the block and of its arities, produces
    a block [md'] that the capture gate accepts.  The model of [md'] is the
    one of the capture gate, obtained from its typing at the trivial
    positivity criterion ([mvp_norm_oi], [nested_tau_cons_checked_gen]); the
    model of the declared block [md] is the same [genv], by the semantic
    transport [nb_env_model_cons_tele]: the two blocks have the same
    parameters, sorts, indices and constructor names, and their fields have
    equal interpretations ([mvp_norm_fields], [tconv_tele_ceqv]).

    The checks of the arm, all decidable: the pass succeeds (every field is
    an assumption, every certificate replays, a changed field is not a
    recursive argument of the declared block, no projections, parameters
    are assumptions, the variance check holds on [md']); the block has a
    body; [md] is closed for universe levels; [md'] is closed for the
    declared names; the capture gate holds on [md'].  [mvp_env_okb_x] and
    [genv_checked] are untouched: a block accepted there keeps its
    interpretation ([genv_checked_n_x]). *)

Section AtNone3.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The step of [genv_checked] at a block, named. *)
Definition genv_block_step (g : genv) (rest : global_declarations) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  if plain_blockb kn mdecl then block_step g kn mdecl
  else let tg := mvp_target_name rest kn in
       let mt := mvp_compile rest kn tg mdecl in
       if mvp_copy_okb rest kn tg mdecl && mvp_deps_okb rest kn tg mdecl &&
          mvp_indexed_okb rest kn tg mdecl && mvp_order_okb false rest kn tg mdecl
       then nested_step g kn tg mt #|mdecl.(ind_bodies)|
       else nested_tau_step g kn tg mt (mvp_caps_fn rest kn tg mdecl) #|mdecl.(ind_bodies)|.

Lemma genv_checked_block rest kn md :
  genv_checked ((kn, InductiveDecl md) :: rest) = genv_block_step (genv_checked rest) rest kn md.
Proof. reflexivity. Qed.

End AtNone3.

Lemma nested_tau_step_agree (g : genv) kn tg mt caps nb :
  genv_agree (fun c => negb (kn == c)) (nested_tau_step g kn tg mt caps nb) g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  rw /nested_tau_step /nested_step. (split; [|split; [|split]]); cbn; try (intros; reflexivity);
    intros; now rw (fr _ H).
Qed.

Section Normalizing.
Context {orc : NestedMvpInfer.mvp_orc} (ncs : list (term × mvp_nc)).
Local Notation o0 := NestedMvpInfer.mvp_orc_none.

(** The interpretation of a block accepted by the normalizing arm: the
    capture model of the normalized block. *)
Definition genv_norm_step (g : genv) (rest : global_declarations) (kn : kername) (md' : mutual_inductive_body) : genv :=
  nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md')
    (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|.

(** The four alternatives of [mvp_env_okb_x_r18] at a block. *)
Definition mvp_block_okb_x (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  plain_blockb kn md || mvp_nested_okb (orc := o0) rest kn md ||
  mvp_nested_cap_okb (orc := o0) rest kn md || mvp_nested_cap_okb (orc := orc) rest kn md.

(** The normalizing arm at a block. *)
Definition mvp_nested_norm_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
  | Some md' =>
    negb (is_nil md.(ind_bodies)) && closedu_mindb md &&
    mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
    mvp_nested_cap_okb (orc := orc) rest kn md'
  | None => false
  end.

(** The run 12 form of the normalizing gate, kept under its own name. *)
Fixpoint mvp_env_okb_n_r12 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r12 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_x rest kn md || mvp_nested_norm_okb rest kn md) && mvp_env_okb_n_r12 rest
  end.

(** The lift-dropping arm (run 13, (U)): the normalized block, with every
    field [tUp s s' X] whose [X] is a container occurrence mentioning the
    block replaced by [X] at the sort [s] (NestedMvpStripPass), then the
    capture gate on the result. *)
Definition mvp_nested_strip_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
  | Some md1 =>
    match mvp_strip_block kn md1 with
    | Some md2 =>
      negb (is_nil md.(ind_bodies)) && closedu_mindb md &&
      mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md2) :: rest) Retroknowledge.empty)) md2 &&
      mvp_nested_cap_okb (orc := orc) rest kn md2
    | None => false
    end
  | None => false
  end.

Fixpoint mvp_env_okb_n_r15 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r15 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_x rest kn md || mvp_nested_norm_okb rest kn md || mvp_nested_strip_okb rest kn md) &&
    mvp_env_okb_n_r15 rest
  end.

Lemma mvp_env_okb_n_r15_of_r12 decls : mvp_env_okb_n_r12 decls -> mvp_env_okb_n_r15 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw h1 (IH h2). reflexivity.
Qed.

(** Everything accepted by [mvp_env_okb_x], at the same inputs, is accepted
    by the normalizing gate, whatever the certificates. *)
Lemma mvp_env_okb_n_r15_of_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n_r15 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_block_okb_x. move=> /andP [-> h]. now rw (IH h).
Qed.

Lemma mvp_env_okb_n_r12_of_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n_r12 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_block_okb_x. move=> /andP [-> h]. now rw (IH h).
Qed.

Lemma mvp_env_okb_n_r15_of decls : mvp_env_okb decls -> mvp_env_okb_n_r15 decls.
Proof. intros h. exact (mvp_env_okb_n_r15_of_x _ (mvp_env_okb_x_r18_of _ h)). Qed.

(** The interpretation: the one of [genv_checked] at a block the
    alternatives of [mvp_env_okb_x] accept, the capture model of the
    normalized block otherwise. *)
(** The run 12 interpretation, kept under its own name. *)
Fixpoint genv_checked_n_r12 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r12 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r12 rest in
    if mvp_block_okb_x rest kn md then genv_block_step g rest kn md
    else match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
         | Some md' => genv_norm_step g rest kn md'
         | None => genv_block_step g rest kn md
         end
  end.

(** The interpretation with the lift-dropping arm: at a block the
    normalizing arm refuses, the capture model of the stripped block. *)
Fixpoint genv_checked_n_r15 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r15 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r15 rest in
    if mvp_block_okb_x rest kn md then genv_block_step g rest kn md
    else match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
         | Some md' =>
           if mvp_nested_norm_okb rest kn md then genv_norm_step g rest kn md'
           else match mvp_strip_block kn md' with
                | Some md2 => genv_norm_step g rest kn md2
                | None => genv_norm_step g rest kn md'
                end
         | None => genv_block_step g rest kn md
         end
  end.

(** Previous targets unchanged: on an environment the run 12 gate accepts,
    the interpretation is the run 12 one. *)
Lemma genv_checked_n_r15_r12_eq decls : mvp_env_okb_n_r12 decls -> genv_checked_n_r15 decls = genv_checked_n_r12 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_n_r12 genv_checked_n_r15 genv_checked_n_r12]. intros h. now rw (IH h).
  - cbn [mvp_env_okb_n_r12 genv_checked_n_r15 genv_checked_n_r12]. move=> /andP [hb h]. rw (IH h).
    destruct (mvp_block_okb_x rest kn md) eqn:hx; [reflexivity|]. cbn in hb.
    destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md'|]; [|reflexivity].
    now rw hb.
Qed.

(** On an environment accepted by [mvp_env_okb_x] the interpretation is
    [genv_checked]: the targets of the blocks accepted before are
    unchanged. *)
Lemma genv_checked_n_r15_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n_r15 decls = genv_checked decls.
Proof.
  intros h. rw (genv_checked_n_r15_r12_eq _ (mvp_env_okb_n_r12_of_x _ h)). move: h.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. intros h. now rw (IH h).
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. move=> /andP [hb h]. rw (IH h) genv_checked_block.
    rw /mvp_block_okb_x. now rw hb.
Qed.

Lemma genv_checked_n_r12_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n_r12 decls = genv_checked decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. intros h. now rw (IH h).
  - cbn [mvp_env_okb_x_r18 genv_checked_n_r12]. move=> /andP [hb h]. rw (IH h) genv_checked_block.
    rw /mvp_block_okb_x. now rw hb.
Qed.

(** The normalizing arm at a block. *)
Theorem nested_norm_cons_checked {cf : checker_flags} univs retro rest kn md md' (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md = Some md' ->
  negb (is_nil md.(ind_bodies)) -> closedu_mindb md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' ->
  mvp_nested_cap_okb (orc := orc) rest kn md' ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) (genv_norm_step g rest kn md').
Proof.
  intros hu hrest hfresh IH hud hon hn hne clu clo hck.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have ne : md.(ind_bodies) <> [] by (intros e; rw e in hne; discriminate).
  destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [[hfin hnp hnpr hpar] [huni hvar hbod hpa hvok]].
  have oi' := mvp_norm_oi (gcc := structural_guard_checker_correct) univs retro rest kn md md' ncs hu hrest hfresh hud hon hn.
  have hud' : on_udecl univs md'.(ind_universes) by rw huni.
  have modeled' : realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) (genv_norm_step g rest kn md').
  { apply (nested_tau_cons_checked_gen (hxf := NestedMvpIContainer.mvp_hx_off) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (orc := orc) (hup := hup)
             univs retro rest kn md' g eq_refl wfr mvp_triv_accepts hfresh IH hud'); [|exact clo|exact (mvp_tbl_fok_nil _ _ _ _ eq_refl)|exact hck].
    rw huni. exact oi'. }
  have hck' := hck. move: hck'. rw /mvp_nested_cap_okb /mvp_nested_transfer_okb.
  move=> /andP [/andP [/andP [/andP [/andP [_ /andP [hmono _]] cls'] _] _] _].
  have mono : ind_universes md = Monomorphic_ctx by (rw -huni; apply/mvp_monomorphicb_spec).
  apply (nb_env_model_cons_tele univs retro rest kn md md' g _ wfr hfresh IH modeled'
           (nested_tau_step_agree _ _ _ _ _ _) hud mono (mvp_norm_nb_block _ _ _ _ _ hn)
           (eq_trans (eq_sym hvar) (mvp_nested_cap_okb_novar _ _ _ hck)) clu cls').
  - intros i b hi.
    eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
    intros c h. exact h.
  - apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) hpa d hd).
    rw /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
  - exact (mvp_norm_args_assumptions _ _ _ _ _ hn).
  - intros w i b b' k c c' hw hi hi' hk hk'.
    apply (tconv_tele_ceqv (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) _ md.(ind_universes) w).
    + exact (snd (realized_sound_in _ _ md.(ind_universes) (mk_global_env univs rest retro) modeled' wfr eq_refl)).
    + exact hw.
    + exact (mvp_norm_fields (gcc := structural_guard_checker_correct) univs retro rest kn md md' ncs
               hu hrest hfresh hud hon hn ne i b b' k c c' hi hi' hk hk').
Qed.

(** ** The zeta arm (run 20)

    A block whose constructors have let-in fields: the zeta'd block (the
    let-ins substituted away, [mvp_zeta_block]) is accepted by the capture
    arm, and the model of the declared block is the capture model of the
    zeta'd block with the branches of the declared block. *)
Theorem nested_zeta_cons_checked {cf : checker_flags} (ft : NestedMvpCompile.mvp_ftab) (hxf : NestedMvpIContainer.mvp_hxf) univs retro rest kn md md' (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  NestedMvpIContainer.mvp_cx = false -> 
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_zeta_block kn md = Some md' -> mvp_nocase_block kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' ->
  mvp_tbl_fok (ft := ft) (hxf := hxf) rest (mvp_target_name rest kn) md' kn ->
  mvp_nested_cap_okb (orc := orc) (ft := ft) (hxf := hxf) rest kn md' ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (zeta_genv (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := ft) rest kn (mvp_target_name rest kn) md')
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|) kn md).
Proof.
  intros hcx hu hrest hfresh IH hud hon hz hnc clo htbl hck.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have oi' := mvp_zeta_on_inductive (gcc := structural_guard_checker_correct) kn
                (mk_global_env univs rest retro, md.(ind_universes)) md md'
                (wf_arities_env hu hrest hfresh hud hon) hon hz.
  have huni := zt_univs _ _ _ hz.
  have hud' : on_udecl univs md'.(ind_universes) by rw huni.
  have modeled' : realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) (nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := ft) rest kn (mvp_target_name rest kn) md')
       (mvp_caps_fn rest kn (mvp_target_name rest kn) md') #|md'.(ind_bodies)|).
  { apply (nested_tau_cons_checked_gen (pc := mvp_triv_pc) (pst := mvp_triv_pst) (orc := orc) (ft := ft) (hxf := hxf) (hup := hup)
             univs retro rest kn md' g hcx wfr mvp_triv_accepts hfresh IH hud'); [|exact clo|exact htbl|exact hck].
    rw huni. exact oi'. }
  have hnov : md.(ind_variance) = None.
  { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [e6 _]]]]]]. rw -e6.
    exact (mvp_nested_cap_okb_novar _ _ _ hck). }
  refine (zb_env_model_cons univs retro rest kn md md' g _ hfresh IH modeled'
            (nested_tau_step_agree _ _ _ _ _ _) hud hz hnc hnov _).
  intros i b hi.
  eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
  intros c h. exact h.
Qed.

(** ** The lift-dropping arm *)

Lemma nb_arg_trans kn d d1 d2 : nb_arg kn d d1 -> nb_arg kn d1 d2 -> nb_arg kn d d2.
Proof.
  intros [b1 h1] [b2 h2]. split; [now rw b1 b2|].
  destruct h1 as [->|h1]; [exact h2|right; exact h1].
Qed.

Lemma mvp_Forall2_trans {A B C} (R : A -> B -> Prop) (R' : B -> C -> Prop) (R'' : A -> C -> Prop) l l' l'' :
  (forall x y z, R x y -> R' y z -> R'' x z) -> Forall2 R l l' -> Forall2 R' l' l'' -> Forall2 R'' l l''.
Proof.
  intros h h1. induction h1 in l'' |- *; intros h2; inversion h2; subst; constructor; eauto.
Qed.

Lemma nb_block_trans kn md md1 md2 : nb_block kn md md1 -> nb_block kn md1 md2 -> nb_block kn md md2.
Proof.
  intros [p1 n1 u1 b1] [p2 n2 u2 b2]. split; [now rw p2 p1|now rw n2 n1|now rw u2 u1|].
  refine (mvp_Forall2_trans _ _ _ _ _ _ _ b1 b2).
  intros x y z [s1 i1 k1 r1 pr1 c1] [s2 i2 k2 r2 pr2 c2].
  split; [now rw s2 s1|now rw i2 i1|now rw k2 k1|now rw r2 r1|exact pr1|].
  refine (mvp_Forall2_trans _ _ _ _ _ _ _ c1 c2).
  intros c c' c'' [ci ca] [ci' ca']. split; [now rw ci' ci|].
  exact (mvp_Forall2_trans _ _ _ _ _ _ (nb_arg_trans kn) ca ca').
Qed.

Lemma mvp_strip_nb_arg kn d : nb_arg kn d (mvp_strip_decl kn d).
Proof.
  split; [rw mvp_strip_decl_body; reflexivity|].
  destruct (mvp_strip_decl_ind kn d) as [e|[s [s' [ind [u [args [et hk]]]]]]]; [now left|right].
  rw /nb_nonrec et. cbn. intros Δd ind' u' args' s0 e. injection e as _ <- _ _ _. exact hk.
Qed.

Lemma mvp_strip_nb_block kn md md' : mvp_strip_block kn md = Some md' -> nb_block kn md md'.
Proof.
  intros hs. destruct (mvp_strip_block_inv _ _ _ hs) as [[_ e2 _ e4] [e5 _ e7 _ _]].
  split; [exact e4|exact e2|exact e5|].
  eapply Forall2_impl; [exact (mvp_omapi_Forall2 _ _ _ _ e7)|].
  intros b b' [i hb]. move: hb. rw /mvp_strip_body.
  destruct (ind_projs b) eqn:hp; [|discriminate]. destruct (forallb _ _); [|discriminate]. intros [= <-].
  split; cbn; try reflexivity; [exact hp|].
  induction (ind_ctors b) as [|c cs IH]; constructor; [|exact IH].
  split; cbn; [reflexivity|].
  induction (cstr_args c) as [|d ds IHd]; constructor; [exact (mvp_strip_nb_arg kn d)|exact IHd].
Qed.

Lemma mvp_strip_interp g w γ kn d :
  interp g w γ (mvp_strip_decl kn d).(decl_type) = interp g w γ d.(decl_type).
Proof.
  destruct (mvp_strip_decl_cases kn d) as [->|[s [s' [X [e1 -> _ _]]]]]; [reflexivity|].
  rw e1. reflexivity.
Qed.

Lemma tele_ceqv_strip g w kn Γ T T1 : tele_ceqv g w Γ T T1 -> tele_ceqv g w Γ T (map (mvp_strip_decl kn) T1).
Proof.
  induction T as [|d T IH] in Γ, T1 |- *; destruct T1 as [|d1 T1]; cbn; try (intros; exact ttS).
  intros [h1 h2]. split; [|exact (IH _ _ h2)].
  intros γ hγ. rw (mvp_strip_interp g w γ kn d1). exact (h1 γ hγ).
Qed.

Theorem nested_strip_cons_checked {cf : checker_flags} univs retro rest kn md md1 md2 (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md = Some md1 ->
  mvp_strip_block kn md1 = Some md2 ->
  negb (is_nil md.(ind_bodies)) -> closedu_mindb md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md2) :: rest) Retroknowledge.empty)) md2 ->
  mvp_nested_cap_okb (orc := orc) rest kn md2 ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) (genv_norm_step g rest kn md2).
Proof.
  intros hu hrest hfresh IH hud hon hn hs hne clu clo hck.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have ne : md.(ind_bodies) <> [] by (intros e; rw e in hne; discriminate).
  destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [[hfin hnp hnpr hpar] [huni hvar hbod hpa hvok]].
  destruct (mvp_strip_block_inv _ _ _ hs) as [[hfin2 hnp2 hnpr2 hpar2] [huni2 hvar2 hbod2 hpa2 hvok2]].
  have oi' := mvp_ns_oi (gcc := structural_guard_checker_correct) univs retro rest kn md md1 md2 ncs hu hrest hfresh hud hon hn hs.
  have hud' : on_udecl univs md2.(ind_universes) by rw huni2 huni.
  have modeled' : realized_env_model (mk_global_env univs ((kn, InductiveDecl md2) :: rest) retro) (genv_norm_step g rest kn md2).
  { apply (nested_tau_cons_checked_gen (hxf := NestedMvpIContainer.mvp_hx_off) (pc := mvp_triv_pc) (pst := mvp_triv_pst) (orc := orc) (hup := hup)
             univs retro rest kn md2 g eq_refl wfr mvp_triv_accepts hfresh IH hud'); [|exact clo|exact (mvp_tbl_fok_nil _ _ _ _ eq_refl)|exact hck].
    rw huni2 huni. exact oi'. }
  have hck' := hck. move: hck'. rw /mvp_nested_cap_okb /mvp_nested_transfer_okb.
  move=> /andP [/andP [/andP [/andP [/andP [_ /andP [hmono _]] cls'] _] _] _].
  have mono : ind_universes md = Monomorphic_ctx by (rw -huni -huni2; apply/mvp_monomorphicb_spec).
  have nbb : nb_block kn md md2 := nb_block_trans _ _ _ _ (mvp_norm_nb_block _ _ _ _ _ hn) (mvp_strip_nb_block _ _ _ hs).
  apply (nb_env_model_cons_tele univs retro rest kn md md2 g _ wfr hfresh IH modeled'
           (nested_tau_step_agree _ _ _ _ _ _) hud mono nbb
           (eq_trans (eq_sym hvar) (eq_trans (eq_sym hvar2) (mvp_nested_cap_okb_novar _ _ _ hck))) clu cls').
  - intros i b hi.
    eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
    intros c h. exact h.
  - apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) hpa d hd).
    rw /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
  - exact (mvp_norm_args_assumptions _ _ _ _ _ hn).
  - intros w i b b2 k c c2 hw hi hi2 hk hk2.
    destruct (mvp_omapi_nth_rev _ _ _ _ hbod2 _ _ hi2) as [b1 [hi1 hbb]]. cbn in hbb.
    move: hbb. rw /mvp_strip_body. destruct (ind_projs b1); [|discriminate].
    destruct (forallb (fun c => forallb SupportedNestedSpec.is_assumption (cstr_args c)) (ind_ctors b1)); [|discriminate]. intros e; injection e as e; subst b2. cbn in hk2.
    rw nth_error_map in hk2. destruct (nth_error (ind_ctors b1) k) as [c1|] eqn:hk1; [|discriminate].
    cbn in hk2. injection hk2 as <-. rw /ctel. cbn. rw -map_rev.
    apply tele_ceqv_strip.
    apply (tconv_tele_ceqv (mk_global_env univs ((kn, InductiveDecl md2) :: rest) retro) _ md.(ind_universes) w).
    + exact (snd (realized_sound_in _ _ md.(ind_universes) (mk_global_env univs rest retro) modeled' wfr eq_refl)).
    + exact hw.
    + exact (mvp_ns_fields (gcc := structural_guard_checker_correct) univs retro rest kn md md1 md2 ncs
               hu hrest hfresh hud hon hn hs ne i b b1 k c c1 hi hi1 hk hk1).
Qed.

(** B4 for the normalizing gate. *)
Theorem nested_env_model_n_r15 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r15 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r15 decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn [mvp_env_okb_n_r15 genv_checked_n_r15 snoc] in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (mvp_block_okb_x rest kn md) eqn:hx.
    + clear hblk. move: hx. rw /mvp_block_okb_x /genv_block_step. intros hblk.
      destruct (plain_blockb kn md) eqn:hp.
      * destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
        exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
      * cbn in hblk.
        destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                  mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                  mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
        -- apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
                   univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon).
           destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn; [reflexivity|].
           rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor].
           destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
           { exact (mvp_nested_okb_of_cap (orc := o0) rest kn md hc0 hco hde hix hor). }
           exact (mvp_nested_okb_of_cap_x _ rest kn md hblk hco hde hix hor).
        -- destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn.
           { exfalso. have h' := mvp_nested_okb_copy (orc := o0) rest kn md hn.
             have h'' := mvp_nested_okb_deps (orc := o0) rest kn md hn.
             have h3 := mvp_nested_okb_indexed (orc := o0) rest kn md hn.
             have h4 := mvp_nested_okb_order (orc := o0) rest kn md hn.
             rw h' h'' h3 h4 in hco. discriminate. }
           destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
           { exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _)
                      univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc0). }
           exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (hup := hup)
                    univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
    + cbn in hblk. destruct (mvp_nested_norm_okb rest kn md) eqn:hno.
      * move: hno. rw /mvp_nested_norm_okb.
        destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md'|] eqn:hn; [|discriminate].
        move=> /andP [/andP [/andP [hne clu] clo] hck].
        exact (nested_norm_cons_checked univs Retroknowledge.empty rest kn md md' _ hu hrest hfresh IH hud hon hn hne clu clo hck).
      * move: hblk hno. rw /mvp_nested_strip_okb /mvp_nested_norm_okb.
        destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md1|] eqn:hn; [|discriminate].
        destruct (mvp_strip_block kn md1) as [md2|] eqn:hs; [|discriminate].
        move=> /andP [/andP [/andP [hne clu] clo] hck] _.
        exact (nested_strip_cons_checked univs Retroknowledge.empty rest kn md md1 md2 _ hu hrest hfresh IH hud hon hn hs hne clu clo hck).
Qed.


(** ** Run 16: the copy-field table arm.  The table [ncs] doubles as the
    explicit (key-specialised copy field, certificate) table of the
    compiler ([NestedMvpCompile.mvp_ftab]); the arm is the capture gate of
    the block compiled with it, plus the replay conjunct [mvp_tbl_okb].
    The run 15 gate and interpretation are kept as [mvp_env_okb_n_r15] and
    [genv_checked_n_r15]. *)
(* Run 23 (ruling 1b): the table's [nc_iirr] flag is the oracle's FAS flag
   [mvp_fasb], false in every oracle record before run 23 (so every arm
   keeps its replay), true only at [mvp_orc_fas], i.e. in the [_n] arm
   [mvp_nested_f_okb]. *)
Definition mvp_ft_of : NestedMvpCompile.mvp_ftab :=
  {| NestedMvpCompile.mvp_ftl := ncs ; NestedMvpCompile.mvp_ftx := @NestedMvpInfer.mvp_fasb orc |}.

(** Run 17 (M3a): the replay conjunct is the per-field [mvp_tbl_fok]
    (replay under the closed earlier-field domains); the run 16 arm is kept
    as [mvp_nested_tbl_okb_r16] and implies it. *)
Definition mvp_nested_tbl_okb_r16 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_okb (ft := mvp_ft_of) rest (mvp_target_name rest kn) md &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) rest kn md.

Definition mvp_nested_tbl_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) rest kn md.

Lemma mvp_nested_tbl_okb_of_r16 rest kn md : mvp_nested_tbl_okb_r16 rest kn md -> mvp_nested_tbl_okb rest kn md.
Proof.
  rewrite /mvp_nested_tbl_okb_r16 /mvp_nested_tbl_okb. move=> /andP [h1 h2].
  by rewrite (mvp_tbl_fok_of_okb _ _ _ _ h1) h2.
Qed.

Definition genv_tbl_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  nested_tau_step g kn (mvp_target_name rest kn) (mvp_compile (ft := mvp_ft_of) rest kn (mvp_target_name rest kn) md)
    (mvp_caps_fn rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|.

(** The run 15 alternatives at a block, and their interpretation. *)
Definition mvp_block_okb_n_r15 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_block_okb_x rest kn md || mvp_nested_norm_okb rest kn md || mvp_nested_strip_okb rest kn md.

Definition genv_block_n_r15 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_block_okb_x rest kn md then genv_block_step g rest kn md
  else match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with
       | Some md' =>
         if mvp_nested_norm_okb rest kn md then genv_norm_step g rest kn md'
         else match mvp_strip_block kn md' with
              | Some md2 => genv_norm_step g rest kn md2
              | None => genv_norm_step g rest kn md'
              end
       | None => genv_block_step g rest kn md
       end.

(** Run 19: the run 18 gate and interpretation, kept by name (every
    alternative at the default [mvp_hx_off]). *)
Fixpoint mvp_env_okb_n_r18 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r18 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md) && mvp_env_okb_n_r18 rest
  end.

(** The run 16 gate (the interpretation did not change: the table arm reads
    [genv_tbl_step] in both runs). *)
Fixpoint mvp_env_okb_n_r16 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r16 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb_r16 rest kn md) && mvp_env_okb_n_r16 rest
  end.

Lemma mvp_env_okb_n_r18_of_r16 decls : mvp_env_okb_n_r16 decls -> mvp_env_okb_n_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [/orP [h1|h1] h2]; rewrite (IH h2) andb_true_r; [by rewrite h1|].
  by rewrite (mvp_nested_tbl_okb_of_r16 _ _ _ h1) orb_true_r.
Qed.

Fixpoint genv_checked_n_r18 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r18 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r18 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md else genv_tbl_step g rest kn md
  end.

(** Run 19: the two arms that reach the run 18 checks ([mvp_hx_on]): the
    capture gate at [orc] (the fifth alternative of [mvp_env_okb_x]) and the
    table arm. *)
Definition mvp_nested_cap_x_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb (orc := orc) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md.

Definition mvp_nested_tbl_x_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hx_on) rest kn md.

(** Run 20: the run 19 gate and interpretation, kept by name. *)
Fixpoint mvp_env_okb_n_r19 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r19 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
     mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md) && mvp_env_okb_n_r19 rest
  end.

(** The interpretation: the run 18 one at a block the run 18 arms accept
    (tested first, so these blocks keep their model), [genv_block_step] (the
    one of [genv_checked]) at a block of the new capture arm, the table
    model otherwise. *)
Fixpoint genv_checked_n_r19 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r19 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r19 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
    else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
    else genv_tbl_step g rest kn md
  end.

(** Run 20: the zeta arm.  A block with let-in constructor fields, no
    [tCase] on itself (restriction z6), whose zeta'd block (restrictions
    z2-z5 of [mvp_zeta_block]: assumption parameters, no projections, no
    SProp body, variance) is closed and accepted by the capture gate at
    [orc] with the run 18 arms on. *)
Definition mvp_nested_zeta_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_has_letb md && mvp_nocase_block kn md &&
  match mvp_zeta_block kn md with
  | Some md' =>
    mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
    (mvp_nested_cap_x_okb rest kn md' || mvp_nested_tbl_okb rest kn md' || mvp_nested_tbl_x_okb rest kn md')
  | None => false
  end.

(** Its interpretation: the capture model of the zeta'd block (without or
    with the certificate table), with the branches of the declared block. *)
Definition genv_zeta_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  match mvp_zeta_block kn md with
  | Some md' =>
    if mvp_nested_cap_x_okb rest kn md' then zeta_genv (genv_norm_step g rest kn md') kn md
    else zeta_genv (genv_tbl_step g rest kn md') kn md
  | None => g
  end.

(** Run 21 (ruling 3): the open key argument arm.  The flag record
    [mvp_hkx_on] turns the run 18 checks on and, in addition, lets the
    container key arguments of an occurrence be open terms without block
    occurrence ([mvp_key_args_ok]), checked by the cap arm
    [mvp_open_arg_mb].  The capture gate and the table arm at that record,
    on the declared block or on its zeta'd block. *)
Definition mvp_nested_cap_k_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn md.

Definition mvp_nested_tbl_k_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_tbl_fok (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest (mvp_target_name rest kn) md kn &&
  mvp_nested_cap_okb (orc := orc) (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn md.

Definition mvp_nested_k1_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_cap_k_okb rest kn md || mvp_nested_tbl_k_okb rest kn md.

Definition mvp_nested_k_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_k1_okb rest kn md ||
  (mvp_has_letb md && mvp_nocase_block kn md &&
   match mvp_zeta_block kn md with
   | Some md' =>
     mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: rest) Retroknowledge.empty)) md' &&
     mvp_nested_k1_okb rest kn md'
   | None => false
   end).

(** Its interpretation: the capture model of the compiled target at
    [mvp_hkx_on] (without or with the certificate table). *)
Definition genv_k1_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  let tg := mvp_target_name rest kn in
  if mvp_nested_cap_k_okb rest kn md then
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md) #|md.(ind_bodies)|
  else
    nested_tau_step g kn tg (mvp_compile (ft := mvp_ft_of) (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md)
      (mvp_caps_fn (hxf := NestedMvpIContainer.mvp_hkx_on) rest kn tg md) #|md.(ind_bodies)|.

Definition genv_k_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_nested_k1_okb rest kn md then genv_k1_step g rest kn md
  else match mvp_zeta_block kn md with
       | Some md' => zeta_genv (genv_k1_step g rest kn md') kn md
       | None => g
       end.

(** Run 21: the run 20 gate and interpretation, kept by name. *)
Fixpoint mvp_env_okb_n_r20 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r20 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
     mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md ||
     mvp_nested_zeta_okb rest kn md) && mvp_env_okb_n_r20 rest
  end.

(** The interpretation: the run 18 one at a block the run 18 arms accept
    (tested first, so these blocks keep their model), [genv_block_step] (the
    one of [genv_checked]) at a block of the new capture arm, the table
    model otherwise. *)
Fixpoint genv_checked_n_r20 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r20 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r20 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
    else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
    else if mvp_nested_tbl_x_okb rest kn md then genv_tbl_step g rest kn md
    else genv_zeta_step g rest kn md
  end.

Fixpoint mvp_env_okb_n_r22 (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n_r22 rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
     mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md ||
     mvp_nested_zeta_okb rest kn md || mvp_nested_k_okb rest kn md) && mvp_env_okb_n_r22 rest
  end.

(** The interpretation: the run 18 one at a block the run 18 arms accept
    (tested first, so these blocks keep their model), [genv_block_step] (the
    one of [genv_checked]) at a block of the new capture arm, the table
    model otherwise. *)
Fixpoint genv_checked_n_r22 (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n_r22 rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n_r22 rest in
    if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
    else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
    else if mvp_nested_tbl_x_okb rest kn md then genv_tbl_step g rest kn md
    else if mvp_nested_zeta_okb rest kn md then genv_zeta_step g rest kn md
    else genv_k_step g rest kn md
  end.

(** Run 21: old implies new, and previous targets keep their model. *)
Lemma mvp_env_okb_n_r22_of_r20 decls : mvp_env_okb_n_r20 decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r. by rewrite h1.
Qed.

Lemma genv_checked_n_r22_r20_eq decls : mvp_env_okb_n_r20 decls -> genv_checked_n_r22 decls = genv_checked_n_r20 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rewrite (IH h).
  - cbn. move=> /andP [h1 h2]. rewrite (IH h2).
    destruct (mvp_block_okb_n_r15 rest kn md); [reflexivity|].
    destruct (mvp_nested_tbl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_cap_x_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_tbl_x_okb rest kn md); [reflexivity|]. cbn in h1. now rewrite h1.
Qed.

(** Run 20: old implies new, and previous targets keep their model. *)
Lemma mvp_env_okb_n_r22_of_r19 decls : mvp_env_okb_n_r19 decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw (IH h2) andb_true_r. by rw h1.
Qed.

Lemma genv_checked_n_r22_r19_eq decls : mvp_env_okb_n_r19 decls -> genv_checked_n_r22 decls = genv_checked_n_r19 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rw (IH h).
  - cbn. move=> /andP [h1 h2]. rw (IH h2).
    destruct (mvp_block_okb_n_r15 rest kn md); [reflexivity|].
    destruct (mvp_nested_tbl_okb rest kn md); [reflexivity|].
    destruct (mvp_nested_cap_x_okb rest kn md); [reflexivity|]. cbn in h1. now rw h1.
Qed.

Lemma mvp_env_okb_n_r22_of_r18 decls : mvp_env_okb_n_r18 decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw (IH h2) andb_true_r. move/orP: h1 => [->|->]; [reflexivity|by rw orb_true_r].
Qed.

(** Previous targets unchanged: on an environment the run 18 gate accepts,
    the interpretation is the run 18 one. *)
Lemma genv_checked_n_r22_r18_eq decls : mvp_env_okb_n_r18 decls -> genv_checked_n_r22 decls = genv_checked_n_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rw (IH h).
  - cbn. move=> /andP [h1 h2]. rw (IH h2).
    destruct (mvp_block_okb_n_r15 rest kn md); [reflexivity|]. cbn in h1. now rw h1.
Qed.

Lemma mvp_env_okb_n_r22_of_r16 decls : mvp_env_okb_n_r16 decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r18 _ (mvp_env_okb_n_r18_of_r16 _ h)). Qed.

Lemma mvp_env_okb_n_r18_of_r15 decls : mvp_env_okb_n_r15 decls -> mvp_env_okb_n_r18 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rw /mvp_block_okb_n_r15 h1 (IH h2). reflexivity.
Qed.

Lemma mvp_env_okb_n_r22_of_r15 decls : mvp_env_okb_n_r15 decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r18 _ (mvp_env_okb_n_r18_of_r15 _ h)). Qed.

Lemma genv_checked_n_r18_r15_eq decls : mvp_env_okb_n_r15 decls -> genv_checked_n_r18 decls = genv_checked_n_r15 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rw (IH h).
  - cbn. move=> /andP [h1 h2]. rw (IH h2) /mvp_block_okb_n_r15 h1. reflexivity.
Qed.

Lemma genv_checked_n_r22_r15_eq decls : mvp_env_okb_n_r15 decls -> genv_checked_n_r22 decls = genv_checked_n_r15 decls.
Proof.
  intros h. rw (genv_checked_n_r22_r18_eq _ (mvp_env_okb_n_r18_of_r15 _ h)). exact (genv_checked_n_r18_r15_eq _ h).
Qed.

Lemma mvp_env_okb_n_r22_of_r12 decls : mvp_env_okb_n_r12 decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r15 _ (mvp_env_okb_n_r15_of_r12 _ h)). Qed.

Lemma mvp_env_okb_n_r22_of_x_r18 decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r15 _ (mvp_env_okb_n_r15_of_x _ h)). Qed.

(** Everything accepted by [mvp_env_okb_x], at the same inputs, is accepted
    by the normalizing gate: the four run 18 alternatives through
    [mvp_block_okb_x], the fifth through [mvp_nested_cap_x_okb]. *)
Lemma mvp_env_okb_n_r22_of_x decls : mvp_env_okb_x (orc := orc) decls -> mvp_env_okb_n_r22 decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_block_okb_n_r15 /mvp_block_okb_x /mvp_nested_cap_x_okb.
  move=> /andP [h1 h2]. rw (IH h2) andb_true_r.
  move/orP: h1 => [h1|h1]; [by rw h1|by rw h1 !orb_true_r].
Qed.

Lemma mvp_env_okb_n_r22_of decls : mvp_env_okb decls -> mvp_env_okb_n_r22 decls.
Proof. intros h. exact (mvp_env_okb_n_r22_of_r15 _ (mvp_env_okb_n_r15_of _ h)). Qed.

Lemma genv_checked_n_r22_r12_eq decls : mvp_env_okb_n_r12 decls -> genv_checked_n_r22 decls = genv_checked_n_r12 decls.
Proof.
  intros h. rw (genv_checked_n_r22_r15_eq _ (mvp_env_okb_n_r15_of_r12 _ h)). exact (genv_checked_n_r15_r12_eq _ h).
Qed.

(** Run 19: restated at the run 18 extended gate (deviation: a block that
    only the fifth alternative of [mvp_env_okb_x] accepts and that the run
    18 table arm also accepts keeps its run 18 model [genv_tbl_step]). *)
Lemma genv_checked_n_r22_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n_r22 decls = genv_checked decls.
Proof.
  intros h. rw (genv_checked_n_r22_r15_eq _ (mvp_env_okb_n_r15_of_x _ h)). exact (genv_checked_n_r15_x _ h).
Qed.

(** Run 19: the capture gate at [orc], at any setting of the run 18 arms,
    gives the step of [genv_checked]. *)
Lemma nested_block_step_cap {cf : checker_flags} (hxf : NestedMvpIContainer.mvp_hxf) univs rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  @NestedMvpIContainer.mvp_kx hxf = false -> @NestedMvpIContainer.mvp_cx hxf = false ->
  wf (mk_global_env univs rest Retroknowledge.empty) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_cap_okb (orc := orc) (hxf := hxf) rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_block_step g rest kn md).
Proof.
  intros hkx hcx wfr hfresh IH hud hon hblk. destruct hxf as [hx kx cx]. cbn in hkx, hcx. subst kx cx. rw /genv_block_step.
  destruct (plain_blockb kn md) eqn:hp.
  - destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
    exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
  - cbn.
    destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
              mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
              mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
    + apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
               univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon).
      move/andP: hco => [/andP [/andP [hco hde] hix] hor].
      exact (mvp_nested_okb_of_cap_x (orc := orc) _ rest kn md hblk hco hde hix hor).
    + rewrite (mvp_compile_kx NestedMvpIContainer.mvp_hx_off {| NestedMvpIContainer.mvp_hx := hx; NestedMvpIContainer.mvp_kx := false; NestedMvpIContainer.mvp_cx := false |})
        ?(mvp_caps_fn_kx NestedMvpIContainer.mvp_hx_off {| NestedMvpIContainer.mvp_hx := hx; NestedMvpIContainer.mvp_kx := false; NestedMvpIContainer.mvp_cx := false |}) //.
      exact (nested_tau_cons_checked (orc := orc) (hup := hup) (hxf := {| NestedMvpIContainer.mvp_hx := hx; NestedMvpIContainer.mvp_kx := false; NestedMvpIContainer.mvp_cx := false |})
               univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
Qed.

(** One run 15 block step, for an arbitrary model of the prefix. *)
Lemma nested_block_n_r15 {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  wf (mk_global_env univs rest Retroknowledge.empty) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_block_okb_n_r15 rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_block_n_r15 g rest kn md).
Proof.
  intros hu hrest wfr hfresh IH hud hon hblk. rw /genv_block_n_r15. rw /mvp_block_okb_n_r15 in hblk.
  destruct (mvp_block_okb_x rest kn md) eqn:hx.
  + clear hblk. move: hx. rw /mvp_block_okb_x /genv_block_step. intros hblk.
    destruct (plain_blockb kn md) eqn:hp.
    * destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
      exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
    * cbn in hblk.
      destruct (mvp_copy_okb (orc := o0) rest kn (mvp_target_name rest kn) md && mvp_deps_okb rest kn (mvp_target_name rest kn) md &&
                mvp_indexed_okb rest kn (mvp_target_name rest kn) md &&
                mvp_order_okb (orc := o0) false rest kn (mvp_target_name rest kn) md) eqn:hco.
      -- apply (nested_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _) (ft := mvp_ft_nil) eq_refl
                 univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon).
         destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn; [reflexivity|].
         rw -hn. move/andP: hco => [/andP [/andP [hco hde] hix] hor].
         destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
         { exact (mvp_nested_okb_of_cap (orc := o0) rest kn md hc0 hco hde hix hor). }
         exact (mvp_nested_okb_of_cap_x _ rest kn md hblk hco hde hix hor).
      -- destruct (mvp_nested_okb (orc := o0) rest kn md) eqn:hn.
         { exfalso. have h' := mvp_nested_okb_copy (orc := o0) rest kn md hn.
           have h'' := mvp_nested_okb_deps (orc := o0) rest kn md hn.
           have h3 := mvp_nested_okb_indexed (orc := o0) rest kn md hn.
           have h4 := mvp_nested_okb_order (orc := o0) rest kn md hn.
           rw h' h'' h3 h4 in hco. discriminate. }
         destruct (mvp_nested_cap_okb (orc := o0) rest kn md) eqn:hc0.
         { exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := o0) (hup := NestedMvpInfer.mvp_up_none_sound _)
                    univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hc0). }
         exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (hup := hup)
                  univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) _ _ _ _ eq_refl) hblk).
  + cbn in hblk. destruct (mvp_nested_norm_okb rest kn md) eqn:hno.
    * move: hno. rw /mvp_nested_norm_okb.
      destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md'|] eqn:hn; [|discriminate].
      move=> /andP [/andP [/andP [hne clu] clo] hck].
      exact (nested_norm_cons_checked univs Retroknowledge.empty rest kn md md' _ hu hrest hfresh IH hud hon hn hne clu clo hck).
    * move: hblk hno. rw /mvp_nested_strip_okb /mvp_nested_norm_okb.
      destruct (mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md) as [md1|] eqn:hn; [|discriminate].
      destruct (mvp_strip_block kn md1) as [md2|] eqn:hs; [|discriminate].
      move=> /andP [/andP [/andP [hne clu] clo] hck] _.
      exact (nested_strip_cons_checked univs Retroknowledge.empty rest kn md md1 md2 _ hu hrest hfresh IH hud hon hn hs hne clu clo hck).
Qed.

(** Run 21: one step of the open key argument arm. *)
Lemma nested_k_step {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_nested_k_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_k_step g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  rewrite /genv_k_step. destruct (mvp_nested_k1_okb rest kn md) eqn:h1.
  - rewrite /genv_k1_step. destruct (mvp_nested_cap_k_okb rest kn md) eqn:hc.
    + exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_nil) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkx_on)
               univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) _ _ _ _ eq_refl) hc).
    + move: h1. rewrite /mvp_nested_k1_okb hc /= /mvp_nested_tbl_k_okb. move=> /andP [htbl hck].
      exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hkx_on)
               univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon htbl hck).
  - move: hk. rewrite /mvp_nested_k_okb h1 /=. move=> /andP [/andP [_ hnc] hz'].
    destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
    move/andP: hz' => [clo hk1]. rewrite /genv_k1_step.
    destruct (mvp_nested_cap_k_okb rest kn md') eqn:hc.
    + exact (nested_zeta_cons_checked mvp_ft_nil NestedMvpIContainer.mvp_hkx_on univs Retroknowledge.empty rest kn md md' _ eq_refl
               hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil (ft := mvp_ft_nil) (hxf := NestedMvpIContainer.mvp_hkx_on) _ _ _ _ eq_refl) hc).
    + move: hk1. rewrite /mvp_nested_k1_okb hc /= /mvp_nested_tbl_k_okb. move=> /andP [htbl hck].
      exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hkx_on univs Retroknowledge.empty rest kn md md' _ eq_refl
               hu hrest hfresh IH hud hon hz hnc clo htbl hck).
Qed.

(** Run 23: the six run 22 alternatives at a block, and their
    interpretation (the block case of [genv_checked_n_r22]). *)
Definition mvp_block_okb_n_r22 (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_block_okb_n_r15 rest kn md || mvp_nested_tbl_okb rest kn md ||
  mvp_nested_cap_x_okb rest kn md || mvp_nested_tbl_x_okb rest kn md ||
  mvp_nested_zeta_okb rest kn md || mvp_nested_k_okb rest kn md.

Definition genv_block_n_r22 (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  if mvp_block_okb_n_r15 rest kn md then genv_block_n_r15 g rest kn md
  else if mvp_nested_tbl_okb rest kn md then genv_tbl_step g rest kn md
  else if mvp_nested_cap_x_okb rest kn md then genv_block_step g rest kn md
  else if mvp_nested_tbl_x_okb rest kn md then genv_tbl_step g rest kn md
  else if mvp_nested_zeta_okb rest kn md then genv_zeta_step g rest kn md
  else genv_k_step g rest kn md.

(** Run 23: the block case of [nested_env_model_n_r22], as a lemma. *)
Lemma nested_block_n_r22 {cf : checker_flags} univs rest kn md (g : genv) {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs Retroknowledge.empty rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest Retroknowledge.empty) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest Retroknowledge.empty, md.(ind_universes)) kn md ->
  mvp_block_okb_n_r22 rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) Retroknowledge.empty) (genv_block_n_r22 g rest kn md).
Proof.
  intros hu hrest hfresh IH hud hon hblk. rewrite /genv_block_n_r22. rewrite /mvp_block_okb_n_r22 in hblk.
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  destruct (mvp_block_okb_n_r15 rest kn md) eqn:hr.
  + exact (nested_block_n_r15 univs rest kn md _ hu hrest wfr hfresh IH hud hon hr).
  + cbn in hblk. destruct (mvp_nested_tbl_okb rest kn md) eqn:ht.
    * move: ht. rw /mvp_nested_tbl_okb. move=> /andP [htbl hck].
      exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (ft := mvp_ft_of) (hup := hup)
               univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon htbl hck).
    * cbn in hblk. destruct (mvp_nested_cap_x_okb rest kn md) eqn:hc.
      { exact (nested_block_step_cap NestedMvpIContainer.mvp_hx_on univs rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon hc). }
      cbn in hblk. destruct (mvp_nested_tbl_x_okb rest kn md) eqn:htx.
      { move: htx. rw /mvp_nested_tbl_x_okb. move=> /andP [htbl hck].
        exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hx_on)
                 univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon htbl hck). }
      cbn in hblk. destruct (mvp_nested_zeta_okb rest kn md) eqn:hze; cycle 1.
      { cbn in hblk. exact (nested_k_step univs rest kn md _ hu hrest hfresh IH hud hon hblk). }
      move: hze. rw /mvp_nested_zeta_okb /genv_zeta_step.
      move=> /andP [/andP [_ hnc] hz'].
      destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
      move/andP: hz' => [clo hck].
      destruct (mvp_nested_cap_x_okb rest kn md') eqn:hcx.
      { exact (nested_zeta_cons_checked mvp_ft_nil NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl
                 hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil _ _ _ _ eq_refl) hcx). }
      cbn in hck. destruct (mvp_nested_tbl_okb rest kn md') eqn:ht'.
      { move/andP: ht' => [htbl hc2].
        exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_off univs Retroknowledge.empty rest kn md md' _ eq_refl
                 hu hrest hfresh IH hud hon hz hnc clo htbl hc2). }
      cbn in hck. move/andP: hck => [htbl hc2].
      exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl
               hu hrest hfresh IH hud hon hz hnc clo htbl hc2).
Qed.

Theorem nested_env_model_n_r22 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r22 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r22 decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn [mvp_env_okb_n_r22 genv_checked_n_r22 snoc] in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (mvp_block_okb_n_r15 rest kn md) eqn:hr.
    + exact (nested_block_n_r15 univs rest kn md _ hu hrest wfr hfresh IH hud hon hr).
    + cbn in hblk. destruct (mvp_nested_tbl_okb rest kn md) eqn:ht.
      * move: ht. rw /mvp_nested_tbl_okb. move=> /andP [htbl hck].
        exact (nested_tau_cons_checked (hxf := NestedMvpIContainer.mvp_hx_off) (orc := orc) (ft := mvp_ft_of) (hup := hup)
                 univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon htbl hck).
      * cbn in hblk. destruct (mvp_nested_cap_x_okb rest kn md) eqn:hc.
        { exact (nested_block_step_cap NestedMvpIContainer.mvp_hx_on univs rest kn md _ eq_refl eq_refl wfr hfresh IH hud hon hc). }
        cbn in hblk. destruct (mvp_nested_tbl_x_okb rest kn md) eqn:htx.
        { move: htx. rw /mvp_nested_tbl_x_okb. move=> /andP [htbl hck].
          exact (nested_tau_cons_checked (orc := orc) (ft := mvp_ft_of) (hup := hup) (hxf := NestedMvpIContainer.mvp_hx_on)
                   univs Retroknowledge.empty rest kn md _ eq_refl wfr hfresh IH hud hon htbl hck). }
        cbn in hblk. destruct (mvp_nested_zeta_okb rest kn md) eqn:hze; cycle 1.
        { cbn in hblk. exact (nested_k_step univs rest kn md _ hu hrest hfresh IH hud hon hblk). }
        move: hze. rw /mvp_nested_zeta_okb /genv_zeta_step.
        move=> /andP [/andP [_ hnc] hz'].
        destruct (mvp_zeta_block kn md) as [md'|] eqn:hz; [|discriminate].
        move/andP: hz' => [clo hck].
        destruct (mvp_nested_cap_x_okb rest kn md') eqn:hcx.
        { exact (nested_zeta_cons_checked mvp_ft_nil NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl
                   hu hrest hfresh IH hud hon hz hnc clo (mvp_tbl_fok_nil _ _ _ _ eq_refl) hcx). }
        cbn in hck. destruct (mvp_nested_tbl_okb rest kn md') eqn:ht'.
        { move/andP: ht' => [htbl hc2].
          exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_off univs Retroknowledge.empty rest kn md md' _ eq_refl
                   hu hrest hfresh IH hud hon hz hnc clo htbl hc2). }
        cbn in hck. move/andP: hck => [htbl hc2].
        exact (nested_zeta_cons_checked mvp_ft_of NestedMvpIContainer.mvp_hx_on univs Retroknowledge.empty rest kn md md' _ eq_refl
                 hu hrest hfresh IH hud hon hz hnc clo htbl hc2).
Qed.

(** Run 17: the run 16 statement, kept by name (same interpretation). *)
Theorem nested_env_model_n_r22_r16 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r16 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r22 decls).
Proof.
  intros e hu hd haf hok. exact (nested_env_model_n_r22 (hup := hup) univs retro decls e hu hd haf (mvp_env_okb_n_r22_of_r16 _ hok)).
Qed.

End Normalizing.

(** * Run 23: the [conv_up_Ind] arm

    The open key argument arm of run 21 ([mvp_nested_k_okb]) run at the
    oracle [mvp_orc_fas orc]: the same lift oracle and table, with the
    conversion case [mvp_cv_upind] (FAS rule [conv_up_Ind]) on.  Added last:
    a block any run 22 alternative accepts keeps its run 22 model. *)
Section NormalizingR23.
Context {orc : NestedMvpInfer.mvp_orc} (ncs : list (term × mvp_nc)).

Definition mvp_nested_f_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_nested_k_okb (orc := NestedMvpInfer.mvp_orc_fas orc) ncs rest kn md.

Definition genv_f_step (g : genv) (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : genv :=
  genv_k_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs g rest kn md.

Fixpoint mvp_env_okb_n (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb_n rest
  | (kn, InductiveDecl md) :: rest =>
    (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md || mvp_nested_f_okb rest kn md) && mvp_env_okb_n rest
  end.

Fixpoint genv_checked_n (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_checked_n rest in mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl md) :: rest =>
    let g := genv_checked_n rest in
    if mvp_block_okb_n_r22 (orc := orc) ncs rest kn md then genv_block_n_r22 (orc := orc) ncs g rest kn md
    else genv_f_step g rest kn md
  end.

(** Old implies new, and previous targets keep their model. *)
Lemma mvp_env_okb_n_of_r22 decls : mvp_env_okb_n_r22 (orc := orc) ncs decls -> mvp_env_okb_n decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  move=> /andP [h1 h2]. rewrite (IH h2) andb_true_r.
  by rewrite /mvp_block_okb_n_r22 h1.
Qed.

Lemma genv_checked_n_r22_eq decls : mvp_env_okb_n_r22 (orc := orc) ncs decls ->
  genv_checked_n decls = genv_checked_n_r22 (orc := orc) ncs decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; [reflexivity| |].
  - cbn. intros h. now rewrite (IH h).
  - cbn. move=> /andP [h1 h2]. rewrite (IH h2).
    have e : mvp_block_okb_n_r22 (orc := orc) ncs rest kn md = true by exact h1.
    rewrite e. reflexivity.
Qed.

Theorem nested_env_model_n {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn [mvp_env_okb_n genv_checked_n snoc] in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (mvp_block_okb_n_r22 (orc := orc) ncs rest kn md) eqn:hr.
    + exact (nested_block_n_r22 (orc := orc) ncs univs rest kn md _ hu hrest hfresh IH hud hon hr).
    + cbn in hblk.
      exact (nested_k_step (orc := NestedMvpInfer.mvp_orc_fas orc) ncs univs rest kn md _
               (hup := NestedMvpInfer.mvp_up_fas_sound _ hup) hu hrest hfresh IH hud hon hblk).
Qed.

(** The run 21/22 links, restated at the run 23 gate. *)
Lemma mvp_env_okb_n_of_r20 decls : mvp_env_okb_n_r20 (orc := orc) ncs decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r22 _ (mvp_env_okb_n_r22_of_r20 _ _ h)). Qed.

Lemma mvp_env_okb_n_of_x decls : mvp_env_okb_x (orc := orc) decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r22 _ (mvp_env_okb_n_r22_of_x _ _ h)). Qed.

Lemma mvp_env_okb_n_of_x_r18 decls : mvp_env_okb_x_r18 (orc := orc) decls -> mvp_env_okb_n decls.
Proof. intros h. exact (mvp_env_okb_n_of_r22 _ (mvp_env_okb_n_r22_of_x_r18 _ _ h)). Qed.

Lemma genv_checked_n_x decls : mvp_env_okb_x_r18 (orc := orc) decls -> genv_checked_n decls = genv_checked decls.
Proof.
  intros h. rewrite (genv_checked_n_r22_eq _ (mvp_env_okb_n_r22_of_x_r18 _ _ h)).
  exact (genv_checked_n_r22_x _ _ h).
Qed.
End NormalizingR23.

(** * Run 24: the run 23 gate, frozen

    Run 24 adds one certificate constructor, [nc_upind] (FAS [conv_up_Ind]
    as a normalization step, [NestedMvpUpInd]), read by [mvp_nred] only
    under the run 23 switch [mvp_nirr].  The text of the gate above is
    unchanged; what changed is the certificate language.  The run 23 gate is
    therefore the gate above on the run 23 tables, those without
    [nc_upind] ([NestedMvpNorm.mvp_nc_r23]), with the same interpretation. *)
Section FrozenR23.
Context {orc : NestedMvpInfer.mvp_orc} (ncs : list (term × mvp_nc)).

Definition mvp_ncs_r23 : bool := forallb (fun p => mvp_nc_r23 p.2) ncs.

Definition mvp_env_okb_n_r23 (decls : global_declarations) : bool :=
  mvp_ncs_r23 && mvp_env_okb_n (orc := orc) ncs decls.

Definition genv_checked_n_r23 (decls : global_declarations) : genv := genv_checked_n (orc := orc) ncs decls.

Lemma mvp_env_okb_n_of_r23 decls : mvp_env_okb_n_r23 decls -> mvp_env_okb_n (orc := orc) ncs decls.
Proof. by move=> /andP [_ h]. Qed.

Lemma genv_checked_n_r23_eq decls : mvp_env_okb_n_r23 decls ->
  genv_checked_n (orc := orc) ncs decls = genv_checked_n_r23 decls.
Proof. reflexivity. Qed.

Theorem nested_env_model_n_r23 {cf : checker_flags} univs retro decls {hup : NestedMvpInfer.mvp_up_sound univs.2} :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb_n_r23 decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked_n_r23 decls).
Proof.
  intros e hu hd haf h. exact (nested_env_model_n (orc := orc) ncs univs retro decls e hu hd haf (mvp_env_okb_n_of_r23 _ h)).
Qed.

(** The run 22 gate is inside the run 23 one on run 23 tables. *)
Lemma mvp_env_okb_n_r23_of_r22 decls : mvp_ncs_r23 -> mvp_env_okb_n_r22 (orc := orc) ncs decls -> mvp_env_okb_n_r23 decls.
Proof. move=> h1 h2. by rewrite /mvp_env_okb_n_r23 h1 (mvp_env_okb_n_of_r22 _ _ h2). Qed.
End FrozenR23.

(** The decidable instance of the normalizing gate: [mvp_env_okb_u] with the
    certificate table [ncs], untrusted like [pairs] and [tbl] (a certificate
    is replayed where it is used). *)
Definition mvp_env_okb_nu (Σ : global_env) (pairs : list (Sort.t × Sort.t))
  (tbl : list (term × term × NestedMvpInfer.mvp_ctrace)) (ncs : list (term × mvp_nc)) : bool :=
  mvp_env_okb_n (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) ncs Σ.(declarations).

(** Everything accepted by [mvp_env_okb_u] is accepted by [mvp_env_okb_nu],
    with the same interpretation. *)
Lemma mvp_env_okb_nu_of_u Σ pairs tbl ncs : mvp_env_okb_u Σ pairs tbl -> mvp_env_okb_nu Σ pairs tbl ncs.
Proof. exact (mvp_env_okb_n_of_x _ _). Qed.

(** Run 19: restated at the run 18 extended gate (see [genv_checked_n_x]). *)
Lemma genv_checked_nu_u Σ pairs tbl ncs :
  mvp_env_okb_x_r18 (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) Σ.(declarations) ->
  genv_checked_n (orc := NestedMvpInfer.mvp_orc_memo (global_constraints Σ) pairs tbl) ncs Σ.(declarations)
  = genv_checked Σ.(declarations).
Proof. exact (genv_checked_n_x _ _). Qed.
End ModelNestedEnv.
