(* Distributed under the terms of the MIT license. *)
(** * Route (b1): an explicit compiler for MVP nested sources

    [mvp_compile Σ kn target md] compiles a nested source block [md] (named
    [kn], declared after [Σ]) into the mutual target block of
    [NestedMutualDeclarations.v], named [target]:

    - every source body becomes an original body; its fields are renamed
      [kn ↦ target];
    - every distinct nested occurrence [tInd (C,i) u args] of the source
      (the arguments lowered to the parameter context and renamed) gets one
      copy of every body of the container [C]; the occurrence becomes a
      reference to the copy of body [i];
    - a copy field is the container field with the container parameters
      replaced by the occurrence arguments ([subst (List.rev args) q]),
      recursive container references becoming copy references
      ([mvp_classify] mirrors [ModelNestedBlockRealization.classify_field]).

    No reduction, no typing: the compiler is a total function.  Its
    correctness with respect to the M5 certificate [nested_copy_certb] and
    [nested_mvp_targetb] is proved in [NestedMvpCompileCorrect.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm.
From MetaRocq.SetModel Require NestedMvpZeta.
From Stdlib Require Import ssreflect ssrbool.

(** Run 29 (S2/S3, coordinator decision (b)): the properties of the widened
    recogniser [mvp_inner_occ_u] and of the dispatchers [mvp_inner_occ_h],
    [mvp_lam_inner_occ_h], [mvp_inner_x_h] of [NestedMvpIContainer] that the
    compiler proofs use (stated here, next to their uses, so that
    [NestedMvpIContainer] compiles as fast as before). *)
Lemma mvp_inner_occ_u_occ Σ kn a : mvp_inner_occ_u Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  destruct a; try discriminate. cbn [mvp_inner_occ_u].
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [_ /negbTE h]. cbn. by rw h andb_false_r.
Qed.

Lemma mvp_inner_occ_u_not_key Σ kn a : mvp_inner_occ_u Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  intros h. have ho := mvp_inner_occ_u_occ _ _ _ h. move: h ho.
  rw /mvp_key_arg /nested_arg. destruct a; try discriminate. cbn [mvp_inner_occ_u].
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. intros _ ho.
  rw ho /= ek /=. reflexivity.
Qed.

Lemma mvp_inner_occ_u_inv Σ kn ind u args : mvp_inner_occ_u Σ kn (tInd ind u args) = true ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ idecl.(ind_indices) = [] /\
    #|args| = cdecl.(ind_npars) /\
    forallb (fun x => mvp_ux_arg kn x || mvp_key_arg kn x || mvp_inner_x_u Σ kn x) args = true /\
    negb (forallb (no_ind_occ kn) args) = true.
Proof.
  cbn [mvp_inner_occ_u]. intros h. apply andb_prop in h as [_ h]. revert h.
  destruct (lookup_global Σ (inductive_mind ind)) as [[|cdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies cdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
  intros h.
  apply andb_prop in h as [h h5]. apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3].
  apply andb_prop in h as [_ h2].
  exists cdecl, idecl. split; [reflexivity|]. split; [exact hb|]. split; [|split; [|split; [exact h4|exact h5]]].
  - revert h2. destruct (ind_indices idecl); [reflexivity|discriminate].
  - apply Nat.eqb_eq. exact h3.
Qed.

Lemma mvp_lam_inner_occ_u_inv Σ kn a : mvp_lam_inner_occ_u Σ kn a = true ->
  exists na sA sS A S t, a = tLambda na sA sS A S t /\ no_ind_occ kn A = true /\ closedn 0 A = true /\
    mvp_inner_occ_u Σ kn t = true.
Proof.
  destruct a; try discriminate. cbn. move=> /andP [/andP [h1 h2] h3]. by eexists _, _, _, _, _, _.
Qed.

Lemma mvp_lam_inner_occ_u_not Σ kn a : mvp_lam_inner_occ_u Σ kn a = true -> mvp_inner_occ_u Σ kn a = false.
Proof. destruct a; try discriminate. reflexivity. Qed.

Lemma mvp_inner_x_u_occ Σ kn a : mvp_inner_x_u Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  rw /mvp_inner_x_u. destruct (mvp_inner_occ_u Σ kn a) eqn:e; [intros _; exact (mvp_inner_occ_u_occ _ _ _ e)|].
  cbn [orb]. intros h. destruct (mvp_lam_inner_occ_u_inv _ _ _ h) as (na & sA & sS & A & S & t & -> & _ & _ & ht).
  cbn. by rw (mvp_inner_occ_u_occ _ _ _ ht) !andb_false_r.
Qed.

Lemma mvp_inner_x_u_not_key Σ kn a : mvp_inner_x_u Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  rw /mvp_inner_x_u. destruct (mvp_inner_occ_u Σ kn a) eqn:e; [intros _; exact (mvp_inner_occ_u_not_key _ _ _ e)|].
  cbn [orb]. intros h. have ho := mvp_inner_x_u_occ Σ kn a. rw /mvp_inner_x_u e h in ho. specialize (ho eq_refl).
  destruct (mvp_lam_inner_occ_u_inv _ _ _ h) as (na & sA & sS & A & S & t & -> & _ & _ & ht).
  rw /mvp_key_arg /nested_arg ho /= !orb_false_r.
  move: ht. destruct t; try discriminate. cbn [mvp_inner_occ_u].
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. intros _. cbn.
  by rw ek /= andb_false_r.
Qed.

Lemma no_ind_occ_strip_up kn a : no_ind_occ kn (mvp_strip_up a) = false -> no_ind_occ kn a = false.
Proof. induction a; cbn [mvp_strip_up]; try (intros h; exact h). cbn [no_ind_occ]. exact IHa. Qed.

(** Run 49 (route G): the same properties for the flag-free recogniser
    [mvp_inner_occ_g] (an inner occurrence one of whose arguments may be a
    lambda over a lifted inner occurrence). *)
Lemma mvp_inner_occ_g_occ Σ kn a : mvp_inner_occ_g Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  destruct a; try discriminate. rw /mvp_inner_occ_g.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [_ /negbTE h]. cbn. by rw h andb_false_r.
Qed.

Lemma mvp_inner_occ_g_not_key Σ kn a : mvp_inner_occ_g Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  intros h. have ho := mvp_inner_occ_g_occ _ _ _ h. move: h ho.
  rw /mvp_key_arg /nested_arg. destruct a; try discriminate. rw /mvp_inner_occ_g.
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. intros _ ho.
  rw ho /= ek /=. reflexivity.
Qed.

Lemma mvp_inner_occ_g_inv Σ kn ind u args : mvp_inner_occ_g Σ kn (tInd ind u args) = true ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ idecl.(ind_indices) = [] /\
    #|args| = cdecl.(ind_npars) /\
    forallb (fun x => if mvp_ux_arg kn x || mvp_key_arg kn x || mvp_inner_x_u Σ kn x then true
                      else mvp_lam_up_inner_u Σ kn x) args = true /\
    negb (forallb (no_ind_occ kn) args) = true.
Proof.
  rw /mvp_inner_occ_g. intros h. apply andb_prop in h as [_ h]. revert h.
  destruct (lookup_global Σ (inductive_mind ind)) as [[|cdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies cdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
  intros h.
  apply andb_prop in h as [h h5]. apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3].
  apply andb_prop in h as [_ h2].
  exists cdecl, idecl. split; [reflexivity|]. split; [exact hb|]. split; [|split; [|split; [exact h4|exact h5]]].
  - revert h2. destruct (ind_indices idecl); [reflexivity|discriminate].
  - apply Nat.eqb_eq. exact h3.
Qed.

(** A lambda over a lifted inner occurrence is an opaque lambda key. *)
Lemma mvp_lam_up_inner_u_opq Σ kn a : mvp_lam_up_inner_u Σ kn a = true -> mvp_opq_arg kn a = true.
Proof.
  destruct a; try discriminate. cbn [mvp_lam_up_inner_u]. move=> /andP [/andP [h1 _] h3].
  rw /mvp_opq_arg /mvp_opq_arg_p h1. move: h3. rw /mvp_up_inner_u.
  destruct (mvp_noup a3); [discriminate|]. intros h3.
  by rw (no_ind_occ_strip_up _ _ (mvp_inner_occ_u_occ _ _ _ h3)) orb_true_r.
Qed.

Section KXH.
Context {hxf : mvp_hxf}.

Lemma mvp_sw_gsw_off : mvp_sw = false -> mvp_gsw = false.
Proof. rw /mvp_gsw /mvp_lsw. by move=> ->. Qed.

(** Run 49: the three cases of the dispatcher [mvp_inner_occ_h]. *)
Lemma mvp_inner_occ_h_cases Σ kn a : mvp_inner_occ_h Σ kn a = true ->
  (mvp_sw = true /\ mvp_inner_occ_u Σ kn a = true) \/ (mvp_gsw = true /\ mvp_inner_occ_g Σ kn a = true) \/
  (mvp_sw = false /\ mvp_inner_occ Σ kn a = true).
Proof.
  rw /mvp_inner_occ_c /mvp_inner_occ_b. destruct mvp_gsw eqn:hg.
  - rw (mvp_lsw_sw (mvp_gsw_lsw hg)). destruct (mvp_inner_occ_u Σ kn a); [by left|by right; left].
  - destruct mvp_sw; [by left|by right; right].
Qed.

Lemma mvp_inner_occ_h_tInd Σ kn a : mvp_inner_occ_h Σ kn a = true -> exists ind u args, a = tInd ind u args.
Proof.
  rw /mvp_inner_occ_c /mvp_inner_occ_b. destruct mvp_gsw, mvp_sw; destruct a; try discriminate; intros _; eauto.
Qed.

Lemma mvp_inner_occ_h_goff Σ kn a : mvp_gsw = false -> mvp_inner_occ_h Σ kn a = mvp_inner_occ_b mvp_sw Σ kn a.
Proof. rw /mvp_inner_occ_c. by move=> ->. Qed.

Lemma mvp_inner_occ_h_off Σ kn a : mvp_ux = false -> mvp_inner_occ_h Σ kn a = mvp_inner_occ Σ kn a.
Proof. rw /mvp_inner_occ_c /mvp_gsw /mvp_lsw /mvp_sw /mvp_inner_occ_b. move=> ->. by rw andb_false_r. Qed.
Lemma mvp_lam_inner_occ_h_off Σ kn a : mvp_ux = false -> mvp_lam_inner_occ_h Σ kn a = mvp_lam_inner_occ Σ kn a.
Proof. rw /mvp_sw /mvp_lam_inner_occ_b. move=> ->. by rw andb_false_r. Qed.

Lemma mvp_inner_occ_h_occ Σ kn a : mvp_inner_occ_h Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  move=> /mvp_inner_occ_h_cases [[_ h]|[[_ h]|[_ h]]];
    [exact (mvp_inner_occ_u_occ _ _ _ h)|exact (mvp_inner_occ_g_occ _ _ _ h)|exact (mvp_inner_occ_occ _ _ _ h)].
Qed.

Lemma mvp_inner_occ_h_not_key Σ kn a : mvp_inner_occ_h Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  move=> /mvp_inner_occ_h_cases [[_ h]|[[_ h]|[_ h]]];
    [exact (mvp_inner_occ_u_not_key _ _ _ h)|exact (mvp_inner_occ_g_not_key _ _ _ h)|exact (mvp_inner_occ_not_key _ _ _ h)].
Qed.

Lemma mvp_inner_occ_h_inv Σ kn ind u args : mvp_inner_occ_h Σ kn (tInd ind u args) = true ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ idecl.(ind_indices) = [] /\
    #|args| = cdecl.(ind_npars).
Proof.
  move=> /mvp_inner_occ_h_cases [[_ h]|[[_ h]|[_ h]]].
  - destruct (mvp_inner_occ_u_inv _ _ _ _ _ h) as (cdecl & idecl & h1 & h2 & h3 & h4 & _). by exists cdecl, idecl.
  - destruct (mvp_inner_occ_g_inv _ _ _ _ _ h) as (cdecl & idecl & h1 & h2 & h3 & h4 & _). by exists cdecl, idecl.
  - destruct (mvp_inner_occ_inv _ _ _ _ _ h) as (cdecl & idecl & h1 & h2 & h3 & h4 & _). by exists cdecl, idecl.
Qed.

Lemma mvp_lam_inner_occ_h_inv Σ kn a : mvp_lam_inner_occ_h Σ kn a = true ->
  exists na sA sS A S t, a = tLambda na sA sS A S t /\ no_ind_occ kn A = true /\ closedn 0 A = true /\
    mvp_inner_occ_h Σ kn t = true.
Proof.
  rw /mvp_lam_inner_occ_b. destruct mvp_sw eqn:hs.
  - intros h. destruct (mvp_lam_inner_occ_u_inv _ _ _ h) as (na & sA & sS & A & S & t & -> & h1 & h2 & h3).
    do 6 eexists. split; [reflexivity|]. split; [exact h1|]. split; [exact h2|].
    rw /mvp_inner_occ_c /mvp_inner_occ_b h3. by destruct mvp_gsw.
  - rw /mvp_inner_occ_c (mvp_sw_gsw_off hs). apply mvp_lam_inner_occ_inv.
Qed.

Lemma mvp_lam_inner_occ_h_not Σ kn a : mvp_lam_inner_occ_h Σ kn a = true -> mvp_inner_occ_h Σ kn a = false.
Proof.
  rw /mvp_lam_inner_occ_b /mvp_inner_occ_c /mvp_inner_occ_b.
  destruct a; (destruct mvp_gsw, mvp_sw; try discriminate; reflexivity).
Qed.

(** The widened inner occurrence is an occurrence (at [mvp_kx && mvp_ux],
    through [mvp_keys_up]). *)
Lemma mvp_inner_occ_g_iocc Σ kn a : mvp_gsw = true -> mvp_inner_occ_g Σ kn a = true -> mvp_iocc Σ kn a = true.
Proof.
  intros hg. have eu := mvp_lsw_sw (mvp_gsw_lsw hg). rw /mvp_sw in eu.
  destruct a; try discriminate. intros h.
  destruct (mvp_inner_occ_g_inv _ _ _ _ _ h) as (cdecl & idecl & hl & hb & hi & hn & ha & hno).
  move: h. rw /mvp_inner_occ_g hl hb.
  move=> /andP [hne /andP [/andP [/andP [/andP [hc _] _] _] _]].
  rw /mvp_iocc hne hl hb hc hi /= -hn Nat.add_0_r Nat.eqb_refl firstn_all skipn_all /= andb_true_r.
  move/andP: eu => [ek eu].
  apply (mvp_key_args_ok_up _ _ _ ek eu). rw /mvp_keys_up hno /=.
  apply forallb_forall => x hx. move: (proj1 (forallb_forall _ _) ha x hx).
  destruct (mvp_ux_arg kn x || mvp_key_arg kn x || mvp_inner_x_u Σ kn x) eqn:e3.
  - intros _. move: e3 => /orP [/orP [h1|h1]|h1].
    + by rw h1 !orb_true_r.
    + by rw (mvp_key_arg_x_of _ _ _ h1).
    + by rw h1 orb_true_r.
  - intros h1. rw /mvp_key_arg_x (mvp_lam_up_inner_u_opq _ _ _ h1). by rw !orb_true_r.
Qed.

Lemma mvp_inner_occ_h_iocc Σ kn a : mvp_inner_occ_h Σ kn a = true -> mvp_iocc Σ kn a = true.
Proof.
  move=> /mvp_inner_occ_h_cases [[eu h]|[[hg h]|[_ h]]];
    [|exact (mvp_inner_occ_g_iocc _ _ _ hg h)|exact (mvp_inner_occ_iocc _ _ _ h)].
  rw /mvp_sw in eu. move: h.
  destruct a; try discriminate. intros h.
  destruct (mvp_inner_occ_u_inv _ _ _ _ _ h) as (cdecl & idecl & hl & hb & hi & hn & ha & hno).
  move: h. cbn [mvp_inner_occ_u]. rw hl hb.
  move=> /andP [hne /andP [/andP [/andP [/andP [hc _] _] _] _]].
  rw /mvp_iocc hne hl hb hc hi /= -hn Nat.add_0_r Nat.eqb_refl firstn_all skipn_all /= andb_true_r.
  move/andP: eu => [ek eu].
  apply (mvp_key_args_ok_up _ _ _ ek eu). rw /mvp_keys_up hno /=.
  apply forallb_forall => x hx. move: (proj1 (forallb_forall _ _) ha x hx).
  move=> /orP [/orP [h1|h1]|h1].
  - by rw h1 !orb_true_r.
  - by rw (mvp_key_arg_x_of _ _ _ h1).
  - by rw h1 orb_true_r.
Qed.


Lemma mvp_inner_x_h_occ Σ kn a : mvp_inner_x_h Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  rw /mvp_inner_x_c /mvp_inner_occ_c /mvp_inner_occ_b /mvp_lam_inner_occ_b. destruct mvp_gsw eqn:hg.
  - rw (mvp_lsw_sw (mvp_gsw_lsw hg)). destruct (mvp_inner_occ_u Σ kn a) eqn:eu.
    + intros _. exact (mvp_inner_occ_u_occ _ _ _ eu).
    + destruct (mvp_inner_occ_g Σ kn a) eqn:eg; [intros _; exact (mvp_inner_occ_g_occ _ _ _ eg)|].
      cbn [orb]. intros h. apply (mvp_inner_x_u_occ Σ). by rw /mvp_inner_x_u eu h.
  - destruct mvp_sw; [exact (mvp_inner_x_u_occ Σ kn a)|exact (mvp_inner_x_occ Σ kn a)].
Qed.

Lemma mvp_inner_x_h_not_key Σ kn a : mvp_inner_x_h Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  rw /mvp_inner_x_c /mvp_inner_occ_c /mvp_inner_occ_b /mvp_lam_inner_occ_b. destruct mvp_gsw eqn:hg.
  - rw (mvp_lsw_sw (mvp_gsw_lsw hg)). destruct (mvp_inner_occ_u Σ kn a) eqn:eu.
    + intros _. exact (mvp_inner_occ_u_not_key _ _ _ eu).
    + destruct (mvp_inner_occ_g Σ kn a) eqn:eg; [intros _; exact (mvp_inner_occ_g_not_key _ _ _ eg)|].
      cbn [orb]. intros h. apply (mvp_inner_x_u_not_key Σ). by rw /mvp_inner_x_u eu h.
  - destruct mvp_sw; [exact (mvp_inner_x_u_not_key Σ kn a)|exact (mvp_inner_x_not_key Σ kn a)].
Qed.

Lemma mvp_inner_x_h_rel Σ kn i : mvp_inner_x_h Σ kn (tRel i) = false.
Proof. rw /mvp_inner_x_c /mvp_inner_occ_c /mvp_inner_occ_b /mvp_lam_inner_occ_b. by destruct mvp_gsw, mvp_sw. Qed.

(** Run 37 (D1): the arguments read by the [tUp] arm of [mvp_inner_view]
    (a statement-level predicate, not used by any gate text). *)
Definition mvp_upl_occ_h Σ kn (a : term) : bool :=
  if mvp_lsw then (if mvp_noup a then false else mvp_inner_occ_h Σ kn (mvp_strip_up a)) else false.

Lemma mvp_upl_occ_h_off Σ kn a : mvp_lx = false -> mvp_upl_occ_h Σ kn a = false.
Proof. rw /mvp_upl_occ_h. move=> hl. by rw (mvp_lsw_off hl). Qed.

Lemma mvp_upl_occ_h_tUp {A} Σ kn s s' b (x y : A) : mvp_upl_occ_h Σ kn (tUp s s' b) = false ->
  (if mvp_lsw then (if mvp_inner_occ_h Σ kn (mvp_strip_up (tUp s s' b)) then x else y) else y) = y.
Proof. rw /mvp_upl_occ_h. cbn [mvp_noup negb]. case: mvp_lsw; [|reflexivity]. by move=> ->. Qed.

Lemma mvp_upl_occ_h_noup Σ kn a : mvp_noup a = true -> mvp_upl_occ_h Σ kn a = false.
Proof. rw /mvp_upl_occ_h. move=> ->. by case: mvp_lsw. Qed.

Lemma mvp_upl_occ_h_inv Σ kn a : mvp_upl_occ_h Σ kn a = true ->
  mvp_lsw = true /\ mvp_noup a = false /\ mvp_inner_occ_h Σ kn (mvp_strip_up a) = true.
Proof. rw /mvp_upl_occ_h. case: mvp_lsw; [|discriminate]. by case: (mvp_noup a). Qed.

Lemma mvp_upl_occ_h_occ Σ kn a : mvp_upl_occ_h Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  move=> /mvp_upl_occ_h_inv [_ [_ h]]. apply no_ind_occ_strip_up. exact (mvp_inner_occ_h_occ _ _ _ h).
Qed.

Lemma mvp_upl_occ_h_x Σ kn a : mvp_upl_occ_h Σ kn a = true -> mvp_inner_x_h Σ kn a = false.
Proof.
  move=> /mvp_upl_occ_h_inv [_ [h _]]. destruct a; try discriminate.
  rw /mvp_inner_x_c /mvp_inner_occ_c /mvp_inner_occ_b /mvp_lam_inner_occ_b. by destruct mvp_gsw, mvp_sw.
Qed.

Lemma mvp_upl_occ_h_not_key Σ kn a : mvp_upl_occ_h Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  intros h. have ho := mvp_upl_occ_h_occ _ _ _ h. move: (mvp_upl_occ_h_inv _ _ _ h) => [_ [hu _]].
  destruct a; try discriminate. rw /mvp_key_arg /nested_arg /direct_occ ho. reflexivity.
Qed.

(** Run 49 (route G): the arguments read by the lambda-over-lift arm of
    [mvp_inner_view] (a statement-level predicate, not used by any gate
    text; the arm itself reads [mvp_gsw] and the flag-free recogniser
    [mvp_lam_up_inner_u]). *)
Definition mvp_lamup_occ_h Σ kn (a : term) : bool := if mvp_gsw then mvp_lam_up_inner_u Σ kn a else false.

Lemma mvp_lamup_occ_h_off Σ kn a : mvp_gx = false -> mvp_lamup_occ_h Σ kn a = false.
Proof. rw /mvp_lamup_occ_h. move=> hg. by rw (mvp_gsw_off hg). Qed.

Lemma mvp_lamup_occ_h_loff Σ kn a : mvp_lx = false -> mvp_lamup_occ_h Σ kn a = false.
Proof. rw /mvp_lamup_occ_h /mvp_gsw. move=> hl. by rw (mvp_lsw_off hl). Qed.

Lemma mvp_lamup_occ_h_inv Σ kn a : mvp_lamup_occ_h Σ kn a = true ->
  mvp_gsw = true /\ exists na sA sS A B t, a = tLambda na sA sS A B t /\ no_ind_occ kn A = true /\ closedn 0 A = true /\
    mvp_noup t = false /\ mvp_inner_occ_h Σ kn (mvp_strip_up t) = true.
Proof.
  rw /mvp_lamup_occ_h. destruct mvp_gsw eqn:hg; [|discriminate]. intros h. split; [reflexivity|].
  destruct a; try discriminate. cbn [mvp_lam_up_inner_u] in h. move/andP: h => [/andP [h1 h2] h3].
  rw /mvp_up_inner_u in h3. destruct (mvp_noup a3) eqn:hn; [discriminate|].
  do 6 eexists. split; [reflexivity|]. repeat split; try assumption.
  by rw /mvp_inner_occ_c h3.
Qed.

Lemma mvp_lamup_occ_h_occ Σ kn a : mvp_lamup_occ_h Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  intros h0. destruct (mvp_lamup_occ_h_inv _ _ _ h0) as [_ (na & sA & sS & A & B & t & -> & _ & _ & _ & ht)].
  cbn [no_ind_occ]. by rw (no_ind_occ_strip_up _ _ (mvp_inner_occ_h_occ _ _ _ ht)) !andb_false_r.
Qed.

Lemma mvp_lamup_occ_h_x Σ kn a : mvp_lamup_occ_h Σ kn a = true -> mvp_inner_x_h Σ kn a = false.
Proof.
  intros h0. destruct (mvp_lamup_occ_h_inv _ _ _ h0) as [_ (na & sA & sS & A & B & t & -> & _ & _ & hn & _)].
  rw /mvp_inner_x_c /mvp_inner_occ_c /mvp_inner_occ_b /mvp_lam_inner_occ_b.
  destruct t; try discriminate. by destruct mvp_gsw, mvp_sw; cbn; rw ?andb_false_r.
Qed.

Lemma mvp_lamup_occ_h_upl Σ kn a : mvp_lamup_occ_h Σ kn a = true -> mvp_upl_occ_h Σ kn a = false.
Proof.
  intros h0. destruct (mvp_lamup_occ_h_inv _ _ _ h0) as [_ (na & sA & sS & A & B & t & -> & _)]. apply mvp_upl_occ_h_noup. reflexivity.
Qed.

Lemma mvp_lamup_occ_h_not_key Σ kn a : mvp_lamup_occ_h Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  intros h. have ho := mvp_lamup_occ_h_occ _ _ _ h.
  destruct (mvp_lamup_occ_h_inv _ _ _ h) as [_ (na & sA & sS & A & B & t & e & _ & _ & hn & ht)]. subst a.
  have hk := mvp_inner_occ_h_not_key _ _ _ ht. rw /mvp_key_arg /nested_arg in hk.
  destruct (direct_occ kn (mvp_strip_up t)) eqn:hd; [discriminate|].
  rw /mvp_key_arg /nested_arg ho. destruct t; try discriminate.
  cbn [direct_occ lam_occ_arg rel_occ_arg orb andb]. rw hd. cbn. by rw ?andb_false_r.
Qed.

(** Run 49: the arguments read by the two later arms of [mvp_inner_view]
    (the lifted one of run 37 and the lambda-over-lift one of run 49).  A
    statement-level predicate, not used by any gate text; the lemmas stated
    off it ([.. = false]) keep their run 37 statements. *)
Definition mvp_up_occ_h Σ kn (a : term) : bool := if mvp_upl_occ_h Σ kn a then true else mvp_lamup_occ_h Σ kn a.

Lemma mvp_up_occ_h_off Σ kn a : mvp_lx = false -> mvp_up_occ_h Σ kn a = false.
Proof.
  rw /mvp_up_occ_h /mvp_lamup_occ_h /mvp_gsw. move=> hl. by rw (mvp_upl_occ_h_off _ _ _ hl) (mvp_lsw_off hl).
Qed.

Lemma mvp_up_occ_h_goff Σ kn a : mvp_gx = false -> mvp_up_occ_h Σ kn a = mvp_upl_occ_h Σ kn a.
Proof. rw /mvp_up_occ_h. move=> hg. rw (mvp_lamup_occ_h_off _ _ _ hg). by destruct mvp_upl_occ_h. Qed.

Lemma mvp_up_occ_h_split Σ kn a : mvp_up_occ_h Σ kn a = false ->
  mvp_upl_occ_h Σ kn a = false /\ mvp_lamup_occ_h Σ kn a = false.
Proof. rw /mvp_up_occ_h. by destruct mvp_upl_occ_h. Qed.

Lemma mvp_up_occ_h_join Σ kn a : mvp_upl_occ_h Σ kn a = false -> mvp_lamup_occ_h Σ kn a = false ->
  mvp_up_occ_h Σ kn a = false.
Proof. rw /mvp_up_occ_h. by move=> -> ->. Qed.

Lemma mvp_up_occ_h_of_upl Σ kn a : mvp_upl_occ_h Σ kn a = true -> mvp_up_occ_h Σ kn a = true.
Proof. rw /mvp_up_occ_h. by move=> ->. Qed.

Lemma mvp_up_occ_h_of_lamup Σ kn a : mvp_lamup_occ_h Σ kn a = true -> mvp_up_occ_h Σ kn a = true.
Proof. rw /mvp_up_occ_h. move=> ->. by destruct mvp_upl_occ_h. Qed.

Lemma mvp_up_occ_h_tUp {A} Σ kn s s' b (x y : A) : mvp_up_occ_h Σ kn (tUp s s' b) = false ->
  (if mvp_lsw then (if mvp_inner_occ_h Σ kn (mvp_strip_up (tUp s s' b)) then x else y) else y) = y.
Proof. move=> /mvp_up_occ_h_split [h _]. exact (mvp_upl_occ_h_tUp _ _ _ _ _ _ _ h). Qed.

(** Run 49: off the predicate, the lambda-over-lift arm is dead. *)
Lemma mvp_up_occ_h_lam {A} Σ kn na sA sS T B b (c : bool) (x y : A) : mvp_up_occ_h Σ kn (tLambda na sA sS T B b) = false ->
  (if mvp_gsw then (if mvp_lam_up_inner_u Σ kn (tLambda na sA sS T B b) && c then x else y) else y) = y.
Proof.
  move=> /mvp_up_occ_h_split [_ h]. move: h. rw /mvp_lamup_occ_h. case: mvp_gsw; [|reflexivity]. by move=> ->.
Qed.

Lemma mvp_up_occ_h_noup Σ kn a : mvp_noup a = true -> mvp_up_occ_h Σ kn a = mvp_lamup_occ_h Σ kn a.
Proof. rw /mvp_up_occ_h. move=> h. by rw (mvp_upl_occ_h_noup _ _ _ h). Qed.

Lemma mvp_up_occ_h_rel Σ kn i : mvp_up_occ_h Σ kn (tRel i) = false.
Proof. rw (mvp_up_occ_h_noup _ _ (tRel i) eq_refl) /mvp_lamup_occ_h. by destruct mvp_gsw. Qed.

Lemma mvp_up_occ_h_inv Σ kn a : mvp_up_occ_h Σ kn a = true ->
  (mvp_lsw = true /\ mvp_noup a = false /\ mvp_inner_occ_h Σ kn (mvp_strip_up a) = true) \/
  mvp_lamup_occ_h Σ kn a = true.
Proof.
  rw /mvp_up_occ_h. destruct (mvp_upl_occ_h Σ kn a) eqn:e; [|by right].
  intros _. left. exact (mvp_upl_occ_h_inv _ _ _ e).
Qed.

Lemma mvp_up_occ_h_occ Σ kn a : mvp_up_occ_h Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  rw /mvp_up_occ_h. destruct (mvp_upl_occ_h Σ kn a) eqn:e;
    [intros _; exact (mvp_upl_occ_h_occ _ _ _ e)|exact (mvp_lamup_occ_h_occ _ _ _)].
Qed.

Lemma mvp_up_occ_h_x Σ kn a : mvp_up_occ_h Σ kn a = true -> mvp_inner_x_h Σ kn a = false.
Proof.
  rw /mvp_up_occ_h. destruct (mvp_upl_occ_h Σ kn a) eqn:e;
    [intros _; exact (mvp_upl_occ_h_x _ _ _ e)|exact (mvp_lamup_occ_h_x _ _ _)].
Qed.

Lemma mvp_up_occ_h_not_key Σ kn a : mvp_up_occ_h Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  rw /mvp_up_occ_h. destruct (mvp_upl_occ_h Σ kn a) eqn:e;
    [intros _; exact (mvp_upl_occ_h_not_key _ _ _ e)|exact (mvp_lamup_occ_h_not_key _ _ _)].
Qed.

End KXH.

(** Run 30 (loose end of run 29): the frozen compiler texts ([_s4] and
    earlier) read the dispatchers [_h].  At every flag instance other than
    [mvp_hkcux_on] the switch is [false] and each dispatcher IS the old
    recogniser; the proofs evaluate the switch and the three-line
    dispatchers only.  So at these instances a frozen text reads, at every
    occurrence of a dispatcher, the recogniser it read before run 29. *)
Lemma mvp_sw_hx_off : @mvp_sw mvp_hx_off = false. Proof. reflexivity. Qed.
Lemma mvp_sw_hx_on : @mvp_sw mvp_hx_on = false. Proof. reflexivity. Qed.
Lemma mvp_sw_hkx_on : @mvp_sw mvp_hkx_on = false. Proof. reflexivity. Qed.
Lemma mvp_sw_hkcx_on : @mvp_sw mvp_hkcx_on = false. Proof. reflexivity. Qed.
Lemma mvp_sw_hkcux_on : @mvp_sw mvp_hkcux_on = true. Proof. reflexivity. Qed.
Lemma mvp_sw_hkcusx_on : @mvp_sw mvp_hkcusx_on = true. Proof. reflexivity. Qed.
(** Run 30: the S2 switch is off at every instance of run 29 and before,
    [mvp_hkcux_on] included, and on only at [mvp_hkcusx_on]. *)
Lemma mvp_ssw_hx_off : @mvp_ssw mvp_hx_off = false. Proof. reflexivity. Qed.
Lemma mvp_ssw_hx_on : @mvp_ssw mvp_hx_on = false. Proof. reflexivity. Qed.
Lemma mvp_ssw_hkx_on : @mvp_ssw mvp_hkx_on = false. Proof. reflexivity. Qed.
Lemma mvp_ssw_hkcx_on : @mvp_ssw mvp_hkcx_on = false. Proof. reflexivity. Qed.
Lemma mvp_ssw_hkcux_on : @mvp_ssw mvp_hkcux_on = false. Proof. reflexivity. Qed.
Lemma mvp_ssw_hkcusx_on : @mvp_ssw mvp_hkcusx_on = true. Proof. reflexivity. Qed.
Lemma mvp_ssw_sw {hxf : mvp_hxf} : mvp_sw = false -> mvp_ssw = false.
Proof. rw /mvp_ssw. intros ->. reflexivity. Qed.

Lemma mvp_inner_occ_b_false Σ kn a : mvp_inner_occ_b false Σ kn a = mvp_inner_occ Σ kn a.
Proof. reflexivity. Qed.
Lemma mvp_lam_inner_occ_b_false Σ kn a : mvp_lam_inner_occ_b false Σ kn a = mvp_lam_inner_occ Σ kn a.
Proof. reflexivity. Qed.
Lemma mvp_inner_x_b_false Σ kn a : mvp_inner_x_b false Σ kn a = mvp_inner_x Σ kn a.
Proof. reflexivity. Qed.

Section KXHsw.
Context {hxf : mvp_hxf} (hsw : mvp_sw = false).
Lemma mvp_inner_occ_h_sw Σ kn a : mvp_inner_occ_h Σ kn a = mvp_inner_occ Σ kn a.
Proof. rw /mvp_inner_occ_c /mvp_gsw /mvp_lsw hsw. reflexivity. Qed.
Lemma mvp_lam_inner_occ_h_sw Σ kn a : mvp_lam_inner_occ_h Σ kn a = mvp_lam_inner_occ Σ kn a.
Proof. rw hsw. reflexivity. Qed.
Lemma mvp_inner_x_h_sw Σ kn a : mvp_inner_x_h Σ kn a = mvp_inner_x Σ kn a.
Proof. rw /mvp_inner_x_c /mvp_inner_occ_c /mvp_gsw /mvp_lsw hsw. reflexivity. Qed.
End KXHsw.

Lemma mvp_inner_occ_h_hx_off Σ kn a : mvp_inner_occ_c (@mvp_sw mvp_hx_off) (@mvp_gsw mvp_hx_off) Σ kn a = mvp_inner_occ Σ kn a.
Proof. exact (mvp_inner_occ_h_sw mvp_sw_hx_off Σ kn a). Qed.
Lemma mvp_inner_occ_h_hx_on Σ kn a : mvp_inner_occ_c (@mvp_sw mvp_hx_on) (@mvp_gsw mvp_hx_on) Σ kn a = mvp_inner_occ Σ kn a.
Proof. exact (mvp_inner_occ_h_sw mvp_sw_hx_on Σ kn a). Qed.
Lemma mvp_inner_occ_h_hkx_on Σ kn a : mvp_inner_occ_c (@mvp_sw mvp_hkx_on) (@mvp_gsw mvp_hkx_on) Σ kn a = mvp_inner_occ Σ kn a.
Proof. exact (mvp_inner_occ_h_sw mvp_sw_hkx_on Σ kn a). Qed.
Lemma mvp_inner_occ_h_hkcx_on Σ kn a : mvp_inner_occ_c (@mvp_sw mvp_hkcx_on) (@mvp_gsw mvp_hkcx_on) Σ kn a = mvp_inner_occ Σ kn a.
Proof. exact (mvp_inner_occ_h_sw mvp_sw_hkcx_on Σ kn a). Qed.
Lemma mvp_lam_inner_occ_h_hx_off Σ kn a : mvp_lam_inner_occ_b (@mvp_sw mvp_hx_off) Σ kn a = mvp_lam_inner_occ Σ kn a.
Proof. exact (mvp_lam_inner_occ_h_sw mvp_sw_hx_off Σ kn a). Qed.
Lemma mvp_lam_inner_occ_h_hx_on Σ kn a : mvp_lam_inner_occ_b (@mvp_sw mvp_hx_on) Σ kn a = mvp_lam_inner_occ Σ kn a.
Proof. exact (mvp_lam_inner_occ_h_sw mvp_sw_hx_on Σ kn a). Qed.
Lemma mvp_lam_inner_occ_h_hkx_on Σ kn a : mvp_lam_inner_occ_b (@mvp_sw mvp_hkx_on) Σ kn a = mvp_lam_inner_occ Σ kn a.
Proof. exact (mvp_lam_inner_occ_h_sw mvp_sw_hkx_on Σ kn a). Qed.
Lemma mvp_lam_inner_occ_h_hkcx_on Σ kn a : mvp_lam_inner_occ_b (@mvp_sw mvp_hkcx_on) Σ kn a = mvp_lam_inner_occ Σ kn a.
Proof. exact (mvp_lam_inner_occ_h_sw mvp_sw_hkcx_on Σ kn a). Qed.
Lemma mvp_inner_x_h_hx_off Σ kn a : mvp_inner_x_c (@mvp_sw mvp_hx_off) (@mvp_gsw mvp_hx_off) Σ kn a = mvp_inner_x Σ kn a.
Proof. exact (mvp_inner_x_h_sw mvp_sw_hx_off Σ kn a). Qed.
Lemma mvp_inner_x_h_hx_on Σ kn a : mvp_inner_x_c (@mvp_sw mvp_hx_on) (@mvp_gsw mvp_hx_on) Σ kn a = mvp_inner_x Σ kn a.
Proof. exact (mvp_inner_x_h_sw mvp_sw_hx_on Σ kn a). Qed.
Lemma mvp_inner_x_h_hkx_on Σ kn a : mvp_inner_x_c (@mvp_sw mvp_hkx_on) (@mvp_gsw mvp_hkx_on) Σ kn a = mvp_inner_x Σ kn a.
Proof. exact (mvp_inner_x_h_sw mvp_sw_hkx_on Σ kn a). Qed.
Lemma mvp_inner_x_h_hkcx_on Σ kn a : mvp_inner_x_c (@mvp_sw mvp_hkcx_on) (@mvp_gsw mvp_hkcx_on) Σ kn a = mvp_inner_x Σ kn a.
Proof. exact (mvp_inner_x_h_sw mvp_sw_hkcx_on Σ kn a). Qed.

(** The canonical parameter references at depth [depth] (as
    [ModelNestedContainerRealization.container_args]). *)
Definition mvp_params_at (n depth : nat) : list term := map (fun p => tRel (depth + (n - S p))) (seq 0 n).

(** A small, functor-free sufficient condition for model well-scopedness
    ([wfm (fun _ => true) k], see [mvp_wf_wfm]): used for the closed
    domain of a β-field. *)
Fixpoint mvp_wf (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => mvp_wf k A && mvp_wf (S k) B
  | tInd _ _ args => forallb (mvp_wf k) args
  | _ => false
  end.

(** G6 (A): a recognised β-field.  After substitution of a lambda key
    argument [fun _ : A => tInd (target, j) ...] for a container parameter
    [P], a field [Π ȳ. P x] becomes a product spine ending in a β-redex
    whose lambda body is a [target] reference; [mvp_beta] returns its
    β-reduct [Π ȳ. tInd (target, j) ...].  Nothing else is reduced: keys
    without lambda arguments never mention [target] under a lambda. *)
Fixpoint mvp_beta1 (target : kername) (t : term) : option term :=
  match t with
  | tProd na s1 s2 B T => option_map (tProd na s1 s2 B) (mvp_beta1 target T)
  | tApp _ _ _ _ _ (tLambda _ _ _ _ _ (tInd ind u pars)) x =>
    if ind.(inductive_mind) == target then Some (subst1 x 0 (tInd ind u pars)) else None
  | _ => None
  end.

(** G7c-3: multi-argument β-fields.  After substitution of a lambda
    telescope key argument [fun x1 .. xn => tInd (target, j) ...] a field
    [Π ȳ. P a1 .. an] ends in an application spine of [n] arguments whose
    head is a telescope of exactly [n] lambdas over a [target] reference;
    [mvp_beta] returns [Π ȳ. (tInd (target, j) ...){an .. a1}].
    [mvp_app_spine t acc] is the head of [t] and its applications
    (codomain sort, domain, argument), innermost first, before [acc];
    [mvp_lam_body n t] is the body of [t] under [n] lambdas.  The
    single-argument [mvp_beta1] (the pre-G7c-3 [mvp_beta]) is the case
    [n = 1] ([mvp_beta_of1]). *)
Fixpoint mvp_app_spine (t : term) (acc : list ((sort × term) × term)) : term × list ((sort × term) × term) :=
  match t with
  | tApp _ _ sB A _ f x => mvp_app_spine f ((sB, A, x) :: acc)
  | _ => (t, acc)
  end.

Fixpoint mvp_lam_body (n : nat) (t : term) : option term :=
  match n with
  | 0 => Some t
  | S n => match t with tLambda _ _ _ _ _ b => mvp_lam_body n b | _ => None end
  end.

Definition mvp_head (t : term) : term := (mvp_app_spine t []).1.
Definition mvp_args (t : term) : list ((sort × term) × term) := (mvp_app_spine t []).2.
(** The simultaneous substitution of the arguments of a spine. *)
Definition mvp_args_subst (args : list ((sort × term) × term)) : list term := List.rev (map snd args).

(** The β-step before E2 stage 3 (the body of the telescope is the block
    itself); kept as a reference, see [mvp_beta_of_s2]. *)
Definition mvp_beta_leaf_s2 (target : kername) (t : term) : option term :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some (tInd ind u pars) =>
    if ind.(inductive_mind) == target then Some (subst (mvp_args_subst (mvp_args t)) 0 (tInd ind u pars)) else None
  | _ => None
  end.

Fixpoint mvp_beta_s2 (target : kername) (t : term) : option term :=
  match t with
  | tProd na s1 s2 B T => option_map (tProd na s1 s2 B) (mvp_beta_s2 target T)
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf_s2 target t
  | _ => None
  end.

(** E2 stage 3 (K1): the body of the telescope is the block under outer
    lifts, [fun x1 .. xn => tUp b a (tInd (target, j) ...)]; the β-step drops
    the lifts, the reduct is the bare occurrence (typed at the source sort
    [b] of the innermost lift, [mvp_beta_src]). *)
Definition mvp_beta_leaf (target : kername) (t : term) : option term :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b =>
    match mvp_strip_up b with
    | tInd ind u pars =>
      if ind.(inductive_mind) == target then Some (subst (mvp_args_subst (mvp_args t)) 0 (tInd ind u pars)) else None
    | _ => None
    end
  | None => None
  end.

Fixpoint mvp_beta (target : kername) (t : term) : option term :=
  match t with
  | tProd na s1 s2 B T => option_map (tProd na s1 s2 B) (mvp_beta target T)
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf target t
  | _ => None
  end.

(** The sort of the reduct of a β-field whose key body is lifted: only for
    an application at top level (no product above it). *)
Definition mvp_beta_src (target : kername) (t : term) : option sort :=
  match t with
  | tApp _ _ _ _ _ _ _ =>
    match mvp_lam_body #|mvp_args t| (mvp_head t) with
    | Some b =>
      match mvp_strip_up b with
      | tInd ind _ _ => if ind.(inductive_mind) == target then mvp_up_src b else None
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.

Lemma mvp_beta_leaf_of_s2 target t t' : mvp_beta_leaf_s2 target t = Some t' -> mvp_beta_leaf target t = Some t'.
Proof.
  rw /mvp_beta_leaf_s2 /mvp_beta_leaf. destruct (mvp_lam_body _ _) as [[]|]; try discriminate.
  cbn [mvp_strip_up]. exact id.
Qed.

Lemma mvp_beta_of_s2 target t t' : mvp_beta_s2 target t = Some t' -> mvp_beta target t = Some t'.
Proof.
  induction t in t' |- *; try discriminate.
  - cbn. destruct (mvp_beta_s2 target t2) as [b|]; [|discriminate]. intros e. rw (IHt2 b eq_refl). exact e.
  - cbn [mvp_beta_s2 mvp_beta]. apply mvp_beta_leaf_of_s2.
Qed.

Lemma mvp_beta_s2_of1 target t t' : mvp_beta1 target t = Some t' -> mvp_beta_s2 target t = Some t'.
Proof.
  induction t in t' |- *; try discriminate.
  - cbn. destruct (mvp_beta1 target t2) as [b|]; [|discriminate]. intros e. rw (IHt2 b eq_refl). exact e.
  - cbn [mvp_beta1]. destruct t3; try discriminate. destruct t3_3; try discriminate. intros e. exact e.
Qed.

Lemma mvp_beta_of1 target t t' : mvp_beta1 target t = Some t' -> mvp_beta target t = Some t'.
Proof. intros h. exact (mvp_beta_of_s2 _ _ _ (mvp_beta_s2_of1 _ _ _ h)). Qed.

(** A lifted β-field is one of the new β-step only. *)
Lemma mvp_beta_src_some target t s : mvp_beta_src target t = Some s ->
  mvp_beta_s2 target t = None /\ exists t', mvp_beta target t = Some t'.
Proof.
  destruct t; try discriminate. cbn [mvp_beta_src mvp_beta_s2 mvp_beta]. rw /mvp_beta_leaf_s2 /mvp_beta_leaf.
  destruct (mvp_lam_body _ _) as [b|]; [|discriminate].
  destruct b; try discriminate.
  - cbn [mvp_strip_up]. destruct (mvp_strip_up b) eqn:eb; try discriminate.
    destruct (inductive_mind ind == target); [|discriminate]. intros _. split; [reflexivity|]. by eexists.
  - cbn [mvp_strip_up mvp_up_src]. by destruct (inductive_mind ind == target).
Qed.

Lemma mvp_beta_src_none_s2 target t : mvp_beta_s2 target t = None -> mvp_beta_src target t = None ->
  match t with tProd _ _ _ _ _ => True | _ => mvp_beta target t = None end.
Proof.
  destruct t; try (intros; exact I); try reflexivity.
  cbn [mvp_beta_src mvp_beta_s2 mvp_beta]. rw /mvp_beta_leaf_s2 /mvp_beta_leaf.
  destruct (mvp_lam_body _ _) as [b|]; [|reflexivity].
  destruct b; try reflexivity.
  - cbn [mvp_strip_up mvp_up_src]. destruct (mvp_strip_up b) eqn:eb; try reflexivity.
    destruct (inductive_mind ind == target); [|reflexivity]. intros _. discriminate.
  - cbn [mvp_strip_up]. exact (fun h _ => h).
Qed.

Definition mvp_beta_or (target : kername) (t : term) : term :=
  match mvp_beta target t with Some t' => t' | None => t end.

(** The decidable side condition of a β-field: the application and the
    lambda are relevant, the lambda domain [A] is closed and is the
    application domain, and the argument [x] is either a variable bound by
    one of the spine's own products whose domain is syntactically [A]
    ([doms] lists the domains, innermost first), or accepted by the oracle
    [xok x A] (closed and checked against [A], see [mvp_xokb]).
    [mvp_beta_okb1] is the pre-G7c-3 single-argument check. *)
Fixpoint mvp_beta_okb1 (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match t with
  | tProd _ _ _ B T => mvp_beta_okb1 aok xok (B :: doms) T
  | tApp _ _ sB A _ (tLambda _ _ sB' A' _ (tInd _ _ _)) x =>
    negb (Sort.is_propositional sB) && negb (Sort.is_propositional sB') && (A == A') && aok A &&
    match x with
    | tRel i => (nth_error doms i == Some A) || xok x A
    | _ => xok x A
    end
  | _ => true
  end.

(** G7c-3: the same condition for every argument of the spine (the
    domains are closed, so the same [doms] serves every argument). *)
Definition mvp_beta_argb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term)
  (sB sB' : sort) (A A' x : term) : bool :=
  negb (Sort.is_propositional sB) && negb (Sort.is_propositional sB') && (A == A') && aok A &&
  match x with
  | tRel i => (nth_error doms i == Some A) || xok x A
  | _ => xok x A
  end.

Fixpoint mvp_beta_argsb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term)
  (l : term) (args : list ((sort × term) × term)) {struct args} : bool :=
  match args with
  | [] => true
  | (sB, A, x) :: args =>
    match l with
    | tLambda _ _ sB' A' _ body => mvp_beta_argb aok xok doms sB sB' A A' x && mvp_beta_argsb aok xok doms body args
    | _ => false
    end
  end.

Definition mvp_beta_leaf_okb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b =>
    match mvp_strip_up b with
    | tInd _ _ _ => mvp_beta_argsb aok xok doms (mvp_head t) (mvp_args t)
    | _ => true
    end
  | None => true
  end.

Fixpoint mvp_beta_okb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match t with
  | tProd _ _ _ B T => mvp_beta_okb aok xok (B :: doms) T
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf_okb aok xok doms t
  | _ => true
  end.

(** On a single-argument β-field the two conditions agree. *)
Lemma mvp_beta_okb_of1 target aok xok t : forall doms t', mvp_beta1 target t = Some t' ->
  mvp_beta_okb aok xok doms t = mvp_beta_okb1 aok xok doms t.
Proof.
  induction t; intros doms t'; try discriminate.
  - cbn. destruct (mvp_beta1 target t2) as [b|] eqn:e; [|discriminate]. intros _. exact (IHt2 _ b eq_refl).
  - cbn [mvp_beta1]. destruct t3; try discriminate. destruct t3_3; try discriminate. intros _.
    cbn. rw /mvp_beta_argb andb_true_r. reflexivity.
Qed.

(** E2 stage 3 (K1): the side condition before stage 3 (the body of the
    telescope is the block itself), kept as a reference; the two agree on a
    field reduced by the previous β-step. *)
Definition mvp_beta_leaf_okb_s2 (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some (tInd _ _ _) => mvp_beta_argsb aok xok doms (mvp_head t) (mvp_args t)
  | _ => true
  end.

Fixpoint mvp_beta_okb_s2 (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match t with
  | tProd _ _ _ B T => mvp_beta_okb_s2 aok xok (B :: doms) T
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf_okb_s2 aok xok doms t
  | _ => true
  end.

Lemma mvp_beta_okb_of_s2 target aok xok t : forall doms t', mvp_beta_s2 target t = Some t' ->
  mvp_beta_okb aok xok doms t = mvp_beta_okb_s2 aok xok doms t.
Proof.
  induction t; intros doms t'; try discriminate.
  - cbn. destruct (mvp_beta_s2 target t2) as [b|] eqn:e; [|discriminate]. intros _. exact (IHt2 _ b eq_refl).
  - cbn [mvp_beta_s2 mvp_beta_okb mvp_beta_okb_s2]. rw /mvp_beta_leaf_s2 /mvp_beta_leaf_okb /mvp_beta_leaf_okb_s2.
    destruct (mvp_lam_body _ _) as [[]|]; try discriminate. reflexivity.
Qed.

(** Spine lemmas. *)
Lemma mvp_app_spine_acc t : forall acc,
  mvp_app_spine t acc = ((mvp_app_spine t []).1, (mvp_app_spine t []).2 ++ acc).
Proof.
  induction t; intros acc; try reflexivity. cbn [mvp_app_spine]. rw IHt3 (IHt3 [_]). cbn [fst snd].
  by rw -app_assoc.
Qed.

Lemma mvp_head_tApp na sA sB A B f x : mvp_head (tApp na sA sB A B f x) = mvp_head f.
Proof. rw /mvp_head. cbn [mvp_app_spine]. by rw mvp_app_spine_acc. Qed.

Lemma mvp_args_tApp na sA sB A B f x : mvp_args (tApp na sA sB A B f x) = mvp_args f ++ [(sB, A, x)].
Proof. rw /mvp_args. cbn [mvp_app_spine]. by rw mvp_app_spine_acc. Qed.

(** A predicate inherited by the function and the argument of an
    application holds of the head and of every argument of a spine. *)
Lemma mvp_app_spine_all (P : term -> bool) t :
  (forall na sA sB A B f x, P (tApp na sA sB A B f x) -> P f /\ P x) ->
  P t -> P (mvp_head t) /\ forallb (fun a => P a.2) (mvp_args t).
Proof.
  intros hP. induction t; intros h; try (split; [exact h|reflexivity]).
  rw mvp_head_tApp mvp_args_tApp forallb_app. destruct (hP _ _ _ _ _ _ _ h) as [hf hx].
  destruct (IHt3 hf) as [h1 h2]. split; [exact h1|]. rw h2. cbn. by rw hx.
Qed.

Lemma mvp_args_subst_length args : #|mvp_args_subst args| = #|args|.
Proof. by rw /mvp_args_subst List.length_rev length_map. Qed.

Lemma mvp_beta_leaf_inv target t t' : mvp_beta_leaf target t = Some t' ->
  ∑ b ind u pars, (mvp_lam_body #|mvp_args t| (mvp_head t) = Some b) × (mvp_strip_up b = tInd ind u pars) ×
    (ind.(inductive_mind) = target) × (t' = subst (mvp_args_subst (mvp_args t)) 0 (tInd ind u pars)).
Proof.
  rw /mvp_beta_leaf. destruct (mvp_lam_body _ _) as [b|] eqn:e; try discriminate.
  destruct (mvp_strip_up b) eqn:eb; try discriminate.
  destruct (inductive_mind ind == target) eqn:hk; [|discriminate]. intros [= <-].
  exists b, ind, ui, args. repeat split; [exact eb|exact (eqb_eq _ _ hk)].
Qed.

Lemma mvp_beta_leaf_okb_inv aok xok doms t b ind u pars :
  mvp_lam_body #|mvp_args t| (mvp_head t) = Some b -> mvp_strip_up b = tInd ind u pars ->
  mvp_beta_leaf_okb aok xok doms t = mvp_beta_argsb aok xok doms (mvp_head t) (mvp_args t).
Proof. intros e eb. by rw /mvp_beta_leaf_okb e eb. Qed.

(** Terms as field views: references to the original bodies of [target]
    become [nfv_recursive], products ending in such a reference become
    [nfv_product]; everything else is retained. *)
Fixpoint mvp_view_of_term (target : kername) (u : Instance.t) (t : term) : nested_field_view :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == target) && (ui == u) then nfv_recursive ind.(inductive_ind) args
    else nfv_constant t
  | tProd na sA sB A B =>
    if no_ind_occ target A then
      match mvp_view_of_term target u B with
      | nfv_constant _ => nfv_constant t
      | v => nfv_product na sA sB A v
      end
    else nfv_constant t
  | _ => nfv_constant t
  end.

(** ** G7c-3 invariance of the compiler

    The spine [mvp_beta] extends the single-redex [mvp_beta1]
    ([mvp_beta_of1]).  A term reduced by [mvp_beta] mentions the target
    ([mvp_beta_occ]) and is read as a constant view ([mvp_beta_view]); hence a
    copy field reduced by [mvp_beta] and not by [mvp_beta1] had an invalid view
    before G7c-3 ([mvp_beta_new_invalid] in NestedMvpTarget.v), and on valid
    old views the reduction used by the compiler is the old one
    ([mvp_beta_or_of1], [mvp_beta_or_valid1]). *)
Definition mvp_beta_or1 (target : kername) (t : term) : term :=
  match mvp_beta1 target t with Some t' => t' | None => t end.
Definition mvp_beta_or_s2 (target : kername) (t : term) : term :=
  match mvp_beta_s2 target t with Some t' => t' | None => t end.

Lemma mvp_beta_or_of_s2 target t : (mvp_beta_s2 target t = None -> mvp_beta target t = None) ->
  mvp_beta_or target t = mvp_beta_or_s2 target t.
Proof.
  intros h. rw /mvp_beta_or /mvp_beta_or_s2. destruct (mvp_beta_s2 target t) eqn:e1.
  - by rw (mvp_beta_of_s2 _ _ _ e1).
  - by rw (h eq_refl).
Qed.

Lemma mvp_lam_body_occ target m : forall l b ind u pars, mvp_lam_body m l = Some b ->
  mvp_strip_up b = tInd ind u pars -> ind.(inductive_mind) = target -> no_ind_occ target l = false.
Proof.
  induction m as [|m IH]; intros l b ind u pars h eb e; cbn in h.
  - injection h as ->. rw -mvp_strip_up_occ eb. cbn. by rw e eqb_refl.
  - destruct l; try discriminate. cbn. by rw (IH _ _ _ _ _ h eb e) andb_false_r.
Qed.

Lemma mvp_head_occ target t : no_ind_occ target (mvp_head t) = false -> no_ind_occ target t = false.
Proof.
  induction t; try (intros h; exact h). rw mvp_head_tApp. intros h. cbn. by rw (IHt3 h).
Qed.

Lemma mvp_beta_occ target t : forall t', mvp_beta target t = Some t' -> no_ind_occ target t = false.
Proof.
  induction t; intros t' h; cbn [mvp_beta] in h; try discriminate.
  - destruct (mvp_beta target t2) eqn:e; [|discriminate]. cbn. by rw (IHt2 _ eq_refl) andb_false_r.
  - destruct (mvp_beta_leaf_inv _ _ _ h) as (b & ind & u & pars & hl & hb & hk & _).
    apply mvp_head_occ. exact (mvp_lam_body_occ target _ _ _ _ _ _ hl hb hk).
Qed.

Lemma mvp_beta_view target u t : forall t', mvp_beta target t = Some t' ->
  mvp_view_of_term target u t = nfv_constant t.
Proof.
  induction t; intros t' h; cbn [mvp_beta] in h; try discriminate.
  - destruct (mvp_beta target t2) eqn:e; [|discriminate]. cbn [mvp_view_of_term].
    rw (IHt2 _ eq_refl). by destruct (no_ind_occ target t1).
  - reflexivity.
Qed.

Lemma mvp_beta_or_of1 target t : (mvp_beta1 target t = None -> mvp_beta target t = None) ->
  mvp_beta_or target t = mvp_beta_or1 target t.
Proof.
  intros h. rw /mvp_beta_or /mvp_beta_or1. destruct (mvp_beta1 target t) eqn:e1.
  - by rw (mvp_beta_of1 _ _ _ e1).
  - by rw (h eq_refl).
Qed.

(** The view denotes the term back. *)
Lemma mvp_view_of_term_target target u originals t :
  nested_field_target target u originals (mvp_view_of_term target u t) = t.
Proof.
  induction t; cbn; try reflexivity.
  - destruct (no_ind_occ target t1); [|reflexivity].
    destruct (mvp_view_of_term target u t2) eqn:e; cbn; try reflexivity; now rw -IHt2.
  - destruct (eqb_spec (inductive_mind ind) target) as [e|]; cbn; [|reflexivity].
    destruct (eqb_spec ui u) as [->|]; cbn; [|reflexivity].
    destruct ind; cbn in *; now subst.
Qed.

(** Heads of a product spine name [target] only below index [o]. *)
Fixpoint mvp_spine_below (target : kername) (o : nat) (t : term) : bool :=
  match t with
  | tInd ind _ _ => negb (ind.(inductive_mind) == target) || (ind.(inductive_ind) <? o)
  | tProd _ _ _ _ B => mvp_spine_below target o B
  | _ => true
  end.

Lemma mvp_spine_below_lift target o n k t :
  mvp_spine_below target o (lift n k t) = mvp_spine_below target o t.
Proof.
  induction t in k |- *; cbn; try reflexivity.
  apply IHt2.
Qed.

Lemma mvp_spine_below_subst target o σ k t :
  forallb (mvp_spine_below target o) σ -> no_ind_occ target t ->
  mvp_spine_below target o (subst σ k t).
Proof.
  intros hσ. induction t in k |- *; cbn; try reflexivity.
  - intros _. destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error σ (n - k)) eqn:e; [|reflexivity].
    rw mvp_spine_below_lift. exact (proj1 (forallb_forall _ _) hσ _ (nth_error_In _ _ e)).
  - move/andP=> [_ h]. exact (IHt2 _ h).
  - move/andP=> [h _]. apply/orP; left.
    destruct (eqb_spec (inductive_mind ind) target) as [e|]; [|reflexivity].
    rw e eqb_refl in h. discriminate.
Qed.

(** Classification of a container field (mirrors [classify_field]; G5:
    mirrors [classify_ifield] of [ModelNestedIndexedRealization.v]).  A
    recursive reference [tInd (C,b) uv (params ++ idx)] carries its index
    arguments [idx]; it must have exactly [n + nth b ics 0] arguments, where
    [ics] lists the number of indices of every container body
    ([mvp_icounts]).  For an index-free container ([nth b ics 0 = 0]) this is
    the former classification, with [idx = []]. *)
Inductive mvp_field_kind :=
| mk_rec (b : nat) (idx : list term)
| mk_pi (na : aname) (s1 s2 : sort) (X : term) (b : nat) (idx : list term)
| mk_fixed.

Definition mvp_icounts (cmd : mutual_inductive_body) : list nat := map (fun b => #|b.(ind_indices)|) cmd.(ind_bodies).

Definition mvp_uniform_rec (C : kername) (uv : Instance.t) (n : nat) (ics : list nat) (depth : nat) (t : term)
  : option (nat * list term) :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == C) && (ui == uv) && (firstn n args == mvp_params_at n depth) &&
       (#|args| == n + nth ind.(inductive_ind) ics 0)
    then Some (ind.(inductive_ind), skipn n args) else None
  | _ => None
  end.

Definition mvp_classify (C : kername) (uv : Instance.t) (n : nat) (ics : list nat) (depth : nat) (t : term)
  : mvp_field_kind :=
  match mvp_uniform_rec C uv n ics depth t with
  | Some (b, idx) => mk_rec b idx
  | None =>
    match t with
    | tProd na s1 s2 X B =>
      if Sort.is_propositional s2 then mk_fixed else
      match mvp_uniform_rec C uv n ics (S depth) B with
      | Some (b, idx) => mk_pi na s1 s2 X b idx
      | None => mk_fixed
      end
    | _ => mk_fixed
    end
  end.

(** ** G7e (E4, B13): the sort of a copy

    A capture becomes a field of every constructor of every copy of its
    key, so [check_ind_sorts] of the compiled block asks every capture sort
    to be below the sort of the copy.  [mvp_cap_sorts_okb] is the
    graph-free sufficient test of G6b (the capture sort is propositional,
    or [Set], or the container body's own sort): when it holds, the copy
    keeps the instantiated sort of the container body, as before G7e.
    Otherwise the copy is compiled at the supremum of that sort and the
    capture sorts ([mvp_sort_lift]), which dominates the captures by
    construction; no inequality is decided against the constraint graph. *)
Definition mvp_cap_sort_okb (s : sort) (nb : nested_binder) : bool :=
  Sort.is_propositional nb.(nb_sort) || (nb.(nb_sort) == Sort.type0) || (nb.(nb_sort) == s).

Definition mvp_cap_sorts_okb (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (mvp_cap_sort_okb bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies).

Definition mvp_sort_lift (caps : list nested_binder) (s : sort) : sort :=
  match s with
  | sType _ => fold_left (fun a nb => Sort.sup a nb.(nb_sort)) caps s
  | _ => s
  end.

Definition mvp_cap_sort (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) (s : sort) : sort :=
  if mvp_cap_sorts_okb caps ui cmd then s else mvp_sort_lift caps s.

Lemma mvp_cap_sort_id caps ui cmd s : mvp_cap_sorts_okb caps ui cmd = true -> mvp_cap_sort caps ui cmd s = s.
Proof. rw /mvp_cap_sort. now intros ->. Qed.

Lemma mvp_cap_sorts_okb_nil ui cmd : mvp_cap_sorts_okb [] ui cmd = true.
Proof. rw /mvp_cap_sorts_okb. now apply forallb_forall. Qed.

Lemma mvp_sort_lift_type caps u : exists u', mvp_sort_lift caps (sType u) = sType u'.
Proof.
  cbn. induction caps as [|nb caps IH] in u |- *; cbn; [now exists u|].
  destruct nb.(nb_sort) as [| |w]; cbn; apply IH.
Qed.

Lemma mvp_sort_lift_propositional caps s : Sort.is_propositional (mvp_sort_lift caps s) = Sort.is_propositional s.
Proof.
  destruct s as [| |u]; try reflexivity. destruct (mvp_sort_lift_type caps u) as [u' ->]. reflexivity.
Qed.

Lemma mvp_cap_sort_propositional caps ui cmd s :
  Sort.is_propositional (mvp_cap_sort caps ui cmd s) = Sort.is_propositional s.
Proof. rw /mvp_cap_sort. destruct mvp_cap_sorts_okb; [reflexivity|apply mvp_sort_lift_propositional]. Qed.

(** Replacing the sort annotation of a declaration. *)
Definition mvp_set_sort (s : sort) (d : context_decl) : context_decl :=
  {| decl_name := d.(decl_name); decl_body := d.(decl_body); decl_type := d.(decl_type); decl_sort := s |}.

Lemma mvp_set_sort_id d : mvp_set_sort d.(decl_sort) d = d.
Proof. now destruct d. Qed.

(** Run 16 (decision 3, ruling (i)): the copy-field certificate table.  An
    entry [(t, c)] says that a key-specialised fixed copy field [t] that the
    β recogniser does not reduce is read at its reduct [mvp_nred c t] (the
    certificate is replayed, nothing is trusted).  The table is a class so
    that it can be threaded like the oracle [mvp_orc]; the global instance
    is the EMPTY table, at which the compiler is convertible to the run 15
    compiler ([mvp_copy_field_m_nil]); every gate arm before run 16 uses it. *)
Class mvp_ftab := { mvp_ftl : list (term × mvp_nc) ; mvp_ftx : bool }.
#[global] Instance mvp_ft_nil : mvp_ftab | 100 := {| mvp_ftl := [] ; mvp_ftx := false |}.

(** Run 23 (ruling 1b): the table also carries the mode flag of the
    normalisation step [nc_iirr]; every table built before run 23 has it
    off, so its replay is unchanged ([mvp_nred_iirr_off]). *)
Definition mvp_ft_nfl {ft : mvp_ftab} : mvp_nfl := {| mvp_nirr := mvp_ftx |}.

(** Run 19 (coordinator ruling 1): the mode switch of the run 18 arms (the
    parameter-open hole arm [mvp_hole_arg_p_mb] and the table replay under
    the block parameters [mvp_tbl_dpredb]).  Threaded like [mvp_ftab]; the
    global instance is OFF, so every gate defined without an explicit
    [mvp_hxf] (the plain gate [mvp_env_okb] and every frozen gate) keeps its
    run 17 acceptance; only the [_x] / [_n] gates pass [mvp_hx_on]. *)
(* Run 21: the class [mvp_hxf] and its instances moved to
   [NestedMvpIContainer] (it now also carries the switch [mvp_kx] of the
   occurrence recogniser [mvp_iocc]). *)

Definition mvp_ftcert {ft : mvp_ftab} (t : term) : option mvp_nc :=
  option_map snd (find (fun p => p.1 == t) mvp_ftl).

Lemma mvp_ftcert_nil t : @mvp_ftcert mvp_ft_nil t = None.
Proof. reflexivity. Qed.

Section Compile.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_rename (k : kername) : kername := if k == kn then target else k.
Definition mvp_npars : nat := #|md.(ind_params)|.
Definition mvp_instance : Instance.t := Instance.of_level_instance (abstract_instance md.(ind_universes)).

(** Lowering a term of depth [q] (not mentioning the [q] innermost locals)
    to the parameter context. *)
Definition mvp_lower (q : nat) (t : term) : term := subst (repeat (tRel 0) q) 0 t.

(** An occurrence: container name, instance, arguments in the target
    parameter context. *)
Definition mvp_key : Type := kername * Instance.t * list term.

(** A genuine nested occurrence: a nested occurrence whose arguments
    mention the block (at least one direct argument).  A field whose type
    does not mention the block is a plain (fixed) field. *)
Definition mvp_genuine (t : term) : bool := mvp_iocc Σ kn t && negb (no_ind_occ kn t).

(** The position of the first genuine occurrence among the fields [T]
    (outermost first), [#|T|] if there is none. *)
Fixpoint mvp_first_occ (T : context) : nat :=
  match T with
  | [] => 0
  | d :: T => if mvp_genuine d.(decl_type) then 0 else S (mvp_first_occ T)
  end.

(** G5: the number of (uniform) parameters of the container of an
    occurrence; only these arguments form the key, the remaining ones are the
    occurrence's indices. *)
Definition mvp_ind_npars (ind : inductive) (args : list term) : nat :=
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl c) => c.(ind_npars)
  | _ => #|args|
  end.

(** The field at position [q] of a constructor whose first genuine
    occurrence is at position [g] is compiled to a copy iff it is a nested
    occurrence at or after [g].  Block-free fields before [g] (such as
    [n : nat] or [l : list nat]) stay fixed fields.  Block-free nested
    occurrences after [g] are still copied: a fixed field after a copy
    field would have to be typed in the context of the compiled fields,
    which needs typing strengthening (see [mvp_occ_orderb]). *)
(** ** G6b: captures

    An open key argument is a bare earlier field [tRel i] ([i < q]) of the
    constructor; the copy captures it.  The captured fields of an occurrence
    are listed in order of first use ([mvp_occ_captures]); the [j]-th one is
    [tRel j] in the abstracted key, which lives in the copy's context
    [params ,,, captures] (captures innermost, the parameters lifted over
    them).  Without captures, [mvp_abstract [] q] is [mvp_lower q]
    ([mvp_abstract_nil]).  A bare parameter key argument (rejected by
    [mvp_arg_okb]) would be abstracted like a capture; [mvp_caps_consistentb]
    rejects a block where two occurrences of a key disagree on captures. *)
Definition mvp_rel_var (q : nat) (a : term) : option nat :=
  match a with tRel i => if i <? q then Some i else None | _ => None end.

Fixpoint mvp_dedup_nat (l : list nat) : list nat :=
  match l with
  | [] => []
  | i :: l => i :: filter (fun j => negb (j =? i)) (mvp_dedup_nat l)
  end.

(** The pre-G7b-2 capture collection: the bare earlier fields among the
    key arguments, in order of first use. *)
Definition mvp_occ_captures_old (q : nat) (t : term) : list nat :=
  match t with
  | tInd ind u args =>
    mvp_dedup_nat (flat_map (fun a => match mvp_rel_var q a with Some i => [i] | None => [] end)
      (firstn (mvp_ind_npars ind args) args))
  | _ => []
  end.

(** The key-argument shape of the pre-G7b-2 dependency check: no earlier
    field at all, or a bare earlier field. *)
Definition mvp_key_dep_okb (q : nat) (a : term) : bool :=
  noccur_between 0 q a || match a with tRel j => j <? q | _ => false end.

(** G7b-2 (B9), design (c'): the captures of an occurrence are the old
    captures first (bare earlier fields, in order of first use), then every
    other earlier field that occurs free in some key argument (by
    increasing de Bruijn index).  So [i] is captured iff [i < q] and [i]
    occurs in some key argument ([mvp_occ_captures_spec]); on an occurrence
    whose key arguments all have the old shape [mvp_key_dep_okb] the list is
    the old one ([mvp_occ_captures_simple], the invariance lemma). *)
Definition mvp_key_freeb (keyargs : list term) (i : nat) : bool :=
  negb (forallb (noccur_between i 1) keyargs).

Definition mvp_occ_captures (q : nat) (t : term) : list nat :=
  match t with
  | tInd ind u args =>
    mvp_occ_captures_old q (tInd ind u args) ++
    filter (fun i => negb (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) &&
                     mvp_key_freeb (firstn (mvp_ind_npars ind args) args) i) (seq 0 q)
  | _ => []
  end.

Fixpoint mvp_cap_index (cs : list nat) (i : nat) : nat :=
  match cs with [] => 0 | j :: cs => if i =? j then 0 else S (mvp_cap_index cs i) end.

Definition mvp_abstract (cs : list nat) (q : nat) (t : term) : term :=
  subst (map (fun i => if existsb (Nat.eqb i) cs then tRel (mvp_cap_index cs i) else tRel 0) (seq 0 q)) 0
    (lift #|cs| q t).

Lemma mvp_abstract_nil q t : mvp_abstract [] q t = mvp_lower q t.
Proof.
  unfold mvp_abstract, mvp_lower. rw lift0_id. f_equal.
  have h : forall n, map (fun i => if existsb (Nat.eqb i) [] then tRel (mvp_cap_index [] i) else tRel 0) (seq n q) = repeat (tRel 0) q.
  { induction q as [|q IH]; intros n; cbn; [reflexivity|]. f_equal. apply IH. }
  apply h.
Qed.

Lemma mvp_forallb_firstn {A} (p : A -> bool) n (l : list A) : forallb p l -> forallb p (firstn n l).
Proof.
  induction l as [|x l IH] in n |- *; destruct n; try reflexivity. cbn. move/andP => [hx hl].
  by rw hx (IH _ hl).
Qed.

Lemma mvp_noccur_between_sub t : forall k n k' n', noccur_between k n t ->
  k <= k' -> k' + n' <= k + n -> noccur_between k' n' t.
Proof.
  induction t using term_forall_list_ind; simpl; intros k0 n0 k' n' h l1 l2;
    unfold test_predicate_k, test_branch_k, test_def in *; rtoProp; try solve_all.
  all: try (apply/negP; move/andP => [/Nat.leb_le a /Nat.ltb_lt b];
    move/negP: h; apply; apply/andP; split; [apply/Nat.leb_le|apply/Nat.ltb_lt]; lia).
  all: try (repeat split; solve_all; eauto with arith).
  all: move/orP: h => [/Nat.ltb_lt a|/Nat.leb_le a]; apply/orP; [left; apply/Nat.ltb_lt|right; apply/Nat.leb_le]; lia.
Qed.

Lemma mvp_filter_nil {A} (p : A -> bool) (l : list A) : (forall x, In x l -> p x = false) -> filter p l = [].
Proof.
  induction l as [|x l IH]; cbn; [reflexivity|]. intros h. rw (h x (or_introl eq_refl)). apply IH.
  intros y hy. apply h. now right.
Qed.

Lemma mvp_forallb_false {A} (p : A -> bool) (l : list A) : forallb p l = false -> exists x, In x l /\ p x = false.
Proof.
  induction l as [|x l IH]; cbn; [discriminate|]. destruct (p x) eqn:hx; cbn.
  - intros h. destruct (IH h) as [y [hy hp]]. exists y. split; [now right|exact hp].
  - intros _. exists x. split; [now left|exact hx].
Qed.

(** Capture-free occurrences (every key argument avoids the fields): no
    captures, abstraction is lowering. *)
Lemma mvp_occ_captures_old_nil q ind u args :
  forallb (noccur_between 0 q) (firstn (mvp_ind_npars ind args) args) -> mvp_occ_captures_old q (tInd ind u args) = [].
Proof.
  rw /mvp_occ_captures_old. generalize (firstn (mvp_ind_npars ind args) args) => l.
  intros h. suff e : flat_map (fun a => match mvp_rel_var q a with Some i => [i] | None => [] end) l = [] by rw e.
  move: h. induction l as [|a l IH]; cbn; [reflexivity|]. move/andP => [ha hl]. rw (IH hl) app_nil_r.
  destruct a; try reflexivity. rw /mvp_rel_var. destruct (Nat.ltb_spec n q) as [hn|hn]; [|reflexivity].
  exfalso. cbn in ha. apply Nat.leb_le in ha. lia.
Qed.

(** A capturing occurrence (old collection) has a bare field variable among
    its key arguments; the first captured field is one. *)
Lemma mvp_occ_captures_old_rel q ind u args cs i : mvp_occ_captures_old q (tInd ind u args) = i :: cs ->
  In (tRel i) (firstn (mvp_ind_npars ind args) args) /\ i < q.
Proof.
  rw /mvp_occ_captures_old. generalize (firstn (mvp_ind_npars ind args) args) => l.
  intros h.
  have hd : forall l' i cs, mvp_dedup_nat l' = i :: cs -> In i l'.
  { intros [|a l'] i' cs'; cbn; [discriminate|]. intros [= <- _]. now left. }
  apply hd in h. apply in_flat_map in h as (a & ha & hi).
  destruct a; try (cbn in hi; easy). unfold mvp_rel_var in hi.
  destruct (Nat.ltb_spec n q) as [hn|hn]; cbn in hi; [|easy]. destruct hi as [<-|[]]. auto.
Qed.

Lemma mvp_dedup_nat_in l i : In i (mvp_dedup_nat l) -> In i l.
Proof.
  induction l as [|a l IH]; cbn; [easy|]. intros [->|h]; [now left|right]. apply IH.
  exact (proj1 (proj1 (filter_In _ _ _) h)).
Qed.

Lemma mvp_dedup_nat_complete l i : In i l -> In i (mvp_dedup_nat l).
Proof.
  induction l as [|a l IH]; cbn; [easy|]. intros [->|h]; [now left|].
  destruct (Nat.eqb_spec i a) as [->|ne]; [now left|right]. apply filter_In. split; [exact (IH h)|].
  by apply negb_true_iff, Nat.eqb_neq.
Qed.

(** Every bare earlier field among the key arguments is captured. *)
Lemma mvp_occ_captures_old_complete q ind u args i : In (tRel i) (firstn (mvp_ind_npars ind args) args) -> i < q ->
  In i (mvp_occ_captures_old q (tInd ind u args)).
Proof.
  intros hin hlt. rw /mvp_occ_captures_old. apply mvp_dedup_nat_complete. apply in_flat_map. exists (tRel i).
  split; [exact hin|]. have hl : (i <? q) = true by apply Nat.ltb_lt.
  cbn in hl |- *. rw hl. now left.
Qed.

Lemma mvp_occ_captures_old_mem q ind u args i : In i (mvp_occ_captures_old q (tInd ind u args)) ->
  In (tRel i) (firstn (mvp_ind_npars ind args) args) /\ i < q.
Proof.
  rw /mvp_occ_captures_old. generalize (firstn (mvp_ind_npars ind args) args) => l.
  intros h. apply mvp_dedup_nat_in in h. apply in_flat_map in h as (a & ha & hi).
  destruct a; try (cbn in hi; easy). unfold mvp_rel_var in hi.
  destruct (Nat.ltb_spec n q) as [hn|hn]; cbn in hi; [|easy]. destruct hi as [<-|[]]. auto.
Qed.

Lemma mvp_occ_captures_eq q ind u args : mvp_occ_captures q (tInd ind u args) =
  mvp_occ_captures_old q (tInd ind u args) ++
  filter (fun i => negb (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) &&
                   mvp_key_freeb (firstn (mvp_ind_npars ind args) args) i) (seq 0 q).
Proof. reflexivity. Qed.

(** G7b-2: membership.  A field is captured iff it is an earlier field that
    occurs free in some key argument. *)
Lemma mvp_occ_captures_spec q ind u args i : In i (mvp_occ_captures q (tInd ind u args)) <->
  i < q /\ exists a, In a (firstn (mvp_ind_npars ind args) args) /\ noccur_between i 1 a = false.
Proof.
  rw mvp_occ_captures_eq in_app_iff filter_In in_seq. split.
  - intros [h|[hq h]].
    + destruct (mvp_occ_captures_old_mem _ _ _ _ _ h) as [hin hlt]. split; [exact hlt|].
      exists (tRel i). split; [exact hin|]. cbn [noccur_between].
      apply orb_false_iff. split; [apply Nat.ltb_ge; lia|apply Nat.leb_gt; lia].
    + split; [lia|]. move/andP: h => [_ h]. rw /mvp_key_freeb in h. apply negb_true_iff in h.
      exact (mvp_forallb_false _ _ h).
  - intros [hq [a [ha hn]]].
    destruct (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) eqn:he.
    + left. apply existsb_exists in he as [j [hj e]]. apply Nat.eqb_eq in e. now subst j.
    + right. split; [lia|]. cbn. rw /mvp_key_freeb. apply negb_true_iff.
      destruct (forallb (noccur_between i 1) (firstn (mvp_ind_npars ind args) args)) eqn:hf; [|reflexivity].
      rw (proj1 (forallb_forall _ _) hf a ha) in hn. discriminate.
Qed.

Lemma mvp_occ_captures_old_incl q t i : In i (mvp_occ_captures_old q t) -> In i (mvp_occ_captures q t).
Proof.
  destruct t; try (cbn; easy). rw mvp_occ_captures_eq in_app_iff. now left.
Qed.

(** G7b-2, invariance: on an occurrence whose key arguments all have the
    pre-G7b-2 shape (no earlier field, or a bare earlier field: what the
    dependency check [mvp_deps_okb] of every block accepted before G7b-2
    imposes) the capture list is the old one.  So the compiled target of
    every such block is unchanged. *)
Lemma mvp_occ_captures_simple q ind u args :
  forallb (mvp_key_dep_okb q) (firstn (mvp_ind_npars ind args) args) ->
  mvp_occ_captures q (tInd ind u args) = mvp_occ_captures_old q (tInd ind u args).
Proof.
  intros h. rw mvp_occ_captures_eq. rw mvp_filter_nil; [|by rw app_nil_r].
  intros i hi. apply in_seq in hi.
  destruct (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) eqn:he; [reflexivity|]. cbn.
  rw /mvp_key_freeb. apply negb_false_iff. apply forallb_forall. intros a ha.
  move: (proj1 (forallb_forall _ _) h a ha). rw /mvp_key_dep_okb. move/orP => [h0|h0].
  - apply (mvp_noccur_between_sub a 0 q i 1 h0); lia.
  - destruct a; try discriminate. apply Nat.ltb_lt in h0.
    destruct (Nat.eq_dec n i) as [->|ne].
    + exfalso. have hin := mvp_occ_captures_old_complete q ind u args i ha h0.
      have : existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args)) = true.
      { apply existsb_exists. exists i. split; [exact hin|apply Nat.eqb_refl]. }
      by rw he.
    + cbn [noccur_between]. apply orb_true_iff. destruct (Nat.ltb_spec n i); [now left|right]. apply Nat.leb_le. lia.
Qed.

Lemma mvp_occ_captures_nil q ind u args :
  forallb (noccur_between 0 q) (firstn (mvp_ind_npars ind args) args) -> mvp_occ_captures q (tInd ind u args) = [].
Proof.
  intros h. rw mvp_occ_captures_simple; [|exact (mvp_occ_captures_old_nil _ _ _ _ h)].
  refine (forallb_impl _ _ _ _ h). intros a _ ha. by rw /mvp_key_dep_okb ha.
Qed.

(** Every bare earlier field among the key arguments is captured. *)
Lemma mvp_occ_captures_complete q ind u args i : In (tRel i) (firstn (mvp_ind_npars ind args) args) -> i < q ->
  In i (mvp_occ_captures q (tInd ind u args)).
Proof. intros hin hlt. apply mvp_occ_captures_old_incl. exact (mvp_occ_captures_old_complete _ _ _ _ _ hin hlt). Qed.

Lemma mvp_abstract_rel cs q i : In i cs -> i < q -> mvp_abstract cs q (tRel i) = tRel (mvp_cap_index cs i).
Proof.
  intros hi hq. rw /mvp_abstract /=. destruct (Nat.leb_spec q i); [lia|].
  rw /= Nat.sub_0_r nth_error_map nth_error_seq.
  destruct (Nat.ltb_spec i q); [|lia]. cbn.
  have -> : existsb (Nat.eqb i) cs = true.
  { apply (proj2 (existsb_exists _ _)). exists i. split; [exact hi|apply Nat.eqb_refl]. }
  reflexivity.
Qed.

Lemma mvp_cap_index_le cs i : mvp_cap_index cs i <= #|cs|.
Proof. induction cs as [|j cs IH]; cbn; [lia|]. destruct (i =? j); lia. Qed.

Lemma mvp_abstract_closed cs q m a : closedn (q + m) a -> closedn (S (#|cs| + m)) (mvp_abstract cs q a).
Proof.
  intros h. rw /mvp_abstract. replace (S (#|cs| + m)) with (S (#|cs| + m) + 0) by lia. apply closedn_subst.
  - apply forallb_forall. intros x hx. apply in_map_iff in hx as [i [<- _]].
    pose proof (mvp_cap_index_le cs i). destruct existsb; cbn; [apply Nat.leb_le; lia|reflexivity].
  - rw length_map length_seq. eapply closed_upwards; [apply closedn_lift; exact h|lia].
Qed.

Lemma mvp_occ_captures_in q ind u args : forall cs, mvp_occ_captures q (tInd ind u args) = cs ->
  forall i, In i cs -> i < q.
Proof. intros cs <- i hi. exact (proj1 (proj1 (mvp_occ_captures_spec _ _ _ _ _) hi)). Qed.

(** The capture arguments passed to a copy at depth [d] (outermost first:
    the capture [tRel j] of the key is the field [tRel (d + j)]). *)
Definition mvp_cap_args (m d : nat) : list term := List.rev (map (fun j => tRel (d + j)) (seq 0 m)).

Lemma mvp_cap_args_noccur m d k n : k + n <= d -> forallb (noccur_between k n) (mvp_cap_args m d).
Proof.
  intros le. rw /mvp_cap_args forallb_rev forallb_map. apply forallb_forall. intros j _. cbn.
  apply orb_true_iff. right. apply Nat.leb_le. lia.
Qed.

Definition mvp_dummy_binder : nested_binder :=
  {| nb_name := {| binder_name := nAnon; binder_relevance := Relevant |}; nb_sort := Sort.type0; nb_type := tSort Sort.type0 |}.

(** The capture telescope of an occurrence at depth [q] among the fields
    [Tc] (outermost first): the type of the captured field [tRel i] (the
    field at position [q - 1 - i], lowered to the parameters, v1 requires it
    closed up to the parameters) lifted over the earlier capture binders;
    outermost first, i.e. the reverse of the order of first use. *)
Definition mvp_cap_binders (Tc : context) (q : nat) (cs : list nat) : list nested_binder :=
  mapi (fun p i => match nth_error Tc (q - 1 - i) with
    | Some d => {| nb_name := d.(decl_name); nb_sort := d.(decl_sort);
                   nb_type := lift0 p (nested_map_names mvp_rename (mvp_lower (q - 1 - i) d.(decl_type))) |}
    | None => mvp_dummy_binder
    end) (List.rev cs).

(** Run 26 (C3): the capture telescope of an inner occurrence below a
    lambda [fun na : A => _] (depth [q] counts the lambda): the capture [0]
    is the lambda's own variable, its binder is the lambda's domain [A]
    (closed: [mvp_lam_inner_occ]); the other captures are read as in
    [mvp_cap_binders].  At [mvp_cx = false] the capture [0] never occurs
    ([mvp_lam_capb]) and both readings agree ([mvp_cap_binders_lam_nz]). *)
Definition mvp_cap_binders_lam (na : aname) (sA : sort) (A : term) (Tc : context) (q : nat) (cs : list nat) : list nested_binder :=
  mapi (fun p i => if i =? 0 then {| nb_name := na; nb_sort := sA; nb_type := lift0 p (nested_map_names mvp_rename A) |}
    else match nth_error Tc (q - 1 - i) with
    | Some d => {| nb_name := d.(decl_name); nb_sort := d.(decl_sort);
                   nb_type := lift0 p (nested_map_names mvp_rename (mvp_lower (q - 1 - i) d.(decl_type))) |}
    | None => mvp_dummy_binder
    end) (List.rev cs).

Lemma mvp_cap_binders_lam_nz na sA A Tc q cs : ~ In 0 cs -> mvp_cap_binders_lam na sA A Tc q cs = mvp_cap_binders Tc q cs.
Proof.
  intros h. rw /mvp_cap_binders_lam /mvp_cap_binders /mapi.
  have hr : forall (l : list nat) k, ~ In 0 l ->
    mapi_rec (fun p i => if i =? 0 then {| nb_name := na; nb_sort := sA; nb_type := lift0 p (nested_map_names mvp_rename A) |}
      else match nth_error Tc (q - 1 - i) with
      | Some d => {| nb_name := d.(decl_name); nb_sort := d.(decl_sort);
                     nb_type := lift0 p (nested_map_names mvp_rename (mvp_lower (q - 1 - i) d.(decl_type))) |}
      | None => mvp_dummy_binder
      end) l k =
    mapi_rec (fun p i => match nth_error Tc (q - 1 - i) with
      | Some d => {| nb_name := d.(decl_name); nb_sort := d.(decl_sort);
                     nb_type := lift0 p (nested_map_names mvp_rename (mvp_lower (q - 1 - i) d.(decl_type))) |}
      | None => mvp_dummy_binder
      end) l k.
  { induction l as [|i l IH]; intros k hl; cbn; [reflexivity|].
    destruct i as [|i]; [exfalso; apply hl; now left|]. cbn [Nat.eqb]. f_equal. apply IH. intros hi; apply hl; now right. }
  apply hr. intros hi; apply h, in_rev, hi.
Qed.

(** Run 9 (O2), copies of copies.  [mvp_occurrence0] is the occurrence as it
    was read until run 9: the key arguments are renamed and abstracted.  It is
    still the reading of an INNER occurrence (a key argument recognised by
    [mvp_inner_occ]).  The keys of the inner occurrences ([mvp_inner_keys])
    come first among the keys, and a key argument that is an inner occurrence
    is compiled ([mvp_arg_c]) to the reference to the copy of its key: the
    target body [#originals + base + body], at the block parameters lifted
    over the captures of the outer occurrence. *)
Definition mvp_occurrence0 (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => nested_map_names mvp_rename (mvp_abstract (mvp_occ_captures q (tInd ind u args)) q a))
          (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

Fixpoint mvp_dedup (l : list mvp_key) : list mvp_key :=
  match l with
  | [] => []
  | k :: l => k :: filter (fun k' => negb (k == k')) (mvp_dedup l)
  end.

(** Run 196 (let-in layer, mechanism A1r): the container of a key is the
    guarded zeta image [NestedMvpZeta.mvp_zeta_gd] of the declared block: the
    image when the block has a let-in constructor field, the image exists and
    [zt_block_recarg_okb] holds; the declared block otherwise.  The
    recognisers ([mvp_iocc], [mvp_iocc_ix]) still test the raw lookup with
    [mvp_icontainer], which refuses let-in fields. *)
Definition mvp_container (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with
  | Some (InductiveDecl c) => Some (NestedMvpZeta.mvp_zeta_gd k.1.1 c)
  | _ => None end.

Lemma mvp_container_lookup k c : lookup_global Σ k.1.1 = Some (InductiveDecl c) ->
  NestedMvpZeta.mvp_has_letb c = false -> mvp_container k = Some c.
Proof. intros hl hn. rw /mvp_container hl (NestedMvpZeta.mvp_zeta_gd_noletb _ _ hn). reflexivity. Qed.

Lemma mvp_container_inv k cmd : mvp_container k = Some cmd ->
  exists c, lookup_global Σ k.1.1 = Some (InductiveDecl c) /\ cmd = NestedMvpZeta.mvp_zeta_gd k.1.1 c.
Proof.
  rw /mvp_container. destruct (lookup_global Σ k.1.1) as [[|c]|]; try discriminate.
  intros e. injection e as <-. now exists c.
Qed.

(** A container block in the sense of [mvp_icontainer] has no let-in field. *)
Lemma mvp_icontainer_noletb c : mvp_icontainer c -> NestedMvpZeta.mvp_has_letb c = false.
Proof.
  move/mvp_icontainer_spec => [_ _ _ hb]. rw /NestedMvpZeta.mvp_has_letb.
  apply/negP. move/existsb_exists => [b [hbin /existsb_exists [c0 [hc /existsb_exists [d [hd hl]]]]]].
  move: (proj1 (Forall_forall _ _) hb b hbin) => [_ hcs].
  move: (proj1 (Forall_forall _ _) hcs c0 hc) => hds.
  move: (proj1 (Forall_forall _ _) hds d hd) => hn. move: hl. rw /NestedMvpZeta.mvp_decl_letb hn. discriminate.
Qed.

Lemma mvp_container_lookup_inv k c cmd : lookup_global Σ k.1.1 = Some (InductiveDecl c) ->
  NestedMvpZeta.mvp_has_letb c = false -> mvp_container k = Some cmd -> cmd = c.
Proof. intros hl hn. rw (mvp_container_lookup k c hl hn). now intros [= <-]. Qed.

Lemma mvp_container_none k : mvp_container k = None ->
  forall c, lookup_global Σ k.1.1 <> Some (InductiveDecl c).
Proof.
  rw /mvp_container. destruct (lookup_global Σ k.1.1) as [[|c0]|]; try discriminate; congruence.
Qed.

Lemma mvp_container_some k cmd : mvp_container k = Some cmd ->
  exists c, lookup_global Σ k.1.1 = Some (InductiveDecl c).
Proof. intros h. destruct (mvp_container_inv k cmd h) as [c [hl _]]. now exists c. Qed.

(** Run 198 (step 3, option O2): the raw lookup of a key's block.  The width
    of a key reads it: the guarded image has the same number of bodies
    ([mvp_width_container]), and the image is not recomputed per lookup. *)
Definition mvp_container_raw (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with
  | Some (InductiveDecl c) => Some c
  | _ => None end.

Lemma mvp_container_raw_eq k : mvp_container k = option_map (NestedMvpZeta.mvp_zeta_gd k.1.1) (mvp_container_raw k).
Proof. rw /mvp_container /mvp_container_raw. by destruct (lookup_global Σ k.1.1) as [[|c]|]. Qed.

Definition mvp_width (k : mvp_key) : nat :=
  match mvp_container_raw k with Some c => #|c.(ind_bodies)| | None => 0 end.

Lemma mvp_width_container k : mvp_width k = match mvp_container k with Some c => #|c.(ind_bodies)| | None => 0 end.
Proof.
  rw /mvp_width mvp_container_raw_eq. destruct (mvp_container_raw k) as [c|]; [|reflexivity].
  cbn. symmetry. exact (proj1 (proj2 (proj2 (proj2 (NestedMvpZeta.mvp_zeta_gd_inv k.1.1 c))))).
Qed.

(** The first copy of the occurrence [k] among the copies. *)
Fixpoint mvp_base_in (keys : list mvp_key) (k : mvp_key) : nat :=
  match keys with
  | [] => 0
  | k' :: keys => if k == k' then 0 else mvp_width k' + mvp_base_in keys k
  end.

(** Run 9, stage 3 (ML1): the inner occurrence of a key argument, with the
    number of lambdas above it (0, or 1 for [fun _ : A => C (I ..)]).  The
    occurrence under the lambda lives one binder deeper; it is capture-free
    there. *)
(** Run 10: the index arguments of the reference to the copy of an inner
    occurrence with captures [ic] (at depth [n + q]) in a key argument of an
    occurrence with captures [cs]: the capture variables re-based into the
    key's capture context ([n] lambdas above). *)
Definition mvp_ref_idx (n : nat) (cs ic : list nat) : list term :=
  map (fun i => if i <? n then tRel i else tRel (n + mvp_cap_index cs (i - n))) (List.rev ic).
(* Run 26 (C3): a capture [i < n] is a variable of one of the [n] lambdas
   above the inner occurrence, passed as itself.  Only reachable at
   [mvp_cx] ([mvp_lam_capb]); otherwise every [i] is [>= n]. *)

Lemma mvp_ref_idx_closed n cs ic M : S (n + #|cs|) <= M -> forallb (closedn M) (mvp_ref_idx n cs ic).
Proof.
  intros hM. rw /mvp_ref_idx forallb_map. apply forallb_forall => i _.
  destruct (Nat.ltb_spec i n); cbn; apply Nat.ltb_lt; [lia|].
  have := mvp_cap_index_le cs (i - n). lia.
Qed.

(** Run 11 (C4): an inner occurrence below a lambda argument may capture
    earlier fields (indices [>= 1] at the body's depth), not the lambda's
    own variable (index [0]; C3, still refused). *)
Definition mvp_lam_capb (q : nat) (b : term) : bool := mvp_cx || negb (existsb (Nat.eqb 0) (mvp_occ_captures q b)).
(* Run 26 (C3): at [mvp_cx] the lambda's own variable may be captured. *)

Lemma mvp_lam_capb_nil q b : is_nil (mvp_occ_captures q b) = true -> mvp_lam_capb q b = true.
Proof. rw /mvp_lam_capb. destruct (mvp_occ_captures q b); [by rw orb_true_r|discriminate]. Qed.

Lemma mvp_lam_capb_off q b : mvp_cx = false -> mvp_lam_capb q b = negb (existsb (Nat.eqb 0) (mvp_occ_captures q b)).
Proof. rw /mvp_lam_capb. by move=> ->. Qed.

Definition mvp_inner_view (q : nat) (a : term) : option (nat * term) :=
  if mvp_inner_occ_h Σ kn a then Some (0, a)
  else match a with
       | tLambda _ _ _ _ _ t =>
         if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) t then Some (1, t)
         else if mvp_gsw then
           (if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up t) then Some (1, mvp_strip_up t) else None)
         else None
       | tUp _ _ _ =>
         if mvp_lsw then (if mvp_inner_occ_h Σ kn (mvp_strip_up a) then Some (0, mvp_strip_up a) else None) else None
       | _ => None
       end.
(* Run 37 (D1): at [mvp_lsw] a lifted inner occurrence [tUp .. (tUp .. X)]
   is read as the inner occurrence [X] at lambda depth 0; the lifts are
   rebuilt around the copy reference by [mvp_rewrap] below.  A [tUp]-headed
   argument mentioning the block is refused by every earlier recogniser, so
   the arm only reads arguments of occurrences refused at the earlier
   instances ([mvp_lsw = false] there: the arm is dead).
   Run 49 (route G): at [mvp_gsw] a lambda over a lifted inner occurrence
   [fun t : A => tUp .. (tUp .. X)] is read as the inner occurrence [X] at
   lambda depth 1; [mvp_rewrap 1] rebuilds the lambda and the lifts around
   the copy reference.  Such an argument is an opaque key argument for the
   earlier recognisers and is compiled as such at [mvp_gsw = false] (the
   arm is then dead and the view is the run 48 one). *)

Fixpoint mvp_rewrap (n : nat) (a r : term) : term :=
  match n, a with
  | S n, tLambda na sA sS A B b => tLambda na sA sS A B (mvp_rewrap n b r)
  | O, tUp s s' b => tUp s s' (mvp_rewrap O b r)
  | _, _ => r
  end.
(* Run 37 (D1): the arm [O, tUp] rebuilds the outer lifts of a lifted inner
   occurrence.  On every argument read by an earlier view (a lambda
   telescope over an inner occurrence, an application-free [tInd] head) the
   value is unchanged; at [mvp_lx = false] it is the run 36 value
   ([mvp_rewrap_old], below). *)

Definition mvp_arg_old (cs : list nat) (q : nat) (a : term) : term :=
  nested_map_names mvp_rename (mvp_abstract cs q a).

(** Run 9, stage 4 (D1): general-depth key enumeration.  [mvp_add] appends a
    key when it is absent (append-only: bases never move). *)
(** Run 41 (D1, route a2): the source sort of the innermost lift of a
    lifted copy reference.  [mvp_resrc c t] replaces the source sort of the
    innermost [tUp] of [t] by [c] (identity on a term that is not
    [tUp]-headed).  [mvp_lc_tc q t] is the telescope of the first
    constructor of the block whose field [q] is an occurrence with a key
    argument [tUp^m t] (possibly inside inner occurrences); [mvp_lc_sort q t]
    is the capture-lifted sort of the copy of the inner occurrence [t] at
    depth [q], computed from the captures of [t] there (the expression of
    [mvp_key_sort], with the captures read at the occurrence instead of
    those of the key).  It is computed only when the source sort of the
    innermost lift ([mvp_up_src]) is the instantiated sort of the container
    body (the sort of the inner occurrence without captures); any other
    source sort is kept (the source is then ill-typed and the copy-sort
    check refuses as before).  [mvp_lcs lc] applies it when [lc] holds and
    keeps the text when the scan fails; the compiler passes [lc := mvp_lc]
    explicitly ([mvp_lcs] itself reads no switch), so that conversion
    between compiled texts at two flag records compares the argument text
    once (a switch read inside [mvp_lcs] made it compare it at every branch,
    exponential in the nesting of occurrences).  Restrictions (decidable; the run 39 text is
    then kept, so the copy-sort check refuses as before): the lifted
    argument must lie in a field occurrence at lambda depth 0, nested only
    through unlifted inner occurrences; when several constructors carry it
    at the same depth, the first one gives the sort, and the literal sort
    check of the gate refuses when it differs from the sort of the copy. *)
Fixpoint mvp_resrc (c : sort) (t : term) : term :=
  match t with
  | tUp s s' b => if mvp_noup b then tUp c s' b else tUp s s' (mvp_resrc c b)
  | _ => t
  end.

Fixpoint mvp_lsrc_in (t u : term) {struct u} : bool :=
  match u with
  | tInd _ _ args =>
    existsb (fun a => if (if mvp_noup a then false else mvp_strip_up a == t) then true else mvp_lsrc_in t a) args
  | _ => false
  end.

Definition mvp_lc_tc (q : nat) (t : term) : option context :=
  List.find (fun Tc => match nth_error Tc q with Some d => mvp_lsrc_in t d.(decl_type) | None => false end)
    (concat (map (fun b => map (fun c => List.rev c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies))).

Definition mvp_lc_sort (q : nat) (t : term) (os : option sort) : option sort :=
  match t with
  | tInd ind u _ =>
    match mvp_lc_tc q t, lookup_global Σ ind.(inductive_mind) with
    | Some Tc, Some (InductiveDecl cmd) =>
      match nth_error cmd.(ind_bodies) ind.(inductive_ind), os with
      | Some b, Some s0 =>
        if s0 == subst_instance u b.(ind_sort)
        then Some (mvp_cap_sort (mvp_cap_binders Tc q (mvp_occ_captures q t)) u cmd (subst_instance u b.(ind_sort)))
        else None
      | _, _ => None
      end
    | _, _ => None
    end
  | _ => None
  end.

(** Run 49 (route G): the same under one lambda.  The compiled argument is
    [fun x : A => tUp s s' (.. (tUp s0 s1 (copy reference)))], the inner
    occurrence [t] sitting at depth [m] (the field at [m - 1]); the captures
    may contain the lambda variable ([mvp_cap_binders_lam]; only the binder
    sorts are read by [mvp_cap_sort]).  The scan [mvp_lsrc_in_l] finds the
    constructor by the lambdas over a lift of [t]; it goes through the
    lifts around an inner occurrence (on the real block the occurrence
    carrying the lambda is itself a lifted argument of an outer one). *)
Fixpoint mvp_lsrc_in_l (t u : term) {struct u} : bool :=
  match u with
  | tInd _ _ args =>
    existsb (fun a =>
      if (match a with
          | tLambda _ _ _ _ _ b => if mvp_noup b then false else mvp_strip_up b == t
          | _ => false
          end) then true else mvp_lsrc_in_l t a) args
  | tUp _ _ b => mvp_lsrc_in_l t b
  | _ => false
  end.

Definition mvp_lg_tc (m : nat) (t : term) : option context :=
  List.find (fun Tc => match nth_error Tc (Nat.pred m) with Some d => mvp_lsrc_in_l t d.(decl_type) | None => false end)
    (concat (map (fun b => map (fun c => List.rev c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies))).

Definition mvp_lg_sort (m : nat) (na : aname) (sA : sort) (A : term) (t : term) (os : option sort) : option sort :=
  match t with
  | tInd ind u _ =>
    match mvp_lg_tc m t, lookup_global Σ ind.(inductive_mind) with
    | Some Tc, Some (InductiveDecl cmd) =>
      match nth_error cmd.(ind_bodies) ind.(inductive_ind), os with
      | Some b, Some s0 =>
        if s0 == subst_instance u b.(ind_sort)
        then Some (mvp_cap_sort (mvp_cap_binders_lam na sA A Tc m (mvp_occ_captures m t)) u cmd (subst_instance u b.(ind_sort)))
        else None
      | _, _ => None
      end
    | _, _ => None
    end
  | _ => None
  end.

Definition mvp_lcl (m : nat) (t x : term) : term :=
  match x with
  | tLambda na sA sS A B b =>
    if mvp_noup b then x
    else match mvp_lg_sort m na sA A t (mvp_up_src b) with
         | Some c => tLambda na sA sS A B (mvp_resrc c b)
         | None => x
         end
  | _ => x
  end.

(** [gl] is the run 49 switch ([mvp_gsw]) and [lc] the run 41 one, both
    passed by the callers. *)
Definition mvp_lcs (gl lc : bool) (q : nat) (t x : term) : term :=
  if lc then
    match mvp_lc_sort q t (mvp_up_src x) with
    | Some c => mvp_resrc c x
    | None => if gl then mvp_lcl q t x else x
    end
  else x.

Lemma mvp_lcs_off gl q t x : mvp_lcs gl false q t x = x.
Proof. reflexivity. Qed.

Lemma mvp_lc_sort_none q t : mvp_lc_sort q t None = None.
Proof.
  rw /mvp_lc_sort. destruct t; try reflexivity. destruct mvp_lc_tc; [|reflexivity].
  destruct lookup_global as [[]|]; try reflexivity. destruct nth_error; reflexivity.
Qed.

(** A lambda over a lift (the only shape [mvp_lcl] changes). *)
Definition mvp_lamup (x : term) : bool := match x with tLambda _ _ _ _ _ b => negb (mvp_noup b) | _ => false end.
Definition mvp_nolu (x : term) : bool := mvp_noup x && negb (mvp_lamup x).

Lemma mvp_lcl_off m t x : mvp_lamup x = false -> mvp_lcl m t x = x.
Proof. destruct x; try reflexivity. cbn [mvp_lamup mvp_lcl]. match goal with |- context [if mvp_noup ?b then _ else _] => by destruct (mvp_noup b) end. Qed.

Lemma mvp_lcs_goff lc q t x : mvp_lcs false lc q t x =
  if lc then match mvp_lc_sort q t (mvp_up_src x) with Some c => mvp_resrc c x | None => x end else x.
Proof. reflexivity. Qed.

Lemma mvp_lcs_nolamup gl lc q t x : mvp_lamup x = false -> mvp_lcs gl lc q t x = mvp_lcs false lc q t x.
Proof. intros h. rw /mvp_lcs. destruct lc; [|reflexivity]. destruct mvp_lc_sort; [reflexivity|]. destruct gl; [exact (mvp_lcl_off _ _ _ h)|reflexivity]. Qed.

Lemma mvp_resrc_noup c x : mvp_noup x = true -> mvp_resrc c x = x.
Proof. by destruct x. Qed.

Lemma mvp_lcs_noup gl lc q t x : mvp_nolu x = true -> mvp_lcs gl lc q t x = x.
Proof.
  rw /mvp_nolu. move=> /andP [h /negbTE h']. rw (mvp_lcs_nolamup _ _ _ _ _ h') /mvp_lcs.
  destruct lc; [|reflexivity]. destruct mvp_lc_sort; [exact (mvp_resrc_noup _ _ h)|reflexivity].
Qed.

Lemma mvp_strip_up_resrc c x : mvp_strip_up (mvp_resrc c x) = mvp_strip_up x.
Proof. induction x; try reflexivity. cbn [mvp_resrc]. match goal with |- context [mvp_noup ?b] => destruct (mvp_noup b); cbn [mvp_strip_up]; [reflexivity|assumption] end. Qed.

Lemma mvp_noup_resrc c x : mvp_noup (mvp_resrc c x) = mvp_noup x.
Proof. destruct x; try reflexivity. cbn [mvp_resrc]. match goal with |- context [mvp_noup ?b] => by destruct (mvp_noup b) end. Qed.

Lemma mvp_strip_up_lcs gl lc q t x : mvp_lamup x = false -> mvp_strip_up (mvp_lcs gl lc q t x) = mvp_strip_up x.
Proof.
  intros h. rw (mvp_lcs_nolamup _ _ _ _ _ h) /mvp_lcs. destruct lc; [|reflexivity].
  destruct mvp_lc_sort; [exact (mvp_strip_up_resrc _ _)|reflexivity].
Qed.

Lemma mvp_noup_lcl m t x : mvp_noup (mvp_lcl m t x) = mvp_noup x.
Proof.
  destruct x; try reflexivity. cbn [mvp_lcl].
  match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end; [reflexivity|]. by destruct mvp_lg_sort.
Qed.

Lemma mvp_noup_lcs gl lc q t x : mvp_noup (mvp_lcs gl lc q t x) = mvp_noup x.
Proof.
  rw /mvp_lcs. destruct lc; [|reflexivity]. destruct mvp_lc_sort; [exact (mvp_noup_resrc _ _)|].
  destruct gl; [exact (mvp_noup_lcl _ _ _)|reflexivity].
Qed.

Lemma mvp_lcs_up gl lc m t s s' X : exists s0 X', mvp_lcs gl lc m t (tUp s s' X) = tUp s0 s' X'.
Proof.
  rw (mvp_lcs_nolamup _ _ _ _ (tUp s s' X) eq_refl) /mvp_lcs. destruct lc; [|eauto]. destruct mvp_lc_sort; [|eauto].
  cbn [mvp_resrc]. destruct (mvp_noup X); eauto.
Qed.

(** Run 49: on a lambda, [mvp_lcs] gives a lambda with the same binder
    annotations, the body re-sourced (the innermost lift source only). *)
Lemma mvp_lcs_lamup gl lc m t na sA sS A B b : exists b', mvp_lcs gl lc m t (tLambda na sA sS A B b) = tLambda na sA sS A B b' /\
  (b' = b \/ exists c, b' = mvp_resrc c b).
Proof.
  rw /mvp_lcs. destruct lc; [|eauto]. cbn [mvp_up_src]. rw mvp_lc_sort_none.
  destruct gl; [|eauto]. cbn [mvp_lcl]. destruct (mvp_noup b); [eauto|]. destruct mvp_lg_sort; eauto.
Qed.

Lemma mvp_lcs_lamup_up gl lc m t na sA sS A B s s' X :
  exists s0 X', mvp_lcs gl lc m t (tLambda na sA sS A B (tUp s s' X)) = tLambda na sA sS A B (tUp s0 s' X').
Proof.
  destruct (mvp_lcs_lamup gl lc m t na sA sS A B (tUp s s' X)) as (b' & e & [->|[c ->]]); rw e; [eauto|].
  cbn [mvp_resrc]. destruct (mvp_noup X); eauto.
Qed.

Definition mvp_add (k : mvp_key) (acc : list mvp_key) : list mvp_key :=
  if existsb (fun k' => k == k') acc then acc else acc ++ [k].

(** The key of the occurrence [t] at depth [q] read against the key list
    [K]: a key argument with an inner view [(n, t')] is compiled to the
    reference to the copy of the key of [t'] (read against [K], recursively,
    at depth [n + q]).  Structural on [t]: the recursive calls are on an
    argument of [t] or on the body of a lambda argument ([mvp_inner_view],
    inlined). *)
Fixpoint mvp_occ_k (K : list mvp_key) (g q : nat) (t : term) {struct t} : option (inductive * mvp_key) :=
  match t with
  | tInd ind u args =>
    if mvp_iocc Σ kn (tInd ind u args) && (g <=? q) then
      Some (ind, (ind.(inductive_mind), u, firstn (mvp_ind_npars ind args) (map (fun a =>
        if mvp_inner_occ_h Σ kn a then
          match mvp_occ_k K g (0 + q) a with
          | Some (ind', k') =>
            mvp_lcs mvp_gsw mvp_lc (0 + q) a (mvp_rewrap 0 (mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a)
              (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in K k' + inductive_ind ind')))
                mvp_instance (mvp_params_at mvp_npars (0 + #|mvp_occ_captures q (tInd ind u args)|) ++
                  mvp_ref_idx 0 (mvp_occ_captures q (tInd ind u args)) (mvp_occ_captures (0 + q) a))))
          | None => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
          end
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b then
              match mvp_occ_k K g (1 + q) b with
              | Some (ind', k') =>
                mvp_lcs mvp_gsw mvp_lc (1 + q) b (mvp_rewrap 1 (mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a)
                  (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in K k' + inductive_ind ind')))
                    mvp_instance (mvp_params_at mvp_npars (1 + #|mvp_occ_captures q (tInd ind u args)|) ++
                      mvp_ref_idx 1 (mvp_occ_captures q (tInd ind u args)) (mvp_occ_captures (1 + q) b))))
              | None => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
              end
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up b) then
                match (fix go (c : term) : option (inductive * mvp_key) :=
                         match c with tUp _ _ c' => go c' | _ => mvp_occ_k K g (1 + q) c end) b with
                | Some (ind', k') =>
                  mvp_lcs mvp_gsw mvp_lc (1 + q) (mvp_strip_up b) (mvp_rewrap 1 (mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a)
                    (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in K k' + inductive_ind ind')))
                      mvp_instance (mvp_params_at mvp_npars (1 + #|mvp_occ_captures q (tInd ind u args)|) ++
                        mvp_ref_idx 1 (mvp_occ_captures q (tInd ind u args)) (mvp_occ_captures (1 + q) (mvp_strip_up b)))))
                | None => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
                end
              else mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
            else mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                match (fix go (b : term) : option (inductive * mvp_key) :=
                         match b with tUp _ _ c => go c | _ => mvp_occ_k K g (0 + q) b end) a with
                | Some (ind', k') =>
                  mvp_lcs mvp_gsw mvp_lc (0 + q) (mvp_strip_up a) (mvp_rewrap 0 (mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a)
                    (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in K k' + inductive_ind ind')))
                      mvp_instance (mvp_params_at mvp_npars (0 + #|mvp_occ_captures q (tInd ind u args)|) ++
                        mvp_ref_idx 0 (mvp_occ_captures q (tInd ind u args)) (mvp_occ_captures (0 + q) (mvp_strip_up a)))))
                | None => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
                end
              else mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
            else mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
          | _ => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
          end) args)))
    else None
  | _ => None
  end.

(** The compiled key argument against [K] (non-recursive reading). *)
Definition mvp_arg_k (K : list mvp_key) (g q : nat) (cs : list nat) (a : term) : term :=
  match mvp_inner_view q a with
  | Some (n, t) =>
    match mvp_occ_k K g (n + q) t with
    | Some (ind', k') =>
      mvp_lcs mvp_gsw mvp_lc (n + q) t (mvp_rewrap n (mvp_arg_old cs q a)
        (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in K k' + inductive_ind ind')))
          mvp_instance (mvp_params_at mvp_npars (n + #|cs|) ++ mvp_ref_idx n cs (mvp_occ_captures (n + q) t))))
    | None => mvp_arg_old cs q a
    end
  | None => mvp_arg_old cs q a
  end.

(** The traversal: the inner occurrences of the key arguments first (each
    one visited recursively), then the key of [t] itself, read against the
    state reached after its arguments. *)
Fixpoint mvp_visit (acc : list mvp_key) (g q : nat) (t : term) {struct t} : list mvp_key :=
  match t with
  | tInd ind u args =>
    if mvp_iocc Σ kn (tInd ind u args) && (g <=? q) then
      let acc' := fold_left (fun acc a =>
        if mvp_inner_occ_h Σ kn a then mvp_visit acc g (0 + q) a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b then mvp_visit acc g (1 + q) b
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up b) then
                (fix go (c : term) : list mvp_key :=
                   match c with tUp _ _ c' => go c' | _ => mvp_visit acc g (1 + q) c end) b
              else acc
            else acc
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                (fix go (b : term) : list mvp_key :=
                   match b with tUp _ _ c => go c | _ => mvp_visit acc g (0 + q) b end) a
              else acc
            else acc
          | _ => acc
          end) args acc in
      match mvp_occ_k acc' g q (tInd ind u args) with
      | Some (_, k) => mvp_add k acc'
      | None => acc'
      end
    else acc
  | _ => acc
  end.

(** The visit of one argument (the inlined [mvp_inner_view]; see
    [mvp_visit_arg_view]). *)
Definition mvp_visit_arg (g q : nat) (acc : list mvp_key) (a : term) : list mvp_key :=
  if mvp_inner_occ_h Σ kn a then mvp_visit acc g (0 + q) a
  else match a with
    | tLambda _ _ _ _ _ b =>
      if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b then mvp_visit acc g (1 + q) b
      else if mvp_gsw then
        if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up b) then mvp_visit acc g (1 + q) (mvp_strip_up b)
        else acc
      else acc
    | tUp _ _ _ =>
      if mvp_lsw then
        if mvp_inner_occ_h Σ kn (mvp_strip_up a) then mvp_visit acc g (0 + q) (mvp_strip_up a) else acc
      else acc
    | _ => acc
    end.

(** The inner keys below a field (not the field's own key). *)
Definition mvp_visit_args (acc : list mvp_key) (g q : nat) (t : term) : list mvp_key :=
  match t with
  | tInd ind u args => if mvp_iocc Σ kn t && (g <=? q) then fold_left (mvp_visit_arg g q) args acc else acc
  | _ => acc
  end.

Fixpoint mvp_fields_visit (acc : list mvp_key) (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => acc
  | d :: T => mvp_fields_visit (mvp_visit_args acc g q d.(decl_type)) g (S q) T
  end.

Definition mvp_ctor_visit (acc : list mvp_key) (T : context) : list mvp_key :=
  mvp_fields_visit acc (mvp_first_occ T) 0 T.

(** Stage 4: the inner keys, at every depth, innermost first. *)
Definition mvp_inner_keys : list mvp_key :=
  fold_left (fun acc b => fold_left (fun acc c => mvp_ctor_visit acc (List.rev c.(cstr_args))) b.(ind_ctors) acc)
    md.(ind_bodies) [].

Definition mvp_inner_key (g q : nat) (a : term) : list mvp_key :=
  match mvp_inner_view q a with
  | Some (n, t) => match mvp_occurrence0 g (n + q) t with Some (_, k) => [k] | None => [] end
  | None => []
  end.

(** The stage 2 reading (no lambda), kept under its own name. *)
Definition mvp_inner_key_s2 (g q : nat) (a : term) : list mvp_key :=
  if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then
    match mvp_occurrence0 g q a with Some (_, k) => [k] | None => [] end
  else [].

Definition mvp_occ_inner (g q : nat) (t : term) : list mvp_key :=
  match t with
  | tInd ind u args =>
    if mvp_iocc Σ kn t && (g <=? q) then
      concat (map (mvp_inner_key g q) (firstn (mvp_ind_npars ind args) args))
    else []
  | _ => []
  end.

Fixpoint mvp_field_inner (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T => mvp_occ_inner g q d.(decl_type) ++ mvp_field_inner g (S q) T
  end.

Definition mvp_ctor_inner (T : context) : list mvp_key := mvp_field_inner (mvp_first_occ T) 0 T.

(** The stage 3 inner keys, kept under their own name. *)
Definition mvp_inner_keys_s3 : list mvp_key :=
  mvp_dedup (concat (map (fun b => concat (map (fun c => mvp_ctor_inner (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

(** The stage 3 compilation of a key argument, kept under its own name. *)
Definition mvp_arg_c_s3 (g q : nat) (cs : list nat) (a : term) : term :=
  match mvp_inner_view q a with
  | Some (n, t) =>
    match mvp_occurrence0 g (n + q) t with
    | Some (ind', k') =>
      mvp_rewrap n (mvp_arg_old cs q a)
        (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in mvp_inner_keys_s3 k' + inductive_ind ind')))
          mvp_instance (mvp_params_at mvp_npars (n + #|cs|)))
    | None => mvp_arg_old cs q a
    end
  | None => mvp_arg_old cs q a
  end.

(** Stage 4: a key argument whose inner view is an occurrence is compiled
    to the reference to the copy of its key read against the inner keys
    ([mvp_occ_k], recursively). *)
Definition mvp_arg_c (g q : nat) (cs : list nat) (a : term) : term :=
  match mvp_inner_view q a with
  | Some (n, t) =>
    match mvp_occ_k mvp_inner_keys g (n + q) t with
    | Some (ind', k') =>
      mvp_lcs mvp_gsw mvp_lc (n + q) t (mvp_rewrap n (mvp_arg_old cs q a)
        (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in mvp_inner_keys k' + inductive_ind ind')))
          mvp_instance (mvp_params_at mvp_npars (n + #|cs|) ++ mvp_ref_idx n cs (mvp_occ_captures (n + q) t))))
    | None => mvp_arg_old cs q a
    end
  | None => mvp_arg_old cs q a
  end.

(** ** Run 10, stage 1: the stage 4 readings (an inner occurrence reached
    without a lambda must be capture-free), kept under their own names; see
    [mvp_inner_keys_eq_s4], [mvp_arg_c_eq_s4]. *)
Definition mvp_inner_view_s4 (q : nat) (a : term) : option (nat * term) :=
  if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then Some (0, a)
  else match a with
       | tLambda _ _ _ _ _ t =>
         if mvp_lam_inner_occ_h Σ kn a && is_nil (mvp_occ_captures (S q) t) then Some (1, t) else None
       | _ => None
       end.

Fixpoint mvp_occ_k_s4 (K : list mvp_key) (g q : nat) (t : term) {struct t} : option (inductive * mvp_key) :=
  match t with
  | tInd ind u args =>
    if mvp_iocc Σ kn (tInd ind u args) && (g <=? q) then
      Some (ind, (ind.(inductive_mind), u, firstn (mvp_ind_npars ind args) (map (fun a =>
        if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then
          match mvp_occ_k_s4 K g (0 + q) a with
          | Some (ind', k') =>
            mvp_rewrap 0 (mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a)
              (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in K k' + inductive_ind ind')))
                mvp_instance (mvp_params_at mvp_npars (0 + #|mvp_occ_captures q (tInd ind u args)|)))
          | None => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
          end
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && is_nil (mvp_occ_captures (S q) b) then
              match mvp_occ_k_s4 K g (1 + q) b with
              | Some (ind', k') =>
                mvp_rewrap 1 (mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a)
                  (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in K k' + inductive_ind ind')))
                    mvp_instance (mvp_params_at mvp_npars (1 + #|mvp_occ_captures q (tInd ind u args)|)))
              | None => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
              end
            else mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
          | _ => mvp_arg_old (mvp_occ_captures q (tInd ind u args)) q a
          end) args)))
    else None
  | _ => None
  end.

Fixpoint mvp_visit_s4 (acc : list mvp_key) (g q : nat) (t : term) {struct t} : list mvp_key :=
  match t with
  | tInd ind u args =>
    if mvp_iocc Σ kn (tInd ind u args) && (g <=? q) then
      let acc' := fold_left (fun acc a =>
        if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then mvp_visit_s4 acc g (0 + q) a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && is_nil (mvp_occ_captures (S q) b) then mvp_visit_s4 acc g (1 + q) b
            else acc
          | _ => acc
          end) args acc in
      match mvp_occ_k_s4 acc' g q (tInd ind u args) with
      | Some (_, k) => mvp_add k acc'
      | None => acc'
      end
    else acc
  | _ => acc
  end.

(** The visit of one argument (the inlined [mvp_inner_view_s4]; see
    [mvp_visit_arg_view]). *)
Definition mvp_visit_arg_s4 (g q : nat) (acc : list mvp_key) (a : term) : list mvp_key :=
  if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then mvp_visit_s4 acc g (0 + q) a
  else match a with
    | tLambda _ _ _ _ _ b =>
      if mvp_lam_inner_occ_h Σ kn a && is_nil (mvp_occ_captures (S q) b) then mvp_visit_s4 acc g (1 + q) b
      else acc
    | _ => acc
    end.

(** The inner keys below a field (not the field's own key). *)
Definition mvp_visit_args_s4 (acc : list mvp_key) (g q : nat) (t : term) : list mvp_key :=
  match t with
  | tInd ind u args => if mvp_iocc Σ kn t && (g <=? q) then fold_left (mvp_visit_arg_s4 g q) args acc else acc
  | _ => acc
  end.

Fixpoint mvp_fields_visit_s4 (acc : list mvp_key) (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => acc
  | d :: T => mvp_fields_visit_s4 (mvp_visit_args_s4 acc g q d.(decl_type)) g (S q) T
  end.

Definition mvp_ctor_visit_s4 (acc : list mvp_key) (T : context) : list mvp_key :=
  mvp_fields_visit_s4 acc (mvp_first_occ T) 0 T.

(** Stage 4: the inner keys, at every depth, innermost first. *)
Definition mvp_inner_keys_s4 : list mvp_key :=
  fold_left (fun acc b => fold_left (fun acc c => mvp_ctor_visit_s4 acc (List.rev c.(cstr_args))) b.(ind_ctors) acc)
    md.(ind_bodies) [].

Definition mvp_arg_c_s4 (g q : nat) (cs : list nat) (a : term) : term :=
  match mvp_inner_view_s4 q a with
  | Some (n, t) =>
    match mvp_occ_k_s4 mvp_inner_keys_s4 g (n + q) t with
    | Some (ind', k') =>
      mvp_rewrap n (mvp_arg_old cs q a)
        (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in mvp_inner_keys_s4 k' + inductive_ind ind')))
          mvp_instance (mvp_params_at mvp_npars (n + #|cs|)))
    | None => mvp_arg_old cs q a
    end
  | None => mvp_arg_old cs q a
  end.


Lemma mvp_arg_c_k g q cs a : mvp_arg_c g q cs a = mvp_arg_k mvp_inner_keys g q cs a.
Proof. reflexivity. Qed.

(** The stage 2 compilation of a key argument (no lambda), kept under its
    own name. *)
Definition mvp_arg_c_s2 (g q : nat) (cs : list nat) (a : term) : term :=
  if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then
    match mvp_occurrence0 g q a with
    | Some (ind', k') =>
      tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in mvp_inner_keys_s3 k' + inductive_ind ind')))
        mvp_instance (mvp_params_at mvp_npars #|cs|)
    | None => mvp_arg_old cs q a
    end
  else mvp_arg_old cs q a.

(** Run 37: the lift arm of [mvp_rewrap] is never taken on an inner
    occurrence (the reading of the previous views). *)
Lemma mvp_rewrap_0_occ cs q a r : mvp_inner_occ_h Σ kn a = true -> mvp_rewrap 0 (mvp_arg_old cs q a) r = r.
Proof.
  intros h. destruct a; try reflexivity; exfalso; move: h; rw /mvp_inner_occ_c /mvp_inner_occ_b; destruct mvp_gsw, mvp_sw; discriminate.
Qed.

Lemma mvp_rewrap_1_lam cs q a : mvp_lam_inner_occ_h Σ kn a = true ->
  exists na sA sS A B, forall r, mvp_rewrap 1 (mvp_arg_old cs q a) r = tLambda na sA sS A B r.
Proof.
  intros h. destruct (mvp_lam_inner_occ_h_inv _ _ _ h) as (na & sA & sS & A & S & t & -> & _ & _ & ht).
  destruct t; try (exfalso; move: ht; rw /mvp_inner_occ_c /mvp_inner_occ_b; destruct mvp_gsw, mvp_sw; discriminate).
  rw /mvp_arg_old /mvp_abstract. cbn. eexists _, _, _, _, _. intros r. reflexivity.
Qed.

(** Run 41: [mvp_lcs] is the identity on the copy reference of an inner
    occurrence and of a lambda argument (not [tUp]-headed). *)
Lemma mvp_lcs_occ gl lc m t cs q a r : mvp_inner_occ_h Σ kn a = true -> mvp_nolu r = true ->
  mvp_lcs gl lc m t (mvp_rewrap 0 (mvp_arg_old cs q a) r) = mvp_rewrap 0 (mvp_arg_old cs q a) r.
Proof. intros h hr. rw (mvp_rewrap_0_occ cs q a r h). exact (mvp_lcs_noup _ _ _ _ _ hr). Qed.

Lemma mvp_lcs_lam gl lc m t cs q a i u l : mvp_lam_inner_occ_h Σ kn a = true ->
  mvp_lcs gl lc m t (mvp_rewrap 1 (mvp_arg_old cs q a) (tInd i u l)) = mvp_rewrap 1 (mvp_arg_old cs q a) (tInd i u l).
Proof. intros h. destruct (mvp_rewrap_1_lam cs q a h) as (na & sA & sS & A & B & e). rw e. exact (mvp_lcs_noup _ _ _ _ (tLambda na sA sS A B (tInd i u l)) eq_refl). Qed.

Lemma mvp_rewrap_0_up cs q a : mvp_noup a = false ->
  exists s s' F, forall r, mvp_rewrap 0 (mvp_arg_old cs q a) r = tUp s s' (F r).
Proof.
  destruct a; try discriminate. intros _. rw /mvp_arg_old /mvp_abstract. cbn.
  eexists _, _, (fun r => mvp_rewrap 0 _ r). intros r. reflexivity.
Qed.

(** Run 49: the rebuilt argument of a lambda over a lifted inner
    occurrence is a lambda over a lift. *)
Lemma mvp_rewrap_1_lamup cs q a : mvp_lamup_occ_h Σ kn a = true ->
  exists na sA sS A B s s' F, forall r, mvp_rewrap 1 (mvp_arg_old cs q a) r = tLambda na sA sS A B (tUp s s' (F r)).
Proof.
  intros h. destruct (mvp_lamup_occ_h_inv _ _ _ h) as [_ (na & sA & sS & A & B & t & -> & _ & _ & hn & _)].
  destruct t; try discriminate hn. rw /mvp_arg_old /mvp_abstract. cbn.
  eexists _, _, _, _, _, _, _, (fun r => mvp_rewrap 0 _ r). intros r. reflexivity.
Qed.

Lemma mvp_inner_view_0 q a : mvp_inner_occ_h Σ kn a = true ->
  mvp_inner_view q a = Some (0, a).
Proof. rw /mvp_inner_view. by move=> ->. Qed.

Lemma mvp_inner_view_inv q a n t : mvp_inner_view q a = Some (n, t) ->
  (n = 0 /\ t = a /\ mvp_inner_occ_h Σ kn a = true) \/
  (n = 1 /\ mvp_lam_inner_occ_h Σ kn a = true /\ mvp_lam_capb (S q) t = true /\
   exists na sA sS A B, a = tLambda na sA sS A B t) \/
  (n = 0 /\ t = mvp_strip_up a /\ mvp_upl_occ_h Σ kn a = true) \/
  (n = 1 /\ mvp_lamup_occ_h Σ kn a = true /\ mvp_lam_capb (S q) t = true /\
   exists na sA sS A B b, a = tLambda na sA sS A B b /\ t = mvp_strip_up b).
Proof.
  rw /mvp_inner_view. destruct (mvp_inner_occ_h Σ kn a) eqn:e.
  - intros [= <- <-]. by left.
  - destruct a; try discriminate.
    + rw /mvp_upl_occ_h. cbn [mvp_noup]. destruct mvp_lsw; [|discriminate].
      destruct (mvp_inner_occ_h Σ kn (mvp_strip_up _)); [|discriminate]. intros [= <- <-]. by right; right; left.
    + match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:e' end.
      * intros [= <- <-]. right; left. move/andP: e' => [h1 h2]. split; [reflexivity|]. split; [exact h1|]. split; [exact h2|].
        by eexists _, _, _, _, _.
      * rw /mvp_lamup_occ_h. destruct mvp_gsw; [|discriminate].
        match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:e2 end; [|discriminate].
        intros [= <- <-]. right; right; right. move/andP: e2 => [h1 h2]. split; [reflexivity|]. split; [exact h1|]. split; [exact h2|].
        by eexists _, _, _, _, _, _.
Qed.

(** Run 37: the view is [None] off the inner occurrences, the lambdas over
    one, and (at [mvp_lsw]) the lifted ones. *)
Lemma mvp_inner_view_none q a : mvp_inner_x_h Σ kn a = false -> mvp_up_occ_h Σ kn a = false -> mvp_inner_view q a = None.
Proof.
  rw /mvp_inner_x_c /mvp_inner_view. move=> /orP h /mvp_up_occ_h_split [hu hg].
  move: hu hg. rw /mvp_upl_occ_h /mvp_lamup_occ_h.
  destruct (mvp_inner_occ_h Σ kn a); [exfalso; apply h; by left|].
  destruct (mvp_lam_inner_occ_h Σ kn a) eqn:el; [exfalso; apply h; by right|].
  destruct a; try reflexivity.
  - cbn [mvp_noup]. destruct mvp_lsw; [|reflexivity]. by move=> ->.
  - cbn [andb]. intros _. destruct mvp_gsw; [|reflexivity]. by move=> ->.
Qed.

Lemma mvp_inner_view_x q a n t : mvp_inner_view q a = Some (n, t) -> mvp_inner_x_h Σ kn a = true \/ mvp_up_occ_h Σ kn a = true.
Proof.
  intros h. destruct (mvp_inner_x_h Σ kn a) eqn:e; [by left|]. right.
  destruct (mvp_up_occ_h Σ kn a) eqn:e'; [reflexivity|]. by rw (mvp_inner_view_none q a e e') in h.
Qed.

Lemma mvp_inner_view_some_occ q a n t : mvp_inner_view q a = Some (n, t) -> no_ind_occ kn a = false.
Proof. move=> /mvp_inner_view_x [h|h]; [exact (mvp_inner_x_h_occ _ _ _ h)|exact (mvp_up_occ_h_occ _ _ _ h)]. Qed.

Lemma mvp_inner_view_some_not_key q a n t : mvp_inner_view q a = Some (n, t) -> mvp_key_arg kn a = false.
Proof. move=> /mvp_inner_view_x [h|h]; [exact (mvp_inner_x_h_not_key _ _ _ h)|exact (mvp_up_occ_h_not_key _ _ _ h)]. Qed.

(** The run 36 form of [mvp_inner_view_x], off the lifted arm. *)
Lemma mvp_inner_view_x_noup q a n t : mvp_up_occ_h Σ kn a = false -> mvp_inner_view q a = Some (n, t) -> mvp_inner_x_h Σ kn a = true.
Proof. move=> hu /mvp_inner_view_x [h|h]; [exact h|]. by rw h in hu. Qed.

(** Run 38 (decision 2): the global lift arm of [mvp_rewrap] gives the run 36
    value whenever [mvp_lx = false].  [mvp_rewrap_r36] is the run 36 text. *)
Fixpoint mvp_rewrap_r36 (n : nat) (a r : term) : term :=
  match n, a with
  | S n, tLambda na sA sS A B b => tLambda na sA sS A B (mvp_rewrap_r36 n b r)
  | _, _ => r
  end.

Lemma mvp_rewrap_old cs q a n t r : mvp_lx = false -> mvp_inner_view q a = Some (n, t) ->
  mvp_rewrap n (mvp_arg_old cs q a) r = mvp_rewrap_r36 n (mvp_arg_old cs q a) r.
Proof.
  intros hl hv. destruct (mvp_inner_view_inv q a n t hv) as [[-> [_ h]]|[[-> [h _]]|[[-> [_ h]]|[-> [h _]]]]];
    [| | |by rw (mvp_lamup_occ_h_loff Σ kn a hl) in h].
  - rw (mvp_rewrap_0_occ cs q a r h). reflexivity.
  - destruct (mvp_lam_inner_occ_h_inv _ _ _ h) as (na & sA & sS & A & S & t' & -> & _ & _ & ht).
    destruct t'; try (exfalso; move: ht; rw /mvp_inner_occ_c /mvp_inner_occ_b; destruct mvp_gsw, mvp_sw; discriminate).
    rw /mvp_arg_old /mvp_abstract. cbn. reflexivity.
  - by rw (mvp_upl_occ_h_off Σ kn a hl) in h.
Qed.

Lemma mvp_inner_view_nolam q a : mvp_lam_inner_occ_h Σ kn a = false -> mvp_up_occ_h Σ kn a = false ->
  mvp_inner_view q a = if mvp_inner_occ_h Σ kn a then Some (0, a) else None.
Proof.
  rw /mvp_inner_view. intros h hu. destruct (mvp_up_occ_h_split _ _ _ hu) as [hu1 hg]. move: hu1 hg.
  rw /mvp_upl_occ_h /mvp_lamup_occ_h. destruct (mvp_inner_occ_h Σ kn a); [reflexivity|].
  rw h. destruct a; try reflexivity.
  - cbn [mvp_noup]. destruct mvp_lsw; [|reflexivity]. by move=> ->.
  - cbn [andb]. intros _. destruct mvp_gsw; [|reflexivity]. by move=> ->.
Qed.

(** Without a lambda over an inner occurrence, the stage 2 readings. *)
Lemma mvp_inner_key_eq_s2 g q a : mvp_lam_inner_occ_h Σ kn a = false -> mvp_up_occ_h Σ kn a = false -> is_nil (mvp_occ_captures q a) = true ->
  mvp_inner_key g q a = mvp_inner_key_s2 g q a.
Proof.
  intros h hu hn. rw /mvp_inner_key /mvp_inner_key_s2 (mvp_inner_view_nolam q a h hu) hn andb_true_r. by destruct (mvp_inner_occ_h Σ kn a).
Qed.

Lemma mvp_arg_c_eq_s2 g q cs a : mvp_lam_inner_occ_h Σ kn a = false -> mvp_up_occ_h Σ kn a = false -> is_nil (mvp_occ_captures q a) = true ->
  mvp_arg_c_s3 g q cs a = mvp_arg_c_s2 g q cs a.
Proof.
  intros h hu hn. rw /mvp_arg_c_s3 /mvp_arg_c_s2 (mvp_inner_view_nolam q a h hu) hn andb_true_r.
  destruct (mvp_inner_occ_h Σ kn a) eqn:ei; [|reflexivity]. cbn [Nat.add]. destruct (mvp_occurrence0 g q a) as [[]|]; [|reflexivity].
  exact (mvp_rewrap_0_occ _ _ _ _ ei).
Qed.

Lemma mvp_arg_c_old g q cs a : mvp_inner_x_h Σ kn a = false -> mvp_up_occ_h Σ kn a = false ->
  mvp_arg_c g q cs a = nested_map_names mvp_rename (mvp_abstract cs q a).
Proof. intros h hu. by rw /mvp_arg_c (mvp_inner_view_none q a h hu). Qed.

Lemma mvp_arg_c_old_s3 g q cs a : mvp_inner_x_h Σ kn a = false -> mvp_up_occ_h Σ kn a = false ->
  mvp_arg_c_s3 g q cs a = nested_map_names mvp_rename (mvp_abstract cs q a).
Proof. intros h hu. by rw /mvp_arg_c_s3 (mvp_inner_view_none q a h hu). Qed.

Definition mvp_occurrence (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => mvp_arg_c g q (mvp_occ_captures q (tInd ind u args)) a)
          (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

(** The stage 3 occurrence, kept under its own name. *)
Definition mvp_occurrence_s3 (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => mvp_arg_c_s3 g q (mvp_occ_captures q (tInd ind u args)) a)
          (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

(** ** Stage 4 (D1): the traversal and its invariants *)

Lemma mvp_in_firstn {A} n (l : list A) a : In a (firstn n l) -> In a l.
Proof. intros h. rw -(firstn_skipn n l). apply in_or_app. now left. Qed.

(** Run 37: the local walk under the lifts of [mvp_occ_k]. *)
Lemma mvp_occ_k_go K g q t : (fix go (b : term) : option (inductive * mvp_key) :=
    match b with tUp _ _ c => go c | _ => mvp_occ_k K g (0 + q) b end) t = mvp_occ_k K g (0 + q) (mvp_strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

(** Run 49: the same walk under the lambda. *)
Lemma mvp_occ_k_go1 K g q t : (fix go (c : term) : option (inductive * mvp_key) :=
    match c with tUp _ _ c' => go c' | _ => mvp_occ_k K g (1 + q) c end) t = mvp_occ_k K g (1 + q) (mvp_strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma mvp_occ_k_eq K g q t : mvp_occ_k K g q t =
  if mvp_iocc Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (mvp_arg_k K g q (mvp_occ_captures q (tInd ind u args))) (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.
Proof.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  cbn [mvp_occ_k]. destruct (_ && _); [|reflexivity]. rw firstn_map. f_equal; f_equal; f_equal.
  apply map_ext => a. rw /mvp_arg_k /mvp_inner_view.
  destruct (mvp_inner_occ_h Σ kn a); [reflexivity|].
  destruct a; try reflexivity.
  - destruct mvp_lsw; [|reflexivity]. destruct (mvp_inner_occ_h Σ kn (mvp_strip_up _)); [|reflexivity].
    rw mvp_occ_k_go. reflexivity.
  - destruct (_ && _); [reflexivity|]. destruct mvp_gsw; [|reflexivity]. destruct (_ && _); [|reflexivity].
    rw mvp_occ_k_go1. reflexivity.
Qed.

Lemma mvp_occurrence_k g q t : mvp_occurrence g q t = mvp_occ_k mvp_inner_keys g q t.
Proof. rw mvp_occ_k_eq /mvp_occurrence. reflexivity. Qed.

Lemma mvp_visit_arg_view g q acc a : mvp_visit_arg g q acc a =
  match mvp_inner_view q a with Some (n, t) => mvp_visit acc g (n + q) t | None => acc end.
Proof.
  rw /mvp_visit_arg /mvp_inner_view. destruct (mvp_inner_occ_h Σ kn a); [reflexivity|].
  destruct a; try reflexivity.
  - destruct mvp_lsw; [|reflexivity]. destruct (mvp_inner_occ_h Σ kn (mvp_strip_up _)); reflexivity.
  - destruct (_ && _); [reflexivity|]. destruct mvp_gsw; [|reflexivity]. destruct (_ && _); reflexivity.
Qed.

(** Run 37: the local walk under the lifts of [mvp_visit]. *)
Lemma mvp_visit_go acc g q t : (fix go (b : term) : list mvp_key :=
    match b with tUp _ _ c => go c | _ => mvp_visit acc g (0 + q) b end) t = mvp_visit acc g (0 + q) (mvp_strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

(** Run 49: the same walk under the lambda. *)
Lemma mvp_visit_go1 acc g q t : (fix go (c : term) : list mvp_key :=
    match c with tUp _ _ c' => go c' | _ => mvp_visit acc g (1 + q) c end) t = mvp_visit acc g (1 + q) (mvp_strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma mvp_visit_eq acc g q t : mvp_visit acc g q t =
  if mvp_iocc Σ kn t && (g <=? q) then
    match mvp_occ_k (mvp_visit_args acc g q t) g q t with
    | Some (_, k) => mvp_add k (mvp_visit_args acc g q t)
    | None => mvp_visit_args acc g q t
    end
  else acc.
Proof.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  cbn [mvp_visit mvp_visit_args]. destruct (_ && _); [|reflexivity].
  match goal with |- context [fold_left (fun x y => @?f x y) args acc] =>
    let h := fresh in
    assert (h : forall l acc0, fold_left f l acc0 = fold_left (mvp_visit_arg g q) l acc0);
    [ intros l; induction l as [|a l IH]; intros acc0; [reflexivity|]; cbn [fold_left]; rw IH; f_equal; cbv beta;
      rw /mvp_visit_arg; destruct (mvp_inner_occ_h Σ kn a); [reflexivity|];
      destruct a; try reflexivity;
      [ destruct mvp_lsw; try reflexivity;
        destruct (mvp_inner_occ_h Σ kn (mvp_strip_up _)); [exact (mvp_visit_go _ _ _ (tUp _ _ _))|reflexivity]
      | destruct (_ && _); [reflexivity|]; destruct mvp_gsw; [|reflexivity];
        destruct (_ && _); [exact (mvp_visit_go1 _ _ _ _)|reflexivity] ]
    | rw h; reflexivity ]
  end.
Qed.

(** Structural induction reaching the bodies of lambda arguments. *)
Lemma mvp_occ_ind (P : term -> Prop) :
  (forall t, (forall ind u args, t = tInd ind u args -> forall a, In a args ->
     P a /\ forall na sA sS A B b, a = tLambda na sA sS A B b -> P b) -> P t) ->
  forall t, P t.
Proof.
  intros h.
  enough (H : forall t, P t /\ forall na sA sS A B b, t = tLambda na sA sS A B b -> P b)
    by (intros t; exact (proj1 (H t))).
  induction t using term_forall_list_ind.
  all: split; [apply h; intros ind0 u0 args0 e; try discriminate|intros na0 sA0 sS0 A0 B0 b0 e; try discriminate].
  all: try (injection e; intros; subst; tauto).
  injection e; intros; subst.
  match goal with H : In ?x ?l, X : All _ ?l |- _ =>
    clear -X H; induction X; [destruct H|destruct H; [subst; assumption|auto]] end.
Qed.

(** Run 37: the same, also reaching the body of a lifted argument. *)
Lemma mvp_occ_ind_u (P : term -> Prop) :
  (forall t, (forall ind u args, t = tInd ind u args -> forall a, In a args ->
     P a /\ (forall na sA sS A B b, a = tLambda na sA sS A B b -> P b) /\ P (mvp_strip_up a) /\
     (forall na sA sS A B b, a = tLambda na sA sS A B b -> P (mvp_strip_up b))) -> P t) ->
  forall t, P t.
Proof.
  intros h.
  enough (H : forall t, P t /\ P (mvp_strip_up t) /\ forall na sA sS A B b, t = tLambda na sA sS A B b -> P b /\ P (mvp_strip_up b))
    by (intros t; exact (proj1 (H t))).
  induction t using term_forall_list_ind.
  all: match goal with |- ?A /\ _ => assert (Pt : A) end.
  all: try (apply h; intros ind0 u0 args0 e; discriminate).
  all: try (split; [exact Pt|]; split; [cbn [mvp_strip_up]; first [exact Pt|tauto]|];
    intros na0 sA0 sS0 A0 B0 b0 e; try discriminate; injection e; intros; subst; tauto).
  apply h; intros ind0 u0 args0 e; injection e; intros e1 e2 e3; subst; intros a ha.
  clear -X ha. induction X; [destruct ha|]. destruct ha as [<-|ha]; [|auto]. cbv beta in *.
  destruct p as [p1 [p2 p3]]. split; [exact p1|]. split; [intros; exact (proj1 (p3 _ _ _ _ _ _ ltac:(eassumption)))|].
  split; [exact p2|]. intros; exact (proj2 (p3 _ _ _ _ _ _ ltac:(eassumption))).
Qed.

(** ** Run 10 stage 1: the stage 4 readings are the current ones on terms
    whose inner occurrences reached without a lambda capture nothing
    ([mvp_nc]); in particular every previously compiled target is unchanged
    ([mvp_inner_keys_eq_s4], [mvp_arg_c_eq_s4]). *)
Inductive mvp_nc : nat -> term -> Prop :=
| mvp_nc_intro q t : (forall ind u args a, t = tInd ind u args -> In a args ->
    (mvp_inner_occ_h Σ kn a = true -> is_nil (mvp_occ_captures q a) = true /\ mvp_nc q a) /\
    (forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_nc (S q) b) /\
    (forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_lam_inner_occ_h Σ kn a = true ->
       is_nil (mvp_occ_captures (S q) b) = true) /\ mvp_up_occ_h Σ kn a = false) -> mvp_nc q t.

Lemma mvp_nc_inv q ind u args a : mvp_nc q (tInd ind u args) -> In a args ->
  (mvp_inner_occ_h Σ kn a = true -> is_nil (mvp_occ_captures q a) = true /\ mvp_nc q a) /\
  (forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_nc (S q) b) /\
  (forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_lam_inner_occ_h Σ kn a = true ->
     is_nil (mvp_occ_captures (S q) b) = true) /\ mvp_up_occ_h Σ kn a = false.
Proof. intros h ha. inversion h as [q' t' h']; subst. exact (h' _ _ _ _ eq_refl ha). Qed.

Lemma mvp_lam_cond_eq q a b : (mvp_lam_inner_occ_h Σ kn a = true -> is_nil (mvp_occ_captures (S q) b) = true) ->
  mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b = mvp_lam_inner_occ_h Σ kn a && is_nil (mvp_occ_captures (S q) b).
Proof.
  intros h. destruct (mvp_lam_inner_occ_h Σ kn a); [|reflexivity]. cbn [andb].
  by rw (h eq_refl) (mvp_lam_capb_nil _ _ (h eq_refl)).
Qed.

Lemma mvp_inner_view_eq_s4 q a : (mvp_inner_occ_h Σ kn a = true -> is_nil (mvp_occ_captures q a) = true) ->
  (forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_lam_inner_occ_h Σ kn a = true ->
     is_nil (mvp_occ_captures (S q) b) = true) -> mvp_up_occ_h Σ kn a = false ->
  mvp_inner_view q a = mvp_inner_view_s4 q a.
Proof.
  intros h hc hu. rw /mvp_inner_view /mvp_inner_view_s4.
  destruct (mvp_inner_occ_h Σ kn a) eqn:hi; [by rw (h eq_refl)|].
  destruct a; try reflexivity; try (rw (mvp_up_occ_h_tUp _ _ _ _ _ _ _ hu); reflexivity). by rw (mvp_up_occ_h_lam _ _ _ _ _ _ _ _ _ _ _ hu) (mvp_lam_cond_eq _ _ _ (hc _ _ _ _ _ _ eq_refl)).
Qed.

Lemma mvp_occ_k_eq_s4 K g t : forall q, mvp_nc q t -> mvp_occ_k K g q t = mvp_occ_k_s4 K g q t.
Proof.
  induction t as [t IH] using mvp_occ_ind. intros q hnc.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  cbn [mvp_occ_k mvp_occ_k_s4]. destruct (_ && _); [|reflexivity]. do 3 f_equal. f_equal.
  apply map_ext_in => a ha. destruct (IH _ _ _ eq_refl a ha) as [IHa IHl].
  destruct (mvp_nc_inv _ _ _ _ _ hnc ha) as [hi [hl [hc hu]]].
  destruct (mvp_inner_occ_h Σ kn a) eqn:eo.
  - destruct (hi eq_refl) as [hn hnca]. rw hn. cbn [andb].
    change (0 + q) with q. rw (IHa _ hnca). destruct (mvp_occ_k_s4 K g q a) as [[ind' k']|]; [|reflexivity].
    rw (mvp_lcs_occ _ _ _ _ _ _ _ (tInd _ _ _) eo eq_refl).
    destruct (mvp_occ_captures q a); [|discriminate hn]. by rw /mvp_ref_idx /= app_nil_r.
  - cbn [andb]. destruct a as [| | | | | | na sA sS A B a6| | | | | | | | | | | | | ]; try reflexivity;
    try (rw (mvp_up_occ_h_tUp _ _ _ _ _ _ _ hu); reflexivity).
    rw (mvp_up_occ_h_lam _ _ _ _ _ _ _ _ _ _ _ hu) (mvp_lam_cond_eq _ _ _ (hc _ _ _ _ _ _ eq_refl)).
    destruct (mvp_lam_inner_occ_h Σ kn _ && is_nil (mvp_occ_captures (S q) a6)) eqn:el; [|reflexivity].
    have hnb := hl _ _ _ _ _ _ eq_refl.
    change (1 + q) with (S q). rw (IHl _ _ _ _ _ _ eq_refl _ hnb). destruct (mvp_occ_k_s4 K g (S q) a6) as [[ind' k']|]; [|reflexivity].
    move/andP: el => [hla hn]. rw (mvp_lcs_lam _ _ _ _ _ _ _ _ _ _ hla).
    destruct (mvp_occ_captures (S q) a6); [|discriminate hn]. by rw /mvp_ref_idx /= app_nil_r.
Qed.

Lemma mvp_visit_eq_s4 g t : forall acc q, mvp_nc q t -> mvp_visit acc g q t = mvp_visit_s4 acc g q t.
Proof.
  induction t as [t IH] using mvp_occ_ind. intros acc q hnc.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  cbn [mvp_visit mvp_visit_s4]. destruct (_ && _); [|reflexivity].
  have -> : fold_left (fun acc a =>
        if mvp_inner_occ_h Σ kn a then mvp_visit acc g (0 + q) a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b then mvp_visit acc g (1 + q) b
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up b) then
                (fix go (c : term) : list mvp_key :=
                   match c with tUp _ _ c' => go c' | _ => mvp_visit acc g (1 + q) c end) b
              else acc
            else acc
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                (fix go (b : term) : list mvp_key :=
                   match b with tUp _ _ c => go c | _ => mvp_visit acc g (0 + q) b end) a
              else acc
            else acc
          | _ => acc
          end) args acc =
    fold_left (fun acc a =>
        if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then mvp_visit_s4 acc g (0 + q) a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && is_nil (mvp_occ_captures (S q) b) then mvp_visit_s4 acc g (1 + q) b
            else acc
          | _ => acc
          end) args acc.
  { have hargs : forall a, In a args -> forall acc,
      (if mvp_inner_occ_h Σ kn a then mvp_visit acc g (0 + q) a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b then mvp_visit acc g (1 + q) b
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up b) then
                (fix go (c : term) : list mvp_key :=
                   match c with tUp _ _ c' => go c' | _ => mvp_visit acc g (1 + q) c end) b
              else acc
            else acc
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                (fix go (b : term) : list mvp_key :=
                   match b with tUp _ _ c => go c | _ => mvp_visit acc g (0 + q) b end) a
              else acc
            else acc
          | _ => acc
          end) =
      (if mvp_inner_occ_h Σ kn a && is_nil (mvp_occ_captures q a) then mvp_visit_s4 acc g (0 + q) a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && is_nil (mvp_occ_captures (S q) b) then mvp_visit_s4 acc g (1 + q) b
            else acc
          | _ => acc
          end).
    { intros a ha acc0. destruct (IH _ _ _ eq_refl a ha) as [IHa IHl].
      destruct (mvp_nc_inv _ _ _ _ _ hnc ha) as [hi [hl [hc hu]]].
      destruct (mvp_inner_occ_h Σ kn a) eqn:eo.
      - destruct (hi eq_refl) as [hn hnca]. rw hn. exact (IHa _ _ hnca).
      - cbn [andb]. destruct a; try reflexivity;
        try (rw (mvp_up_occ_h_tUp _ _ _ _ _ _ _ hu); reflexivity).
        rw (mvp_up_occ_h_lam _ _ _ _ _ _ _ _ _ _ _ hu) (mvp_lam_cond_eq _ _ _ (hc _ _ _ _ _ _ eq_refl)).
        destruct (_ && _); [|reflexivity]. exact (IHl _ _ _ _ _ _ eq_refl _ _ (hl _ _ _ _ _ _ eq_refl)). }
    clear IH hnc. induction args as [|a args IHs] in acc, hargs |- *; [reflexivity|].
    cbn [fold_left]. rw (hargs a (or_introl eq_refl)). apply IHs. intros a' ha'. exact (hargs a' (or_intror ha')). }
  rw mvp_occ_k_eq_s4; [|reflexivity]. exact hnc.
Qed.

Definition mvp_arg_nc (q : nat) (a : term) : Prop :=
  (mvp_inner_occ_h Σ kn a = true -> is_nil (mvp_occ_captures q a) = true /\ mvp_nc q a) /\
  (forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_nc (S q) b) /\
  (forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_lam_inner_occ_h Σ kn a = true ->
       is_nil (mvp_occ_captures (S q) b) = true) /\ mvp_up_occ_h Σ kn a = false.

Lemma mvp_visit_arg_eq_s4 g q acc a : mvp_arg_nc q a -> mvp_visit_arg g q acc a = mvp_visit_arg_s4 g q acc a.
Proof.
  intros [hi [hl [hc hu]]]. rw /mvp_visit_arg /mvp_visit_arg_s4.
  destruct (mvp_inner_occ_h Σ kn a) eqn:eo.
  - destruct (hi eq_refl) as [hn hnca]. rw hn. exact (mvp_visit_eq_s4 _ _ _ _ hnca).
  - cbn [andb]. destruct a as [| | | | | | na sA sS A B a6| | | | | | | | | | | | | ]; try reflexivity;
    try (rw (mvp_up_occ_h_tUp _ _ _ _ _ _ _ hu); reflexivity).
    rw (mvp_up_occ_h_lam _ _ _ _ _ _ _ _ _ _ _ hu) (mvp_lam_cond_eq _ _ _ (hc _ _ _ _ _ _ eq_refl)).
    destruct (_ && _); [|reflexivity]. exact (mvp_visit_eq_s4 _ _ _ _ (hl _ _ _ _ _ _ eq_refl)).
Qed.

Lemma mvp_visit_args_eq_s4 acc g q t : mvp_nc q t -> mvp_visit_args acc g q t = mvp_visit_args_s4 acc g q t.
Proof.
  intros hnc. rw /mvp_visit_args /mvp_visit_args_s4.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity. destruct (_ && _); [|reflexivity].
  have h : forall a, In a args -> mvp_arg_nc q a by (intros a ha; exact (mvp_nc_inv _ _ _ _ _ hnc ha)).
  clear hnc. induction args as [|a args IH] in acc, h |- *; [reflexivity|].
  cbn [fold_left]. rw (mvp_visit_arg_eq_s4 _ _ _ _ (h a (or_introl eq_refl))). apply IH.
  intros a' ha'. exact (h a' (or_intror ha')).
Qed.

Lemma mvp_fields_visit_eq_s4 acc g q T : (forall i d, nth_error T i = Some d -> mvp_nc (q + i) d.(decl_type)) ->
  mvp_fields_visit acc g q T = mvp_fields_visit_s4 acc g q T.
Proof.
  induction T as [|d T IH] in acc, q |- *; intros h; [reflexivity|]. cbn [mvp_fields_visit mvp_fields_visit_s4].
  rw mvp_visit_args_eq_s4; [rw -(Nat.add_0_r q); exact (h 0 d eq_refl)|].
  apply IH. intros i d' hi. replace (S q + i) with (q + S i) by lia. exact (h (S i) d' hi).
Qed.

(** Every field type of the block captures nothing at its inner occurrences
    reached without a lambda: the stage 4 situation. *)
Definition mvp_src_nc : Prop :=
  forall b c i d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
    mvp_nc i d.(decl_type).

Theorem mvp_inner_keys_eq_s4 : mvp_src_nc -> mvp_inner_keys = mvp_inner_keys_s4.
Proof.
  intros hs. rw /mvp_inner_keys /mvp_inner_keys_s4. generalize (@nil mvp_key) as acc.
  unfold mvp_src_nc in hs. induction (ind_bodies md) as [|b bs IH]; intros acc; [reflexivity|].
  cbn [fold_left]. rw IH; [intros b' c i d hb; exact (hs b' c i d (or_intror hb))|]. f_equal.
  have hsb := hs b. clear IH hs.
  induction (ind_ctors b) as [|c cs IH'] in acc, hsb |- *; [reflexivity|].
  cbn [fold_left]. rw IH'; [intros c' i d hb hc; exact (hsb c' i d hb (or_intror hc))|]. f_equal.
  rw /mvp_ctor_visit /mvp_ctor_visit_s4 mvp_fields_visit_eq_s4; [|reflexivity].
  intros i d hi. exact (hsb c i d (or_introl eq_refl) (or_introl eq_refl) hi).
Qed.

Theorem mvp_arg_c_eq_s4 g q cs a : mvp_src_nc -> mvp_arg_nc q a -> mvp_arg_c g q cs a = mvp_arg_c_s4 g q cs a.
Proof.
  intros hs [hi [hl [hc hu]]]. rw /mvp_arg_c /mvp_arg_c_s4 (mvp_inner_keys_eq_s4 hs).
  rw /mvp_inner_view /mvp_inner_view_s4. destruct (mvp_inner_occ_h Σ kn a) eqn:eo.
  - destruct (hi eq_refl) as [hn hnca]. rw hn. cbn [andb]. change (0 + q) with q.
    rw (mvp_occ_k_eq_s4 _ _ _ _ hnca). destruct (mvp_occ_k_s4 _ g q a) as [[ind' k']|]; [|reflexivity].
    rw (mvp_lcs_occ _ _ _ _ _ _ _ (tInd _ _ _) eo eq_refl).
    destruct (mvp_occ_captures q a); [|discriminate hn]. by rw /mvp_ref_idx /= app_nil_r.
  - cbn [andb]. destruct a as [| | | | | | na sA sS A B a6| | | | | | | | | | | | | ]; try reflexivity;
    try (rw (mvp_up_occ_h_tUp _ _ _ _ _ _ _ hu); reflexivity).
    rw (mvp_up_occ_h_lam _ _ _ _ _ _ _ _ _ _ _ hu) (mvp_lam_cond_eq _ _ _ (hc _ _ _ _ _ _ eq_refl)).
    destruct (_ && is_nil (mvp_occ_captures (S q) a6)) eqn:el; [|reflexivity]. change (1 + q) with (S q).
    rw (mvp_occ_k_eq_s4 _ _ _ _ (hl _ _ _ _ _ _ eq_refl)).
    destruct (mvp_occ_k_s4 _ g (S q) a6) as [[ind' k']|]; [|reflexivity].
    move/andP: el => [hla hn]. rw (mvp_lcs_lam _ _ _ _ _ _ _ _ _ _ hla).
    destruct (mvp_occ_captures (S q) a6); [|discriminate hn]. by rw /mvp_ref_idx /= app_nil_r.
Qed.

(** One step: from an occurrence to the inner occurrence of one of its key
    arguments; [mvp_reach] is the reflexive-transitive closure. *)
Definition mvp_step (g q : nat) (t : term) (q' : nat) (t' : term) : Prop :=
  exists ind u args a n, t = tInd ind u args /\ mvp_iocc Σ kn t && (g <=? q) = true /\
    In a (firstn (mvp_ind_npars ind args) args) /\ mvp_inner_view q a = Some (n, t') /\ q' = n + q.

Inductive mvp_reach (g : nat) : nat -> term -> nat -> term -> Prop :=
| mvp_reach_refl q t : mvp_reach g q t q t
| mvp_reach_cons q t q1 t1 q2 t2 : mvp_step g q t q1 t1 -> mvp_reach g q1 t1 q2 t2 -> mvp_reach g q t q2 t2.

Lemma mvp_reach_trans g q t q1 t1 q2 t2 : mvp_reach g q t q1 t1 -> mvp_reach g q1 t1 q2 t2 -> mvp_reach g q t q2 t2.
Proof. induction 1; [done|]. intros h. econstructor; [eassumption|]. auto. Qed.

Lemma mvp_reach_inv g q t q2 t2 : mvp_reach g q t q2 t2 ->
  (q2 = q /\ t2 = t) \/ exists q1 t1, mvp_step g q t q1 t1 /\ mvp_reach g q1 t1 q2 t2.
Proof. destruct 1; [left; split; reflexivity|right; eauto]. Qed.

(** A property inherited by the arguments of an inductive type and by the
    body of a lambda holds along reachability. *)
Lemma mvp_reach_pres (P : term -> Prop) g q t q2 t2 :
  (forall ind u args a, P (tInd ind u args) -> In a args -> P a) ->
  (forall na sA sS A B b, P (tLambda na sA sS A B b) -> P b) ->
  (forall s s' b, P (tUp s s' b) -> P b) ->
  mvp_reach g q t q2 t2 -> P t -> P t2.
Proof.
  intros hI hL hU. induction 1 as [|q t q1 t1 q2 t2 hs hr IH]; [done|]. intros hp. apply IH.
  destruct hs as (ind & u & args & a & n & -> & _ & ha & hv & ->).
  have hpa := hI _ _ _ _ hp (mvp_in_firstn _ _ _ ha).
  have hS : forall x, P x -> P (mvp_strip_up x).
  { clear -hU. intros x. induction x; intros hx; try exact hx. exact (IHx (hU _ _ _ hx)). }
  destruct (mvp_inner_view_inv _ _ _ _ hv) as [(_ & e & _)|[(_ & _ & _ & na & sA & sS & A & B & e)|[(_ & e & _)|(_ & _ & _ & na & sA & sS & A & B & b & e & e')]]]; subst; [done| | |].
  - exact (hL _ _ _ _ _ _ hpa).
  - exact (hS _ hpa).
  - exact (hS _ (hL _ _ _ _ _ _ hpa)).
Qed.

(** [K] contains the key of every occurrence reachable from [t]. *)
Definition mvp_closed_keys (K : list mvp_key) (g q : nat) (t : term) : Prop :=
  forall q2 t2 ind k, mvp_reach g q t q2 t2 -> mvp_occ_k K g q2 t2 = Some (ind, k) -> In k K.

(** ... and of every one strictly below [t]. *)
Definition mvp_covered (K : list mvp_key) (g q : nat) (t : term) : Prop :=
  forall q1 t1, mvp_step g q t q1 t1 -> mvp_closed_keys K g q1 t1.

Lemma mvp_closed_covered K g q t : mvp_closed_keys K g q t -> mvp_covered K g q t.
Proof. intros h q1 t1 hs q2 t2 ind k hr. apply h. econstructor; eassumption. Qed.

Lemma mvp_closed_reach K g q t q2 t2 : mvp_closed_keys K g q t -> mvp_reach g q t q2 t2 -> mvp_closed_keys K g q2 t2.
Proof. intros h hr q3 t3 ind k hr'. apply h. exact (mvp_reach_trans _ _ _ _ _ _ _ hr hr'). Qed.

Lemma mvp_closed_intro K g q t : (forall ind k, mvp_occ_k K g q t = Some (ind, k) -> In k K) ->
  mvp_covered K g q t -> mvp_closed_keys K g q t.
Proof.
  intros h hc q2 t2 ind k hr ho. destruct (mvp_reach_inv _ _ _ _ _ hr) as [[-> ->]|(q1 & t1 & hs & hr')].
  - exact (h _ _ ho).
  - exact (hc _ _ hs _ _ _ _ hr' ho).
Qed.

Lemma mvp_base_in_app K E k : In k K -> mvp_base_in (K ++ E) k = mvp_base_in K k.
Proof.
  induction K as [|k' K IH]; [intros []|]. intros h. cbn [app mvp_base_in].
  destruct (k == k') eqn:e; [reflexivity|]. f_equal. apply IH.
  destruct h as [<-|h]; [by rw eqb_refl in e|exact h].
Qed.

(** Stability: a key read against [K] does not depend on the bases of keys
    outside [K]. *)
Lemma mvp_occ_k_stable g t : forall q K K', mvp_covered K g q t ->
  (forall k, In k K -> mvp_base_in K' k = mvp_base_in K k) -> mvp_occ_k K' g q t = mvp_occ_k K g q t.
Proof.
  induction t as [t IH] using mvp_occ_ind_u. intros q K K' hc hb.
  rw !mvp_occ_k_eq. destruct (mvp_iocc Σ kn t && (g <=? q)) eqn:ec; [|reflexivity].
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  f_equal; f_equal; f_equal. apply map_ext_in => a ha. rw /mvp_arg_k.
  destruct (mvp_inner_view q a) as [[n t']|] eqn:ev; [|reflexivity].
  have hs : mvp_step g q (tInd ind u args) (n + q) t' by exists ind, u, args, a, n.
  have hcl := hc _ _ hs.
  have IHt' : mvp_occ_k K' g (n + q) t' = mvp_occ_k K g (n + q) t'.
  { destruct (IH ind u args eq_refl a (mvp_in_firstn _ _ _ ha)) as [Pa [Pb [Pu Pg]]].
    destruct (mvp_inner_view_inv _ _ _ _ ev) as [(-> & -> & _)|[(-> & _ & _ & na & sA & sS & A & B & ->)|[(-> & -> & _)|(-> & _ & _ & na & sA & sS & A & B & b & -> & ->)]]].
    - apply Pa; [exact (mvp_closed_covered _ _ _ _ hcl)|exact hb].
    - apply (Pb na sA sS A B t' eq_refl); [exact (mvp_closed_covered _ _ _ _ hcl)|exact hb].
    - apply Pu; [exact (mvp_closed_covered _ _ _ _ hcl)|exact hb].
    - apply (Pg na sA sS A B b eq_refl); [exact (mvp_closed_covered _ _ _ _ hcl)|exact hb]. }
  rw IHt'. destruct (mvp_occ_k K g (n + q) t') as [[ind' k']|] eqn:eo; [|reflexivity].
  rw (hb k' (hcl _ _ _ _ (mvp_reach_refl _ _ _) eo)). reflexivity.
Qed.

Lemma mvp_closed_ext_eq K E g q t q2 t2 : mvp_closed_keys K g q t -> mvp_reach g q t q2 t2 ->
  mvp_occ_k (K ++ E) g q2 t2 = mvp_occ_k K g q2 t2.
Proof.
  intros h hr. apply mvp_occ_k_stable.
  - exact (mvp_closed_covered _ _ _ _ (mvp_closed_reach _ _ _ _ _ _ h hr)).
  - intros k hk. exact (mvp_base_in_app _ _ _ hk).
Qed.

Lemma mvp_closed_ext K E g q t : mvp_closed_keys K g q t -> mvp_closed_keys (K ++ E) g q t.
Proof.
  intros h q2 t2 ind k hr ho. rw (mvp_closed_ext_eq _ _ _ _ _ _ _ h hr) in ho.
  apply in_or_app. left. exact (h _ _ _ _ hr ho).
Qed.

Lemma mvp_covered_ext K E g q t : mvp_covered K g q t -> mvp_covered (K ++ E) g q t.
Proof. intros h q1 t1 hs. apply mvp_closed_ext. exact (h _ _ hs). Qed.

Lemma mvp_add_ext k acc : exists E, mvp_add k acc = acc ++ E.
Proof. rw /mvp_add. destruct existsb; [exists []; by rw app_nil_r|by eexists]. Qed.

Lemma mvp_add_in k acc : In k (mvp_add k acc).
Proof.
  rw /mvp_add. destruct existsb eqn:e.
  - apply existsb_exists in e as [x [hx e]]. destruct (eqb_spec k x) as [->|]; [exact hx|discriminate].
  - apply in_or_app. right. now left.
Qed.

Lemma mvp_add_inv k acc k' : In k' (mvp_add k acc) -> In k' acc \/ k' = k.
Proof.
  rw /mvp_add. destruct existsb; [now left|]. intros h.
  apply in_app_or in h as [h|[<-|[]]]; [now left|now right].
Qed.

Lemma mvp_add_nodup k acc : NoDup acc -> NoDup (mvp_add k acc).
Proof.
  rw /mvp_add. destruct existsb eqn:e; [done|]. intros h.
  have hk : ~ In k acc.
  { intros hk. have e' : existsb (fun k' => k == k') acc = true.
    { apply existsb_exists. exists k. split; [exact hk|by rw eqb_refl]. }
    by rw e' in e. }
  clear e. induction h as [|x l hx hl ih]; cbn; constructor.
  - intros [].
  - constructor.
  - intros hin. apply in_app_or in hin as [hin|[<-|[]]]; [exact (hx hin)|apply hk; now left].
  - apply ih. intros hin. apply hk. now right.
Qed.

(** Generic append-only folds. *)
Lemma mvp_fold_ext {A} (F : list mvp_key -> A -> list mvp_key) (Q : list mvp_key -> A -> Prop) l acc :
  (forall acc x, In x l -> (exists E, F acc x = acc ++ E) /\ Q (F acc x) x /\ (NoDup acc -> NoDup (F acc x))) ->
  (forall K E x, In x l -> Q K x -> Q (K ++ E) x) ->
  (exists E, fold_left F l acc = acc ++ E) /\ (forall x, In x l -> Q (fold_left F l acc) x) /\
  (NoDup acc -> NoDup (fold_left F l acc)).
Proof.
  induction l as [|x l IH] in acc |- *; intros hF hQ; cbn [fold_left].
  - split; [exists []; by rw app_nil_r|split; [intros ? []|done]].
  - destruct (hF acc x (or_introl eq_refl)) as [[E1 e1] [hq hn]].
    destruct (IH (F acc x)) as [[E2 e2] [hq' hn']].
    { intros acc' y hy. exact (hF acc' y (or_intror hy)). }
    { intros K E y hy. exact (hQ K E y (or_intror hy)). }
    split; [exists (E1 ++ E2); by rw e2 e1 app_assoc|split].
    + intros y [<-|hy]; [|exact (hq' y hy)]. rw e2. exact (hQ _ _ _ (or_introl eq_refl) hq).
    + intros h. exact (hn' (hn h)).
Qed.

Lemma mvp_fold_app {A} (F : list mvp_key -> A -> list mvp_key) l acc :
  (forall acc x, In x l -> exists E, F acc x = acc ++ E) -> exists E, fold_left F l acc = acc ++ E.
Proof.
  induction l as [|x l IH] in acc |- *; intros hF; cbn [fold_left]; [exists []; by rw app_nil_r|].
  destruct (hF acc x (or_introl eq_refl)) as [E1 e1].
  destruct (IH (F acc x)) as [E2 e2]; [intros ? y hy; exact (hF _ y (or_intror hy))|].
  exists (E1 ++ E2). by rw e2 e1 app_assoc.
Qed.

Lemma mvp_fold_inv {A} (F : list mvp_key -> A -> list mvp_key) (R : list mvp_key -> A -> mvp_key -> Prop) l acc k :
  (forall acc x, In x l -> exists E, F acc x = acc ++ E) ->
  (forall acc x k, In x l -> In k (F acc x) -> In k acc \/ R (F acc x) x k) ->
  (forall K E x k, In x l -> R K x k -> R (K ++ E) x k) ->
  In k (fold_left F l acc) -> In k acc \/ exists x, In x l /\ R (fold_left F l acc) x k.
Proof.
  induction l as [|x l IH] in acc |- *; intros hF hI hR; cbn [fold_left]; [now left|]. intros h.
  have hF' : forall acc x, In x l -> exists E, F acc x = acc ++ E by (intros ? ? hy; exact (hF _ _ (or_intror hy))).
  destruct (IH (F acc x) hF' (fun acc y k hy => hI acc y k (or_intror hy))
    (fun K E y k hy => hR K E y k (or_intror hy)) h) as [h1|(y & hy & hr)].
  - destruct (hI acc x k (or_introl eq_refl) h1) as [h2|h2]; [now left|right].
    exists x. split; [now left|].
    destruct (mvp_fold_app F l (F acc x) hF') as [E e].
    rw e. exact (hR _ _ _ _ (or_introl eq_refl) h2).
  - right. exists y. split; [now right|exact hr].
Qed.

Lemma mvp_iocc_args_split ind u args : mvp_iocc Σ kn (tInd ind u args) ->
  forallb (no_ind_occ kn) (skipn (mvp_ind_npars ind args) args).
Proof.
  rw /mvp_iocc /mvp_ind_npars. destruct (negb _); [|discriminate]. cbn [andb].
  destruct lookup_global as [[|c]|]; try discriminate. destruct nth_error; [|discriminate].
  by move/andP=> [_ ->].
Qed.

Lemma mvp_view_firstn ind u args q a n t' : mvp_iocc Σ kn (tInd ind u args) -> In a args ->
  mvp_inner_view q a = Some (n, t') -> In a (firstn (mvp_ind_npars ind args) args).
Proof.
  intros h ha ev. have e := firstn_skipn (mvp_ind_npars ind args) args.
  rw -e in ha. apply in_app_or in ha as [ha|ha]; [exact ha|exfalso].
  have h1 := proj1 (forallb_forall _ _) (mvp_iocc_args_split _ _ _ h) a ha.
  by rw (mvp_inner_view_some_occ _ _ _ _ ev) in h1.
Qed.

Lemma mvp_visit_spec g t : forall q acc,
  (exists E, mvp_visit acc g q t = acc ++ E) /\ mvp_closed_keys (mvp_visit acc g q t) g q t /\
  (NoDup acc -> NoDup (mvp_visit acc g q t)).
Proof.
  induction t as [t IH] using mvp_occ_ind_u. intros q acc.
  rw mvp_visit_eq. destruct (mvp_iocc Σ kn t && (g <=? q)) eqn:ec.
  2:{ split; [exists []; by rw app_nil_r|split; [|done]]. apply mvp_closed_intro.
      - intros ind k h. rw mvp_occ_k_eq ec in h. discriminate.
      - intros q1 t1 (ind' & u' & args' & a & n & e & hc & _). congruence. }
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try discriminate.
  have eS : mvp_visit_args acc g q (tInd ind u args) = fold_left (mvp_visit_arg g q) args acc.
  { cbn [mvp_visit_args]. by rw ec. }
  rw eS.
  destruct (mvp_fold_ext (mvp_visit_arg g q)
    (fun K a => forall n t', mvp_inner_view q a = Some (n, t') -> mvp_closed_keys K g (n + q) t') args acc)
    as [[E1 e1] [hq hn]].
  { intros acc0 a ha. rw mvp_visit_arg_view. destruct (mvp_inner_view q a) as [[n t']|] eqn:ev.
    - destruct (IH ind u args eq_refl a ha) as [Pa [Pb [Pu Pg]]].
      have Pt : (exists E, mvp_visit acc0 g (n + q) t' = acc0 ++ E) /\
        mvp_closed_keys (mvp_visit acc0 g (n + q) t') g (n + q) t' /\ (NoDup acc0 -> NoDup (mvp_visit acc0 g (n + q) t')).
      { destruct (mvp_inner_view_inv _ _ _ _ ev) as [(-> & -> & _)|[(-> & _ & _ & na & sA & sS & A & B & ->)|[(-> & -> & _)|(-> & _ & _ & na & sA & sS & A & B & b & -> & ->)]]].
        - exact (Pa _ _).
        - exact (Pb na sA sS A B t' eq_refl _ _).
        - exact (Pu _ _).
        - exact (Pg na sA sS A B b eq_refl _ _). }
      destruct Pt as [h1 [h2 h3]]. split; [exact h1|split; [|exact h3]]. intros n0 t0 [= <- <-]. exact h2.
    - split; [exists []; by rw app_nil_r|split; [discriminate|done]]. }
  { intros K E a _ h n t' ev. exact (mvp_closed_ext _ _ _ _ _ (h n t' ev)). }
  have hcov : mvp_covered (fold_left (mvp_visit_arg g q) args acc) g q (tInd ind u args).
  { intros q1 t1 (ind' & u' & args' & a & n & e & _ & ha & ev & ->). injection e as <- <- <-.
    exact (hq a (mvp_in_firstn _ _ _ ha) n t1 ev). }
  destruct (mvp_occ_k (fold_left (mvp_visit_arg g q) args acc) g q (tInd ind u args)) as [[ind0 k0]|] eqn:eo.
  - destruct (mvp_add_ext k0 (fold_left (mvp_visit_arg g q) args acc)) as [E2 e2].
    split; [exists (E1 ++ E2); by rw e2 e1 app_assoc|split].
    + rw e2. apply mvp_closed_intro; [|exact (mvp_covered_ext _ _ _ _ _ hcov)].
      intros ind1 k1. rw (mvp_occ_k_stable g _ q _ _ hcov (fun k hk => mvp_base_in_app _ _ _ hk)) eo.
      intros [= _ <-]. rw -e2. apply mvp_add_in.
    + intros h. exact (mvp_add_nodup _ _ (hn h)).
  - split; [exists E1; exact e1|split; [|exact hn]]. apply mvp_closed_intro; [|exact hcov].
    intros ? ? h. rw eo in h. discriminate.
Qed.

Lemma mvp_visit_args_spec g q t acc :
  (exists E, mvp_visit_args acc g q t = acc ++ E) /\ mvp_covered (mvp_visit_args acc g q t) g q t /\
  (NoDup acc -> NoDup (mvp_visit_args acc g q t)).
Proof.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; cbn [mvp_visit_args];
    try (split; [exists []; by rw app_nil_r|split; [intros ? ? (? & ? & ? & ? & ? & ?e & _); discriminate|done]]).
  destruct (mvp_iocc Σ kn (tInd ind u args) && (g <=? q)) eqn:ec.
  2:{ split; [exists []; by rw app_nil_r|split; [|done]]. intros q1 t1 (ind' & u' & args' & a & n & e & hc & _). congruence. }
  destruct (mvp_fold_ext (mvp_visit_arg g q)
    (fun K a => forall n t', mvp_inner_view q a = Some (n, t') -> mvp_closed_keys K g (n + q) t') args acc)
    as [h1 [hq hn]].
  { intros acc0 a ha. rw mvp_visit_arg_view. destruct (mvp_inner_view q a) as [[n t']|] eqn:ev.
    - destruct (mvp_visit_spec g t' (n + q) acc0) as [h1 [h2 h3]]. split; [exact h1|split; [|exact h3]].
      intros n0 t0 [= <- <-]. exact h2.
    - split; [exists []; by rw app_nil_r|split; [discriminate|done]]. }
  { intros K E a _ h n t' ev. exact (mvp_closed_ext _ _ _ _ _ (h n t' ev)). }
  split; [exact h1|split; [|exact hn]].
  intros q1 t1 (ind' & u' & args' & a & n & e & _ & ha & ev & ->). injection e as <- <- <-.
  exact (hq a (mvp_in_firstn _ _ _ ha) n t1 ev).
Qed.

Lemma mvp_visit_args_inv_gen g q ind u args acc k :
  (forall a n t' acc0 k0, In a args -> mvp_inner_view q a = Some (n, t') -> In k0 (mvp_visit acc0 g (n + q) t') ->
     In k0 acc0 \/ exists q2 t2 ind1, mvp_reach g (n + q) t' q2 t2 /\
       mvp_occ_k (mvp_visit acc0 g (n + q) t') g q2 t2 = Some (ind1, k0)) ->
  In k (mvp_visit_args acc g q (tInd ind u args)) -> In k acc \/
  exists q1 t1 q2 t2 ind1, mvp_step g q (tInd ind u args) q1 t1 /\ mvp_reach g q1 t1 q2 t2 /\
    mvp_closed_keys (mvp_visit_args acc g q (tInd ind u args)) g q1 t1 /\
    mvp_occ_k (mvp_visit_args acc g q (tInd ind u args)) g q2 t2 = Some (ind1, k).
Proof.
  intros hIH. cbn [mvp_visit_args]. destruct (mvp_iocc Σ kn (tInd ind u args) && (g <=? q)) eqn:ec; [|now left].
  intros hin.
  pose R := fun K a k => exists n t' q2 t2 ind1, mvp_inner_view q a = Some (n, t') /\
     mvp_closed_keys K g (n + q) t' /\ mvp_reach g (n + q) t' q2 t2 /\ mvp_occ_k K g q2 t2 = Some (ind1, k).
  have hext : forall acc0 a, In a args -> exists E, mvp_visit_arg g q acc0 a = acc0 ++ E.
  { intros acc0 a _. rw mvp_visit_arg_view. destruct (mvp_inner_view q a) as [[n t']|].
    - exact (proj1 (mvp_visit_spec g t' (n + q) acc0)).
    - exists []. by rw app_nil_r. }
  have hinv : forall acc0 a k0, In a args -> In k0 (mvp_visit_arg g q acc0 a) ->
      In k0 acc0 \/ R (mvp_visit_arg g q acc0 a) a k0.
  { intros acc0 a k0 ha h. rw /R mvp_visit_arg_view in h |- *.
    destruct (mvp_inner_view q a) as [[n t']|] eqn:ev; [|now left].
    destruct (hIH a n t' acc0 k0 ha ev h) as [h'|(q2 & t2 & ind1 & hr & ho)]; [now left|right].
    exists n, t', q2, t2, ind1. split; [reflexivity|split; [exact (proj1 (proj2 (mvp_visit_spec g t' (n + q) acc0)))|]].
    split; [exact hr|exact ho]. }
  have hmono : forall K E a k0, In a args -> R K a k0 -> R (K ++ E) a k0.
  { intros K E a k0 _ (n & t' & q2 & t2 & ind1 & ev & hc & hr & ho). exists n, t', q2, t2, ind1.
    split; [exact ev|split; [exact (mvp_closed_ext _ _ _ _ _ hc)|split; [exact hr|]]].
    rw (mvp_closed_ext_eq _ _ _ _ _ _ _ hc hr). exact ho. }
  destruct (mvp_fold_inv (mvp_visit_arg g q) R args acc k hext hinv hmono hin)
    as [h|(a & ha & n & t' & q2 & t2 & ind1 & ev & hc & hr & ho)]; [now left|right].
  exists (n + q), t', q2, t2, ind1. split.
  { exists ind, u, args, a, n. split; [reflexivity|split; [exact ec|split; [|split; [exact ev|reflexivity]]]].
    exact (mvp_view_firstn _ _ _ _ _ _ _ (proj1 (andb_prop _ _ ec)) ha ev). }
  split; [exact hr|split; [exact hc|exact ho]].
Qed.

Lemma mvp_visit_inv g t : forall q acc k, In k (mvp_visit acc g q t) -> In k acc \/
  exists q2 t2 ind, mvp_reach g q t q2 t2 /\ mvp_occ_k (mvp_visit acc g q t) g q2 t2 = Some (ind, k).
Proof.
  induction t as [t IH] using mvp_occ_ind_u. intros q acc k.
  destruct (mvp_visit_args_spec g q t acc) as [_ [hcov _]].
  rw mvp_visit_eq. destruct (mvp_iocc Σ kn t && (g <=? q)) eqn:ec; [|intros h; now left].
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try discriminate.
  have hIH : forall a n t' acc0 k0, In a args -> mvp_inner_view q a = Some (n, t') ->
      In k0 (mvp_visit acc0 g (n + q) t') -> In k0 acc0 \/
     exists q2 t2 ind1, mvp_reach g (n + q) t' q2 t2 /\ mvp_occ_k (mvp_visit acc0 g (n + q) t') g q2 t2 = Some (ind1, k0).
  { intros a n t' acc0 k0 ha ev. destruct (IH ind u args eq_refl a ha) as [Pa [Pb [Pu Pg]]].
    destruct (mvp_inner_view_inv _ _ _ _ ev) as [(-> & -> & _)|[(-> & _ & _ & na & sA & sS & A & B & ->)|[(-> & -> & _)|(-> & _ & _ & na & sA & sS & A & B & b & -> & ->)]]].
    - exact (Pa _ _ _).
    - exact (Pb na sA sS A B t' eq_refl _ _ _).
    - exact (Pu _ _ _).
    - exact (Pg na sA sS A B b eq_refl _ _ _). }
  have hS := mvp_visit_args_inv_gen g q ind u args acc k hIH.
  destruct (mvp_occ_k (mvp_visit_args acc g q (tInd ind u args)) g q (tInd ind u args)) as [[ind0 k0]|] eqn:eo.
  - destruct (mvp_add_ext k0 (mvp_visit_args acc g q (tInd ind u args))) as [E2 e2]. intros hin.
    destruct (mvp_add_inv _ _ _ hin) as [hin'|ek]; [clear hin; rename hin' into hin|subst k]; rw e2.
    + destruct (hS hin) as [h|(q1 & t1 & q2 & t2 & ind1 & hs & hr & hc & ho)]; [now left|right].
      exists q2, t2, ind1. split; [econstructor; eassumption|].
      rw (mvp_closed_ext_eq _ _ _ _ _ _ _ hc hr). exact ho.
    + right. exists q, (tInd ind u args), ind0. split; [constructor|].
      rw (mvp_occ_k_stable g _ q _ _ hcov (fun k hk => mvp_base_in_app _ _ _ hk)). exact eo.
  - intros hin. destruct (hS hin) as [h|(q1 & t1 & q2 & t2 & ind1 & hs & hr & hc & ho)]; [now left|right].
    exists q2, t2, ind1. split; [econstructor; eassumption|exact ho].
Qed.

Lemma mvp_visit_args_inv g q t acc k : In k (mvp_visit_args acc g q t) -> In k acc \/
  exists q1 t1 q2 t2 ind1, mvp_step g q t q1 t1 /\ mvp_reach g q1 t1 q2 t2 /\
    mvp_closed_keys (mvp_visit_args acc g q t) g q1 t1 /\ mvp_occ_k (mvp_visit_args acc g q t) g q2 t2 = Some (ind1, k).
Proof.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try (cbn [mvp_visit_args]; intros h; now left).
  apply mvp_visit_args_inv_gen. intros a n t' acc0 k0 _ _. apply mvp_visit_inv.
Qed.

Lemma mvp_fields_visit_spec g T : forall q acc,
  (exists E, mvp_fields_visit acc g q T = acc ++ E) /\
  (forall i d, nth_error T i = Some d -> mvp_covered (mvp_fields_visit acc g q T) g (q + i) d.(decl_type)) /\
  (NoDup acc -> NoDup (mvp_fields_visit acc g q T)).
Proof.
  induction T as [|d T IH]; intros q acc; cbn [mvp_fields_visit].
  - split; [exists []; by rw app_nil_r|split; [intros [|i] ? [=]|done]].
  - destruct (mvp_visit_args_spec g q d.(decl_type) acc) as [[E1 e1] [hc hn]].
    destruct (IH (S q) (mvp_visit_args acc g q d.(decl_type))) as [[E2 e2] [hc' hn']].
    split; [exists (E1 ++ E2); by rw e2 e1 app_assoc|split].
    + intros [|i] d' hi; cbn in hi.
      * injection hi as <-. rw e2 Nat.add_0_r. exact (mvp_covered_ext _ _ _ _ _ hc).
      * rw Nat.add_succ_r. exact (hc' i d' hi).
    + intros h. exact (hn' (hn h)).
Qed.

Lemma mvp_fields_visit_inv g T : forall q acc k, In k (mvp_fields_visit acc g q T) -> In k acc \/
  exists i d q1 t1 q2 t2 ind, nth_error T i = Some d /\ mvp_step g (q + i) d.(decl_type) q1 t1 /\
    mvp_reach g q1 t1 q2 t2 /\ mvp_closed_keys (mvp_fields_visit acc g q T) g q1 t1 /\
    mvp_occ_k (mvp_fields_visit acc g q T) g q2 t2 = Some (ind, k).
Proof.
  induction T as [|d T IH]; intros q acc k; cbn [mvp_fields_visit]; [intros h; now left|]. intros h.
  destruct (IH _ _ _ h) as [h1|(i & d' & q1 & t1 & q2 & t2 & ind & hi & hs & hr & hc & ho)].
  - destruct (mvp_visit_args_inv g q d.(decl_type) acc k h1) as [h2|(q1 & t1 & q2 & t2 & ind & hs & hr & hc & ho)];
      [now left|right].
    destruct (mvp_fields_visit_spec g T (S q) (mvp_visit_args acc g q d.(decl_type))) as [[E e] _].
    exists 0, d, q1, t1, q2, t2, ind. rw Nat.add_0_r e.
    split; [reflexivity|split; [exact hs|split; [exact hr|split]]].
    + exact (mvp_closed_ext _ _ _ _ _ hc).
    + rw (mvp_closed_ext_eq _ _ _ _ _ _ _ hc hr). exact ho.
  - right. exists (S i), d', q1, t1, q2, t2, ind. rw Nat.add_succ_r.
    split; [exact hi|split; [exact hs|split; [exact hr|split; [exact hc|exact ho]]]].
Qed.

(** The inner keys: no duplicate, and every key strictly below a field
    occurrence is among them. *)
Lemma mvp_inner_keys_spec : NoDup mvp_inner_keys /\
  forall b c i d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
    mvp_covered mvp_inner_keys (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type).
Proof.
  pose Qc := fun K (c : constructor_body) => forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
    mvp_covered K (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type).
  have hc : forall (b : one_inductive_body) acc,
    (exists E, fold_left (fun acc c => mvp_ctor_visit acc (List.rev c.(cstr_args))) b.(ind_ctors) acc = acc ++ E) /\
    (forall c, In c b.(ind_ctors) -> Qc (fold_left (fun acc c => mvp_ctor_visit acc (List.rev c.(cstr_args))) b.(ind_ctors) acc) c) /\
    (NoDup acc -> NoDup (fold_left (fun acc c => mvp_ctor_visit acc (List.rev c.(cstr_args))) b.(ind_ctors) acc)).
  { intros b acc. apply mvp_fold_ext.
    - intros acc0 c _. rw /mvp_ctor_visit.
      destruct (mvp_fields_visit_spec (mvp_first_occ (List.rev c.(cstr_args))) (List.rev c.(cstr_args)) 0 acc0) as [h1 [h2 h3]].
      split; [exact h1|split; [|exact h3]]. intros i d hi. exact (h2 i d hi).
    - intros K E c _ h i d hi. exact (mvp_covered_ext _ _ _ _ _ (h i d hi)). }
  have hnil : NoDup (@nil mvp_key) by constructor.
  destruct (mvp_fold_ext (fun acc b => fold_left (fun acc c => mvp_ctor_visit acc (List.rev c.(cstr_args))) b.(ind_ctors) acc)
    (fun K b => forall c, In c b.(ind_ctors) -> Qc K c) md.(ind_bodies) []) as [_ [hq hn]].
  - intros acc b _. destruct (hc b acc) as [h1 [h2 h3]]. split; [exact h1|split; [exact h2|exact h3]].
  - intros K E b _ h c hc' i d hi. exact (mvp_covered_ext _ _ _ _ _ (h c hc' i d hi)).
  - split; [exact (hn hnil)|]. intros b c i d hb hc' hi. exact (hq b hb c hc' i d hi).
Qed.

Lemma mvp_inner_keys_nodup : NoDup mvp_inner_keys.
Proof. exact (proj1 mvp_inner_keys_spec). Qed.

Lemma mvp_inner_keys_complete0 b c i d q1 t1 q2 t2 ind k : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_step (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type) q1 t1 ->
  mvp_reach (mvp_first_occ (List.rev c.(cstr_args))) q1 t1 q2 t2 ->
  mvp_occ_k mvp_inner_keys (mvp_first_occ (List.rev c.(cstr_args))) q2 t2 = Some (ind, k) -> In k mvp_inner_keys.
Proof. intros hb hc hi hs hr ho. exact (proj2 mvp_inner_keys_spec b c i d hb hc hi _ _ hs _ _ _ _ hr ho). Qed.

Lemma mvp_inner_keys_inv0 k : In k mvp_inner_keys ->
  exists b c i d q1 t1 q2 t2 ind, In b md.(ind_bodies) /\ In c b.(ind_ctors) /\
    nth_error (List.rev c.(cstr_args)) i = Some d /\
    mvp_step (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type) q1 t1 /\
    mvp_reach (mvp_first_occ (List.rev c.(cstr_args))) q1 t1 q2 t2 /\
    mvp_occ_k mvp_inner_keys (mvp_first_occ (List.rev c.(cstr_args))) q2 t2 = Some (ind, k).
Proof.
  pose Rc := fun K (c : constructor_body) k => exists i d q1 t1 q2 t2 ind, nth_error (List.rev c.(cstr_args)) i = Some d /\
    mvp_step (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type) q1 t1 /\
    mvp_reach (mvp_first_occ (List.rev c.(cstr_args))) q1 t1 q2 t2 /\
    mvp_closed_keys K (mvp_first_occ (List.rev c.(cstr_args))) q1 t1 /\
    mvp_occ_k K (mvp_first_occ (List.rev c.(cstr_args))) q2 t2 = Some (ind, k).
  have hRc : forall K E c k, Rc K c k -> Rc (K ++ E) c k.
  { intros K E c k0 (i & d & q1 & t1 & q2 & t2 & ind & hi & hs & hr & hc & ho). exists i, d, q1, t1, q2, t2, ind.
    split; [exact hi|split; [exact hs|split; [exact hr|split; [exact (mvp_closed_ext _ _ _ _ _ hc)|]]]].
    rw (mvp_closed_ext_eq _ _ _ _ _ _ _ hc hr). exact ho. }
  pose Fc := fun acc (c : constructor_body) => mvp_ctor_visit acc (List.rev c.(cstr_args)).
  have hextc : forall acc c, exists E, Fc acc c = acc ++ E.
  { intros acc c. exact (proj1 (mvp_fields_visit_spec _ _ 0 acc)). }
  have hinvc : forall acc c k, In k (Fc acc c) -> In k acc \/ Rc (Fc acc c) c k.
  { intros acc c k0 h. destruct (mvp_fields_visit_inv _ _ 0 acc k0 h)
      as [h'|(i & d & q1 & t1 & q2 & t2 & ind & hi & hs & hr & hc & ho)]; [now left|right].
    exists i, d, q1, t1, q2, t2, ind. split; [exact hi|split; [exact hs|split; [exact hr|split; [exact hc|exact ho]]]]. }
  pose Fb := fun acc (b : one_inductive_body) => fold_left Fc b.(ind_ctors) acc.
  pose Rb := fun K (b : one_inductive_body) k => exists c, In c b.(ind_ctors) /\ Rc K c k.
  have hextb : forall acc b, In b md.(ind_bodies) -> exists E, Fb acc b = acc ++ E.
  { intros acc b _. apply mvp_fold_app. intros acc0 c _. apply hextc. }
  have hinvb : forall acc b k, In b md.(ind_bodies) -> In k (Fb acc b) -> In k acc \/ Rb (Fb acc b) b k.
  { intros acc b k0 _ h.
    exact (mvp_fold_inv Fc Rc b.(ind_ctors) acc k0 (fun acc0 c _ => hextc acc0 c)
      (fun acc0 c k1 _ => hinvc acc0 c k1) (fun K E c k1 _ => hRc K E c k1) h). }
  have hRb : forall K E b k, In b md.(ind_bodies) -> Rb K b k -> Rb (K ++ E) b k.
  { intros K E b k0 _ [c [hc h]]. exists c. split; [exact hc|exact (hRc _ _ _ _ h)]. }
  intros hk. destruct (mvp_fold_inv Fb Rb md.(ind_bodies) [] k hextb hinvb hRb hk)
    as [[]|(b & hb & c & hc & i & d & q1 & t1 & q2 & t2 & ind & hi & hs & hr & _ & ho)].
  exists b, c, i, d, q1, t1, q2, t2, ind.
  split; [exact hb|split; [exact hc|split; [exact hi|split; [exact hs|split; [exact hr|exact ho]]]]].
Qed.

(** The inner occurrence of a view is an inner occurrence; with the stage 3
    recogniser (arguments [nested_arg]) it has no step below it. *)
Lemma mvp_inner_view_occ q a n t : mvp_inner_view q a = Some (n, t) -> mvp_inner_occ_h Σ kn t = true.
Proof.
  intros h. destruct (mvp_inner_view_inv _ _ _ _ h) as [(_ & -> & h1)|[(_ & h1 & _ & na & sA & sS & A & B & ->)|[(_ & -> & h1)|(_ & h1 & _ & na & sA & sS & A & B & b & -> & ->)]]].
  - exact h1.
  - destruct (mvp_lam_inner_occ_h_inv _ _ _ h1) as (na' & sA' & sS' & A' & S' & t' & e & _ & _ & ht).
    injection e; intros; subst. exact ht.
  - exact (proj2 (proj2 (mvp_upl_occ_h_inv _ _ _ h1))).
  - destruct (mvp_lamup_occ_h_inv _ _ _ h1) as [_ (na' & sA' & sS' & A' & B' & t' & e & _ & _ & _ & ht)].
    injection e; intros; subst. exact ht.
Qed.

Lemma mvp_fold_visit_none g q l acc : (forall a, In a l -> mvp_inner_view q a = None) ->
  fold_left (mvp_visit_arg g q) l acc = acc.
Proof.
  induction l as [|a l IH] in acc |- *; intros h; [reflexivity|]. cbn [fold_left].
  rw mvp_visit_arg_view (h a (or_introl eq_refl)). apply IH. intros a' ha. apply h. now right.
Qed.

Lemma mvp_visit_args_r9 acc g q t : (mvp_iocc Σ kn t = true -> mvp_iocc_r9 Σ kn t = true) ->
  mvp_visit_args acc g q t = acc.
Proof.
  intros h. destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity. cbn [mvp_visit_args].
  destruct (mvp_iocc Σ kn (tInd ind u args)) eqn:hio; [|reflexivity]. cbn [andb]. destruct (g <=? q); [|reflexivity].
  destruct (mvp_iocc_r9_args _ _ _ _ _ (h eq_refl)) as [cdecl [hl hk]].
  have hs := mvp_iocc_args_split _ _ _ hio. rw /mvp_ind_npars hl in hs.
  apply mvp_fold_visit_none. intros a ha.
  destruct (mvp_inner_view q a) as [[n t]|] eqn:ev; [exfalso|reflexivity].
  have ea := firstn_skipn (ind_npars cdecl) args. rw -ea in ha. apply in_app_or in ha as [ha|ha].
  - have := proj1 (forallb_forall _ _) hk a ha. by rw (mvp_inner_view_some_not_key _ _ _ _ ev).
  - have := proj1 (forallb_forall _ _) hs a ha. by rw (mvp_inner_view_some_occ _ _ _ _ ev).
Qed.

Lemma mvp_fields_visit_r9 acc g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = true -> mvp_iocc_r9 Σ kn d.(decl_type) = true) ->
  mvp_fields_visit acc g q T = acc.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_fields_visit].
  rw mvp_visit_args_r9; [exact (h d (or_introl eq_refl))|]. apply IH. intros d' hd. apply h. now right.
Qed.

Lemma mvp_fold_id {A} (F : list mvp_key -> A -> list mvp_key) l acc :
  (forall acc x, In x l -> F acc x = acc) -> fold_left F l acc = acc.
Proof.
  induction l as [|x l IH] in acc |- *; intros h; [reflexivity|]. cbn [fold_left].
  rw (h acc x (or_introl eq_refl)). apply IH. intros ? y hy. apply h. now right.
Qed.

Lemma mvp_step_inner_s3 g q t q1 t1 : mvp_inner_occ_s3 Σ kn t = true -> ~ mvp_step g q t q1 t1.
Proof.
  intros hi (ind & u & args & a & n & -> & _ & ha & ev & _).
  destruct (mvp_inner_occ_s3_inv _ _ _ _ _ hi) as (cdecl & idecl & _ & _ & _ & _ & hn).
  have h1 := proj1 (forallb_forall _ _) hn a (mvp_in_firstn _ _ _ ha).
  have h2 := mvp_inner_view_some_not_key _ _ _ _ ev.
  rw /mvp_key_arg h1 in h2. discriminate.
Qed.

Lemma mvp_reach_inner_s3 g q1 t1 q2 t2 : mvp_inner_occ_s3 Σ kn t1 = true -> mvp_reach g q1 t1 q2 t2 -> q2 = q1 /\ t2 = t1.
Proof.
  intros hi hr. destruct (mvp_reach_inv _ _ _ _ _ hr) as [h|(q0 & t0 & hs & _)]; [exact h|].
  exfalso. exact (mvp_step_inner_s3 _ _ _ _ _ hi hs).
Qed.

(** Run 9: on a type of the previous recogniser the occurrence is read as
    before, and it has no inner key. *)
Lemma mvp_occurrence_eq0 g q t : mvp_iocc_r9 Σ kn t = true -> mvp_occurrence g q t = mvp_occurrence0 g q t.
Proof.
  intros h. rw /mvp_occurrence /mvp_occurrence0. destruct (mvp_iocc Σ kn t && (g <=? q)); [|reflexivity].
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  destruct (mvp_iocc_r9_args _ _ _ _ _ h) as [cdecl [hl hk]].
  f_equal; f_equal; f_equal. apply map_ext_in => a ha.
  move: ha. rw /mvp_ind_npars hl => ha. have hka := proj1 (forallb_forall _ _) hk a ha.
  apply mvp_arg_c_old.
  - destruct (mvp_inner_x_h Σ kn a) eqn:e; [|reflexivity]. move: hka. by rw (mvp_inner_x_h_not_key _ _ _ e).
  - destruct (mvp_up_occ_h Σ kn a) eqn:e; [|reflexivity]. move: hka. by rw (mvp_up_occ_h_not_key _ _ _ e).
Qed.

(** Stage 4 (D1): on a type of the run 9 recogniser the traversal reads
    the occurrence as [mvp_occurrence0], whatever the key list. *)
Lemma mvp_occ_k_r9 K g q t : mvp_iocc_r9 Σ kn t = true -> mvp_occ_k K g q t = mvp_occurrence0 g q t.
Proof.
  intros h. rw mvp_occ_k_eq /mvp_occurrence0. destruct (mvp_iocc Σ kn t && (g <=? q)); [|reflexivity].
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  destruct (mvp_iocc_r9_args _ _ _ _ _ h) as [cdecl [hl hk]].
  f_equal; f_equal; f_equal. apply map_ext_in => a ha. rw /mvp_arg_k.
  move: ha. rw /mvp_ind_npars hl => ha.
  destruct (mvp_inner_view q a) as [[n t]|] eqn:ev; [exfalso|reflexivity].
  have := proj1 (forallb_forall _ _) hk a ha. by rw (mvp_inner_view_some_not_key _ _ _ _ ev).
Qed.

(** Stage 4a (D1): with the run 9 stage 3 recogniser the traversal yields
    exactly the previous inner keys, and the compiled key arguments are the
    previous ones ([mvp_arg_c_eq_s3]); hence the whole compiler is the run 9
    stage 3 compiler.  Since stage 4b (recursive [mvp_inner_occ]) these
    statements take the hypothesis that every inner occurrence met by a
    view is one of the stage 3 recogniser ([mvp_src_s3]), i.e. none has an
    inner occurrence as argument. *)
Definition mvp_occ_s3 (q : nat) (t : term) : Prop :=
  forall ind u args a n t', t = tInd ind u args -> In a args -> mvp_inner_view q a = Some (n, t') ->
    mvp_inner_occ_s3 Σ kn t' = true.

Definition mvp_src_s3 : Prop :=
  forall b c i d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
    mvp_occ_s3 i d.(decl_type).

Definition mvp_fold_add (acc l : list mvp_key) : list mvp_key := fold_left (fun acc k => mvp_add k acc) l acc.

Lemma mvp_fold_add_cons acc k l : mvp_fold_add acc (k :: l) = mvp_fold_add (mvp_add k acc) l.
Proof. reflexivity. Qed.

Lemma mvp_fold_add_app acc l1 l2 : mvp_fold_add acc (l1 ++ l2) = mvp_fold_add (mvp_fold_add acc l1) l2.
Proof. by rw /mvp_fold_add fold_left_app. Qed.

Lemma mvp_fold_add_concat acc ls : mvp_fold_add acc (concat ls) = fold_left mvp_fold_add ls acc.
Proof. induction ls as [|l ls IH] in acc |- *; [reflexivity|]. cbn [concat fold_left]. by rw mvp_fold_add_app IH. Qed.

Lemma mvp_filter_and (P Q : mvp_key -> bool) X : filter P (filter Q X) = filter (fun x => P x && Q x) X.
Proof.
  induction X as [|x X IH]; [reflexivity|]. cbn.
  destruct (Q x) eqn:hq; destruct (P x) eqn:hp; cbn; rw ?hp ?hq IH; reflexivity.
Qed.

Lemma mvp_filter_ext' (P Q : mvp_key -> bool) X : (forall x, P x = Q x) -> filter P X = filter Q X.
Proof. intros h. induction X as [|x X IH]; [reflexivity|]. cbn. by rw h IH. Qed.

Lemma mvp_fold_add_dedup acc l :
  mvp_fold_add acc l = acc ++ filter (fun k => negb (existsb (fun k' => k == k') acc)) (mvp_dedup l).
Proof.
  induction l as [|k l IH] in acc |- *; [by rw /= app_nil_r|].
  rw mvp_fold_add_cons IH /mvp_add. cbn [mvp_dedup filter].
  destruct (existsb (fun k' => k == k') acc) eqn:e; cbn [negb].
  - f_equal. rw mvp_filter_and. apply mvp_filter_ext'. intros x. cbv beta.
    destruct (eqb_spec k x) as [<-|ne]; [by rw e|by rw andb_true_r].
  - rw -app_assoc. cbn [app]. f_equal. f_equal.
    rw mvp_filter_and. apply mvp_filter_ext'. intros x. cbv beta.
    rw existsb_app /= orb_false_r negb_orb. f_equal.
    destruct (eqb_spec x k) as [->|ne]; [by rw eqb_refl|]. destruct (eqb_spec k x); [congruence|reflexivity].
Qed.

Lemma mvp_fold_add_nil l : mvp_fold_add [] l = mvp_dedup l.
Proof.
  rw mvp_fold_add_dedup. cbn [app existsb negb].
  induction (mvp_dedup l) as [|x X IH]; [reflexivity|]. cbn. by rw IH.
Qed.

Lemma mvp_visit_inner_s3 acc g q t : mvp_inner_occ_s3 Σ kn t = true ->
  mvp_visit acc g q t = match mvp_occurrence0 g q t with Some (_, k) => mvp_add k acc | None => acc end.
Proof.
  intros h. have h9 := mvp_inner_occ_s3_iocc_r9 _ _ _ h.
  rw mvp_visit_eq mvp_visit_args_r9; [intros _; exact h9|].
  rw mvp_occ_k_r9; [exact h9|]. rw /mvp_occurrence0.
  destruct (mvp_iocc Σ kn t && (g <=? q)); reflexivity.
Qed.

Lemma mvp_visit_arg_s3 g q acc a : (forall n t, mvp_inner_view q a = Some (n, t) -> mvp_inner_occ_s3 Σ kn t = true) ->
  mvp_visit_arg g q acc a = mvp_fold_add acc (mvp_inner_key g q a).
Proof.
  intros h3. rw mvp_visit_arg_view /mvp_inner_key. destruct (mvp_inner_view q a) as [[n t]|] eqn:ev; [|reflexivity].
  rw mvp_visit_inner_s3; [exact (h3 _ _ eq_refl)|].
  destruct (mvp_occurrence0 g (n + q) t) as [[? k]|]; reflexivity.
Qed.

Lemma mvp_visit_args_s3 acc g q t : mvp_occ_s3 q t -> mvp_visit_args acc g q t = mvp_fold_add acc (mvp_occ_inner g q t).
Proof.
  intros h3. rw /mvp_visit_args /mvp_occ_inner. destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  destruct (mvp_iocc Σ kn (tInd ind u args) && (g <=? q)) eqn:ec; [|reflexivity].
  have hs : forall a, In a (skipn (mvp_ind_npars ind args) args) -> mvp_inner_view q a = None.
  { intros a ha. destruct (mvp_inner_view q a) as [[n t']|] eqn:ev; [|reflexivity]. exfalso.
    have h1 := proj1 (forallb_forall _ _) (mvp_iocc_args_split _ _ _ (proj1 (andb_prop _ _ ec))) a ha.
    by rw (mvp_inner_view_some_occ _ _ _ _ ev) in h1. }
  transitivity (fold_left (mvp_visit_arg g q) (firstn (mvp_ind_npars ind args) args ++ skipn (mvp_ind_npars ind args) args) acc).
  { by rw firstn_skipn. }
  rw fold_left_app (mvp_fold_visit_none g q _ _ hs) mvp_fold_add_concat. clear hs.
  have h3' : forall a, In a (firstn (mvp_ind_npars ind args) args) ->
    forall n t, mvp_inner_view q a = Some (n, t) -> mvp_inner_occ_s3 Σ kn t = true.
  { intros a ha n t ev. exact (h3 _ _ _ a n t eq_refl (mvp_in_firstn _ _ _ ha) ev). }
  clear h3. induction (firstn (mvp_ind_npars ind args) args) as [|a l IH] in acc, h3' |- *; [reflexivity|].
  cbn [map fold_left]. rw IH; [intros a' ha'; exact (h3' a' (or_intror ha'))|].
  rw mvp_visit_arg_s3; [exact (h3' a (or_introl eq_refl))|]. reflexivity.
Qed.

Lemma mvp_fields_visit_s3 acc g q T : (forall i d, nth_error T i = Some d -> mvp_occ_s3 (q + i) d.(decl_type)) ->
  mvp_fields_visit acc g q T = mvp_fold_add acc (mvp_field_inner g q T).
Proof.
  induction T as [|d T IH] in acc, q |- *; intros h3; [reflexivity|]. cbn [mvp_fields_visit mvp_field_inner].
  rw IH; [intros i d' hi; replace (S q + i) with (q + S i) by lia; exact (h3 (S i) d' hi)|].
  rw mvp_visit_args_s3; [rw -(Nat.add_0_r q); exact (h3 0 d eq_refl)|]. by rw mvp_fold_add_app.
Qed.

Theorem mvp_inner_keys_eq_s3 : mvp_src_s3 -> mvp_inner_keys = mvp_inner_keys_s3.
Proof.
  intros h3. rw /mvp_inner_keys /mvp_inner_keys_s3 -mvp_fold_add_nil mvp_fold_add_concat.
  generalize (@nil mvp_key) as acc. unfold mvp_src_s3 in h3.
  induction (ind_bodies md) as [|b bs IH]; intros acc; [reflexivity|].
  cbn [map fold_left]. rw IH; [intros b' c i d hb; exact (h3 b' c i d (or_intror hb))|]. f_equal.
  rw mvp_fold_add_concat. have h3b := h3 b. clear IH h3.
  induction (ind_ctors b) as [|c cs IH'] in acc, h3b |- *; [reflexivity|].
  cbn [map fold_left]. rw IH'; [intros c' i d hb hc; exact (h3b c' i d hb (or_intror hc))|]. f_equal.
  rw /mvp_ctor_visit /mvp_ctor_inner mvp_fields_visit_s3; [|reflexivity].
  intros i d hi. exact (h3b c i d (or_introl eq_refl) (or_introl eq_refl) hi).
Qed.

(** Since run 10 stage 1 the inner occurrence may capture earlier fields;
    the equality with the stage 3 reading takes the hypothesis that it
    does not ([mvp_occ_nocap]). *)
Definition mvp_occ_nocap (q : nat) (t : term) : Prop :=
  forall ind u args a n t', t = tInd ind u args -> In a args -> mvp_inner_view q a = Some (n, t') ->
    is_nil (mvp_occ_captures (n + q) t') = true.

Theorem mvp_arg_c_eq_s3 g q cs a : mvp_lc = false -> mvp_src_s3 ->
  (forall n t, mvp_inner_view q a = Some (n, t) -> mvp_inner_occ_s3 Σ kn t = true) ->
  (forall n t, mvp_inner_view q a = Some (n, t) -> is_nil (mvp_occ_captures (n + q) t) = true) ->
  mvp_arg_c g q cs a = mvp_arg_c_s3 g q cs a.
Proof.
  intros hlc hs h3 hn. rw /mvp_arg_c /mvp_arg_c_s3 (mvp_inner_keys_eq_s3 hs) hlc /mvp_lcs.
  destruct (mvp_inner_view q a) as [[n t]|] eqn:ev; [|reflexivity].
  have hn' := hn _ _ eq_refl. destruct (mvp_occ_captures (n + q) t); [|discriminate].
  rw /mvp_ref_idx /= app_nil_r.
  rw mvp_occ_k_r9; [exact (mvp_inner_occ_s3_iocc_r9 _ _ _ (h3 _ _ eq_refl))|reflexivity].
Qed.

Corollary mvp_occurrence_eq_s3 g q t : mvp_lc = false -> mvp_src_s3 -> mvp_occ_s3 q t -> mvp_occ_nocap q t ->
  mvp_occurrence g q t = mvp_occurrence_s3 g q t.
Proof.
  intros hlc hs h3 hn. rw /mvp_occurrence /mvp_occurrence_s3. destruct (_ && _); [|reflexivity].
  destruct t; try reflexivity. do 3 f_equal. apply map_ext_in => a ha. apply mvp_arg_c_eq_s3; [exact hlc|exact hs| |].
  - intros n t ev. exact (h3 _ _ _ a n t eq_refl (mvp_in_firstn _ _ _ ha) ev).
  - intros n t ev. exact (hn _ _ _ a n t eq_refl (mvp_in_firstn _ _ _ ha) ev).
Qed.

Lemma mvp_occ_inner_nil g q t : (mvp_iocc Σ kn t = true -> mvp_iocc_r9 Σ kn t = true) -> mvp_occ_inner g q t = [].
Proof.
  intros h. rw /mvp_occ_inner. destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity.
  destruct (mvp_iocc Σ kn (tInd ind u args)) eqn:hio; [|reflexivity]. cbn [andb]. destruct (g <=? q); [|reflexivity].
  destruct (mvp_iocc_r9_args _ _ _ _ _ (h eq_refl)) as [cdecl [hl hk]].
  rw /mvp_ind_npars hl. move: hk. generalize (firstn (ind_npars cdecl) args) => l.
  induction l as [|a l IH]; [reflexivity|]. cbn [map concat forallb]. move=> /andP [ha hl']. rw (IH hl') /mvp_inner_key.
  destruct (mvp_inner_view q a) as [[n t]|] eqn:ev; [|reflexivity].
  by rw (mvp_inner_view_some_not_key _ _ _ _ ev) in ha.
Qed.

Lemma mvp_field_inner_nil g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = true -> mvp_iocc_r9 Σ kn d.(decl_type) = true) ->
  mvp_field_inner g q T = [].
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_field_inner].
  rw (mvp_occ_inner_nil _ _ _ (h d (or_introl eq_refl))) IH; [|reflexivity].
  intros d' hd. apply h. now right.
Qed.

(** Every field recognised by [mvp_iocc] is recognised by the previous
    recogniser: no key argument of the block is an inner occurrence. *)
Definition mvp_src_r9 : Prop :=
  forall b c d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
  mvp_iocc Σ kn d.(decl_type) = true -> mvp_iocc_r9 Σ kn d.(decl_type) = true.

Lemma mvp_concat_map_nil {A B} (f : A -> list B) l : (forall x, In x l -> f x = []) -> concat (map f l) = [].
Proof.
  induction l as [|x l IH]; intros h; [reflexivity|]. cbn [map concat].
  rw (h x (or_introl eq_refl)) IH; [|reflexivity]. intros y hy. apply h. now right.
Qed.

Lemma mvp_inner_keys_s3_nil : mvp_src_r9 -> mvp_inner_keys_s3 = [].
Proof.
  intros h. rw /mvp_inner_keys_s3 mvp_concat_map_nil; [|reflexivity].
  intros b hb. apply mvp_concat_map_nil => c hc. apply mvp_field_inner_nil.
  intros d hd. apply (h b c d hb hc). exact (proj2 (in_rev _ _) hd).
Qed.

Lemma mvp_inner_keys_nil : mvp_src_r9 -> mvp_inner_keys = [].
Proof.
  intros h. rw /mvp_inner_keys. apply mvp_fold_id => acc b hb. apply mvp_fold_id => acc0 c hc.
  rw /mvp_ctor_visit. apply mvp_fields_visit_r9. intros d hd. apply (h b c d hb hc). exact (proj2 (in_rev _ _) hd).
Qed.

(** G5: the index arguments of an occurrence (renamed, at the field's own
    depth); empty for an index-free container. *)
Definition mvp_occ_indices (t : term) : list term :=
  match t with
  | tInd ind u args => map (nested_map_names mvp_rename) (skipn (mvp_ind_npars ind args) args)
  | _ => []
  end.

(** The pre-G7b-2 shape of an occurrence: every key argument mentions no
    earlier field or is a bare earlier field ([mvp_key_dep_okb]).  The
    closed-mode dependency check [mvp_deps_okb] imposes it on every
    occurrence ([mvp_deps_okb_simple] in NestedMvpTarget.v). *)
Definition mvp_occ_simpleb (q : nat) (t : term) : bool :=
  match t with
  | tInd ind u args => forallb (mvp_key_dep_okb q) (firstn (mvp_ind_npars ind args) args)
  | _ => true
  end.

Lemma mvp_occ_captures_simpleb q t : mvp_occ_simpleb q t -> mvp_occ_captures q t = mvp_occ_captures_old q t.
Proof. destruct t; try reflexivity. exact (mvp_occ_captures_simple _ _ _ _). Qed.

(** Bridging lemmas: a simple occurrence whose key mentions no bare variable
    has no captures, and its key is the lowered key prefix (the pre-G6b
    key).  (Since G7b-2 simplicity is needed: [list (T n)] has the capture
    [n] and no bare variable in its key.) *)
Lemma mvp_occurrence_rel_free g q t ind k : mvp_occurrence g q t = Some (ind, k) -> mvp_occ_simpleb q t ->
  (forall j, ~ In (tRel j) k.2) -> mvp_occ_captures q t = [].
Proof.
  rw /mvp_occurrence. destruct (mvp_iocc Σ kn t && (g <=? q)); [|discriminate].
  destruct t as [| | | | | | | | | | ind' u args| | | | | | | | | ]; try discriminate.
  remember (mvp_occ_captures q (tInd ind' u args)) as caps eqn:ec. intros [= <- <-] hs hno.
  have es : caps = mvp_occ_captures_old q (tInd ind' u args).
  { rw ec. exact (mvp_occ_captures_simple _ _ _ _ hs). }
  clear ec. destruct caps as [|i cs]; [reflexivity|].
  exfalso. destruct (mvp_occ_captures_old_rel _ _ _ _ _ _ (eq_sym es)) as [hin hlt].
  apply (hno (mvp_cap_index (i :: cs) i)). cbv beta iota zeta.
  apply in_map_iff. exists (tRel i). split; [|exact hin].
  cbv beta. rw (mvp_arg_c_old g q (i :: cs) (tRel i) (mvp_inner_x_h_rel _ _ _) (mvp_up_occ_h_rel _ _ i)) (mvp_abstract_rel (i :: cs) q i); [now left|exact hlt|reflexivity].
Qed.

Lemma mvp_occurrence_capfree g q t ind k : mvp_occurrence g q t = Some (ind, k) -> mvp_occ_captures q t = [] ->
  exists u args, (t = tInd ind u args) /\
    (k = (ind.(inductive_mind), u, map (fun a => if mvp_inner_x_h Σ kn a || mvp_up_occ_h Σ kn a then mvp_arg_c g q [] a
        else nested_map_names mvp_rename (mvp_lower q a)) (firstn (mvp_ind_npars ind args) args))) /\
    mvp_iocc Σ kn t /\ g <= q.
Proof.
  rw /mvp_occurrence. destruct (mvp_iocc Σ kn t && (g <=? q)) eqn:hc; [|discriminate].
  destruct t as [| | | | | | | | | | ind' u args| | | | | | | | | ]; try discriminate.
  remember (mvp_occ_captures q (tInd ind' u args)) as caps eqn:ec0. intros [= <- <-] ec. exists u, args.
  rw ec.
  move/andP: hc => [hio /Nat.leb_le hg]. split; [reflexivity|]. split; [|split; [exact hio|exact hg]].
  f_equal. apply map_ext => a. destruct (mvp_inner_x_h Σ kn a) eqn:ei; [reflexivity|].
  destruct (mvp_up_occ_h Σ kn a) eqn:eu; [reflexivity|].
  by rw (mvp_arg_c_old _ _ _ _ ei eu) mvp_abstract_nil.
Qed.

Fixpoint mvp_field_keys (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys g (S q) T
    | None => mvp_field_keys g (S q) T
    end
  end.

(** The keys of the fields [T] of a constructor. *)
Definition mvp_ctor_keys (T : context) : list mvp_key := mvp_field_keys (mvp_first_occ T) 0 T.

Definition mvp_keys : list mvp_key :=
  mvp_dedup (mvp_inner_keys ++ concat (map (fun b => concat (map (fun c => mvp_ctor_keys (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Definition mvp_base (k : mvp_key) : nat := mvp_base_in mvp_keys k.

(** G6b: the capture telescope of a key is the one of its first occurrence
    (every occurrence of the key must agree: [mvp_caps_consistentb]). *)
Fixpoint mvp_fields_caps (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_occurrence g q d.(decl_type) with
    | Some (_, k') =>
      if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q d.(decl_type)))
      else mvp_fields_caps Tc g (S q) T k
    | None => mvp_fields_caps Tc g (S q) T k
    end
  end.

Definition mvp_ctor_caps (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps Tc (mvp_first_occ Tc) 0 Tc k.

Fixpoint mvp_first_some {A} (l : list (option A)) : option A :=
  match l with [] => None | Some a :: _ => Some a | None :: l => mvp_first_some l end.

(** Run 10 stage 2: the captures of a key met only below a field, at an
    inner occurrence: the first inner occurrence of the key, in the order
    of the traversal, gives them (an inner occurrence reached through a
    lambda captures nothing).  Run 42: at [mvp_li] the search goes on
    below a lifted inner occurrence of another key (the [tUp] arm recurses
    into the stripped occurrence, as the unlifted arm does); at [mvp_li =
    false] the function is the run 41 one.  Run 49: at [mvp_gsw] the
    lambda over a lifted inner occurrence gives the captures of the
    stripped occurrence (not recursive, as the lambda arm). *)
Fixpoint mvp_inner_caps (Tc : context) (g q : nat) (t : term) (k : mvp_key) {struct t} : option (list nested_binder) :=
  match t with
  | tInd ind u args =>
    if mvp_iocc Σ kn (tInd ind u args) && (g <=? q) then
      mvp_first_some (firstn (mvp_ind_npars ind args) (map (fun a =>
        if mvp_inner_occ_h Σ kn a then
          match mvp_occurrence g q a with
          | Some (_, k') => if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q a))
                           else mvp_inner_caps Tc g q a k
          | None => mvp_inner_caps Tc g q a k
          end
        else match a with
          | tLambda na sA _ A _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b then
              match mvp_occurrence g (S q) b with
              | Some (_, k') => if k == k' then Some (mvp_cap_binders_lam na sA A Tc (S q) (mvp_occ_captures (S q) b)) else None
              | None => None
              end
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up b) then
                match mvp_occurrence g (S q) (mvp_strip_up b) with
                | Some (_, k') =>
                  if k == k' then Some (mvp_cap_binders_lam na sA A Tc (S q) (mvp_occ_captures (S q) (mvp_strip_up b))) else None
                | None => None
                end
              else None
            else None
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                match mvp_occurrence g q (mvp_strip_up a) with
                | Some (_, k') => if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q (mvp_strip_up a)))
                                 else if mvp_li then mvp_inner_caps Tc g q (mvp_strip_up a) k else None
                | None => if mvp_li then mvp_inner_caps Tc g q (mvp_strip_up a) k else None
                end
              else None
            else None
          | _ => None
          end) args))
    else None
  | _ => None
  end.

Fixpoint mvp_fields_inner_caps (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_inner_caps Tc g q d.(decl_type) k with
    | Some caps => Some caps
    | None => mvp_fields_inner_caps Tc g (S q) T k
    end
  end.

Definition mvp_ctor_inner_caps (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_inner_caps Tc (mvp_first_occ Tc) 0 Tc k.

(** The captures of a key: those of its first field occurrence, else those
    of its first inner occurrence (run 10 stage 2). *)
Definition mvp_key_caps (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None =>
    match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_inner_caps c k) b.(ind_ctors)) md.(ind_bodies))) with
    | Some caps => caps
    | None => []
    end
  end.

(** The previous reading (field occurrences only), kept under its own name. *)
Definition mvp_key_caps_r10a (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None => []
  end.

Lemma mvp_noccur_strip_up k n a : noccur_between k n a = true -> noccur_between k n (mvp_strip_up a) = true.
Proof. induction a; try (intros h; exact h). exact IHa. Qed.

Lemma mvp_inner_caps_gen (P : nat -> term -> Prop) Tc g k :
  (forall q ind u args a, P q (tInd ind u args) -> In a (firstn (mvp_ind_npars ind args) args) ->
     mvp_inner_occ_h Σ kn a = true -> is_nil (mvp_occ_captures q a) = true /\ P q a) ->
  (forall q ind u args a, P q (tInd ind u args) -> In a (firstn (mvp_ind_npars ind args) args) ->
     mvp_upl_occ_h Σ kn a = true -> is_nil (mvp_occ_captures q (mvp_strip_up a)) = true /\ P q (mvp_strip_up a)) ->
  (forall q ind u args a, P q (tInd ind u args) -> In a (firstn (mvp_ind_npars ind args) args) ->
     mvp_lamup_occ_h Σ kn a = true -> forall na sA sS A B b, a = tLambda na sA sS A B b ->
     mvp_lam_capb (S q) (mvp_strip_up b) = true -> is_nil (mvp_occ_captures (S q) (mvp_strip_up b)) = true) ->
  (forall q ind u args a, P q (tInd ind u args) -> In a (firstn (mvp_ind_npars ind args) args) ->
     mvp_lam_inner_occ_h Σ kn a = true -> forall na sA sS A B b, a = tLambda na sA sS A B b ->
     mvp_lam_capb (S q) b = true -> is_nil (mvp_occ_captures (S q) b) = true) ->
  forall t q, P q t -> mvp_inner_caps Tc g q t k = None \/ mvp_inner_caps Tc g q t k = Some [].
Proof.
  intros hP hU hG hL t. induction t as [t IH] using mvp_occ_ind_u. intros q hnc.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try (left; reflexivity).
  cbn [mvp_inner_caps]. destruct (_ && _); [|left; reflexivity].
  pose l := firstn (mvp_ind_npars ind args) args. have hl : forall a, In a l -> In a args by (intros a; apply mvp_in_firstn).
  have h : forall a, In a l -> forall o, o = (if mvp_inner_occ_h Σ kn a then
          match mvp_occurrence g q a with
          | Some (_, k') => if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q a))
                           else mvp_inner_caps Tc g q a k
          | None => mvp_inner_caps Tc g q a k
          end
        else match a with
          | tLambda na sA _ A _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb (S q) b then
              match mvp_occurrence g (S q) b with
              | Some (_, k') => if k == k' then Some (mvp_cap_binders_lam na sA A Tc (S q) (mvp_occ_captures (S q) b)) else None
              | None => None
              end
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb (S q) (mvp_strip_up b) then
                match mvp_occurrence g (S q) (mvp_strip_up b) with
                | Some (_, k') =>
                  if k == k' then Some (mvp_cap_binders_lam na sA A Tc (S q) (mvp_occ_captures (S q) (mvp_strip_up b))) else None
                | None => None
                end
              else None
            else None
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                match mvp_occurrence g q (mvp_strip_up a) with
                | Some (_, k') => if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q (mvp_strip_up a)))
                                 else if mvp_li then mvp_inner_caps Tc g q (mvp_strip_up a) k else None
                | None => if mvp_li then mvp_inner_caps Tc g q (mvp_strip_up a) k else None
                end
              else None
            else None
          | _ => None
          end) -> o = None \/ o = Some [].
  { intros a ha o ->. destruct (IH _ _ _ eq_refl a (hl a ha)) as [IHa [_ [IHu _]]].
    destruct (mvp_inner_occ_h Σ kn a) eqn:eo.
    - destruct (hP _ _ _ _ _ hnc ha eo) as [hn hnca].
      destruct (mvp_occurrence g q a) as [[? k']|]; [|exact (IHa _ hnca)].
      destruct (k == k'); [|exact (IHa _ hnca)].
      destruct (mvp_occ_captures q a); [right; reflexivity|discriminate hn].
    - destruct a as [| | | | | | na sA sS A B a6| | | | | | | | | | | | | ]; try (left; reflexivity).
      1: { match goal with |- context [mvp_strip_up (tUp ?s ?s' ?b)] =>
             destruct mvp_lsw eqn:el; [|left; reflexivity];
             destruct (mvp_inner_occ_h Σ kn (mvp_strip_up (tUp s s' b))) eqn:eu; [|left; reflexivity];
             have hu : mvp_upl_occ_h Σ kn (tUp s s' b) = true by rw /mvp_upl_occ_h el /= eu
           end.
           destruct (hU _ _ _ _ _ hnc ha hu) as [hn hncu].
           destruct (mvp_occurrence g q (mvp_strip_up _)) as [[? k']|];
             [|destruct mvp_li; [exact (IHu _ hncu)|left; reflexivity]].
           destruct (k == k'); [|destruct mvp_li; [exact (IHu _ hncu)|left; reflexivity]].
           destruct (mvp_occ_captures q (mvp_strip_up _)); [right; reflexivity|discriminate hn]. }
      destruct (_ && _) eqn:el.
      + move/andP: el => [el1 el2].
        have hn := hL _ _ _ _ _ hnc ha el1 _ _ _ _ _ _ eq_refl el2.
        destruct (mvp_occurrence g (S q) a6) as [[? k']|]; [|left; reflexivity].
        destruct (k == k'); [right|left; reflexivity].
        destruct (mvp_occ_captures (S q) a6); [reflexivity|discriminate hn].
      + clear el. destruct mvp_gsw eqn:eg; [|left; reflexivity]. destruct (_ && _) eqn:el'; [|left; reflexivity].
        move/andP: el' => [g1 g2].
        have hg : mvp_lamup_occ_h Σ kn (tLambda na sA sS A B a6) = true by rw /mvp_lamup_occ_h eg.
        have hn := hG _ _ _ _ _ hnc ha hg _ _ _ _ _ _ eq_refl g2.
        destruct (mvp_occurrence g (S q) (mvp_strip_up a6)) as [[? k']|]; [|left; reflexivity].
        destruct (k == k'); [right|left; reflexivity].
        destruct (mvp_occ_captures (S q) (mvp_strip_up a6)); [reflexivity|discriminate hn]. }
  rw firstn_map -/l. clear IH hnc hl. clearbody l.
  induction l as [|a l' IHs]; [left; reflexivity|].
  cbn [map mvp_first_some]. destruct (h a (or_introl eq_refl) _ eq_refl) as [e|e]; rw e; [|right; reflexivity].
  apply IHs. intros a' ha'. exact (h a' (or_intror ha')).
Qed.

Lemma mvp_inner_caps_nc Tc g t k : forall q, mvp_nc q t ->
  mvp_inner_caps Tc g q t k = None \/ mvp_inner_caps Tc g q t k = Some [].
Proof.
  intros q. apply mvp_inner_caps_gen.
  - intros q' ind u args a hnc ha eo. exact (proj1 (mvp_nc_inv _ _ _ _ _ hnc (mvp_in_firstn _ _ _ ha)) eo).
  - intros q' ind u args a hnc ha eu. exfalso.
    move: (proj2 (proj2 (proj2 (mvp_nc_inv _ _ _ _ _ hnc (mvp_in_firstn _ _ _ ha))))). by rw (mvp_up_occ_h_of_upl _ _ _ eu).
  - intros q' ind u args a hnc ha eu. exfalso.
    move: (proj2 (proj2 (proj2 (mvp_nc_inv _ _ _ _ _ hnc (mvp_in_firstn _ _ _ ha))))). by rw (mvp_up_occ_h_of_lamup _ _ _ eu).
  - intros q' ind u args a hnc ha el na sA sS A B b -> _.
    exact (proj1 (proj2 (proj2 (mvp_nc_inv _ _ _ _ _ hnc (mvp_in_firstn _ _ _ ha)))) _ _ _ _ _ _ eq_refl el).
Qed.

(** The closed-mode reading: an inner occurrence mentioning no earlier field
    captures nothing, nor does anything below it. *)
Definition mvp_inner_noccb (q : nat) (t : term) : Prop :=
  match t with
  | tInd ind u args => forall a, In a (firstn (mvp_ind_npars ind args) args) ->
      mvp_inner_occ_h Σ kn a = true \/ mvp_lam_inner_occ_h Σ kn a = true \/ mvp_up_occ_h Σ kn a = true ->
      noccur_between 0 q a = true
  | _ => True
  end.

Lemma mvp_occ_captures_nocc q t : noccur_between 0 q t = true -> mvp_occ_captures q t = [].
Proof.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity. intros h.
  destruct (mvp_occ_captures q (tInd ind u args)) as [|i l] eqn:e; [reflexivity|].
  have hi : In i (mvp_occ_captures q (tInd ind u args)) by rw e; left.
  apply mvp_occ_captures_spec in hi as [hq [a [ha hn]]].
  cbn in h. move/forallb_forall: h => /(_ a (mvp_in_firstn _ _ _ ha)) h.
  by rw (mvp_noccur_between_sub _ _ _ i 1 h ltac:(lia) ltac:(lia)) in hn.
Qed.

Lemma mvp_lam_capb_nocc q b : mvp_cx = false -> noccur_between 1 q b = true -> mvp_lam_capb (S q) b = true ->
  is_nil (mvp_occ_captures (S q) b) = true.
Proof.
  intros hcx. rw (mvp_lam_capb_off _ _ hcx).
  destruct b as [| | | | | | | | | | ind u args| | | | | | | | | ]; try reflexivity. intros h hc.
  destruct (mvp_occ_captures (S q) (tInd ind u args)) as [|i l] eqn:e; [reflexivity|].
  have hi : In i (mvp_occ_captures (S q) (tInd ind u args)) by rw e; left.
  apply mvp_occ_captures_spec in hi as [hq [a [ha hn]]].
  move: hc. rw ?e /=. destruct i as [|i]; [discriminate|intros _].
  cbn in h. move/forallb_forall: h => /(_ a (mvp_in_firstn _ _ _ ha)) h.
  by rw (mvp_noccur_between_sub _ _ _ (S i) 1 h ltac:(lia) ltac:(lia)) in hn.
Qed.

Lemma mvp_inner_caps_nocc Tc g t k q : mvp_cx = false -> mvp_inner_noccb q t ->
  mvp_inner_caps Tc g q t k = None \/ mvp_inner_caps Tc g q t k = Some [].
Proof.
  intros hcx. revert t q. apply mvp_inner_caps_gen; last first.
  { intros q ind u args a hnc ha el na sA sS A B b -> hc. cbn in hnc.
    move: (hnc _ ha (or_intror (or_introl el))) => /= /andP [_ hb]. exact (mvp_lam_capb_nocc _ _ hcx hb hc). }
  { intros q ind u args a hnc ha eu na sA sS A B b -> hc. cbn in hnc.
    move: (hnc _ ha (or_intror (or_intror (mvp_up_occ_h_of_lamup _ _ _ eu)))) => /= /andP [_ hb].
    exact (mvp_lam_capb_nocc _ _ hcx (mvp_noccur_strip_up _ _ _ hb) hc). }
  { intros q ind u args a hnc ha eu. cbn in hnc.
    have hn := mvp_noccur_strip_up _ _ _ (hnc a ha (or_intror (or_intror (mvp_up_occ_h_of_upl _ _ _ eu)))).
    split; [by rw (mvp_occ_captures_nocc _ _ hn)|].
    move: hn. generalize (mvp_strip_up a) => a0 hn.
    destruct a0 as [| | | | | | | | | | ind' u' args'| | | | | | | | | ]; try exact I.
    intros a' ha' _. cbn in hn. move/forallb_forall: hn => hn. exact (hn a' (mvp_in_firstn _ _ _ ha')). }
  intros q ind u args a hnc ha eo. cbn in hnc.
  have hn := hnc a ha (or_introl eo). split; [by rw (mvp_occ_captures_nocc _ _ hn)|].
  destruct a as [| | | | | | | | | | ind' u' args'| | | | | | | | | ]; try exact I.
  intros a' ha' _. cbn in hn. move/forallb_forall: hn => hn. exact (hn a' (mvp_in_firstn _ _ _ ha')).
Qed.

Lemma mvp_fields_inner_caps_nc Tc g q T k : (forall i d, nth_error T i = Some d -> mvp_nc (q + i) d.(decl_type)) ->
  mvp_fields_inner_caps Tc g q T k = None \/ mvp_fields_inner_caps Tc g q T k = Some [].
Proof.
  induction T as [|d T IH] in q |- *; intros h; [left; reflexivity|]. cbn [mvp_fields_inner_caps].
  destruct (mvp_inner_caps_nc Tc g d.(decl_type) k q) as [e|e]; [rw -(Nat.add_0_r q); exact (h 0 d eq_refl)| |];
    rw e; [|right; reflexivity].
  apply IH. intros i d' hi. replace (S q + i) with (q + S i) by lia. exact (h (S i) d' hi).
Qed.

Lemma mvp_key_caps_r10a_eq k :
  (forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
     mvp_ctor_inner_caps c k = None \/ mvp_ctor_inner_caps c k = Some []) ->
  mvp_key_caps k = mvp_key_caps_r10a k.
Proof.
  intros hs. rw /mvp_key_caps /mvp_key_caps_r10a. destruct mvp_first_some; [reflexivity|].
  enough (H : forall l : list (option (list nested_binder)), (forall o, In o l -> o = None \/ o = Some []) ->
    match mvp_first_some l with Some caps => caps | None => [] end = []).
  { apply H. intros o ho. apply in_concat in ho as [l [hl ho]]. apply in_map_iff in hl as [b [<- hb]].
    apply in_map_iff in ho as [c [<- hc]]. exact (hs b c hb hc). }
  intros l hl. induction l as [|o l IHl]; [reflexivity|]. cbn [mvp_first_some].
  destruct (hl o (or_introl eq_refl)) as [->| ->]; [|reflexivity]. apply IHl. intros o' ho'. exact (hl o' (or_intror ho')).
Qed.

Theorem mvp_key_caps_eq_r10a k : mvp_src_nc -> mvp_key_caps k = mvp_key_caps_r10a k.
Proof.
  intros hs. apply mvp_key_caps_r10a_eq. intros b c hb hc. rw /mvp_ctor_inner_caps. apply mvp_fields_inner_caps_nc.
  intros i d hi. exact (hs b c i d hb hc hi).
Qed.

(** G7e (E4): the sort at which the copies of the key [k] read a sort of
    the container [cmd] (identity when [mvp_cap_sorts_okb] holds). *)
Definition mvp_key_sort (k : mvp_key) (cmd : mutual_inductive_body) (s : sort) : sort :=
  mvp_cap_sort (mvp_key_caps k) k.1.2 cmd s.

Lemma mvp_key_sort_id k cmd s : mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true -> mvp_key_sort k cmd s = s.
Proof. apply mvp_cap_sort_id. Qed.

(** Every occurrence of the block is simple ([mvp_occ_simpleb]). *)
Fixpoint mvp_fields_simpleb (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (if isSome (mvp_occurrence g q d.(decl_type)) then mvp_occ_simpleb q d.(decl_type) else true) &&
    mvp_fields_simpleb g (S q) T
  end.

Definition mvp_keys_simpleb : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
    mvp_fields_simpleb (mvp_first_occ Tc) 0 Tc) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_simpleb_nth g q T i d ik : mvp_fields_simpleb g q T -> nth_error T i = Some d ->
  mvp_occurrence g (q + i) d.(decl_type) = Some ik -> mvp_occ_simpleb (q + i) d.(decl_type).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rw Nat.add_0_r in ho |- *. by rw ho in h.
  - cbn in h. move/andP: h => [_ h]. rw -Nat.add_succ_comm in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_keys_simpleb_spec b c i d ik : mvp_keys_simpleb -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type) = Some ik ->
  mvp_occ_simpleb i d.(decl_type).
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  exact (mvp_fields_simpleb_nth _ 0 _ i d ik hcc hi ho).
Qed.

(** The capture telescope of a key without bare variables is empty, in a
    block whose occurrences are simple. *)
Lemma mvp_fields_caps_nil Tc g q T k caps : mvp_fields_simpleb g q T -> (forall j, ~ In (tRel j) k.2) ->
  mvp_fields_caps Tc g q T k = Some caps -> caps = [].
Proof.
  intros hs hno. induction T as [|d T IH] in q, hs |- *; cbn; [discriminate|].
  cbn in hs. move/andP: hs => [hd hs].
  destruct (mvp_occurrence g q (decl_type d)) as [[ind k']|] eqn:ho; [|exact (IH _ hs)].
  match goal with |- context [if ?b then _ else _] => destruct b eqn:hk end; [|exact (IH _ hs)].
  apply eqb_eq in hk. subst k'.
  intros [= <-]. by rw (mvp_occurrence_rel_free _ _ _ _ _ ho hd hno).
Qed.

Lemma mvp_first_some_in {A} (l : list (option A)) a : mvp_first_some l = Some a -> In (Some a) l.
Proof. induction l as [|[x|] l IH]; cbn; [discriminate|intros [= <-]; now left|intros h; right; exact (IH h)]. Qed.

Lemma mvp_inner_caps_simple Tc g q t k : mvp_cx = false -> (if isSome (mvp_occurrence g q t) then mvp_occ_simpleb q t else true) ->
  mvp_inner_caps Tc g q t k = None \/ mvp_inner_caps Tc g q t k = Some [].
Proof.
  intros hcx h. destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try (left; reflexivity).
  destruct (mvp_iocc Σ kn (tInd ind u args) && (g <=? q)) eqn:eg; [|left; cbn [mvp_inner_caps]; by rw eg].
  apply mvp_inner_caps_nocc; [exact hcx|]. move: h. rw /mvp_occurrence eg /= => /forallb_forall h.
  intros a ha eo. move: (h a ha). rw /mvp_key_dep_okb.
  destruct eo as [eo|[eo|eo]].
  2: move: eo; rw /mvp_sw /mvp_lam_inner_occ_b; case: (_ && _) => eo.
  1: { destruct (mvp_inner_occ_h_tInd _ _ _ eo) as (ind' & u' & args' & e'). subst a. by rw orb_false_r. }
  3: { destruct (mvp_up_occ_h_inv _ _ _ eo) as [(_ & hu & _)|hg].
       - destruct a as [| | | | | | | | | | ind' u' args'| | | | | | | | | ]; try discriminate hu; by rw orb_false_r.
       - destruct (mvp_lamup_occ_h_inv _ _ _ hg) as [_ (na' & sA' & sS' & A' & B' & t' & -> & _)]. by rw orb_false_r. }
  all: destruct a as [| | | | | | | | | | ind' u' args'| | | | | | | | | ]; try (discriminate eo);
    by rw orb_false_r.
Qed.

Lemma mvp_fields_inner_caps_simple Tc g q T k : mvp_cx = false -> mvp_fields_simpleb g q T ->
  mvp_fields_inner_caps Tc g q T k = None \/ mvp_fields_inner_caps Tc g q T k = Some [].
Proof.
  intros hcx. induction T as [|d T IH] in q |- *; intros h; [left; reflexivity|]. cbn in h. move/andP: h => [hd h].
  cbn [mvp_fields_inner_caps]. destruct (mvp_inner_caps_simple Tc g q d.(decl_type) k hcx hd) as [e|e]; rw e;
    [exact (IH _ h)|right; reflexivity].
Qed.

Lemma mvp_key_caps_nil k : mvp_cx = false -> mvp_keys_simpleb -> (forall j, ~ In (tRel j) k.2) -> mvp_key_caps k = [].
Proof.
  intros hcx hs hno. rw /mvp_key_caps. destruct mvp_first_some as [caps|] eqn:hf.
  { apply mvp_first_some_in in hf. apply in_concat in hf as [l [hl hf]]. apply in_map_iff in hl as [b [<- hb]].
    apply in_map_iff in hf as [c [hc hcin]].
    move: hs => /forallb_forall /(_ b hb) /forallb_forall /(_ c hcin) hsc.
    exact (mvp_fields_caps_nil _ _ _ _ _ _ hsc hno hc). }
  destruct (mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_inner_caps c k) b.(ind_ctors)) md.(ind_bodies))))
    as [caps|] eqn:hf'; [|reflexivity].
  apply mvp_first_some_in in hf'. apply in_concat in hf' as [l [hl hf']]. apply in_map_iff in hl as [b [<- hb]].
  apply in_map_iff in hf' as [c [hc hcin]].
  move: hs => /forallb_forall /(_ b hb) /forallb_forall /(_ c hcin) hsc.
  move: hc. rw /mvp_ctor_inner_caps.
  by destruct (mvp_fields_inner_caps_simple (List.rev c.(cstr_args)) (mvp_first_occ (List.rev c.(cstr_args))) 0
    (List.rev c.(cstr_args)) k hcx hsc) as [->| ->]; [|intros [= <-]].
Qed.

(** G6b: capture consistency. Every occurrence of key [k] in the source
    block must read the capture telescope recorded on [k]'s copies
    ([mvp_key_caps k], taken from the first occurrence). Decidable; part of
    [mvp_copies_validb]. *)
Definition mvp_binder_eqb (b b' : nested_binder) : bool :=
  (b.(nb_name) == b'.(nb_name)) && (b.(nb_sort) == b'.(nb_sort)) && (b.(nb_type) == b'.(nb_type)).

Lemma mvp_binder_eqb_eq b b' : mvp_binder_eqb b b' -> b = b'.
Proof.
  destruct b, b'. rw /mvp_binder_eqb /=.
  move/andP => [/andP [h1 h2] h3]. apply eqb_eq in h1, h2, h3. subst. reflexivity.
Qed.

Lemma mvp_binders_eqb_eq l l' : forallb2 mvp_binder_eqb l l' -> l = l'.
Proof.
  induction l as [|b l IH] in l' |- *; destruct l' as [|b' l']; cbn; try discriminate; [reflexivity|].
  move/andP => [h1 h2]. apply mvp_binder_eqb_eq in h1. apply IH in h2. subst. reflexivity.
Qed.

(** Run 32 (D4): the comparison up to the binder NAME.  The relevance mark
    of the binder, its sort and its type are still compared; the four users
    of [mvp_caps_okb_spec] read the length of the telescope, the binder
    sorts and the binder types only ([mvp_binders_sim]).  The name-blind
    comparison is an explicit second alternative read at [mvp_wx]
    ([mvp_caps_eqb]); at [mvp_wx = false] the check is the run 31 one
    ([mvp_caps_eqb_off]). *)
Definition mvp_binder_eqwb (b b' : nested_binder) : bool :=
  (b.(nb_name).(binder_relevance) == b'.(nb_name).(binder_relevance)) && (b.(nb_sort) == b'.(nb_sort)) &&
  (b.(nb_type) == b'.(nb_type)).

Definition mvp_binders_sim (l l' : list nested_binder) : Prop :=
  map nb_sort l = map nb_sort l' /\ map nb_type l = map nb_type l'.

Lemma mvp_binders_sim_refl l : mvp_binders_sim l l.
Proof. split; reflexivity. Qed.

Lemma mvp_binders_sim_length l l' : mvp_binders_sim l l' -> #|l| = #|l'|.
Proof. intros [h _]. rw -(length_map nb_sort l) h length_map. reflexivity. Qed.

Lemma mvp_binders_sim_Forall_sort (P : sort -> Prop) l l' : mvp_binders_sim l l' ->
  Forall (fun nb => P nb.(nb_sort)) l -> Forall (fun nb => P nb.(nb_sort)) l'.
Proof.
  intros [e _] h. apply Forall_forall. intros nb hin.
  have hin' : In (nb_sort nb) (map nb_sort l') := in_map _ _ _ hin.
  rw -e in hin'. apply in_map_iff in hin' as [nb0 [e0 hin0]]. rw -e0.
  exact (proj1 (Forall_forall _ _) h nb0 hin0).
Qed.

Lemma mvp_binders_types_All2 {A} (R : A -> nested_binder -> Type) (l : list A) (c c' : list nested_binder) :
  (forall a nb nb', nb_type nb = nb_type nb' -> R a nb -> R a nb') ->
  map nb_type c = map nb_type c' -> All2 R l c -> All2 R l c'.
Proof.
  intros hR e h. induction h in c', e |- *; destruct c' as [|nb' c']; try discriminate; constructor.
  - injection e as e1 e2. exact (hR _ _ _ e1 r).
  - injection e as e1 e2. exact (IHh _ e2).
Qed.

Lemma mvp_binder_eqb_eqwb b b' : mvp_binder_eqb b b' -> mvp_binder_eqwb b b'.
Proof. intros h. rw (mvp_binder_eqb_eq _ _ h) /mvp_binder_eqwb !eqb_refl. reflexivity. Qed.

Lemma mvp_binders_eqwb_sim l l' : forallb2 mvp_binder_eqwb l l' -> mvp_binders_sim l l'.
Proof.
  induction l as [|b l IH] in l' |- *; destruct l' as [|b' l']; cbn [forallb2]; try discriminate; [intros _; apply mvp_binders_sim_refl|].
  move/andP => [h1 h2]. destruct (IH _ h2) as [e1 e2].
  move: h1. rw /mvp_binder_eqwb. move/andP => [/andP [_ hs] ht]. apply eqb_eq in hs, ht.
  split; cbn [map]; [rw hs e1|rw ht e2]; reflexivity.
Qed.

Definition mvp_caps_eqb (l l' : list nested_binder) : bool :=
  if forallb2 mvp_binder_eqb l l' then true else if mvp_wx then forallb2 mvp_binder_eqwb l l' else false.

Lemma mvp_caps_eqb_off l l' : mvp_wx = false -> mvp_caps_eqb l l' = forallb2 mvp_binder_eqb l l'.
Proof. intros hw. rw /mvp_caps_eqb hw. destruct (forallb2 mvp_binder_eqb l l'); reflexivity. Qed.

Lemma mvp_caps_eqb_of l l' : forallb2 mvp_binder_eqb l l' -> mvp_caps_eqb l l'.
Proof. intros h. rw /mvp_caps_eqb h. reflexivity. Qed.

Lemma mvp_caps_eqb_sim l l' : mvp_caps_eqb l l' -> mvp_binders_sim l l'.
Proof.
  rw /mvp_caps_eqb. destruct (forallb2 mvp_binder_eqb l l') eqn:h.
  - intros _. rw (mvp_binders_eqb_eq _ _ h). apply mvp_binders_sim_refl.
  - destruct mvp_wx; [exact (mvp_binders_eqwb_sim l l')|discriminate].
Qed.

Fixpoint mvp_fields_caps_okb (Tc : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence g q d.(decl_type) with
    | Some (_, k) => mvp_caps_eqb (mvp_cap_binders Tc q (mvp_occ_captures q d.(decl_type))) (mvp_key_caps k)
    | None => true
    end && mvp_fields_caps_okb Tc g (S q) T
  end.

Definition mvp_ctor_caps_okb (c : constructor_body) : bool :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_okb Tc (mvp_first_occ Tc) 0 Tc.

Definition mvp_caps_okb : bool :=
  forallb (fun b => forallb mvp_ctor_caps_okb b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_caps_okb_nth Tc g q T i d ind k : mvp_fields_caps_okb Tc g q T -> nth_error T i = Some d ->
  mvp_occurrence g (q + i) d.(decl_type) = Some (ind, k) ->
  mvp_binders_sim (mvp_cap_binders Tc (q + i) (mvp_occ_captures (q + i) d.(decl_type))) (mvp_key_caps k).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rw Nat.add_0_r in ho |- *. rw ho in h.
    exact (mvp_caps_eqb_sim _ _ h).
  - cbn in h. move/andP: h => [_ h]. rw -Nat.add_succ_comm in ho |- *. exact (IH (S q) i h hi ho).
Qed.

(** Run 32 (D4): the telescope read at an occurrence of [k] and the one
    recorded on the copies of [k] have the same sorts and the same types
    (hence the same length); before run 32 they were equal. *)
Lemma mvp_caps_okb_spec b c i d ind k : mvp_caps_okb -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  mvp_binders_sim (mvp_cap_binders (List.rev c.(cstr_args)) i (mvp_occ_captures i d.(decl_type))) (mvp_key_caps k).
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  exact (mvp_fields_caps_okb_nth _ _ 0 _ i d ind k hcc hi ho).
Qed.

Lemma mvp_cap_binders_length Tc q cs : #|mvp_cap_binders Tc q cs| = #|cs|.
Proof. by rw /mvp_cap_binders mapi_length List.length_rev. Qed.

(** ** Fields *)

Definition mvp_original_field (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q)
      (map tRel (List.rev (mvp_occ_captures q t)) ++ mvp_occ_indices t) (mvp_base k + ind.(inductive_ind))
  | None => mvp_view_of_term target mvp_instance (nested_map_names mvp_rename t)
  end.

(** G6b: a copy field of a container field at container depth [q] sits at
    copy depth [m + q] below the [m] capture fields; the key substitution
    stays at depth [q] (the key's captures [tRel j] land on the capture
    fields [tRel (q + j)]), recursive references pass the captures along. *)
(** Run 9 (O2): the key and the body of the copy at position [j] among the
    copies, and the view of a copy field that points at a copy (the field of
    a copy whose key argument is an earlier copy): the same target term,
    read as a container field so that it is a valid field of the block. *)
Fixpoint mvp_key_at (keys : list mvp_key) (j : nat) : option (mvp_key * nat) :=
  match keys with
  | [] => None
  | k :: keys => if j <? mvp_width k then Some (k, j) else mvp_key_at keys (j - mvp_width k)
  end.

Fixpoint mvp_view_cc (v : nested_field_view) : nested_field_view :=
  match v with
  | nfv_recursive i args =>
    if #|md.(ind_bodies)| <=? i then
      match mvp_key_at mvp_keys (i - #|md.(ind_bodies)|) with
      | Some (k', b) => nfv_container (mkInd k'.1.1 b) k'.1.2 k'.2 [] args (i - #|md.(ind_bodies)|)
      | None => v
      end
    else v
  | nfv_product na sA sB A body => nfv_product na sA sB A (mvp_view_cc body)
  | _ => v
  end.

(** The view is only changed for a block that has inner keys: for every
    other block the compile is literally the previous one. *)
Definition mvp_view_c (v : nested_field_view) : nested_field_view :=
  match mvp_inner_keys with [] => v | _ :: _ => mvp_view_cc v end.

Lemma mvp_view_cc_target u v :
  nested_field_target target u #|md.(ind_bodies)| (mvp_view_cc v) = nested_field_target target u #|md.(ind_bodies)| v.
Proof.
  induction v as [t|i args|ind ui pars caps idx c|na sA sB A body IH]; cbn; try reflexivity.
  - destruct (#|md.(ind_bodies)| <=? i) eqn:e; [|reflexivity].
    destruct (mvp_key_at _ _) as [[k' b]|]; [|reflexivity]. cbn.
    move/Nat.leb_le: e => e. by replace (#|ind_bodies md| + (i - #|ind_bodies md|)) with i by lia.
  - by rw IH.
Qed.

Lemma mvp_view_c_target u v :
  nested_field_target target u #|md.(ind_bodies)| (mvp_view_c v) = nested_field_target target u #|md.(ind_bodies)| v.
Proof. rw /mvp_view_c. destruct mvp_inner_keys; [reflexivity|apply mvp_view_cc_target]. Qed.

Lemma mvp_view_c_nil v : mvp_inner_keys = [] -> mvp_view_c v = v.
Proof. by rw /mvp_view_c => ->. Qed.

(** Run 30 (S2): a container argument that is a lifted direct occurrence
    ([tUp s1 s2 (tInd target ..)]).  A fixed copy field whose key-specialised
    type is such a lifted reference to the target is read at the body of the
    lifts, at the source sort of the innermost lift ([mvp_up_src]).  The
    recogniser and the dispatchers are flag-free; the switch is an explicit
    boolean, [mvp_ssw] at the call sites, and the new work is under the
    [then] branch only. *)
Definition mvp_up_ref (t : term) : bool :=
  negb (mvp_noup t) &&
  match mvp_strip_up t with tInd ind _ _ => ind.(inductive_mind) == target | _ => false end.

Definition mvp_s2b (b : bool) (t : term) : bool := if b then mvp_up_ref t else false.

Definition mvp_beta_or_b (b : bool) (t : term) : term :=
  if b then (if mvp_up_ref t then mvp_strip_up t else mvp_beta_or target t) else mvp_beta_or target t.

Definition mvp_beta_src_b (b : bool) (t : term) : option sort :=
  if b then (if mvp_up_ref t then mvp_up_src t else mvp_beta_src target t) else mvp_beta_src target t.

Lemma mvp_beta_or_b_false t : mvp_beta_or_b false t = mvp_beta_or target t.
Proof. reflexivity. Qed.
Lemma mvp_beta_src_b_false t : mvp_beta_src_b false t = mvp_beta_src target t.
Proof. reflexivity. Qed.
Lemma mvp_s2b_false t : mvp_s2b false t = false.
Proof. reflexivity. Qed.

Lemma mvp_beta_or_b_nos2 b t : mvp_s2b b t = false -> mvp_beta_or_b b t = mvp_beta_or target t.
Proof. rw /mvp_s2b /mvp_beta_or_b. destruct b; [|reflexivity]. intros ->. reflexivity. Qed.
Lemma mvp_beta_or_b_s2 b t : mvp_s2b b t = true -> mvp_beta_or_b b t = mvp_strip_up t.
Proof. rw /mvp_s2b /mvp_beta_or_b. destruct b; [|discriminate]. intros ->. reflexivity. Qed.
Lemma mvp_beta_src_b_nos2 b t : mvp_s2b b t = false -> mvp_beta_src_b b t = mvp_beta_src target t.
Proof. rw /mvp_s2b /mvp_beta_src_b. destruct b; [|reflexivity]. intros ->. reflexivity. Qed.
Lemma mvp_beta_src_b_s2 b t : mvp_s2b b t = true -> mvp_beta_src_b b t = mvp_up_src t.
Proof. rw /mvp_s2b /mvp_beta_src_b. destruct b; [|discriminate]. intros ->. reflexivity. Qed.

(** A lifted reference is no β-redex, and has a source sort. *)
Lemma mvp_up_ref_noup t : mvp_up_ref t = true -> mvp_noup t = false.
Proof. rw /mvp_up_ref. by destruct (mvp_noup t). Qed.
Lemma mvp_s2b_noup b t : mvp_s2b b t = true -> mvp_noup t = false.
Proof. destruct b; [exact (mvp_up_ref_noup t)|discriminate]. Qed.
Lemma mvp_noup_beta t : mvp_noup t = false -> mvp_beta target t = None.
Proof. by destruct t. Qed.
Lemma mvp_noup_beta_src t : mvp_noup t = false -> mvp_beta_src target t = None.
Proof. by destruct t. Qed.
Lemma mvp_noup_up_src t : mvp_noup t = false -> exists s, mvp_up_src t = Some s.
Proof. destruct t; try discriminate. intros _. cbn [mvp_up_src]. eexists; reflexivity. Qed.
Lemma mvp_s2b_strip b t : mvp_s2b b t = true ->
  exists ind u pars, mvp_strip_up t = tInd ind u pars /\ ind.(inductive_mind) = target.
Proof.
  destruct b; [|discriminate]. rw /mvp_s2b /mvp_up_ref. destruct (mvp_noup t); [discriminate|]. cbn [negb andb].
  destruct (mvp_strip_up t); try discriminate. intros h. do 3 eexists. split; [reflexivity|]. exact (eqb_eq _ _ h).
Qed.

(** The run 15 copy field, frozen (run 30: with the S2 arm, which is the
    run 15 text when the switch is off, see [mvp_beta_or_b_false]). *)
Definition mvp_copy_field_m_r15 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_key_sort k cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    (* G6 (A): a recognised β-field is read at its β-reduct *)
    mvp_view_c (mvp_view_of_term target mvp_instance (mvp_beta_or_b mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

(** Run 16: the fixed copy field.  A field the β recogniser reduces is read
    at its β-reduct as before; otherwise, when the table has an entry for the
    key-specialised field and the certificate replays, at the reduct. *)
Context {ft : mvp_ftab}.

Definition mvp_fix_red (t : term) : term :=
  match mvp_beta target t with
  | Some t' => t'
  | None =>
    match mvp_ftcert t with
    | Some c => match mvp_nred (nfl := mvp_ft_nfl) (lookup_global Σ) c t with Some t' => t' | None => t end
    | None => t
    end
  end.

Lemma mvp_fix_red_noentry t : mvp_ftcert t = None -> mvp_fix_red t = mvp_beta_or target t.
Proof. rw /mvp_fix_red /mvp_beta_or => ->. by destruct mvp_beta. Qed.

(** Run 30 (S2): the dispatcher of the live fixed field. *)
Definition mvp_fix_red_b (b : bool) (t : term) : term :=
  if b then (if mvp_up_ref t then mvp_strip_up t else mvp_fix_red t) else mvp_fix_red t.

Lemma mvp_fix_red_b_false t : mvp_fix_red_b false t = mvp_fix_red t.
Proof. reflexivity. Qed.
Lemma mvp_fix_red_b_nos2 b t : mvp_s2b b t = false -> mvp_fix_red_b b t = mvp_fix_red t.
Proof. rw /mvp_s2b /mvp_fix_red_b. destruct b; [|reflexivity]. intros ->. reflexivity. Qed.
Lemma mvp_fix_red_b_s2 b t : mvp_s2b b t = true -> mvp_fix_red_b b t = mvp_strip_up t.
Proof. rw /mvp_s2b /mvp_fix_red_b. destruct b; [|discriminate]. intros ->. reflexivity. Qed.
Lemma mvp_fix_red_b_noentry b t : mvp_ftcert t = None -> mvp_fix_red_b b t = mvp_beta_or_b b t.
Proof. intros h. rw /mvp_fix_red_b /mvp_beta_or_b (mvp_fix_red_noentry t h). reflexivity. Qed.

Definition mvp_copy_field_m (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_key_sort k cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    (* G6 (A): a recognised β-field is read at its β-reduct *)
    mvp_view_c (mvp_view_of_term target mvp_instance (mvp_fix_red_b mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

(** Without an entry for the key-specialised field, the field is the run 15
    one. *)
Lemma mvp_copy_field_m_noentry C cmd k m q tc :
  mvp_ftcert (subst (List.rev k.2) q (subst_instance k.1.2 tc)) = None ->
  mvp_copy_field_m C cmd k m q tc = mvp_copy_field_m_r15 C cmd k m q tc.
Proof.
  intros h. rw /mvp_copy_field_m /mvp_copy_field_m_r15. destruct mvp_classify; try reflexivity.
  by rw mvp_fix_red_b_noentry.
Qed.

Definition mvp_copy_field (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_copy_field_m C cmd k #|mvp_key_caps k| q tc.

(** The run 15 copy field (frozen). *)
Definition mvp_copy_field_r15 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_copy_field_m_r15 C cmd k #|mvp_key_caps k| q tc.

(** G2: the fields of a copy are the container's fields read at the
    occurrence instance [k.1.2].  Classification reads the raw field (whose
    recursive references carry the container's abstract instance), the
    produced types and sorts are instantiated; [mvp_inst_sorts] instantiates
    only the sorts of a context, so that the raw types stay available to the
    classification in [mvp_fields]. *)
Definition mvp_inst_sorts (u : Instance.t) (T : context) : context :=
  map (fun d => {| decl_name := d.(decl_name); decl_body := d.(decl_body); decl_type := d.(decl_type);
                   decl_sort := subst_instance u d.(decl_sort) |}) T.

(** G7e (E4): the sort annotations that follow the sort of a copy.  In a
    source constructor an occurrence field is typed at the sort of its copy;
    in a container constructor (sorts already instantiated) a recursive
    field is typed at the sort of the copy it refers to, a function field
    at the product sort.  All are the identity when [mvp_cap_sorts_okb]
    holds for the key. *)
Definition mvp_orig_sort (g q : nat) (d : context_decl) : sort :=
  match mvp_occurrence g q d.(decl_type) with
  | Some (_, k) =>
    match mvp_container k with
    | Some cmd => mvp_key_sort k cmd d.(decl_sort)
    | None => d.(decl_sort)
    end
  | None => d.(decl_sort)
  end.

Fixpoint mvp_orig_sorts (g q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_orig_sort g q d) d :: mvp_orig_sorts g (S q) T
  end.

Definition mvp_copy_sort (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_key_sort k cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_key_sort k cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    (* E2 stage 3 (K1): the reduct of a lifted β-field lives at the source sort of the lift *)
    match mvp_beta_src_b mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) with
    | Some b => b
    | None => d.(decl_sort)
    end
  end.

Fixpoint mvp_copy_sorts (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort C cmd k q d) d :: mvp_copy_sorts C cmd k (S q) T
  end.

Lemma mvp_orig_sorts_length g q T : #|mvp_orig_sorts g q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

Lemma mvp_orig_sorts_nth g q T i d : nth_error (mvp_orig_sorts g q T) i = Some d ->
  { d0 : context_decl | nth_error T i = Some d0 /\ d = mvp_set_sort (mvp_orig_sort g (q + i) d0) d0 }.
Proof.
  induction T as [|d0 T IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rw Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rw -Nat.add_succ_comm.
Qed.

Lemma mvp_orig_sorts_nth_some g q T i d0 : nth_error T i = Some d0 ->
  nth_error (mvp_orig_sorts g q T) i = Some (mvp_set_sort (mvp_orig_sort g (q + i) d0) d0).
Proof.
  induction T as [|d1 T IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. now rw Nat.add_0_r.
  - intros h. rw (IH _ _ h). now rw -Nat.add_succ_comm.
Qed.

Lemma mvp_orig_sorts_app g q T1 T2 :
  mvp_orig_sorts g q (T1 ++ T2) = mvp_orig_sorts g q T1 ++ mvp_orig_sorts g (q + #|T1|) T2.
Proof.
  induction T1 as [|d T1 IH] in q |- *; cbn; [now rw Nat.add_0_r|]. now rw IH -Nat.add_succ_comm.
Qed.

Lemma mvp_orig_sorts_types g q T : map decl_type (mvp_orig_sorts g q T) = map decl_type T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

Lemma mvp_copy_sorts_length C cmd k q T : #|mvp_copy_sorts C cmd k q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

Lemma mvp_copy_sorts_nth C cmd k q T i d : nth_error (mvp_copy_sorts C cmd k q T) i = Some d ->
  { d0 : context_decl | nth_error T i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort C cmd k (q + i) d0) d0 }.
Proof.
  induction T as [|d0 T IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rw Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rw -Nat.add_succ_comm.
Qed.

Lemma mvp_copy_sorts_app C cmd k q T1 T2 :
  mvp_copy_sorts C cmd k q (T1 ++ T2) = mvp_copy_sorts C cmd k q T1 ++ mvp_copy_sorts C cmd k (q + #|T1|) T2.
Proof.
  induction T1 as [|d T1 IH] in q |- *; cbn; [now rw Nat.add_0_r|]. now rw IH -Nat.add_succ_comm.
Qed.

Lemma mvp_copy_sorts_types C cmd k q T : map decl_type (mvp_copy_sorts C cmd k q T) = map decl_type T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

(** E2 stage 3 (K1): no field of the container is a lifted β-field at the
    key (then the sort annotations of the fixed fields are the source's). *)
Fixpoint mvp_fields_noupb (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => negb (isSome (mvp_beta_src target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))))) &&
              mvp_fields_noupb k (S q) T
  end.

Definition mvp_key_noupb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => mvp_fields_noupb k 0 (List.rev c.(cstr_args))) b.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_fields_noupb_types k q T T' : map decl_type T = map decl_type T' ->
  mvp_fields_noupb k q T = mvp_fields_noupb k q T'.
Proof.
  induction T as [|d T IH] in q, T' |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. by rw e1 (IH _ _ e2).
Qed.

Lemma mvp_fields_noupb_nth k q T i d : mvp_fields_noupb k q T -> nth_error T i = Some d ->
  mvp_beta_src target (subst (List.rev k.2) (q + i) (subst_instance k.1.2 d.(decl_type))) = None.
Proof.
  induction T as [|d0 T IH] in q, i |- *; [destruct i; discriminate|]. cbn [mvp_fields_noupb].
  move=> /andP [h0 hT]. destruct i as [|i]; cbn.
  - intros [= <-]. rw Nat.add_0_r. by destruct (mvp_beta_src _ _).
  - intros h. rw -Nat.add_succ_comm. exact (IH _ _ hT h).
Qed.

(** When the capture sort test holds for the key and no field is a lifted
    β-field, nothing changes (run 30: with the S2 switch off). *)
Lemma mvp_copy_sorts_id C cmd k q T : mvp_ssw = false -> mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true ->
  mvp_fields_noupb k q T ->
  mvp_copy_sorts C cmd k q T = T.
Proof.
  intros hsw h. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. move=> /andP [h0 hT]. rw (IH _ hT). f_equal.
  rw /mvp_copy_sort h hsw mvp_beta_src_b_false. destruct (mvp_beta_src _ _); [discriminate|].
  destruct mvp_classify; rw ?mvp_key_sort_id //; apply mvp_set_sort_id.
Qed.

Lemma mvp_orig_sorts_id g q T :
  (forall i d ind k cmd, nth_error T i = Some d -> mvp_occurrence g (q + i) d.(decl_type) = Some (ind, k) ->
     mvp_container k = Some cmd -> mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true) ->
  mvp_orig_sorts g q T = T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; cbn; [reflexivity|]. rw IH.
  - intros i d' ind k cmd hi ho hc. apply (h (S i) d' ind k cmd hi); [|exact hc]. now rw -Nat.add_succ_comm.
  - f_equal. rw /mvp_orig_sort.
    destruct (mvp_occurrence g q d.(decl_type)) as [[ind k]|] eqn:ho; [|apply mvp_set_sort_id].
    destruct (mvp_container k) as [cmd|] eqn:hc; [|apply mvp_set_sort_id].
    rw mvp_key_sort_id; [|apply mvp_set_sort_id].
    apply (h 0 d ind k cmd eq_refl); [|exact hc]. now rw Nat.add_0_r.
Qed.

(** ** Constructors and bodies *)

Fixpoint mvp_fields (field : nat -> term -> nested_field_view) (q : nat) (T : context)
  (result : nat -> list term) : nested_constructor_view :=
  match T with
  | [] => ncv_result (result q)
  | d :: T => ncv_argument d.(decl_name) d.(decl_sort) Sort.type0 (field q d.(decl_type))
      (mvp_fields field (S q) T result)
  end.

Definition mvp_original_constructor (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field (mvp_first_occ (List.rev c.(cstr_args)))) 0
     (mvp_orig_sorts (mvp_first_occ (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).

Definition mvp_elimination (b : one_inductive_body) : allowed_eliminations :=
  match b.(ind_kelim) with Some e => e | None => IntoAny end.

(** G4: the compiled originals keep the indices of the source bodies
    (renamed like the constructor results); the copies stay index-free. *)
Definition mvp_index_binder (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := nested_map_names mvp_rename d.(decl_type) |}.
Definition mvp_original_indices (b : one_inductive_body) : list nested_binder :=
  List.rev (map mvp_index_binder b.(ind_indices)).

Definition mvp_original_body (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor b.(ind_ctors) |}.

(** G5: the copy of a constructor of an indexed container has the container
    result indices under the key substitution (at the instance of the key). *)
Definition mvp_copy_cindices (k : mvp_key) (c : constructor_body) (q : nat) : list term :=
  map (fun t => subst (List.rev k.2) q (subst_instance k.1.2 t)) c.(cstr_indices).

(** G6b: the copy constructor starts with the capture fields (the key's
    telescope, as fixed fields), its result passes them as the leading
    indices of the copy. *)
Definition mvp_copy_constructor C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps k)
     (mvp_fields (mvp_copy_field C cmd k) 0 (mvp_copy_sorts C cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

(** Run 16: the run 15 copy constructor (frozen; no certificate table). *)
Definition mvp_copy_constructor_r15 C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps k)
     (mvp_fields (mvp_copy_field_r15 C cmd k) 0 (mvp_copy_sorts C cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

(** G5: the copy of an indexed container body has the container indices
    under the key substitution; the [i]-th index (outermost first) lies
    below [i] earlier indices. *)
Definition mvp_copy_index_binder (k : mvp_key) (i : nat) (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := subst_instance k.1.2 d.(decl_sort);
     nb_type := subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type)) |}.
Definition mvp_copy_indices (k : mvp_key) (b : one_inductive_body) : list nested_binder :=
  mapi (mvp_copy_index_binder k) (List.rev b.(ind_indices)).

Definition mvp_copy_body C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_key_sort k cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_copy_body k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_param_binder (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := d.(decl_type) |}.
Definition mvp_params : list nested_binder := List.rev (map mvp_param_binder md.(ind_params)).
Definition mvp_originals : list nested_body_view := map mvp_original_body md.(ind_bodies).
Lemma mvp_view_c_target_o u v :
  nested_field_target target u #|mvp_originals| (mvp_view_c v) = nested_field_target target u #|mvp_originals| v.
Proof. rw /mvp_originals length_map. apply mvp_view_c_target. Qed.

Definition mvp_copies : list nested_body_view := concat (map mvp_copies_of mvp_keys).

Definition mvp_compile : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_originals mvp_copies.

(** ** G7e (E4): the compiler as it was before the sort of a copy could be lifted

    [mvp_compile_ref] is the compiler of G7e-1 and before: a copy has the
    instantiated sort of its container body, and every field keeps the
    sort annotation of the source.  It is a reference only (nothing is
    proved about its output); [mvp_compile_ref_eq] says that [mvp_compile]
    is this very block as soon as every key passes [mvp_cap_sorts_okb],
    which the capture gate required before E4. *)
Definition mvp_ref_copy_field_m (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (subst_instance k.1.2 s2)
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    mvp_view_of_term target mvp_instance (mvp_fix_red (subst (List.rev k.2) q (subst_instance k.1.2 tc)))
  end.
Definition mvp_ref_copy_field (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_ref_copy_field_m C cmd k #|mvp_key_caps k| q tc.
Definition mvp_ref_original_constructor (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field (mvp_first_occ (List.rev c.(cstr_args)))) 0 (List.rev c.(cstr_args))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).
Definition mvp_ref_original_body (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_ref_original_constructor b.(ind_ctors) |}.
Definition mvp_ref_copy_constructor C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps k)
     (mvp_fields (mvp_ref_copy_field C cmd k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).
Definition mvp_ref_copy_body C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := subst_instance k.1.2 b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_ref_copy_constructor C cmd k) b.(ind_ctors) |}.
Definition mvp_ref_copies_of (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_ref_copy_body k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.
Definition mvp_ref_originals : list nested_body_view := map mvp_ref_original_body md.(ind_bodies).
Definition mvp_ref_copies : list nested_body_view := concat (map mvp_ref_copies_of mvp_keys).
Definition mvp_compile_ref : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_ref_originals mvp_ref_copies.

Lemma mvp_fields_ext (f f' : nat -> term -> nested_field_view) q T res :
  (forall q t, f q t = f' q t) -> mvp_fields f q T res = mvp_fields f' q T res.
Proof. intros h. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw h IH. Qed.

Lemma mvp_copy_field_ref C cmd k q tc : mvp_ssw = false -> mvp_inner_keys = [] -> mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true ->
  mvp_copy_field C cmd k q tc = mvp_ref_copy_field C cmd k q tc.
Proof.
  intros hsw hin h. rw /mvp_copy_field /mvp_ref_copy_field /mvp_copy_field_m /mvp_ref_copy_field_m.
  destruct mvp_classify; rw ?(mvp_key_sort_id _ _ _ h) ?(mvp_view_c_nil _ hin) ?hsw ?mvp_fix_red_b_false //.
Qed.

Lemma mvp_inst_sorts_types u T : map decl_type (mvp_inst_sorts u T) = map decl_type T.
Proof. rw /mvp_inst_sorts map_map. reflexivity. Qed.

Lemma mvp_fields_noupb_inst k q u T :
  mvp_fields_noupb k q (List.rev (mvp_inst_sorts u T)) = mvp_fields_noupb k q (List.rev T).
Proof. apply mvp_fields_noupb_types. by rw !map_rev mvp_inst_sorts_types. Qed.

Lemma mvp_copy_body_ref C cmd k b : mvp_ssw = false -> mvp_inner_keys = [] -> mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true ->
  forallb (fun c => mvp_fields_noupb k 0 (List.rev c.(cstr_args))) b.(ind_ctors) ->
  mvp_copy_body C cmd k b = mvp_ref_copy_body C cmd k b.
Proof.
  intros hsw hin h hn. rw /mvp_copy_body /mvp_ref_copy_body (mvp_key_sort_id _ _ _ h). f_equal.
  apply map_ext_in. intros c hc. rw /mvp_copy_constructor /mvp_ref_copy_constructor (mvp_copy_sorts_id _ _ _ _ _ hsw h).
  { rw mvp_fields_noupb_inst. exact (proj1 (forallb_forall _ _) hn c hc). }
  f_equal. f_equal. apply mvp_fields_ext. intros q t. exact (mvp_copy_field_ref C cmd k q t hsw hin h).
Qed.

Lemma mvp_copies_ref : mvp_ssw = false -> mvp_inner_keys = [] ->
  (forall k cmd, In k mvp_keys -> mvp_container k = Some cmd -> mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true) ->
  (forall k cmd, In k mvp_keys -> mvp_container k = Some cmd -> mvp_key_noupb k cmd) ->
  mvp_copies = mvp_ref_copies.
Proof.
  intros hsw hin h hn. rw /mvp_copies /mvp_ref_copies. f_equal. apply map_ext_in. intros k hk.
  rw /mvp_copies_of /mvp_ref_copies_of. destruct (mvp_container k) as [cmd|] eqn:hc; [|reflexivity].
  apply map_ext_in. intros b hb. apply (mvp_copy_body_ref _ _ _ _ hsw hin (h k cmd hk hc)).
  exact (proj1 (forallb_forall _ _) (hn k cmd hk hc) b hb).
Qed.

(** ** E2 stage 3 (K1): the previous compiler, kept as a reference

    Textual copy of the compilation chain as it stood before stage 3: the
    recogniser is [mvp_iocc_s2], a β-field is read through [mvp_beta_or_s2]
    and the sort annotation of a fixed copy field is the declared one.
    [mvp_compile_eq_s2] below proves that the stage 3 compiler produces the
    same target whenever the two recognisers agree on the source fields and
    no copy field is a β-field of the new compiler only. *)

Definition mvp_genuine_s2 (t : term) : bool := mvp_iocc_s2 Σ kn t && negb (no_ind_occ kn t).

Fixpoint mvp_first_occ_s2 (T : context) : nat :=
  match T with
  | [] => 0
  | d :: T => if mvp_genuine_s2 d.(decl_type) then 0 else S (mvp_first_occ_s2 T)
  end.

Definition mvp_occurrence_s2 (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc_s2 Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => nested_map_names mvp_rename (mvp_abstract (mvp_occ_captures q (tInd ind u args)) q a))
          (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

Fixpoint mvp_field_keys_s2 (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence_s2 g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys_s2 g (S q) T
    | None => mvp_field_keys_s2 g (S q) T
    end
  end.

Definition mvp_ctor_keys_s2 (T : context) : list mvp_key := mvp_field_keys_s2 (mvp_first_occ_s2 T) 0 T.

Definition mvp_keys_s2 : list mvp_key :=
  mvp_dedup (concat (map (fun b => concat (map (fun c => mvp_ctor_keys_s2 (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Definition mvp_base_s2 (k : mvp_key) : nat := mvp_base_in mvp_keys_s2 k.

Fixpoint mvp_fields_caps_s2 (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_occurrence_s2 g q d.(decl_type) with
    | Some (_, k') =>
      if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q d.(decl_type)))
      else mvp_fields_caps_s2 Tc g (S q) T k
    | None => mvp_fields_caps_s2 Tc g (S q) T k
    end
  end.

Definition mvp_ctor_caps_s2 (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_s2 Tc (mvp_first_occ_s2 Tc) 0 Tc k.

Definition mvp_key_caps_s2 (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps_s2 c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None => []
  end.

Definition mvp_key_sort_s2 (k : mvp_key) (cmd : mutual_inductive_body) (s : sort) : sort :=
  mvp_cap_sort (mvp_key_caps_s2 k) k.1.2 cmd s.

Definition mvp_original_field_s2 (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence_s2 g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q)
      (map tRel (List.rev (mvp_occ_captures q t)) ++ mvp_occ_indices t) (mvp_base_s2 k + ind.(inductive_ind))
  | None => mvp_view_of_term target mvp_instance (nested_map_names mvp_rename t)
  end.

Definition mvp_copy_field_m_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base_s2 k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_key_sort_s2 k cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    mvp_view_of_term target mvp_instance (mvp_beta_or_s2 target (subst (List.rev k.2) q (subst_instance k.1.2 tc)))
  end.

Definition mvp_copy_field_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_copy_field_m_s2 C cmd k #|mvp_key_caps_s2 k| q tc.

Definition mvp_orig_sort_s2 (g q : nat) (d : context_decl) : sort :=
  match mvp_occurrence_s2 g q d.(decl_type) with
  | Some (_, k) =>
    match mvp_container k with
    | Some cmd => mvp_key_sort_s2 k cmd d.(decl_sort)
    | None => d.(decl_sort)
    end
  | None => d.(decl_sort)
  end.

Fixpoint mvp_orig_sorts_s2 (g q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_orig_sort_s2 g q d) d :: mvp_orig_sorts_s2 g (S q) T
  end.

Definition mvp_copy_sort_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_key_sort_s2 k cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb (mvp_key_caps_s2 k) k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_key_sort_s2 k cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    d.(decl_sort)
  end.

Fixpoint mvp_copy_sorts_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_s2 C cmd k q d) d :: mvp_copy_sorts_s2 C cmd k (S q) T
  end.

Definition mvp_original_constructor_s2 (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field_s2 (mvp_first_occ_s2 (List.rev c.(cstr_args)))) 0
     (mvp_orig_sorts_s2 (mvp_first_occ_s2 (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).

Definition mvp_original_body_s2 (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor_s2 b.(ind_ctors) |}.

Definition mvp_copy_constructor_s2 C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps_s2 k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps_s2 k)
     (mvp_fields (mvp_copy_field_s2 C cmd k) 0 (mvp_copy_sorts_s2 C cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_s2 C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps_s2 k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_key_sort_s2 k cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_s2 C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of_s2 (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_copy_body_s2 k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_originals_s2 : list nested_body_view := map mvp_original_body_s2 md.(ind_bodies).

Definition mvp_copies_s2 : list nested_body_view := concat (map mvp_copies_of_s2 mvp_keys_s2).

Definition mvp_compile_s2 : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_originals_s2 mvp_copies_s2.

(** No copy field of the key is a β-field of the stage 3 compiler only. *)
Fixpoint mvp_fields_nonewb (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (isSome (mvp_beta_s2 target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)))) ||
     negb (isSome (mvp_beta target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)))))) &&
    mvp_fields_nonewb k (S q) T
  end.

Definition mvp_key_nonewb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => mvp_fields_nonewb k 0 (List.rev c.(cstr_args))) b.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_fields_nonewb_types k q T T' : map decl_type T = map decl_type T' ->
  mvp_fields_nonewb k q T = mvp_fields_nonewb k q T'.
Proof.
  induction T as [|d T IH] in q, T' |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. by rw e1 (IH _ _ e2).
Qed.

(** Without a new β-field, no field crosses a lift. *)
Lemma mvp_fields_nonewb_noup k q T : mvp_fields_nonewb k q T -> mvp_fields_noupb k q T.
Proof.
  induction T as [|d T IH] in q |- *; [done|]. cbn [mvp_fields_nonewb mvp_fields_noupb].
  move=> /andP [h0 hT]. rw (IH _ hT) andb_true_r.
  destruct (mvp_beta_src target _) as [s|] eqn:es; [|reflexivity].
  destruct (mvp_beta_src_some _ _ _ es) as [e1 [t' e2]]. by rw e1 e2 in h0.
Qed.

(** The two recognisers agree on every field of the source block. *)
Definition mvp_src_iocc_eq : Prop :=
  forall b c d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
  mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type).

Lemma mvp_fields_ext_in (f f' : nat -> term -> nested_field_view) q T res :
  (forall d, In d T -> forall q, f q d.(decl_type) = f' q d.(decl_type)) ->
  mvp_fields f q T res = mvp_fields f' q T res.
Proof.
  induction T as [|d T IH] in q |- *; intros h; cbn; [reflexivity|].
  have hT : forall d', In d' T -> forall q, f q d'.(decl_type) = f' q d'.(decl_type) by (intros d' hd; apply h; now right).
  by rw (h d (or_introl eq_refl)) (IH (S q) hT).
Qed.

Section K1Invariance.
Context (hi : mvp_src_iocc_eq).

Lemma mvp_src_iocc_rev b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall d, In d (List.rev c.(cstr_args)) -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type).
Proof. intros hb hc d hd. apply In_rev in hd. exact (hi b c d hb hc hd). Qed.

Lemma mvp_first_occ_eq_s2 T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_first_occ T = mvp_first_occ_s2 T.
Proof.
  induction T as [|d T IH]; intros h; [reflexivity|]. cbn [mvp_first_occ mvp_first_occ_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rw /mvp_genuine /mvp_genuine_s2 (h d (or_introl eq_refl)) (IH hT).
Qed.

Lemma mvp_occurrence_eq_s2 g q t : mvp_iocc Σ kn t = mvp_iocc_s2 Σ kn t ->
  mvp_occurrence g q t = mvp_occurrence_s2 g q t.
Proof.
  intros h. destruct (mvp_iocc_s2 Σ kn t) eqn:e2.
  - rw (mvp_occurrence_eq0 _ _ _ (mvp_iocc_r9_of_s2 _ _ _ e2)) /mvp_occurrence0 /mvp_occurrence_s2 h e2. reflexivity.
  - rw /mvp_occurrence /mvp_occurrence_s2 h e2. reflexivity.
Qed.

Lemma mvp_src_r9_of_s2 : mvp_src_r9.
Proof.
  intros b c d hb hc hd e. rw (hi b c d hb hc hd) in e. exact (mvp_iocc_r9_of_s2 _ _ _ e).
Qed.

Lemma mvp_field_keys_eq_s2 g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_field_keys g q T = mvp_field_keys_s2 g q T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_field_keys mvp_field_keys_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rw (mvp_occurrence_eq_s2 _ _ _ (h d (or_introl eq_refl))) (IH (S q) hT).
Qed.

(** I1 (recognition): the key set is the previous one. *)
Lemma mvp_keys_eq_s2 : mvp_keys = mvp_keys_s2.
Proof.
  rw /mvp_keys /mvp_keys_s2 (mvp_inner_keys_nil mvp_src_r9_of_s2) app_nil_l. f_equal. f_equal. apply map_ext_in => b hb. f_equal. apply map_ext_in => c hc.
  rw /mvp_ctor_keys /mvp_ctor_keys_s2 (mvp_first_occ_eq_s2 _ (mvp_src_iocc_rev b c hb hc)).
  exact (mvp_field_keys_eq_s2 _ _ _ (mvp_src_iocc_rev b c hb hc)).
Qed.

Lemma mvp_base_eq_s2 k : mvp_base k = mvp_base_s2 k.
Proof. by rw /mvp_base /mvp_base_s2 mvp_keys_eq_s2. Qed.

Lemma mvp_fields_caps_eq_s2 Tc g q T k :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_fields_caps Tc g q T k = mvp_fields_caps_s2 Tc g q T k.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_fields_caps mvp_fields_caps_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rw (mvp_occurrence_eq_s2 _ _ _ (h d (or_introl eq_refl))) (IH (S q) hT).
Qed.

Lemma mvp_inner_caps_s2 Tc g q t k : mvp_iocc Σ kn t = mvp_iocc_s2 Σ kn t ->
  mvp_inner_caps Tc g q t k = None \/ mvp_inner_caps Tc g q t k = Some [].
Proof.
  intros h. destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try (left; reflexivity).
  destruct (mvp_iocc Σ kn (tInd ind u args) && (g <=? q)) eqn:eg; [|left; cbn [mvp_inner_caps]; by rw eg].
  move/andP: eg => [eg _]. rw h in eg.
  have hno : forall a, In a (firstn (mvp_ind_npars ind args) args) -> mvp_inner_x_h Σ kn a = false /\ mvp_up_occ_h Σ kn a = false.
  { intros a ha.
    have hk : mvp_key_arg kn a = true.
    { move: eg. rw /mvp_iocc_s2 /mvp_ind_npars in ha |- *. destruct (negb _); [|discriminate]. cbn [andb].
      destruct (lookup_global Σ _) as [[|cdecl]|]; try discriminate. destruct (nth_error _ _); [|discriminate].
      move=> /andP [/andP [_ /forallb_forall /(_ a ha) hk] _]. exact (mvp_key_arg_of_s2 _ _ hk). }
    split; [destruct (mvp_inner_x_h Σ kn a) eqn:eo; [by rw (mvp_inner_x_h_not_key _ _ _ eo) in hk|reflexivity]|].
    destruct (mvp_up_occ_h Σ kn a) eqn:eo; [by rw (mvp_up_occ_h_not_key _ _ _ eo) in hk|reflexivity]. }
refine (mvp_inner_caps_gen (fun q t => match t with tInd ind u args =>
    forall a, In a (firstn (mvp_ind_npars ind args) args) -> mvp_inner_x_h Σ kn a = false /\ mvp_up_occ_h Σ kn a = false | _ => True end)
    Tc g k _ _ _ _ (tInd ind u args) q hno).
  - intros q' ind' u' args' a hP ha eo. move: (proj1 (hP a ha)). by rw /mvp_inner_x_c eo.
  - intros q' ind' u' args' a hP ha eu. move: (proj2 (hP a ha)). by rw (mvp_up_occ_h_of_upl _ _ _ eu).
  - intros q' ind' u' args' a hP ha eu. move: (proj2 (hP a ha)). by rw (mvp_up_occ_h_of_lamup _ _ _ eu).
  - intros q' ind' u' args' a hP ha el. move: (proj1 (hP a ha)). by rw /mvp_inner_x_c el orb_true_r.
Qed.

Lemma mvp_fields_inner_caps_s2 Tc g q T k :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_fields_inner_caps Tc g q T k = None \/ mvp_fields_inner_caps Tc g q T k = Some [].
Proof.
  induction T as [|d T IH] in q |- *; intros h; [left; reflexivity|]. cbn [mvp_fields_inner_caps].
  destruct (mvp_inner_caps_s2 Tc g q d.(decl_type) k (h d (or_introl eq_refl))) as [e|e]; rw e; [|right; reflexivity].
  apply IH. intros d' hd'. exact (h d' (or_intror hd')).
Qed.

Lemma mvp_key_caps_eq_s2 k : mvp_key_caps k = mvp_key_caps_s2 k.
Proof.
  rw mvp_key_caps_r10a_eq.
  { intros b c hb hc. rw /mvp_ctor_inner_caps. exact (mvp_fields_inner_caps_s2 _ _ _ _ _ (mvp_src_iocc_rev b c hb hc)). }
  rw /mvp_key_caps_r10a /mvp_key_caps_s2.
  have -> : concat (map (fun b => map (fun c => mvp_ctor_caps c k) b.(ind_ctors)) md.(ind_bodies)) =
            concat (map (fun b => map (fun c => mvp_ctor_caps_s2 c k) b.(ind_ctors)) md.(ind_bodies)); [|reflexivity].
  f_equal. apply map_ext_in => b hb. apply map_ext_in => c hc.
  rw /mvp_ctor_caps /mvp_ctor_caps_s2. cbv zeta. rw (mvp_first_occ_eq_s2 _ (mvp_src_iocc_rev b c hb hc)).
  exact (mvp_fields_caps_eq_s2 _ _ _ _ _ (mvp_src_iocc_rev b c hb hc)).
Qed.

Lemma mvp_key_sort_eq_s2 k cmd s : mvp_key_sort k cmd s = mvp_key_sort_s2 k cmd s.
Proof. by rw /mvp_key_sort /mvp_key_sort_s2 mvp_key_caps_eq_s2. Qed.

Lemma mvp_original_field_eq_s2 g q t : mvp_iocc Σ kn t = mvp_iocc_s2 Σ kn t ->
  mvp_original_field g q t = mvp_original_field_s2 g q t.
Proof.
  intros h. rw /mvp_original_field /mvp_original_field_s2 (mvp_occurrence_eq_s2 _ _ _ h).
  destruct (mvp_occurrence_s2 g q t) as [[ind k]|]; [|reflexivity]. by rw mvp_base_eq_s2.
Qed.

Lemma mvp_orig_sorts_eq_s2 g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_orig_sorts g q T = mvp_orig_sorts_s2 g q T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_orig_sorts mvp_orig_sorts_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  rw (IH (S q) hT). f_equal. f_equal.
  rw /mvp_orig_sort /mvp_orig_sort_s2 (mvp_occurrence_eq_s2 _ _ _ (h d (or_introl eq_refl))).
  destruct (mvp_occurrence_s2 g q _) as [[ind k]|]; [|reflexivity].
  destruct (mvp_container k); [|reflexivity]. apply mvp_key_sort_eq_s2.
Qed.

Lemma mvp_original_constructor_eq_s2 b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  mvp_original_constructor c = mvp_original_constructor_s2 c.
Proof.
  intros hb hc. have h := mvp_src_iocc_rev b c hb hc.
  rw /mvp_original_constructor /mvp_original_constructor_s2.
  rw -(mvp_first_occ_eq_s2 _ h) -(mvp_orig_sorts_eq_s2 _ _ _ h). f_equal.
  apply mvp_fields_ext_in. intros d' hd' q.
  have hin : In d'.(decl_type) (map decl_type (List.rev c.(cstr_args))).
  { rw -(mvp_orig_sorts_types (mvp_first_occ (List.rev c.(cstr_args))) 0). now apply in_map. }
  apply in_map_iff in hin as [d [e hd]]. rw -e. apply mvp_original_field_eq_s2. exact (h d hd).
Qed.

Lemma mvp_originals_eq_s2 : mvp_originals = mvp_originals_s2.
Proof.
  apply map_ext_in => b hb. rw /mvp_original_body /mvp_original_body_s2. f_equal.
  apply map_ext_in => c hc. exact (mvp_original_constructor_eq_s2 b c hb hc).
Qed.

Lemma mvp_copy_fields_eq_s2 C cmd k T res : mvp_ssw = false -> mvp_ftl = [] -> forall q, mvp_fields_nonewb k q T ->
  mvp_fields (mvp_copy_field C cmd k) q (mvp_copy_sorts C cmd k q T) res =
  mvp_fields (mvp_copy_field_s2 C cmd k) q (mvp_copy_sorts_s2 C cmd k q T) res.
Proof.
  intros hsw hft. induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_fields_nonewb]. move=> /andP [h0 hT].
  cbn [mvp_copy_sorts mvp_copy_sorts_s2 mvp_fields mvp_set_sort decl_name decl_sort decl_type]. rw (IH _ hT).
  have hb : mvp_beta_s2 target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) = None ->
            mvp_beta target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) = None.
  { intros e. rw e in h0. cbn in h0. by destruct (mvp_beta target _). }
  f_equal.
  - rw /mvp_copy_sort /mvp_copy_sort_s2. destruct mvp_classify; rw ?mvp_key_sort_eq_s2 ?mvp_key_caps_eq_s2 //.
    rw hsw mvp_beta_src_b_false.
    destruct (mvp_beta_src target _) as [s|] eqn:es; [|reflexivity].
    destruct (mvp_beta_src_some _ _ _ es) as [e1 [t' e2]]. by rw (hb e1) in e2.
  - rw /mvp_copy_field /mvp_copy_field_s2 /mvp_copy_field_m /mvp_copy_field_m_s2. cbv zeta. rw -mvp_key_caps_eq_s2.
    destruct mvp_classify; rw -?mvp_base_eq_s2 -?mvp_key_sort_eq_s2 -?mvp_key_caps_eq_s2 //.
    by rw (mvp_view_c_nil _ (mvp_inner_keys_nil mvp_src_r9_of_s2)) hsw mvp_fix_red_b_false mvp_fix_red_noentry ?(mvp_beta_or_of_s2 _ _ hb) /mvp_ftcert ?hft.
Qed.

Lemma mvp_copy_body_eq_s2 C cmd k b : mvp_ssw = false -> mvp_ftl = [] ->
  forallb (fun c => mvp_fields_nonewb k 0 (List.rev c.(cstr_args))) b.(ind_ctors) ->
  mvp_copy_body C cmd k b = mvp_copy_body_s2 C cmd k b.
Proof.
  intros hsw hft h. rw /mvp_copy_body /mvp_copy_body_s2 -mvp_key_caps_eq_s2 -mvp_key_sort_eq_s2. f_equal.
  apply map_ext_in => c hc. rw /mvp_copy_constructor /mvp_copy_constructor_s2. cbv zeta.
  rw -mvp_key_caps_eq_s2. f_equal. f_equal. apply mvp_copy_fields_eq_s2; [exact hsw|exact hft|].
  rw (mvp_fields_nonewb_types _ _ _ (List.rev c.(cstr_args))); [by rw !map_rev mvp_inst_sorts_types|].
  exact (proj1 (forallb_forall _ _) h c hc).
Qed.

Lemma mvp_copies_eq_s2 : mvp_ssw = false -> mvp_ftl = [] ->
  (forall k cmd, In k mvp_keys_s2 -> mvp_container k = Some cmd -> mvp_key_nonewb k cmd) ->
  mvp_copies = mvp_copies_s2.
Proof.
  intros hsw hft hn. rw /mvp_copies /mvp_copies_s2 mvp_keys_eq_s2. f_equal. apply map_ext_in => k hk.
  rw /mvp_copies_of /mvp_copies_of_s2. destruct (mvp_container k) as [cmd|] eqn:hc; [|reflexivity].
  apply map_ext_in => b hb. apply mvp_copy_body_eq_s2; [exact hsw|exact hft|]. exact (proj1 (forallb_forall _ _) (hn k cmd hk hc) b hb).
Qed.

(** I2 (compiler): the compiled target is the previous one. *)
Theorem mvp_compile_eq_s2 : mvp_ssw = false -> mvp_ftl = [] ->
  (forall k cmd, In k mvp_keys_s2 -> mvp_container k = Some cmd -> mvp_key_nonewb k cmd) ->
  mvp_compile = mvp_compile_s2.
Proof. intros hsw hft hn. by rw /mvp_compile /mvp_compile_s2 mvp_originals_eq_s2 (mvp_copies_eq_s2 hsw hft hn). Qed.

End K1Invariance.

(** ** Run 9 (O2): the previous compiler, kept as a reference

    Textual copy of the compilation chain as it stood before run 9: the
    recogniser is [mvp_iocc_r9] (no key argument is itself a container
    occurrence), the key set has no inner keys and a fixed copy field is
    read by [mvp_view_of_term] alone.  [mvp_compile_eq_r9] proves that the
    run 9 compiler produces the same target for every block whose fields
    are recognised alike by the two recognisers. *)
Definition mvp_genuine_r9 (t : term) : bool := mvp_iocc_r9 Σ kn t && negb (no_ind_occ kn t).

Fixpoint mvp_first_occ_r9 (T : context) : nat :=
  match T with
  | [] => 0
  | d :: T => if mvp_genuine_r9 d.(decl_type) then 0 else S (mvp_first_occ_r9 T)
  end.

Definition mvp_occurrence_r9 (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc_r9 Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => nested_map_names mvp_rename (mvp_abstract (mvp_occ_captures q (tInd ind u args)) q a))
          (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

Fixpoint mvp_field_keys_r9 (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence_r9 g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys_r9 g (S q) T
    | None => mvp_field_keys_r9 g (S q) T
    end
  end.

Definition mvp_ctor_keys_r9 (T : context) : list mvp_key := mvp_field_keys_r9 (mvp_first_occ_r9 T) 0 T.

Definition mvp_keys_r9 : list mvp_key :=
  mvp_dedup (concat (map (fun b => concat (map (fun c => mvp_ctor_keys_r9 (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Definition mvp_base_r9 (k : mvp_key) : nat := mvp_base_in mvp_keys_r9 k.

Fixpoint mvp_fields_caps_r9 (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_occurrence_r9 g q d.(decl_type) with
    | Some (_, k') =>
      if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q d.(decl_type)))
      else mvp_fields_caps_r9 Tc g (S q) T k
    | None => mvp_fields_caps_r9 Tc g (S q) T k
    end
  end.

Definition mvp_ctor_caps_r9 (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_r9 Tc (mvp_first_occ_r9 Tc) 0 Tc k.

Definition mvp_key_caps_r9 (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps_r9 c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None => []
  end.

Definition mvp_key_sort_r9 (k : mvp_key) (cmd : mutual_inductive_body) (s : sort) : sort :=
  mvp_cap_sort (mvp_key_caps_r9 k) k.1.2 cmd s.

Definition mvp_original_field_r9 (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence_r9 g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q)
      (map tRel (List.rev (mvp_occ_captures q t)) ++ mvp_occ_indices t) (mvp_base_r9 k + ind.(inductive_ind))
  | None => mvp_view_of_term target mvp_instance (nested_map_names mvp_rename t)
  end.

Definition mvp_copy_field_m_r9 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base_r9 k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_key_sort_r9 k cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    (* G6 (A): a recognised β-field is read at its β-reduct *)
    (mvp_view_of_term target mvp_instance (mvp_fix_red (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_field_r9 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_copy_field_m_r9 C cmd k #|mvp_key_caps_r9 k| q tc.

Definition mvp_orig_sort_r9 (g q : nat) (d : context_decl) : sort :=
  match mvp_occurrence_r9 g q d.(decl_type) with
  | Some (_, k) =>
    match mvp_container k with
    | Some cmd => mvp_key_sort_r9 k cmd d.(decl_sort)
    | None => d.(decl_sort)
    end
  | None => d.(decl_sort)
  end.

Fixpoint mvp_orig_sorts_r9 (g q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_orig_sort_r9 g q d) d :: mvp_orig_sorts_r9 g (S q) T
  end.

Definition mvp_copy_sort_r9 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_key_sort_r9 k cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb (mvp_key_caps_r9 k) k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_key_sort_r9 k cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    (* E2 stage 3 (K1): the reduct of a lifted β-field lives at the source sort of the lift *)
    match mvp_beta_src target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) with
    | Some b => b
    | None => d.(decl_sort)
    end
  end.

Fixpoint mvp_copy_sorts_r9 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_r9 C cmd k q d) d :: mvp_copy_sorts_r9 C cmd k (S q) T
  end.

Definition mvp_original_constructor_r9 (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field_r9 (mvp_first_occ_r9 (List.rev c.(cstr_args)))) 0
     (mvp_orig_sorts_r9 (mvp_first_occ_r9 (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).

Definition mvp_original_body_r9 (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor_r9 b.(ind_ctors) |}.

Definition mvp_copy_constructor_r9 C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps_r9 k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps_r9 k)
     (mvp_fields (mvp_copy_field_r9 C cmd k) 0 (mvp_copy_sorts_r9 C cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_r9 C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps_r9 k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_key_sort_r9 k cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_r9 C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of_r9 (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_copy_body_r9 k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_originals_r9 : list nested_body_view := map mvp_original_body_r9 md.(ind_bodies).

Definition mvp_copies_r9 : list nested_body_view := concat (map mvp_copies_of_r9 mvp_keys_r9).

Definition mvp_compile_r9 : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_originals_r9 mvp_copies_r9.

(** The two recognisers agree on every field of the source block. *)
Definition mvp_src_iocc_eq_r9 : Prop :=
  forall b c d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
  mvp_iocc Σ kn d.(decl_type) = mvp_iocc_r9 Σ kn d.(decl_type).

Section R9Invariance.
Context (hi : mvp_src_iocc_eq_r9).

Lemma mvp_src_iocc_rev_r9 b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall d, In d (List.rev c.(cstr_args)) -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_r9 Σ kn d.(decl_type).
Proof. intros hb hc d hd. apply In_rev in hd. exact (hi b c d hb hc hd). Qed.

Lemma mvp_first_occ_eq_r9 T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_r9 Σ kn d.(decl_type)) ->
  mvp_first_occ T = mvp_first_occ_r9 T.
Proof.
  induction T as [|d T IH]; intros h; [reflexivity|]. cbn [mvp_first_occ mvp_first_occ_r9].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_r9 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rw /mvp_genuine /mvp_genuine_r9 (h d (or_introl eq_refl)) (IH hT).
Qed.

Lemma mvp_occurrence_eq_r9 g q t : mvp_iocc Σ kn t = mvp_iocc_r9 Σ kn t ->
  mvp_occurrence g q t = mvp_occurrence_r9 g q t.
Proof.
  intros h. destruct (mvp_iocc_r9 Σ kn t) eqn:e2.
  - rw (mvp_occurrence_eq0 _ _ _ e2) /mvp_occurrence0 /mvp_occurrence_r9 h e2. reflexivity.
  - rw /mvp_occurrence /mvp_occurrence_r9 h e2. reflexivity.
Qed.

Lemma mvp_src_r9_of_eq : mvp_src_r9.
Proof. intros b c d hb hc hd e. by rw -(hi b c d hb hc hd). Qed.

Lemma mvp_field_keys_eq_r9 g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_r9 Σ kn d.(decl_type)) ->
  mvp_field_keys g q T = mvp_field_keys_r9 g q T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_field_keys mvp_field_keys_r9].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_r9 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rw (mvp_occurrence_eq_r9 _ _ _ (h d (or_introl eq_refl))) (IH (S q) hT).
Qed.

(** I1 (recognition): the key set is the previous one. *)
Lemma mvp_keys_eq_r9 : mvp_keys = mvp_keys_r9.
Proof.
  rw /mvp_keys /mvp_keys_r9 (mvp_inner_keys_nil mvp_src_r9_of_eq) app_nil_l. f_equal. f_equal. apply map_ext_in => b hb. f_equal. apply map_ext_in => c hc.
  rw /mvp_ctor_keys /mvp_ctor_keys_r9 (mvp_first_occ_eq_r9 _ (mvp_src_iocc_rev_r9 b c hb hc)).
  exact (mvp_field_keys_eq_r9 _ _ _ (mvp_src_iocc_rev_r9 b c hb hc)).
Qed.

Lemma mvp_base_eq_r9 k : mvp_base k = mvp_base_r9 k.
Proof. by rw /mvp_base /mvp_base_r9 mvp_keys_eq_r9. Qed.

Lemma mvp_fields_caps_eq_r9 Tc g q T k :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_r9 Σ kn d.(decl_type)) ->
  mvp_fields_caps Tc g q T k = mvp_fields_caps_r9 Tc g q T k.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_fields_caps mvp_fields_caps_r9].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_r9 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rw (mvp_occurrence_eq_r9 _ _ _ (h d (or_introl eq_refl))) (IH (S q) hT).
Qed.

Lemma mvp_inner_caps_r9 Tc g q t k : mvp_iocc Σ kn t = mvp_iocc_r9 Σ kn t ->
  mvp_inner_caps Tc g q t k = None \/ mvp_inner_caps Tc g q t k = Some [].
Proof.
  intros h. destruct t as [| | | | | | | | | | ind u args| | | | | | | | | ]; try (left; reflexivity).
  destruct (mvp_iocc Σ kn (tInd ind u args) && (g <=? q)) eqn:eg; [|left; cbn [mvp_inner_caps]; by rw eg].
  move/andP: eg => [eg _]. rw h in eg.
  have hno : forall a, In a (firstn (mvp_ind_npars ind args) args) -> mvp_inner_x_h Σ kn a = false /\ mvp_up_occ_h Σ kn a = false.
  { intros a ha.
    have hk : mvp_key_arg kn a = true.
    { move: eg. rw /mvp_iocc_r9 /mvp_ind_npars in ha |- *. destruct (negb _); [|discriminate]. cbn [andb].
      destruct (lookup_global Σ _) as [[|cdecl]|]; try discriminate. destruct (nth_error _ _); [|discriminate].
      move=> /andP [/andP [_ /forallb_forall /(_ a ha) hk] _]. exact hk. }
    split; [destruct (mvp_inner_x_h Σ kn a) eqn:eo; [by rw (mvp_inner_x_h_not_key _ _ _ eo) in hk|reflexivity]|].
    destruct (mvp_up_occ_h Σ kn a) eqn:eo; [by rw (mvp_up_occ_h_not_key _ _ _ eo) in hk|reflexivity]. }
refine (mvp_inner_caps_gen (fun q t => match t with tInd ind u args =>
    forall a, In a (firstn (mvp_ind_npars ind args) args) -> mvp_inner_x_h Σ kn a = false /\ mvp_up_occ_h Σ kn a = false | _ => True end)
    Tc g k _ _ _ _ (tInd ind u args) q hno).
  - intros q' ind' u' args' a hP ha eo. move: (proj1 (hP a ha)). by rw /mvp_inner_x_c eo.
  - intros q' ind' u' args' a hP ha eu. move: (proj2 (hP a ha)). by rw (mvp_up_occ_h_of_upl _ _ _ eu).
  - intros q' ind' u' args' a hP ha eu. move: (proj2 (hP a ha)). by rw (mvp_up_occ_h_of_lamup _ _ _ eu).
  - intros q' ind' u' args' a hP ha el. move: (proj1 (hP a ha)). by rw /mvp_inner_x_c el orb_true_r.
Qed.

Lemma mvp_fields_inner_caps_r9 Tc g q T k :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_r9 Σ kn d.(decl_type)) ->
  mvp_fields_inner_caps Tc g q T k = None \/ mvp_fields_inner_caps Tc g q T k = Some [].
Proof.
  induction T as [|d T IH] in q |- *; intros h; [left; reflexivity|]. cbn [mvp_fields_inner_caps].
  destruct (mvp_inner_caps_r9 Tc g q d.(decl_type) k (h d (or_introl eq_refl))) as [e|e]; rw e; [|right; reflexivity].
  apply IH. intros d' hd'. exact (h d' (or_intror hd')).
Qed.

Lemma mvp_key_caps_eq_r9 k : mvp_key_caps k = mvp_key_caps_r9 k.
Proof.
  rw mvp_key_caps_r10a_eq.
  { intros b c hb hc. rw /mvp_ctor_inner_caps. exact (mvp_fields_inner_caps_r9 _ _ _ _ _ (mvp_src_iocc_rev_r9 b c hb hc)). }
  rw /mvp_key_caps_r10a /mvp_key_caps_r9.
  have -> : concat (map (fun b => map (fun c => mvp_ctor_caps c k) b.(ind_ctors)) md.(ind_bodies)) =
            concat (map (fun b => map (fun c => mvp_ctor_caps_r9 c k) b.(ind_ctors)) md.(ind_bodies)); [|reflexivity].
  f_equal. apply map_ext_in => b hb. apply map_ext_in => c hc.
  rw /mvp_ctor_caps /mvp_ctor_caps_r9. cbv zeta. rw (mvp_first_occ_eq_r9 _ (mvp_src_iocc_rev_r9 b c hb hc)).
  exact (mvp_fields_caps_eq_r9 _ _ _ _ _ (mvp_src_iocc_rev_r9 b c hb hc)).
Qed.

Lemma mvp_key_sort_eq_r9 k cmd s : mvp_key_sort k cmd s = mvp_key_sort_r9 k cmd s.
Proof. by rw /mvp_key_sort /mvp_key_sort_r9 mvp_key_caps_eq_r9. Qed.

Lemma mvp_original_field_eq_r9 g q t : mvp_iocc Σ kn t = mvp_iocc_r9 Σ kn t ->
  mvp_original_field g q t = mvp_original_field_r9 g q t.
Proof.
  intros h. rw /mvp_original_field /mvp_original_field_r9 (mvp_occurrence_eq_r9 _ _ _ h).
  destruct (mvp_occurrence_r9 g q t) as [[ind k]|]; [|reflexivity]. by rw mvp_base_eq_r9.
Qed.

Lemma mvp_orig_sorts_eq_r9 g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_r9 Σ kn d.(decl_type)) ->
  mvp_orig_sorts g q T = mvp_orig_sorts_r9 g q T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_orig_sorts mvp_orig_sorts_r9].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_r9 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  rw (IH (S q) hT). f_equal. f_equal.
  rw /mvp_orig_sort /mvp_orig_sort_r9 (mvp_occurrence_eq_r9 _ _ _ (h d (or_introl eq_refl))).
  destruct (mvp_occurrence_r9 g q _) as [[ind k]|]; [|reflexivity].
  destruct (mvp_container k); [|reflexivity]. apply mvp_key_sort_eq_r9.
Qed.

Lemma mvp_original_constructor_eq_r9 b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  mvp_original_constructor c = mvp_original_constructor_r9 c.
Proof.
  intros hb hc. have h := mvp_src_iocc_rev_r9 b c hb hc.
  rw /mvp_original_constructor /mvp_original_constructor_r9.
  rw -(mvp_first_occ_eq_r9 _ h) -(mvp_orig_sorts_eq_r9 _ _ _ h). f_equal.
  apply mvp_fields_ext_in. intros d' hd' q.
  have hin : In d'.(decl_type) (map decl_type (List.rev c.(cstr_args))).
  { rw -(mvp_orig_sorts_types (mvp_first_occ (List.rev c.(cstr_args))) 0). now apply in_map. }
  apply in_map_iff in hin as [d [e hd]]. rw -e. apply mvp_original_field_eq_r9. exact (h d hd).
Qed.

Lemma mvp_originals_eq_r9 : mvp_originals = mvp_originals_r9.
Proof.
  apply map_ext_in => b hb. rw /mvp_original_body /mvp_original_body_r9. f_equal.
  apply map_ext_in => c hc. exact (mvp_original_constructor_eq_r9 b c hb hc).
Qed.

Lemma mvp_copy_fields_eq_r9 C cmd k T res : mvp_ssw = false -> forall q,
  mvp_fields (mvp_copy_field C cmd k) q (mvp_copy_sorts C cmd k q T) res =
  mvp_fields (mvp_copy_field_r9 C cmd k) q (mvp_copy_sorts_r9 C cmd k q T) res.
Proof.
  intros hsw. induction T as [|d T IH]; intros q; [reflexivity|].
  cbn [mvp_copy_sorts mvp_copy_sorts_r9 mvp_fields mvp_set_sort decl_name decl_sort decl_type]. rw IH.
  f_equal.
  - rw /mvp_copy_sort /mvp_copy_sort_r9. destruct mvp_classify; rw ?mvp_key_sort_eq_r9 ?mvp_key_caps_eq_r9 ?hsw ?mvp_beta_src_b_false //.
  - rw /mvp_copy_field /mvp_copy_field_r9 /mvp_copy_field_m /mvp_copy_field_m_r9. cbv zeta. rw -mvp_key_caps_eq_r9.
    destruct mvp_classify; rw -?mvp_base_eq_r9 -?mvp_key_sort_eq_r9 -?mvp_key_caps_eq_r9 //.
    by rw (mvp_view_c_nil _ (mvp_inner_keys_nil mvp_src_r9_of_eq)) hsw mvp_fix_red_b_false.
Qed.

Lemma mvp_copy_body_eq_r9 C cmd k b : mvp_ssw = false -> mvp_copy_body C cmd k b = mvp_copy_body_r9 C cmd k b.
Proof.
  intros hsw. rw /mvp_copy_body /mvp_copy_body_r9 -mvp_key_caps_eq_r9 -mvp_key_sort_eq_r9. f_equal.
  apply map_ext_in => c hc. rw /mvp_copy_constructor /mvp_copy_constructor_r9. cbv zeta.
  rw -mvp_key_caps_eq_r9. f_equal. f_equal. apply mvp_copy_fields_eq_r9. exact hsw.
Qed.

Lemma mvp_copies_eq_r9 : mvp_ssw = false -> mvp_copies = mvp_copies_r9.
Proof.
  intros hsw. rw /mvp_copies /mvp_copies_r9 mvp_keys_eq_r9. f_equal. apply map_ext_in => k hk.
  rw /mvp_copies_of /mvp_copies_of_r9. destruct (mvp_container k) as [cmd|] eqn:hc; [|reflexivity].
  apply map_ext_in => b hb. apply mvp_copy_body_eq_r9. exact hsw.
Qed.

(** I2 (compiler): the compiled target is the previous one (run 30: with the
    S2 switch off, which holds whenever [mvp_ux = false]). *)
Theorem mvp_compile_eq_r9 : mvp_ssw = false -> mvp_compile = mvp_compile_r9.
Proof. intros hsw. by rw /mvp_compile /mvp_compile_r9 mvp_originals_eq_r9 (mvp_copies_eq_r9 hsw). Qed.

End R9Invariance.

End Compile.

(* Run 21: the lemmas below are stated at any switch [mvp_hxf]. *)
Section CompileX.
Context {hxf : mvp_hxf}.

(** At the empty table the compiler is, by conversion, the run 15 one: every
    target compiled before run 16 is unchanged. *)
Lemma mvp_copy_field_m_nil Σ kn target md C cmd k m q tc :
  mvp_copy_field_m (ft := mvp_ft_nil) Σ kn target md C cmd k m q tc = mvp_copy_field_m_r15 Σ kn target md C cmd k m q tc.
Proof. reflexivity. Qed.

(** ** G5: index-free containers compile as before *)

Lemma mvp_ind_npars_occ Σ kn ind u args : nested_occ Σ kn (tInd ind u args) -> mvp_ind_npars Σ ind args = #|args|.
Proof.
  rw /mvp_ind_npars /nested_occ. move/andP => [_].
  destruct lookup_global as [[|c]|]; try reflexivity; try discriminate.
  destruct nth_error; [|discriminate]. move/andP => [hc _].
  move: hc. rw /nested_container. move/andP => [/andP [/andP [/andP [/Nat.eqb_eq -> _] _] _] _].
  reflexivity.
Qed.

Lemma mvp_occ_indices_occ Σ kn target t : nested_occ Σ kn t -> mvp_occ_indices Σ kn target t = [].
Proof.
  destruct t; try reflexivity. intros h. rw /mvp_occ_indices (mvp_ind_npars_occ _ _ _ _ _ h).
  now rw skipn_all.
Qed.

Lemma mvp_firstn_occ Σ kn ind u args : nested_occ Σ kn (tInd ind u args) ->
  firstn (mvp_ind_npars Σ ind args) args = args.
Proof. intros h. rw (mvp_ind_npars_occ _ _ _ _ _ h). apply firstn_all. Qed.

Lemma mvp_uniform_rec_spec C uv n ics d t b idx : mvp_uniform_rec C uv n ics d t = Some (b, idx) ->
  t = tInd (mkInd C b) uv (mvp_params_at n d ++ idx) /\ #|idx| = nth b ics 0.
Proof.
  destruct t; try discriminate. cbn.
  destruct (eqb_spec (inductive_mind ind) C) as [e1|]; cbn; [|discriminate].
  destruct (eqb_spec ui uv) as [->|]; cbn; [|discriminate].
  destruct (eqb_spec (firstn n args) (mvp_params_at n d)) as [e3|]; cbn; [|discriminate].
  destruct (eqb_spec #|args| (n + nth (inductive_ind ind) ics 0)) as [e4|]; cbn; [|discriminate].
  intros [= <- <-]. destruct ind; cbn in *; subst. rw -e3 firstn_skipn. split; [reflexivity|].
  rw length_skipn e4. have := f_equal (@length _) e3. rw length_firstn.
  unfold mvp_params_at. rw length_map length_seq. lia.
Qed.

Lemma mvp_uniform_rec_canonical C uv n ics d j : nth j ics 0 = 0 ->
  mvp_uniform_rec C uv n ics d (tInd (mkInd C j) uv (mvp_params_at n d)) = Some (j, []).
Proof.
  intros h. cbn. rw !eqb_refl h. cbn.
  have hl : #|mvp_params_at n d| = n by rw /mvp_params_at length_map length_seq.
  rw firstn_all2; [lia|]. rw eqb_refl hl Nat.add_0_r eqb_refl skipn_all2; [lia|]. reflexivity.
Qed.

Definition mvp_index_free (cmd : mutual_inductive_body) : Prop := forall b, nth b (mvp_icounts cmd) 0 = 0.

Lemma mvp_index_free_of cmd : forallb (fun b => is_nil b.(ind_indices)) cmd.(ind_bodies) -> mvp_index_free cmd.
Proof.
  rw /mvp_index_free /mvp_icounts. intros h b.
  destruct (nth_in_or_default b (map (fun b => #|ind_indices b|) (ind_bodies cmd)) 0) as [hin|e]; [|now rw e].
  apply in_map_iff in hin as [x [<- hx]]. move/forallb_forall: h => /(_ x hx). by destruct (ind_indices x).
Qed.

Lemma mvp_classify_rec C uv n ics d t b idx : mvp_classify C uv n ics d t = mk_rec b idx ->
  t = tInd (mkInd C b) uv (mvp_params_at n d ++ idx) /\ #|idx| = nth b ics 0.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec C uv n ics d t) as [[b' idx']|] eqn:e.
  - intros [= <- <-]. now apply mvp_uniform_rec_spec.
  - destruct t; try discriminate. destruct Sort.is_propositional; [discriminate|].
    destruct (mvp_uniform_rec C uv n ics (S d) t2) as [[]|]; discriminate.
Qed.

Lemma mvp_classify_pi C uv n ics d t na s1 s2 X b idx : mvp_classify C uv n ics d t = mk_pi na s1 s2 X b idx ->
  t = tProd na s1 s2 X (tInd (mkInd C b) uv (mvp_params_at n (S d) ++ idx)) /\ Sort.is_propositional s2 = false /\
  #|idx| = nth b ics 0.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec C uv n ics d t) as [[]|]; [discriminate|].
  destruct t; try discriminate. destruct Sort.is_propositional eqn:p; [discriminate|].
  destruct (mvp_uniform_rec C uv n ics (S d) t2) as [[b' idx']|] eqn:e; [|discriminate].
  intros [= <- <- <- <- <- <-]. destruct (mvp_uniform_rec_spec _ _ _ _ _ _ _ _ e) as [-> h].
  now split.
Qed.

Lemma mvp_classify_rec_free C uv n ics d t b idx : (forall b, nth b ics 0 = 0) -> mvp_classify C uv n ics d t = mk_rec b idx ->
  t = tInd (mkInd C b) uv (mvp_params_at n d) /\ idx = [].
Proof.
  intros hf h. destruct (mvp_classify_rec _ _ _ _ _ _ _ _ h) as [-> hl]. rw hf in hl.
  destruct idx; [|discriminate]. now rw app_nil_r.
Qed.

Lemma mvp_classify_pi_free C uv n ics d t na s1 s2 X b idx : (forall b, nth b ics 0 = 0) ->
  mvp_classify C uv n ics d t = mk_pi na s1 s2 X b idx ->
  t = tProd na s1 s2 X (tInd (mkInd C b) uv (mvp_params_at n (S d))) /\ Sort.is_propositional s2 = false /\ idx = [].
Proof.
  intros hf h. destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ h) as [-> [hp hl]]. rw hf in hl.
  destruct idx; [|discriminate]. now rw app_nil_r.
Qed.

Lemma mvp_copy_indices_nil k b : b.(ind_indices) = [] -> mvp_copy_indices k b = [].
Proof. intros h. now rw /mvp_copy_indices h. Qed.

Lemma mvp_copy_cindices_nil k c q : c.(cstr_indices) = [] -> mvp_copy_cindices k c q = [].
Proof. intros h. now rw /mvp_copy_cindices h. Qed.

Lemma nested_container_body_indices cmd n b : nested_container cmd n -> In b cmd.(ind_bodies) ->
  b.(ind_indices) = [] /\ forall c, In c b.(ind_ctors) -> c.(cstr_indices) = [].
Proof.
  move/andP => [_ /forallb_forall h] hb. move: (h b hb) => /andP [/andP [hi _] /forallb_forall hc].
  split; [by destruct (ind_indices b)|]. intros c hc'. move: (hc c hc') => /andP [hci _].
  by destruct (cstr_indices c).
Qed.

Lemma nested_container_index_free cmd n : nested_container cmd n -> mvp_index_free cmd.
Proof.
  intros h. apply mvp_index_free_of. apply/forallb_forall => b hb.
  by rw (proj1 (nested_container_body_indices _ _ _ h hb)).
Qed.

(** G5: an indexed occurrence splits at the container's parameter count. *)
Lemma mvp_iocc_split Σ kn ind u args : mvp_iocc Σ kn (tInd ind u args) ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ mvp_icontainer cdecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    mvp_key_args_ok Σ kn (firstn cdecl.(ind_npars) args) /\ forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) /\
    inductive_mind ind <> kn.
Proof.
  intros h. destruct (proj1 (mvp_iocc_spec _ _ _) h) as (ind' & u' & args' & cdecl & idecl & e & hk & hl & hb & hc & hn & ha & hi).
  injection e as <- <- <-. exists cdecl, idecl. rw /mvp_ind_npars hl.
  repeat split; try assumption. exact (proj2 (mvp_icontainer_spec _) hc).
Qed.

Lemma mvp_iocc_split_at Σ kn ind u args cdecl idecl : mvp_iocc Σ kn (tInd ind u args) ->
  lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) ->
  nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  mvp_icontainer cdecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    mvp_key_args_ok Σ kn (firstn cdecl.(ind_npars) args) /\ forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) /\
    inductive_mind ind <> kn.
Proof.
  intros h hl hb. destruct (mvp_iocc_split _ _ _ _ _ h) as (c & i & hl' & hb' & r).
  rw hl in hl'. injection hl' as <-. rw hb in hb'. injection hb' as <-. exact r.
Qed.

Lemma mvp_iocc_lookup Σ kn ind u args : mvp_iocc Σ kn (tInd ind u args) ->
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl cdecl) => nth_error cdecl.(ind_bodies) ind.(inductive_ind) <> None
  | _ => False
  end.
Proof.
  intros h. destruct (mvp_iocc_split _ _ _ _ _ h) as (c & i & hl & hb & _). rw hl hb. discriminate.
Qed.

End CompileX.
