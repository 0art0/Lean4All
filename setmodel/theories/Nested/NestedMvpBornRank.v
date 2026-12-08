(* Distributed under the terms of the MIT license. *)
(** * Run 137 (L6, item 9 of design/R122-L6.md): the rank of the born keys

    The joint born realization [born_copy_realization_r]
    ([ModelNestedBornRealBwd.v]) needs a rank [rk] on the keys of the born
    table such that every BORN LINK of a key [k] (a constructor field of a
    copy of [k] that is fixed in [k]'s container but a reference [ik_rec j']
    in the target block) points either to an original body ([j' < norig])
    or to a copy of a key [k'] with [rk k' < rk k] ([blink_r]).

    This file reads that graph off the EMITTED block [mt] and the table
    [T] (copies at [mvp_bcopy_idx], as in [ModelNestedBornTau]):
    - [mvp_blinks]: the born-link targets of a key;
    - [mvp_brank]: a rank table computed by [#|keys|] rounds of
      longest-path relaxation (untrusted, it is checked);
    - [mvp_brank_okb]: the check, and [mvp_brank_okb_spec], its reading
      in the shape [blink_r] uses.

    Purely syntactic (no model, no functor).  No axiom, no admitted
    statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMvpCompile NestedMvpBorn.
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization.
Set Default Goal Selector "!".

Section BRank.
Context (Σ : global_declarations) (tg : kername) (norig : nat) (mt : mutual_inductive_body) (T : mvp_btab).

(** The target indices of the copies of a key (as [mvp_bcopy_idx]). *)
Definition mvp_bidx (k : mvp_key) (cmd : mutual_inductive_body) : list nat :=
  map (fun b => norig + (mvp_base_in Σ (mvp_bkeys T) k + b)) (seq 0 #|cmd.(ind_bodies)|).

(** Born-link targets of one pair of constructor field lists: container
    fields [Tc] (classified at [q]) against target fields [Tt] (classified at
    [q + m]). *)
Fixpoint mvp_blinks_fields (kc : kername) (cmd : mutual_inductive_body) (m q : nat) (Tc Tt : context) : list nat :=
  match Tc, Tt with
  | c :: Tc, t :: Tt =>
    let l := match classify_ifield kc xpredT (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q c.(decl_type),
                   classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) t.(decl_type) with
             | ik_fixed, ik_rec j _ => [j]
             | _, _ => []
             end in
    l ++ mvp_blinks_fields kc cmd m (S q) Tc Tt
  | _, _ => []
  end.

Fixpoint mvp_blinks_ctors (kc : kername) (cmd : mutual_inductive_body) (m : nat) (Cc Ct : list constructor_body) : list nat :=
  match Cc, Ct with
  | cc :: Cc, ct :: Ct =>
    mvp_blinks_fields kc cmd m 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) ++
    mvp_blinks_ctors kc cmd m Cc Ct
  | _, _ => []
  end.

(** All born-link targets of a key. *)
Definition mvp_blinks (k : mvp_key) : list nat :=
  match mvp_container Σ k with
  | Some cmd =>
    let m := #|mvp_bcaps T k| in
    concat (mapi (fun b j =>
      match nth_error cmd.(ind_bodies) b, nth_error mt.(ind_bodies) j with
      | Some bc, Some bt => mvp_blinks_ctors k.1.1 cmd m bc.(ind_ctors) bt.(ind_ctors)
      | _, _ => []
      end) (mvp_bidx k cmd))
  | None => []
  end.

(** The key whose copies contain [j], if any. *)
(** Run 198 (step 3, option O2): it reads the raw lookup; [mvp_bidx] uses
    only the number of bodies, which the guarded image keeps. *)
Definition mvp_bkey_at (j : nat) : option mvp_key :=
  find (fun k => match mvp_container_raw Σ k with
                 | Some cmd => existsb (Nat.eqb j) (mvp_bidx k cmd)
                 | None => false
                 end) (mvp_bkeys T).

(** Rank tables. *)
Definition mvp_brk (R : list (mvp_key * nat)) (k : mvp_key) : nat :=
  match find (fun e => k == e.1) R with Some e => e.2 | None => 0 end.

Definition mvp_brank_step (R : list (mvp_key * nat)) : list (mvp_key * nat) :=
  map (fun k => (k, fold_left (fun a j =>
      match mvp_bkey_at j with Some k' => if k' == k then a else Nat.max a (S (mvp_brk R k')) | None => a end)
      (mvp_blinks k) 0))
    (mvp_bkeys T).

(** Run 168: the relaxation reads the link graph through a table [D]
    computed once (each key with the resolved owners of its born links),
    instead of recomputing [mvp_blinks] and [mvp_bkey_at] at every round.
    The table is untrusted (only [mvp_brank_okb] is read by the
    theory); [mvp_brank_step_deps_eq] shows the rounds are the same. *)
Definition mvp_bdeps : list (mvp_key * list (option mvp_key)) :=
  map (fun k => (k, map mvp_bkey_at (mvp_blinks k))) (mvp_bkeys T).

Definition mvp_brank_step_deps (D : list (mvp_key * list (option mvp_key))) (R : list (mvp_key * nat)) : list (mvp_key * nat) :=
  map (fun e => (e.1, fold_left (fun a o =>
      match o with Some k' => if k' == e.1 then a else Nat.max a (S (mvp_brk R k')) | None => a end)
      e.2 0))
    D.

Lemma mvp_brank_step_deps_eq R : mvp_brank_step_deps mvp_bdeps R = mvp_brank_step R.
Proof.
  rw /mvp_brank_step_deps /mvp_bdeps /mvp_brank_step map_map. apply map_ext => k. cbn.
  f_equal. generalize 0. induction (mvp_blinks k) as [|j l IH]; [reflexivity|]. intros a. cbn. apply IH.
Qed.

Definition mvp_brank : list (mvp_key * nat) :=
  let D := mvp_bdeps in
  Nat.iter (S #|mvp_bkeys T|) (mvp_brank_step_deps D) (map (fun k => (k, 0)) (mvp_bkeys T)).

Lemma mvp_brank_eq : mvp_brank = Nat.iter (S #|mvp_bkeys T|) mvp_brank_step (map (fun k => (k, 0)) (mvp_bkeys T)).
Proof.
  rw /mvp_brank. cbv zeta. induction (S #|mvp_bkeys T|) as [|n IH]; [reflexivity|].
  rw !Nat.iter_succ IH mvp_brank_step_deps_eq. reflexivity.
Qed.

(** The check: every born link of every key points to an original body,
    to a copy of a key of smaller rank, or (run 139, D138-1) to a copy of
    the key itself (its own recursion at other captures, e.g. the [All2i]
    copies whose non-uniform index is a capture; it puts no constraint on
    the rank). *)
Definition mvp_brank_okb (R : list (mvp_key * nat)) : bool :=
  forallb (fun k => forallb (fun j => (j <? norig) ||
      match mvp_bkey_at j with
      | Some k' => if k' == k then true else mvp_brk R k' <? mvp_brk R k
      | None => false
      end) (mvp_blinks k)) (mvp_bkeys T).

Definition mvp_brank_max (R : list (mvp_key * nat)) : nat := fold_left (fun a e => Nat.max a e.2) R 0.

(** ** Reading the check *)

Lemma mvp_blinks_fields_spec kc cmd m : forall Tc Tt q n c t j it,
  nth_error Tc n = Some c -> nth_error Tt n = Some t ->
  classify_ifield kc xpredT (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (q + n) c.(decl_type) = ik_fixed ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + n + m) t.(decl_type) = ik_rec j it ->
  In j (mvp_blinks_fields kc cmd m q Tc Tt).
Proof.
  induction Tc as [|c0 Tc IH]; intros Tt q n c t j it hc ht h1 h2; [destruct n; discriminate|].
  destruct Tt as [|t0 Tt]; [destruct n; discriminate|]. cbn [mvp_blinks_fields]. apply in_or_app.
  destruct n as [|n].
  - cbn in hc, ht. injection hc as <-. injection ht as <-. left. rw Nat.add_0_r in h1. rw Nat.add_0_r in h2. rw h1 h2. now left.
  - right. apply (IH Tt (S q) n c t j it hc ht).
    + by replace (S q + n) with (q + S n) by lia.
    + by replace (S q + n) with (q + S n) by lia.
Qed.

Lemma mvp_blinks_ctors_spec kc cmd m : forall Cc Ct i cc ct j,
  nth_error Cc i = Some cc -> nth_error Ct i = Some ct ->
  In j (mvp_blinks_fields kc cmd m 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args)))) ->
  In j (mvp_blinks_ctors kc cmd m Cc Ct).
Proof.
  induction Cc as [|c0 Cc IH]; intros Ct i cc ct j hc ht hj; [destruct i; discriminate|].
  destruct Ct as [|t0 Ct]; [destruct i; discriminate|]. cbn [mvp_blinks_ctors]. apply in_or_app.
  destruct i as [|i]; cbn in hc, ht.
  - injection hc as <-. injection ht as <-. now left.
  - right. exact (IH Ct i cc ct j hc ht hj).
Qed.

Lemma mvp_blinks_spec k cmd b j bc bt i cc ct n c t j' it :
  mvp_container Σ k = Some cmd -> nth_error (mvp_bidx k cmd) b = Some j ->
  nth_error cmd.(ind_bodies) b = Some bc -> nth_error mt.(ind_bodies) j = Some bt ->
  nth_error bc.(ind_ctors) i = Some cc -> nth_error bt.(ind_ctors) i = Some ct ->
  nth_error (List.rev cc.(cstr_args)) n = Some c -> nth_error (skipn #|mvp_bcaps T k| (List.rev ct.(cstr_args))) n = Some t ->
  classify_ifield k.1.1 xpredT (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) n c.(decl_type) = ik_fixed ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (n + #|mvp_bcaps T k|) t.(decl_type) = ik_rec j' it ->
  In j' (mvp_blinks k).
Proof.
  intros hcm hb hbc hbt hcc hct hc ht h1 h2.
  rw /mvp_blinks hcm. apply in_concat. eexists. split.
  - apply (nth_error_In _ b). rw nth_error_mapi hb. reflexivity.
  - rw hbc hbt. apply (mvp_blinks_ctors_spec _ _ _ _ _ i cc ct _ hcc hct).
    exact (mvp_blinks_fields_spec _ _ _ _ _ 0 n c t j' it hc ht h1 h2).
Qed.

Lemma mvp_bkey_at_spec j k' : mvp_bkey_at j = Some k' ->
  In k' (mvp_bkeys T) /\ exists cmd' b', mvp_container Σ k' = Some cmd' /\ nth_error (mvp_bidx k' cmd') b' = Some j.
Proof.
  rw /mvp_bkey_at => hf. have [hin hp] := find_some _ _ hf. split; [exact hin|].
  rw mvp_container_raw_eq. destruct (mvp_container_raw Σ k') as [c'|]; [|discriminate].
  move/existsb_exists: hp => [j0 [hj0 /Nat.eqb_eq e]]. subst j0.
  apply In_nth_error in hj0 as [b' hb']. exists (NestedMvpZeta.mvp_zeta_gd k'.1.1 c'), b'. split; [reflexivity|].
  rw -hb' /mvp_bidx. f_equal. f_equal. f_equal. exact (proj1 (proj2 (proj2 (proj2 (NestedMvpZeta.mvp_zeta_gd_inv k'.1.1 c'))))).
Qed.

(** The shape [blink_r] reads: a born link of [k] is an original body or
    a copy of a key of smaller rank. *)
Theorem mvp_brank_okb_spec R : mvp_brank_okb R = true ->
  forall k j', In k (mvp_bkeys T) -> In j' (mvp_blinks k) ->
  j' < norig \/ exists k' cmd' b', In k' (mvp_bkeys T) /\ mvp_container Σ k' = Some cmd' /\
    nth_error (mvp_bidx k' cmd') b' = Some j' /\ (k' = k \/ mvp_brk R k' < mvp_brk R k).
Proof.
  move=> /forallb_forall h k j' hk hj. move: (h k hk) => /forallb_forall /(_ j' hj) /orP [/Nat.ltb_lt hl|hr].
  - now left.
  - right. destruct (mvp_bkey_at j') as [k'|] eqn:e; [|discriminate].
    have [hk' [cmd' [b' [hc hb]]]] := mvp_bkey_at_spec _ _ e.
    exists k', cmd', b'. repeat split; try assumption.
    move: hr. destruct (eqb_spec k' k) as [ek|_]; [by left|]. move/Nat.ltb_lt. by right.
Qed.

End BRank.
