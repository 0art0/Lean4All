(* Distributed under the terms of the MIT license. *)
(** * Decision F, τ for born keys (run 67): the per-key statement with its
    telescope

    [mvp_born_norm_den] ([NestedMvpBornDen.v]) asks the per-key statement for
    every born occurrence whose key is in the final table [Tf], whatever the
    capture telescope [bs] computed at the occurrence.  The model reads the
    captured values in the telescope of the copy, [mvp_bcaps Tf k'], which
    is [bs] only when the pair [(k', bs)] is in [Tf] and the keys of [Tf] are
    distinct (as [mvp_born_closedb] checks).  This file proves the variant
    [mvp_born_norm_den_in] whose per-key statement [mvp_born_key_den_in]
    additionally assumes [In (k', bs) Tf]: [mvp_badd k' bs T] always
    contains the pair ([mvp_badd_in_pair]).  [mvp_bcaps_nodup] reads the
    telescope of a key of a table with distinct keys.

    No axiom, no admitted statement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornDen.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_forallb2_binder_eq bs bs' : forallb2 mvp_binder_eqb bs bs' -> bs = bs'.
Proof.
  induction bs as [|b bs IH] in bs' |- *; destruct bs' as [|b' bs']; cbn; try discriminate; [reflexivity|].
  move/andP => [h1 h2]. f_equal; [exact (mvp_binder_eqb_eq _ _ h1)|exact (IH _ h2)].
Qed.

Lemma mvp_badd_in_pair k bs T : In (k, bs) (mvp_badd k bs T).
Proof.
  rewrite /mvp_badd. destruct existsb eqn:e.
  - apply existsb_exists in e as [[k0 c0] [hin he]]. move/andP: he => [hk hc]. apply eqb_eq in hk. cbn in hk, hc.
    subst k0. by rewrite (mvp_forallb2_binder_eq _ _ hc).
  - apply in_or_app. right. by left.
Qed.

Lemma mvp_bcaps_nodup T k bs : NoDup (mvp_bkeys T) -> In (k, bs) T -> mvp_bcaps T k = bs.
Proof.
  rewrite /mvp_bcaps /mvp_bkeys. induction T as [|[k0 c0] T IH]; cbn; [intros _ []|].
  intros hnd hin. inversion hnd as [|? ? hn hnd']; subst. destruct (eqb_spec k k0) as [<-|ne]; cbn.
  - destruct hin as [e|hin]; [by injection e|]. exfalso. apply hn. apply in_map_iff. by exists (k, bs).
  - destruct hin as [e|hin]; [injection e as -> _; contradiction|exact (IH hnd' hin)].
Qed.

Section BornDenIn.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context {X : Type} (R : X -> X -> Prop) (Rrefl : forall x, R x x) (Rtrans : forall x y z, R x y -> R y z -> R x z).
Context (den : term -> X).
Context (hcong : forall ind u l l', Forall2 (fun a a' => R (den a) (den a')) l l' -> R (den (tInd ind u l)) (den (tInd ind u l'))).
Context (Tf : mvp_btab) (d : nat) (cty : nat -> option nested_binder).

(** The per-key statement, for the pairs of the final table. *)
Definition mvp_born_key_den_in : Prop :=
  forall ind u args ind' k' cs bs c b0,
    mvp_born_key Σ target d cty (tInd ind u args) = Some (ind', k', cs, bs) ->
    mvp_bcontainer Σ ind' = Some (c, b0) -> In (k', bs) Tf ->
    R (den (tInd ind u args)) (den (mvp_born_ref Σ target md Tf d ind' k' (map tRel (List.rev cs) ++ skipn c.(ind_npars) args))).
Hypothesis hkey : mvp_born_key_den_in.

Theorem mvp_born_norm_den_in t : forall T, (exists E, Tf = (mvp_born_norm Σ target md T d cty t).1 ++ E) ->
  R (den t) (den (mvp_born_norm Σ target md T d cty t).2).
Proof.
  induction t using term_forall_list_ind; intros T hpre; cbn [mvp_born_norm fst snd] in hpre |- *; try exact (Rrefl _).
  rename i into ind. rename X0 into Xa.
  set (go := fix go (T : mvp_btab) (l : list term) {struct l} : mvp_btab * list term :=
    match l with [] => (T, []) | a :: l => let r := mvp_born_norm Σ target md T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2) end) in hpre |- *.
  have hgoext : forall l T, exists E, (go T l).1 = T ++ E.
  { intros l. induction l as [|a l IH]; intros T0; cbn; [exists []; by rewrite app_nil_r|].
    destruct (mvp_born_norm_ext Σ target md d cty a T0) as [E1 e1]. destruct (IH (mvp_born_norm Σ target md T0 d cty a).1) as [E2 e2].
    exists (E1 ++ E2). by rewrite e2 e1 app_assoc. }
  have hgo : forall l, All (fun a => forall T, (exists E, Tf = (mvp_born_norm Σ target md T d cty a).1 ++ E) ->
      R (den a) (den (mvp_born_norm Σ target md T d cty a).2)) l ->
    forall T, (exists E, Tf = (go T l).1 ++ E) -> Forall2 (fun a a' => R (den a) (den a')) l (go T l).2.
  { intros l hl. induction hl as [|a l Ha Hl IH]; intros T0 [E e]; cbn; [constructor|]. constructor.
    - apply Ha. destruct (hgoext l (mvp_born_norm Σ target md T0 d cty a).1) as [E1 e1].
      exists (E1 ++ E). cbn in e. by rewrite e e1 app_assoc.
    - apply IH. by exists E. }
  destruct (hgoext args T) as [E1 e1].
  destruct mvp_born_key as [[[[ind' k'] cs] bs]|] eqn:hbk.
  - destruct mvp_bcontainer as [[c b0]|] eqn:hbc; cbn [fst snd] in hpre |- *; [|exact (Rrefl _)].
    destruct hpre as [E he].
    have hin : In k' (mvp_bkeys (mvp_badd k' bs (go T args).1)) := mvp_badd_in k' bs _.
    have hinp : In (k', bs) (mvp_badd k' bs (go T args).1) := mvp_badd_in_pair k' bs _.
    destruct (mvp_badd_ext k' bs (go T args).1) as [E2 e2].
    refine (Rtrans _ _ _ (hcong ind u _ _ (hgo args Xa T _)) _).
    + exists (E2 ++ E). by rewrite he e2 app_assoc.
    + have hk := hkey ind u (go T args).2 ind' k' cs bs c b0 hbk hbc.
      rewrite he mvp_born_ref_app in hk; [exact hin|].
      apply hk. apply in_or_app. by left.
  - cbn [fst snd] in hpre |- *. exact (hcong ind u _ _ (hgo args Xa T hpre)).
Qed.
End BornDenIn.
