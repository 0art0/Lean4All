(* Distributed under the terms of the MIT license. *)
(** * Decision F, τ for born keys (run 66): normalisation preserves the
    denotation

    The born normalisation [mvp_born_norm] replaces, innermost first, every
    target-language container occurrence [tInd C u args] whose key [k'] is
    born ([mvp_born_key]) by the reference [mvp_born_ref] to the copy of
    [k'], with the capture arguments followed by the index arguments.

    DESIGN §4 phrased against the model: there is no syntactic τ; the model
    reads a container occurrence through the τ-image of its copy, and the
    per-key statement is the born analogue of [tau_ref_stmt]
    ([ModelNestedTauSource.v]): in the target environment a container
    occurrence and the reference to the copy of its key denote the same set.
    This file proves, for an arbitrary denotation [den] that is a congruence
    on [tInd] arguments (as [interp g w E] is: [g_ind] is applied to the
    denotations of the arguments), that the per-key statement at the final
    table implies that [mvp_born_norm] preserves the denotation of every
    term ([mvp_born_norm_den]).  The base of a key read in an intermediate
    table is its base in the final table ([mvp_base_in_app]), since the
    tables only grow ([mvp_born_norm_ext]).

    No axiom, no admitted statement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornDen.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Lemma mvp_badd_in k bs T : In k (mvp_bkeys (mvp_badd k bs T)).
Proof.
  rewrite /mvp_badd. destruct existsb eqn:e.
  - apply existsb_exists in e as [[k0 c0] [hin he]]. move/andP: he => [hk _]. apply eqb_eq in hk. cbn in hk. subst k0.
    apply in_map_iff. by exists (k, c0).
  - rewrite /mvp_bkeys map_app. apply in_or_app. right. by left.
Qed.

Lemma mvp_bkeys_prefix_in T E k : In k (mvp_bkeys T) -> In k (mvp_bkeys (T ++ E)).
Proof. rewrite /mvp_bkeys map_app. intros h. apply in_or_app. by left. Qed.

(** An arbitrary denotation, a congruence on [tInd] arguments. *)
Context {X : Type} (R : X -> X -> Prop) (Rrefl : forall x, R x x) (Rtrans : forall x y z, R x y -> R y z -> R x z).
Context (den : term -> X).
Context (hcong : forall ind u l l', Forall2 (fun a a' => R (den a) (den a')) l l' -> R (den (tInd ind u l)) (den (tInd ind u l'))).
Context (Tf : mvp_btab) (d : nat) (cty : nat -> option nested_binder).

(** The per-key statement at the final table [Tf]: a born container
    occurrence denotes the reference to the copy of its key. *)
Definition mvp_born_key_den : Prop :=
  forall ind u args ind' k' cs bs c b0,
    mvp_born_key Σ target d cty (tInd ind u args) = Some (ind', k', cs, bs) ->
    mvp_bcontainer Σ ind' = Some (c, b0) -> In k' (mvp_bkeys Tf) ->
    R (den (tInd ind u args)) (den (mvp_born_ref Σ target md Tf d ind' k' (map tRel (List.rev cs) ++ skipn c.(ind_npars) args))).

Hypothesis hkey : mvp_born_key_den.

Lemma mvp_born_ref_app T E ind' k' idx : In k' (mvp_bkeys T) ->
  mvp_born_ref Σ target md (T ++ E) d ind' k' idx = mvp_born_ref Σ target md T d ind' k' idx.
Proof. intros h. rewrite /mvp_born_ref {1}/mvp_bkeys map_app -/(mvp_bkeys T) (mvp_base_in_app Σ _ _ _ h). reflexivity. Qed.

Theorem mvp_born_norm_den t : forall T, (exists E, Tf = (mvp_born_norm Σ target md T d cty t).1 ++ E) ->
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
    destruct (mvp_badd_ext k' bs (go T args).1) as [E2 e2].
    refine (Rtrans _ _ _ (hcong ind u _ _ (hgo args Xa T _)) _).
    + exists (E2 ++ E). by rewrite he e2 app_assoc.
    + have hk := hkey ind u (go T args).2 ind' k' cs bs c b0 hbk hbc.
      rewrite he mvp_born_ref_app in hk; [exact hin|].
      exact (hk (mvp_bkeys_prefix_in _ _ _ hin)).
  - cbn [fst snd] in hpre |- *. exact (hcong ind u _ _ (hgo args Xa T hpre)).
Qed.

End BornDen.
