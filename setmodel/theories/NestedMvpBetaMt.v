(** * Run 119 (D118-2, first half): the β alternatives at a reference block

    The β alternatives of a key read the sorts and the index telescopes of
    the copies in a compiled block.  [mvp_beta_alt_mt] and what it is built
    on (NestedMvpTarget.v, run 31) take that block [mt] as a value; the
    alternatives of the gate are the instances at [mvp_compile], by
    conversion ([mvp_beta_alt_mt_eq]).

    This file has the inversions of the alternatives at a block given as a
    value, as they are stated in NestedMvpTarget.v for [mvp_compile]:
    [mvp_beta_redlc_indb_mt_inv], [mvp_beta_lcupb_mt_inv],
    [mvp_beta_alt_mt_orb], [mvp_beta_alt_mt_up].  They are read by the
    typing of the constructors of a copy (NestedMvpCtorTyping.v), stated
    there at a reference block whose bodies agree with the generic block in
    sort and indices. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpIContainer NestedMvpTarget.
Set Default Goal Selector "!".

Section BetaMt.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (ue : option LevelSet.t) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body)
  (mt : mutual_inductive_body).

Lemma mvp_beta_redlc_indb_mt_inv caps loc o t s : mvp_beta_redlc_indb_mt ue target md mt caps loc o t s = true ->
  ∑ ind u pars, t = tInd ind u pars.
Proof.
  rewrite /mvp_beta_redlc_indb_mt. intros h. destruct t; cbv beta iota in h; try discriminate.
  do 3 eexists; reflexivity.
Qed.

Lemma mvp_beta_lcupb_mt_inv caps q X s : mvp_beta_lcupb_mt ue Σ target md mt caps q X s = true ->
  ∑ b, mvp_beta_src target X = Some b /\ mvp_up_chain b s /\
       mvp_beta_redlcb_mt ue Σ target md mt caps q X b = true.
Proof.
  rewrite /mvp_beta_lcupb_mt. destruct mvp_cx; [|discriminate].
  destruct (mvp_beta_src target X) as [b|]; [|discriminate].
  destruct (mvp_lam_body _ _) as [bdy|]; [|discriminate].
  destruct (mvp_upc ue bdy s) as [[b' x]|] eqn:hu; [|discriminate].
  destruct (b' == b) eqn:e; [|discriminate]. apply eqb_eq in e. intros h. subst b'. exists b.
  repeat split; [eapply mvp_upc_chain; exact hu|exact h].
Qed.

Lemma mvp_beta_alt_mt_orb caps k cmd q X s : mvp_beta_alt_mt ue Σ target md mt caps k cmd q X s =
  mvp_beta_alt_r26_mt ue Σ target md mt caps k cmd q X s || mvp_beta_lccopyb_mt ue Σ target md mt caps q X s ||
  (mvp_gx && mvp_beta_lcupb_mt ue Σ target md mt caps q X s).
Proof.
  rewrite /mvp_beta_alt_mt.
  by case: (mvp_beta_alt_r26_mt _ _ _ _ _ _ _ _ _ _ _); case: (mvp_beta_lccopyb_mt _ _ _ _ _ _ _ _ _); case: mvp_gx.
Qed.

(** The lifts of a lifted β-field accepted by an alternative read at [mt]
    form a chain of accepted lifts ([mvp_beta_alt_up]): the alternative of
    run 9 does not read the block, the others either refuse a lifted field
    or carry the chain. *)
Lemma mvp_beta_alt_mt_up caps k cmd q X s b :
  mvp_beta_alt_mt ue Σ target md mt caps k cmd q X s = true -> mvp_beta_src target X = Some b -> mvp_up_chain b s.
Proof.
  rewrite mvp_beta_alt_mt_orb. move=> /orP [/orP [h|h]|/andP [_ h]];
    [|intros hs; move: h; rewrite /mvp_beta_lccopyb_mt hs andb_false_r; discriminate
     |intros hs; destruct (mvp_beta_lcupb_mt_inv _ _ _ _ h) as (b' & hb & hc & _); rewrite hb in hs; injection hs as <-; exact hc].
  move: h. rewrite /mvp_beta_alt_r26_mt. move=> /orP [h|h]; [|intros hs; move: h; rewrite /mvp_beta_ccopyb_mt hs; discriminate].
  move: h. rewrite /mvp_beta_alt_r10_mt. move=> /orP [h|h]; [|intros hs; move: h; rewrite /mvp_beta_copyb_mt hs; discriminate].
  intros hs. exact (mvp_beta_alt_up ue Σ target md target caps k cmd q X s b (mvp_beta_alt_of_r9 ue Σ target md target caps k cmd q X s h) hs).
Qed.

End BetaMt.
