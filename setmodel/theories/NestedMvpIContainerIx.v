(** * Run 133 (G2a): indexed inner containers, recogniser layer

    An inner occurrence (an occurrence of a container inside a key argument
    of another occurrence) was so far required to be index-free
    ([is_nil ind_indices] in [mvp_inner_occ_u], [mvp_inner_occ_g], ...).
    The first key argument of the top [prod] of field 24 of [conv_Case]
    (convSpec0, design/R132-G2.md) is the indexed container [conv_ctx_inst]
    (2 parameters, 3 target-free indices).

    This file adds, additively and flag-free, the twin [mvp_inner_occ_ix]
    (key test on the [ind_npars] first arguments, the indices free of the
    block), its lifted form, the key list [mvp_keys_ix] and, under the
    switches, the twin [mvp_key_args_ok_ix] of [mvp_key_args_ok] in the form
    [if old then true else if mvp_gsw then new else false].  The
    gate-evaluated [mvp_key_args_ok] and [mvp_iocc] are untouched; the twins
    are read by nothing in the live gate.

    The old recognisers are special cases: [mvp_inner_occ_ix_of_g],
    [mvp_keys_ix_of_ug], [mvp_key_args_ok_ix_of], [mvp_iocc_ix_of].  An
    indexed inner occurrence is an ordinary (top-level, indexed) occurrence:
    [mvp_inner_occ_ix_iocc]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpIContainerNpr NestedMvpNorm NestedMvpCompile.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** The key test of an argument of an indexed inner occurrence: the test of
    [mvp_keys_up]. *)
Definition mvp_ix_argt (Σ : global_declarations) (kn : kername) (x : term) : bool :=
  mvp_key_arg_x Σ kn x || mvp_inner_x_u Σ kn x || mvp_ux_arg kn x.

Definition mvp_inner_occ_ix (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  match a with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl && (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        forallb (mvp_ix_argt Σ kn) (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) &&
        negb (forallb (no_ind_occ kn) (firstn cdecl.(ind_npars) args))
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

(** The lifted form ([mvp_up_inner_g] for [mvp_inner_occ_ix]). *)
Definition mvp_up_inner_ix (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  if mvp_noup a then false else mvp_inner_occ_ix Σ kn (mvp_strip_up a).

(** The key list of [mvp_keys_ug] in which an argument may also be an
    indexed inner occurrence, possibly lifted (tested last, [if]). *)
Definition mvp_keys_ix (Σ : global_declarations) (kn : kername) (l : list term) : bool :=
  negb (forallb (no_ind_occ kn) l) &&
  forallb (fun a => if mvp_key_arg_x Σ kn a || mvp_inner_x_u Σ kn a || mvp_ux_arg kn a then true
                    else if mvp_up_inner_u Σ kn a then true
                    else if mvp_inner_occ_g Σ kn a then true
                    else if mvp_up_inner_g Σ kn a then true
                    else if mvp_inner_occ_ix Σ kn a then true else mvp_up_inner_ix Σ kn a) l.

(** ** The old recognisers are special cases *)

Lemma mvp_inner_occ_ix_of_g Σ kn a : mvp_inner_occ_g Σ kn a = true -> mvp_inner_occ_ix Σ kn a = true.
Proof.
  destruct a; try discriminate. intros h.
  destruct (mvp_inner_occ_g_inv _ _ _ _ _ h) as (cdecl & idecl & hl & hb & hi & hn & ha & hno).
  move: h. rw /mvp_inner_occ_g /mvp_inner_occ_ix hl hb.
  move=> /andP [-> /andP [/andP [/andP [/andP [hc _] _] _] _]].
  rw hc hi /= -hn Nat.add_0_r Nat.eqb_refl firstn_all skipn_all /= andb_true_r hno andb_true_r.
  apply forallb_forall => x hx. move: (proj1 (forallb_forall _ _) ha x hx). rw /mvp_ix_argt.
  destruct (mvp_ux_arg kn x || mvp_key_arg kn x || mvp_inner_x_u Σ kn x) eqn:e3.
  - intros _. move: e3 => /orP [/orP [h1|h1]|h1].
    + by rw h1 !orb_true_r.
    + by rw (mvp_key_arg_x_of _ _ _ h1).
    + by rw h1 orb_true_r.
  - intros h1. rw /mvp_key_arg_x (mvp_lam_up_inner_u_opq _ _ _ h1). by rw !orb_true_r.
Qed.

Lemma mvp_up_inner_ix_of_g Σ kn a : mvp_up_inner_g Σ kn a = true -> mvp_up_inner_ix Σ kn a = true.
Proof.
  rw /mvp_up_inner_g /mvp_up_inner_ix. destruct (mvp_noup a); [discriminate|]. apply mvp_inner_occ_ix_of_g.
Qed.

Lemma mvp_keys_ix_of_ug Σ kn l : mvp_keys_ug Σ kn l = true -> mvp_keys_ix Σ kn l = true.
Proof.
  rw /mvp_keys_ug /mvp_keys_ix. move=> /andP [-> h]. cbn [andb].
  apply forallb_forall => x hx. move: (proj1 (forallb_forall _ _) h x hx).
  destruct (_ || _); [done|]. destruct (mvp_up_inner_u _ _ _); [done|].
  destruct (mvp_inner_occ_g _ _ _); [done|]. by move=> ->.
Qed.

(** ** Properties of the indexed inner occurrence *)

Lemma mvp_inner_occ_ix_inv Σ kn ind u args : mvp_inner_occ_ix Σ kn (tInd ind u args) = true ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    (ind.(inductive_mind) == kn) = false /\ mvp_icontainer cdecl = true /\
    #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    forallb (mvp_ix_argt Σ kn) (firstn cdecl.(ind_npars) args) = true /\
    forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) = true /\
    negb (forallb (no_ind_occ kn) (firstn cdecl.(ind_npars) args)) = true.
Proof.
  rw /mvp_inner_occ_ix. move=> /andP [/negbTE hne h]. revert h.
  destruct (lookup_global Σ (inductive_mind ind)) as [[|cdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies cdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
  move=> /andP [/andP [/andP [/andP [hc /Nat.eqb_spec hn] ha] hs] hno].
  by exists cdecl, idecl.
Qed.

Lemma mvp_inner_occ_ix_occ Σ kn a : mvp_inner_occ_ix Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  destruct a; try discriminate. move=> /mvp_inner_occ_ix_inv [cdecl [idecl [_ [_ [_ [_ [_ [_ [_ h]]]]]]]]].
  cbn. apply/negbTE. rw negb_andb. apply/orP; right.
  move: h. rw -{2}(firstn_skipn (ind_npars cdecl) args) forallb_app. by move=> /negP h; apply/negP => /andP [h1 _]; apply h.
Qed.

Lemma mvp_inner_occ_ix_not_key Σ kn a : mvp_inner_occ_ix Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  intros h. have ho := mvp_inner_occ_ix_occ _ _ _ h. move: h ho.
  rw /mvp_key_arg /nested_arg. destruct a; try discriminate.
  move=> /mvp_inner_occ_ix_inv [cdecl [idecl [_ [_ [ek _]]]]] ho.
  rw ho /= ek /=. reflexivity.
Qed.

Section KXIx.
Context {hxf : mvp_hxf}.

(** The twin of [mvp_key_args_ok]: the old value, else (at [mvp_gsw]) an
    [mvp_keys_ix] list. *)
Definition mvp_key_args_ok_ix (Σ : global_declarations) (kn : kername) (l : list term) : bool :=
  if mvp_key_args_ok Σ kn l then true else if mvp_gsw then mvp_keys_ix Σ kn l else false.

Lemma mvp_key_args_ok_ix_of Σ kn l : mvp_key_args_ok Σ kn l = true -> mvp_key_args_ok_ix Σ kn l = true.
Proof. rw /mvp_key_args_ok_ix. by move=> ->. Qed.

Lemma mvp_key_args_ok_ix_ix Σ kn l : mvp_gsw = true -> mvp_keys_ix Σ kn l = true -> mvp_key_args_ok_ix Σ kn l = true.
Proof. rw /mvp_key_args_ok_ix. move=> -> ->. by case: (mvp_key_args_ok _ _ _). Qed.

Lemma mvp_key_args_ok_ix_cases Σ kn l : mvp_key_args_ok_ix Σ kn l = true ->
  mvp_key_args_ok Σ kn l = true \/ (mvp_gsw = true /\ mvp_keys_ix Σ kn l = true).
Proof.
  rw /mvp_key_args_ok_ix. destruct (mvp_key_args_ok _ _ _); [by left|].
  destruct mvp_gsw; [by right|discriminate].
Qed.

(** With [mvp_gsw] off the twin is the old test. *)
Lemma mvp_key_args_ok_ix_off Σ kn l : mvp_gsw = false -> mvp_key_args_ok_ix Σ kn l = mvp_key_args_ok Σ kn l.
Proof. rw /mvp_key_args_ok_ix. move=> ->. by case: (mvp_key_args_ok _ _ _). Qed.

(** The twin of the occurrence recogniser [mvp_iocc]. *)
Definition mvp_iocc_ix (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        (if mvp_gsw then mvp_icontainer (mvp_npr_full cdecl) else mvp_icontainer cdecl) &&
        (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        mvp_key_args_ok_ix Σ kn (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Lemma mvp_iocc_ix_of Σ kn t : mvp_iocc Σ kn t = true -> mvp_iocc_ix Σ kn t = true.
Proof.
  rw /mvp_iocc /mvp_iocc_ix. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [/andP [hic ->] /mvp_key_args_ok_ix_of ->] ->].
  by case: mvp_gsw; rw ?(mvp_icontainer_npr_full _ hic) ?hic.
Qed.

Lemma mvp_iocc_ix_off Σ kn t : mvp_gsw = false -> mvp_iocc_ix Σ kn t = mvp_iocc Σ kn t.
Proof.
  intros hg. rw /mvp_iocc /mvp_iocc_ix. destruct t; try reflexivity.
  destruct (negb _); [|reflexivity]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try reflexivity.
  destruct (nth_error _ _) as [idecl|]; try reflexivity.
  by rw mvp_key_args_ok_ix_off hg.
Qed.

(** An indexed inner occurrence is an ordinary indexed occurrence (at
    [mvp_kx && mvp_ux], through [mvp_keys_up]); it is read by the old
    occurrence recogniser [mvp_iocc] itself. *)
Lemma mvp_inner_occ_ix_iocc Σ kn a : mvp_sw = true -> mvp_inner_occ_ix Σ kn a = true -> mvp_iocc Σ kn a = true.
Proof.
  intros eu. rw /mvp_sw in eu. move/andP: eu => [ek eu].
  destruct a; try discriminate. intros h.
  destruct (mvp_inner_occ_ix_inv _ _ _ _ _ h) as (cdecl & idecl & hl & hb & hne & hc & hn & ha & hs & hno).
  rw /mvp_iocc hne hl hb hc hn Nat.eqb_refl hs /= andb_true_r.
  apply (mvp_key_args_ok_up _ _ _ ek eu). by rw /mvp_keys_up hno ha.
Qed.

Lemma mvp_inner_occ_ix_iocc_ix Σ kn a : mvp_sw = true -> mvp_inner_occ_ix Σ kn a = true -> mvp_iocc_ix Σ kn a = true.
Proof. move=> hs h. exact (mvp_iocc_ix_of _ _ _ (mvp_inner_occ_ix_iocc _ _ _ hs h)). Qed.

End KXIx.
