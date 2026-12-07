(* Distributed under the terms of the MIT license. *)
(** * Run 140: the field check [mvp_fields_okb] generic in the occurrence recogniser

    [mvp_fields_okb] (NestedMvpTarget.v) accepts a field when it has no
    target occurrence and is a container occurrence ([mvp_iocc]), free of
    [kn], or a recursive argument.  The generic [TauNewIndG] only uses the
    recursive-argument consequences, and of the recogniser only that it
    never accepts a head in [kn] ([mvp_ihead_notkn]).  [mvp_fields_okb_g io]
    abstracts the recogniser: the compile route is [io := mvp_iocc Σ kn]
    (definitionally), the born route is [io := mvp_iocc_ix Σ kn]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMvpCompile NestedMvpTarget.
From MetaRocq.SetModel Require Import NestedMvpIContainerIx ModelNestedNewInd.

Definition mvp_ihead_notkn (kn : kername) (t : term) : bool :=
  match t with tInd ind _ _ => negb (ind.(inductive_mind) == kn) | _ => false end.

Definition mvp_field_okb_g (io : term -> bool) kn target md (t : term) : bool :=
  no_ind_occ target t &&
  (io t || no_ind_occ kn t || mvp_rec_shapeb kn (mvp_instance md) (mvp_arities (mvp_npars md) md.(ind_bodies)) t).

Definition mvp_fields_okb_g (io : term -> bool) kn target md : bool :=
  forallb (fun b => forallb (fun c => forallb (fun d => mvp_field_okb_g io kn target md d.(decl_type)) c.(cstr_args))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_okb_flat {hxf : mvp_hxf} Σ kn target md :
  mvp_fields_okb Σ kn target md = mvp_fields_okb_g (mvp_iocc Σ kn) kn target md.
Proof. reflexivity. Qed.

Lemma mvp_iocc_ihead {hxf : mvp_hxf} Σ kn t : mvp_iocc Σ kn t -> mvp_ihead_notkn kn t.
Proof. destruct t; cbn; try discriminate. by move/andP => []. Qed.

Lemma mvp_iocc_ix_ihead {hxf : mvp_hxf} Σ kn t : mvp_iocc_ix Σ kn t -> mvp_ihead_notkn kn t.
Proof.
  destruct t; try (rw /mvp_iocc_ix /mvp_iocc_ix_r191 /mvp_iocc_ix_zz; by destruct mvp_gsw).
  move=> h. destruct (mvp_iocc_ix_inv _ _ _ _ _ h) as (? & ? & ? & _ & _ & _ & hne & _). by rw /= hne.
Qed.

(** The recursive-argument consequences of the check. *)
Lemma mvp_field_okb_g_rec (io : term -> bool) kn target (md : mutual_inductive_body) (t : term) Δ ind' u' args' s s' :
  (forall t, io t -> mvp_ihead_notkn kn t) ->
  mvp_field_okb_g io kn target md t ->
  FixShape.decompose_prods t s = (Δ, tInd ind' u' args', s') -> ind'.(inductive_mind) = kn ->
  ind'.(inductive_ind) < #|md.(ind_bodies)| /\ forallb (no_ind_occ kn) args' /\ u' = mvp_instance md.
Proof.
  intros hio h hdec hm. move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
  - exfalso. have h := hio _ hn. destruct t; cbn in h; try discriminate.
    cbn in hdec. injection hdec as _ e1 _ _ _. subst ind'. by rw hm eqb_refl in h.
  - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
    move: h => /andP [h _]. by rw hm eqb_refl in h.
  - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt hargs]]]]].
    injection e as e1 e2 e3. subst ind0 args0.
    split; [|split; [exact hargs|exact e2]].
    have hs : nth_error (mvp_arities (mvp_npars md) md.(ind_bodies)) (inductive_ind ind') <> None by rw hlt.
    apply nth_error_Some in hs. by rw /mvp_arities length_map in hs.
Qed.

Lemma mvp_fields_okb_g_at (io : term -> bool) kn target (md : mutual_inductive_body) b c d :
  mvp_fields_okb_g io kn target md -> In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
  mvp_field_okb_g io kn target md d.(decl_type).
Proof.
  move=> /forallb_forall h hb hc hd. move: (h b hb) => /forallb_forall /(_ c hc) /forallb_forall /(_ d hd). exact.
Qed.
