(** * Run 136: further specs of the G2 (ix) original checks

    Key completeness over [mvp_keys_k_ix], the capture lemma of
    [mvp_depsgb_ix], the result-instance spec of [mvp_indexed_cvb_ix] and the
    caps table of the ix share.  Additive; nothing wired into the gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenamingFacts PCUICInductiveRenaming.
From Stdlib Require Import Lia.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainerIx NestedMvpCompileIx NestedMvpShareIx NestedMvpILead NestedMvpConv NestedMvpShare NestedMvpOrigIxChecks.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section OrigIxChecks2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ik : list mvp_key).

Local Notation OCC := (mvp_occurrence_k_ix Σ kn target md ik).
Local Notation FO := (mvp_first_occ_ix Σ kn).

Lemma mvp_field_keys_k_ix_complete g q T i d ind k :
  nth_error T i = Some d -> OCC g (q + i) d.(decl_type) = Some (ind, k) ->
  In k (mvp_field_keys_k_ix Σ kn target md ik g q T).
Proof.
  induction T as [|d' T IH] in q, i |- *; [destruct i; discriminate|].
  destruct i as [|i]; cbn [nth_error mvp_field_keys_k_ix].
  - intros [= ->]. rewrite Nat.add_0_r => ->. now left.
  - intros hi ho. have hin := IH (S q) i hi ltac:(now rewrite -plus_n_Sm in ho).
    destruct (OCC g q (decl_type d')) as [[]|]; [now right|exact hin].
Qed.

Lemma mvp_keys_k_ix_complete b c i d ind k :
  In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  In k (mvp_keys_k_ix Σ kn target md ik).
Proof.
  intros hb hc hi ho. apply mvp_dedup_complete, in_or_app; right. apply in_concat.
  eexists; split; [apply in_map_iff; exists b; split; [reflexivity|exact hb]|].
  apply in_concat. eexists; split; [apply in_map_iff; exists c; split; [reflexivity|exact hc]|].
  exact (mvp_field_keys_k_ix_complete _ 0 _ i d ind k hi ho).
Qed.

Lemma mvp_depsb_capture_ix {w} g nf q T : mvp_depsgb_ix Σ kn target md ik w g nf q T ->
  forall i d p, nth_error T i = Some d -> OCC g (q + i) d.(decl_type) = Some p ->
  forall j, In j (mvp_occ_captures Σ (q + i) d.(decl_type)) ->
  j < q + i /\
  (j < i -> exists d', nth_error T (i - S j) = Some d' /\ mvp_fixedb_ix Σ kn target md ik g (q + i - S j) d'.(decl_type)) /\
  (i <= j -> ~ In (j - i) nf).
Proof.
  induction T as [|d T IH] in nf, q |- *; intros h [|i] d' ik' hi; cbn in hi; try discriminate; cbn in h;
    move/andP: h => [/andP [_ h1] h2].
  - injection hi as <-. rewrite Nat.add_0_r => ho j hj.
    have hf : mvp_fixedb_ix Σ kn target md ik g q d.(decl_type) = false by rewrite /mvp_fixedb_ix ho andb_false_r.
    have hg := proj2 (mvp_occurrence_k_ix_some _ _ _ _ _ _ _ _ _ ho).
    have e : (q <? g) = false by apply Nat.ltb_ge.
    rewrite hf e ho /= in h1. destruct (decl_type d) as [| | | | | | | | | | ind u args| | | | | | | |]; cbn in h1; try discriminate.
    destruct (proj1 (mvp_occ_captures_spec _ _ _ _ _ _) hj) as [hlt (a & hin & hocc)].
    split; [exact hlt|split; [lia|]]. intros _. rewrite Nat.sub_0_r. intros hin'.
    move: (proj1 (forallb_forall _ _) (proj1 (andb_prop _ _ h1)) _ hin).
    move/orP => [/orP [hn|hc]|/andP [_ hn]].
    + have := mvp_noccur_between_sub _ 0 q j 1 hn ltac:(lia) ltac:(lia). by rewrite hocc.
    + destruct a; try discriminate. cbn [mvp_cap_depb] in hc. cbn [noccur_between] in hocc.
      move/andP: hc => [_ /negP hne]. apply hne.
      apply existsb_exists. exists j. split; [exact hin'|]. apply Nat.eqb_eq.
      apply orb_false_elim in hocc as [h1' h2']. apply Nat.ltb_ge in h1'. apply Nat.leb_gt in h2'. lia.
    + have := proj1 (forallb_forall _ _) hn j hin'. by rewrite hocc.
  - rewrite -plus_n_Sm => ho j hj.
    destruct (IH _ _ h2 i d' ik' hi ho j hj) as (hlt & hfx & hnf). split; [exact hlt|split].
    + intros hji. destruct (Nat.eq_dec j i) as [->|hne].
      * rewrite Nat.sub_diag. exists d. split; [reflexivity|].
        have -> : S (q + i) - S i = q by lia.
        destruct (mvp_fixedb_ix Σ kn target md ik g q d.(decl_type)) eqn:ef; [reflexivity|].
        exfalso. apply (hnf (Nat.le_refl _)). rewrite Nat.sub_diag. now left.
      * destruct (hfx ltac:(lia)) as (d'' & hd'' & hf''). exists d''.
        have -> : S i - S j = S (i - S j) by lia. split; [exact hd''|].
        exact hf''.
    + intros hij hin. apply (hnf ltac:(lia)).
      have -> : j - i = S (j - S i) by lia.
      destruct (mvp_fixedb_ix _ _ _ _ _ _ _ _); [|right]; apply in_map_iff; now exists (j - S i).
Qed.

Lemma mvp_indexed_cvb_ix_spec cv : mvp_indexed_cvb_ix Σ kn target md cv -> forall b, In b md.(ind_bodies) ->
  b.(ind_indices) = [] \/
  forall c, In c b.(ind_ctors) -> #|c.(cstr_args)| <= FO (List.rev c.(cstr_args)) \/ mvp_res_inst_cvib_ix Σ kn md cv b c.
Proof.
  rewrite /mvp_indexed_cvb_ix. move=> /forallb_forall h b hb. move: (h b hb) => /andP [_ h3].
  move/orP: h3 => [h3|h3]; [left; destruct (ind_indices b); [reflexivity|discriminate]|right].
  intros c hc. move: (proj1 (forallb_forall _ _) h3 c hc) => /orP [h4|h4]; [left; apply Nat.leb_le, h4|right; exact h4].
Qed.

Lemma mvp_caps_of_tbl_k_ix keys k cmd : In k keys -> mvp_container Σ k = Some cmd ->
  mvp_caps_of Σ kn target md (mvp_caps_tbl_k_ix Σ kn target md ik keys) k = mvp_key_caps_k_ix Σ kn target md ik k.
Proof.
  intros hk hcm. rewrite /mvp_caps_of.
  enough (e : mvp_caps_find (mvp_caps_tbl_k_ix Σ kn target md ik keys) k = Some (mvp_key_caps_k_ix Σ kn target md ik k))
    by rewrite e //.
  induction keys as [|k0 keys IH]; [destruct hk|]. cbn [mvp_caps_tbl_k_ix].
  destruct (k == k0) eqn:e.
  - apply eqb_eq in e. subst k0. rewrite hcm /= eqb_refl. reflexivity.
  - destruct hk as [->|hk]; [by rewrite eqb_refl in e|].
    destruct (mvp_container Σ k0); cbn; [rewrite e|]; exact (IH hk).
Qed.

End OrigIxChecks2.
