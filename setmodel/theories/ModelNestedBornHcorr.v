(* Distributed under the terms of the MIT license. *)
(** * Run 140 (L6, T1): the born [hcorr], container case
    The born original constructors ([mvp_original_constructor_sh_ix],
    [NestedMvpShareIx.v]) read a key occurrence of a field as a reference
    to the copy of its key at [mvp_base_in keys k].  The copy of the key
    sits in the emitted block at [mvp_base_in (mvp_bkeys Tf) k]; under the
    born realization of that copy ([hreal], the shape of
    [BornDen.born_fam_realization_kb]) the field denotes its target:
    - [born_container_field_transfer_core]: the analogue of the flat
      [TauSourceG.tau_container_field_transfer_core], through the shared
      reading [TauSourceG.tau_occ_read].
    Nothing here is used by a gate.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICClosed.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDen NestedMvpBornDenIn.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpShareIx NestedMvpOrigIxChecks NestedMvpOrigIxChecks2 NestedMvpBornTwinsIx ModelNestedBornDen.
From MetaRocq.SetModel Require Import NestedMvpBornNoInner ModelNestedFieldOkG.

Set Default Goal Selector "!".

Section IoccIx.
Context {hxf : mvp_hxf}.

Lemma mvp_iocc_ix_split Σ kn ind u args : mvp_iocc_ix Σ kn (tInd ind u args) ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ inductive_mind ind <> kn.
Proof.
  rw /mvp_iocc_ix /mvp_ind_npars. case: eqb_spec => //= hne.
  destruct (lookup_global _ _) as [[|cdecl]|] => //.
  destruct (nth_error _ _) as [idecl|] eqn:e => // _. by exists cdecl, idecl.
Qed.

(** Run 196 (A1r): an ix occurrence's raw declaration is let-free (so its
    guarded container is the raw declaration). *)
Lemma mvp_iocc_ix_noletb Σ kn ind u args cdecl : mvp_iocc_ix Σ kn (tInd ind u args) ->
  lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) -> NestedMvpZeta.mvp_has_letb cdecl = false.
Proof.
  rw /mvp_iocc_ix. move/andP=> [_]. intros h hl. move: h. rw hl.
  destruct (nth_error _ _); [|discriminate]. move/andP=> [/andP [/andP [hic _] _] _].
  move: hic. destruct mvp_gsw => hic; exact (mvp_icontainer_noletb _ hic).
Qed.

End IoccIx.

Module ModelNestedBornHcorr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.

Module BornHcorr.

Section BornCore.
Context {cf : checker_flags} {hxf : mvp_hxf}.
Context (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT) (v : valuation).
Context (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (ik keys : list mvp_key) (Tf : mvp_btab).
Context (mt_npars : mt.(ind_npars) = #|md.(ind_params)|) (eu : ind_universes mt = Monomorphic_ctx)
  (hinst : mvp_instance md = []) (ftg : lookup_global Σ tg = None).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.
Context (Bs : list ZFSet) (hl : #|Bs| = #|md.(ind_params)|).

(** The born realization of the copies of a key of the table. *)
Hypothesis hcu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd -> closedu_instance 0 k.1.2.
Hypothesis hkfree : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true.
Hypothesis hreal : forall k cmd b cs Is, In k (mvp_bkeys Tf) -> In k keys -> mvp_container Σ k = Some cmd ->
  b < #|cmd.(ind_bodies)| -> #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)) (cs ++ Is)
  ≡ iblock_original gt k.1.1 b k.1.2 v (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs)) k.2) Is.

Lemma born_container_field_transfer_core oo g q t ind k Es :
  oo = #|md.(ind_bodies)| ->
  mvp_occurrence_k_ix Σ kn tg md ik g q t = Some (ind, k) -> In k (mvp_bkeys Tf) -> In k keys ->
  mvp_base_in Σ keys k = mvp_base_in Σ (mvp_bkeys Tf) k ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures Σ q t| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures Σ q t))) ∅ ∈ interp gt w junk B) ->
  (forall ind0 u args a n t', t = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
     mvp_inner_view_ix Σ kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q t))))
          (mvp_abstract (mvp_occ_captures Σ q t) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q t))))
       (mvp_arg_k_ix Σ kn tg md ik g q (mvp_occ_captures Σ q t) a)) ->
  interp g' w Es (nested_map_names (mvp_rename kn tg) t) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) oo
    (mvp_original_field_sh_ix Σ kn tg md ik keys g q t)).
Proof.
  intros hoo hocc hin hkk hbase hγ caplen csfit hinner.
  rw /mvp_original_field_sh_ix hocc.
  move: hocc. rw /mvp_occurrence_k_ix. destruct (mvp_iocc_ix Σ kn t) eqn:hn; [|discriminate].
  destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  have hinner' := fun a n t' => hinner _ _ _ a n t' eq_refl. clear hinner. rename hinner' into hinner.
  destruct (mvp_iocc_ix_split _ _ _ _ _ hn) as (cdecl & body & hlk & hb & hnp' & hneq').
  have hnl := mvp_iocc_ix_noletb _ _ _ _ _ _ hn hlk.
  have hcomp := fun i => proj2 (mvp_occ_captures_spec Σ q ind0 ui args i).
  remember (mvp_occ_captures Σ q (tInd ind0 ui args)) as occ eqn:eocc. clear eocc.
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  rw /mvp_occ_indices.
  rw ?hnp' in hin hkk hbase caplen csfit hcomp hinner |- *.
  set (P := firstn (ind_npars cdecl) args) in *.
  set (I := skipn (ind_npars cdecl) args).
  clear hnp' hn.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  set (k2 := map (fun a => mvp_arg_k_ix Σ kn tg md ik g q occ a) P) in *.
  have hcmd : mvp_container Σ (C, ui, k2) = Some cdecl by apply mvp_container_lookup; [exact hlk|exact hnl].
  have cu := hcu _ _ hin hcmd. cbn [fst snd] in cu.
  set (m := #|mvp_bcaps Tf (C, ui, k2)|) in *.
  set (cs := map Es (List.rev occ)) in *.
  have csl : #|cs| = m by rw /cs length_map List.length_rev.
  have Bsl : #|Bs| = ind_npars mt by rw mt_npars.
  have hbl : b < #|ind_bodies cdecl| := nth_error_Some_length hb.
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
  pose (Is := map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) I)).
  pose proof (e4 := hreal _ _ b cs Is hin hkk hcmd hbl csl csfit).
  have hCt : (C == tg) = false.
  { destruct (eqb_spec C tg) as [e|]; [|reflexivity]. subst C. congruence. }
  have hrn : mvp_rename kn tg C = C.
  { rw /mvp_rename. move: hneq. by case: eqb_spec. }
  cbn [nested_field_target fst snd]. rw hinst hoo hbase.
  cbn [nested_map_names].
  change (GR.rename_to kn tg) with (mvp_rename kn tg).
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rw /nested_map_inductive /= hrn.
  rw hmi.
  assert (eS : interp g' w Es (tInd (mkInd C b) ui (map (nested_map_names (mvp_rename kn tg)) args))
    ≡ iblock_original gt C b ui v (map (interp g' w (tau_cap_env gt mt v [] m Bs cs)) k2) Is).
  { refine (TauSourceG.tau_occ_read [] kn tg md gt hgt caps mt mt_npars v C b ui args (ind_npars cdecl) q m occ
      (mvp_arg_k_ix Σ kn tg md ik g q occ) Bs Es cu hCt caplen hγ (fun i h => hcomp i h) _).
    intros a ha.
    destruct (mvp_inner_view_ix Σ kn q a) as [[n' t']|] eqn:einn; [right; constructor; exact (hinner a n' t' ha einn)|].
    left. by rw /mvp_arg_k_ix einn. }
  refine (trans eS _). refine (trans (sym e4) _).
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  pose proof (h := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q Es
    (#|ind_bodies md| + (mvp_base_in Σ (mvp_bkeys Tf) (C, ui, k2) + b))
    (map tRel (List.rev occ) ++ map (nested_map_names (mvp_rename kn tg)) I) hγ).
  rw map_app map_map in h. apply sym.
  rw eu mt_npars in h. exact h.
Qed.

(** ** The born field correspondence
    On the ix share ([ik := mvp_inner_keys_ix], [keys := mvp_keys_k_ix ik]),
    the table coherence of a key comes from the gate's
    [mvp_born_oldkeyb_ix] check, the capture length and fit from
    [mvp_caps_ok_ix]/[mvp_caps_closed_ix]/[mvp_deps_gokb_ix]. *)
Section BornCtor.
Context {orc : mvp_orc} {ft : mvp_ftab}.
Context (g0 : genv) (tgof : genv_target_of tg g0 gt).
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (eik : ik = mvp_inner_keys_ix Σ kn tg md) (ekeys : keys = mvp_keys_k_ix Σ kn tg md ik).
Context (wd : bool) (hold : mvp_born_oldkeyb_ix Σ kn tg md Tf) (hcok : mvp_caps_ok_ix Σ kn tg md ik)
  (hccl : mvp_caps_closed_ix Σ kn tg md ik) (hdeps : mvp_deps_gokb_ix Σ kn tg md ik wd).
(** ** Inner occurrences of the born block (run 140)
    A key argument with a direct inner view [(0, a)] reads as the
    reference to the copy of its own key [k'], by recursion through the
    inner occurrences ([mvp_occ_ind_u]); the side conditions are the
    decidable [mvp_d1r] check. *)
Lemma born_abs_read q occ m E X : #|occ| = m -> (forall i, E (q + i) ≡ penv gt w mt Bs i) ->
  (forall i, i < q -> noccur_between i 1 X = false -> In i occ) ->
  interp g' w E (nested_map_names (mvp_rename kn tg) X) ≡
  interp g' w (tau_cap_env gt mt v [] m Bs (map E (List.rev occ))) (mvp_arg_old kn tg occ q X).
Proof.
  intros caplen hγ hX. rw /mvp_arg_old TauSource.mvp_abstract_rename.
  apply TauSource.interp_abstract.
  - intros i hi hni. rw noccur_between_nested_map_names.
    destruct (noccur_between i 1 X) eqn:hna; [reflexivity|]. exfalso. exact (hni (hX i hi hna)).
  - intros i hin' hi. unfold tau_cap_env. have hlt := TauSource.mvp_cap_index_lt occ i hin'.
    destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
    rw -map_rev List.rev_involutive.
    rw (nth_indep _ ∅ (E 0)); [rw length_map; lia|].
    rw (map_nth E). rw TauSource.mvp_cap_index_nth; [exact hin'|]. reflexivity.
  - intros i. unfold tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [lia|].
    assert (e : #|occ| + i - m = i) by lia. rw e. exact (sym (hγ i)).
Qed.

Definition born_rd_stmt (t : term) : Prop :=
  forall g q E ind1 u1 args1 k, t = tInd ind1 u1 args1 -> mvp_iocc_ix Σ kn t ->
  k = (inductive_mind ind1, u1, map (mvp_arg_k_ix Σ kn tg md ik g q (mvp_occ_captures Σ q t))
         (firstn (mvp_ind_npars Σ ind1 args1) args1)) ->
  In k (mvp_bkeys Tf) ->
  (forall i, E (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures Σ q t| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
     nth p (map E (List.rev (mvp_occ_captures Σ q t))) ∅ ∈ interp gt w junk B) ->
  mvp_d1r Σ kn tg md ik keys g q (mvp_occ_captures Σ q t) (mvp_bcaps Tf k) t ->
  Box (interp g' w E (nested_map_names (mvp_rename kn tg) t) ≡
  iblock_original gt (inductive_mind ind1) (inductive_ind ind1) u1 v
    (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map E (List.rev (mvp_occ_captures Σ q t))))) k.2)
    (map (interp g' w E) (map (nested_map_names (mvp_rename kn tg)) (skipn (mvp_ind_npars Σ ind1 args1) args1)))).

Lemma born_cap_sub q ind0 u0 args0 a i : In a (firstn (mvp_ind_npars Σ ind0 args0) args0) ->
  i < q -> noccur_between i 1 a = false -> In i (mvp_occ_captures Σ q (tInd ind0 u0 args0)).
Proof.
  intros ha hi hn. apply (proj2 (mvp_occ_captures_spec Σ q ind0 u0 args0 i)). split; [exact hi|]. by exists a.
Qed.

Lemma born_noccur_arg i ind u args a : In a args -> noccur_between i 1 a = false ->
  noccur_between i 1 (tInd ind u args) = false.
Proof.
  intros ha hn. cbn. apply/negP => /forallb_forall /(_ a ha). by rw hn.
Qed.

Lemma born_inner_arg g q E ind0 u0 args0 k a n t' :
  (forall i, E (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures Σ q (tInd ind0 u0 args0)| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
     nth p (map E (List.rev (mvp_occ_captures Σ q (tInd ind0 u0 args0)))) ∅ ∈ interp gt w junk B) ->
  In a (firstn (mvp_ind_npars Σ ind0 args0) args0) ->
  mvp_inner_view_ix Σ kn q a = Some (n, t') ->
  mvp_arg_d1 Σ kn tg md ik keys g q (mvp_occ_captures Σ q (tInd ind0 u0 args0)) (mvp_bcaps Tf k) a ->
  born_rd_stmt (mvp_strip_up a) /\ (forall na sA sS A B b, a = tLambda na sA sS A B b -> born_rd_stmt b) ->
  interp g' w E (nested_map_names (mvp_rename kn tg) a) ≡
  interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map E (List.rev (mvp_occ_captures Σ q (tInd ind0 u0 args0)))))
    (mvp_arg_k_ix Σ kn tg md ik g q (mvp_occ_captures Σ q (tInd ind0 u0 args0)) a).
Proof.
  intros hγ caplen csfit ha einn hd IH.
  set (occ := mvp_occ_captures Σ q (tInd ind0 u0 args0)) in *.
  set (m := #|mvp_bcaps Tf k|) in *.
  set (CE := tau_cap_env gt mt v [] m Bs (map E (List.rev occ))).
  move: hd. rw /mvp_arg_d1 einn.
  destruct (Nat.eqb_spec n 0) as [->|hn0]; cycle 1.
  { (* Run 140: a lambda over an inner occurrence (view depth 1). *)
    destruct (Nat.eqb_spec n 1) as [->|]; [|discriminate].
    destruct a; try (intros hh; discriminate hh).
    match goal with |- context [tLambda ?na0 ?sA0 ?sS0 ?A0 ?B0 ?t00] =>
      rename na0 into na; rename sA0 into sA; rename sS0 into sS; rename A0 into A; rename B0 into B; rename t00 into t0 end.
    destruct (eqb_spec t' t0) as [->|]; [|discriminate].
    destruct (closedn 0 (nested_map_names (mvp_rename kn tg) A)) eqn:hcA; [|discriminate].
    destruct t0; try (intros hh; discriminate hh).
    match goal with |- context [tLambda _ _ _ _ _ (tInd ?i0 ?u0 ?l0)] => rename i0 into ind1; rename u0 into u1; rename l0 into args1 end.
    destruct (mvp_occ_k_ix Σ kn tg md ik g (S q) (tInd ind1 u1 args1)) as [[ind' k']|] eqn:hok; [|discriminate].
    destruct (eqb_spec ind' ind1) as [->|]; [|discriminate].
    destruct (eqb_spec k' (inductive_mind ind1, u1, map (mvp_arg_k_ix Σ kn tg md ik g (S q) (mvp_occ_captures Σ (S q) (tInd ind1 u1 args1)))
      (firstn (mvp_ind_npars Σ ind1 args1) args1))) as [ek'|]; [|discriminate].
    destruct (mvp_inner_occ_ixn Σ kn (tInd ind1 u1 args1)) eqn:hixn; [discriminate|].
    destruct (Nat.eqb_spec #|skipn (mvp_ind_npars Σ ind1 args1) args1| 0) as [hnil|]; [|discriminate].
    apply length_zero_iff_nil in hnil.
    match goal with |- context [ (?l1 == ?l2) ] => destruct (eqb_spec l1 l2) as [hty|]; [|discriminate] end.
    destruct (existsb (fun k0 => k0 == k') keys) eqn:hkin; [|discriminate].
    destruct (Nat.eqb_spec (mvp_base_in Σ ik k') (mvp_base_in Σ keys k')) as [hbs|]; [|discriminate].
    intros hd'.
    set (ica := mvp_occ_captures Σ (S q) (tInd ind1 u1 args1)) in *.
    have hioa : mvp_iocc_ix Σ kn (tInd ind1 u1 args1).
    { move: hok. cbn [mvp_occ_k_ix]. by destruct (mvp_iocc_ix Σ kn (tInd ind1 u1 args1)). }
    destruct (mvp_iocc_ix_split _ _ _ _ _ hioa) as (cdecl & body & hlk & hb1 & hnp1 & hneq1).
    have hk'k : In k' keys.
    { move: hkin => /existsb_exists [k0 [hk0 he]]. destruct (eqb_spec k0 k') as [<-|]; [exact hk0|discriminate]. }
    have hc' : mvp_container Σ k' = Some cdecl by rw ek'; apply mvp_container_lookup; [exact hlk|exact (mvp_iocc_ix_noletb _ _ _ _ _ _ hioa hlk)].
    have hk'k' := hk'k. rw ekeys eik in hk'k'.
    destruct (mvp_born_oldkeyb_ix_at _ _ _ _ _ _ _ hold hk'k' hc') as [hin' hbase' hcp' _ _].
    rw -eik -ekeys in hbase' hcp'.
    rw hcp' in hty hd'.
    have hfirst : forall (X : term) n0 (l : list term), In X (firstn n0 l) -> In X l.
    { intros X n0 l hX. rw -(firstn_skipn n0 l). apply in_or_app. by left. }
    have hsub : forall i, In (S i) ica -> In i occ.
    { intros i hi. destruct (proj1 (mvp_occ_captures_spec Σ (S q) ind1 u1 args1 (S i)) hi) as [hiq (a' & ha' & hn')].
      apply (born_cap_sub q ind0 u0 args0 _ i ha); [lia|].
      have hn2 := born_noccur_arg (S i) ind1 u1 args1 a' (hfirst _ _ _ ha') hn'.
      move: hn2. cbn. intros hn2. rw hn2. by rw !andb_false_r. }
    assert (hE : forall i, In i occ -> CE (mvp_cap_index occ i) ≡ E i).
    { intros i hi. have hlt := TauSource.mvp_cap_index_lt occ i hi. unfold CE, tau_cap_env.
      destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
      rw -map_rev List.rev_involutive (nth_indep _ ∅ (E 0)); [rw length_map; lia|].
      rw (map_nth E) TauSource.mvp_cap_index_nth; [exact hi|]. reflexivity. }
    have caplen' : #|ica| = #|mvp_bcaps Tf k'|.
    { apply (f_equal (@length _)) in hty. rw !length_map List.length_rev in hty. exact hty. }
    (* the domain *)
    assert (hdom : interp g' w E (nested_map_names (mvp_rename kn tg) A) ≡ interp g' w CE (mvp_arg_old kn tg occ q A)).
    { apply (born_abs_read q occ m E A caplen hγ). intros i hi hn. exfalso.
      have h0 : noccur_between i 1 (nested_map_names (mvp_rename kn tg) A).
      { apply closedn_noccur_between. eapply closed_upwards; [exact hcA|lia]. }
      rw noccur_between_nested_map_names in h0. by rw hn in h0. }
    have hBs : #|Bs| = ind_npars mt by rw mt_npars.
    have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
    have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
    assert (hγc : forall i, CE (#|occ| + i) ≡ penv gt w mt Bs i).
    { intros i. unfold CE, tau_cap_env. rw caplen. destruct (Nat.ltb_spec (m + i) m); [lia|].
      replace (m + i - m) with i by lia. reflexivity. }
    destruct (TauSourceG.tau_abstract_lam_ind occ q na sA sS A B ind1 u1 args1) as (B' & args'' & eab).
    rw /mvp_arg_k_ix einn. change (1 + q) with (S q). rw hok.
    refine (trans _ (sym (TauSourceG.tau_interp_lcs _ _ _ _ _ _ _ _ _ _ _ _))).
    rw {1}/mvp_arg_old eab. cbn [nested_map_names mvp_rewrap].
    apply TauSourceG.tau_interp_lam_ext_mem; [exact hdom|].
    intros x hxA.
    have hxE : x ∈ interp g' w E (nested_map_names (mvp_rename kn tg) A) := transpS (fun X => x ∈ X) (sym hdom) hxA.
    assert (hγx : forall i, scons x E (S q + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγ i)).
    assert (hγcx : forall i, scons x CE (S #|occ| + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγc i)).
    assert (csfit' : forall p B0, nth_error (map nb_type (mvp_bcaps Tf k')) p = Some B0 ->
       nth p (map (scons x E) (List.rev ica)) ∅ ∈ interp gt w junk B0).
    { intros p B0 hB.
      have hp : nth_error (map (fun i => if i =? 0 then Some (nested_map_names (mvp_rename kn tg) A)
           else nth_error (map nb_type (mvp_bcaps Tf k)) (#|occ| - 1 - mvp_cap_index occ (i - 1))) (List.rev ica)) p = Some (Some B0)
        by rw hty nth_error_map hB.
      rw nth_error_map in hp.
      destruct (nth_error (List.rev ica) p) as [i|] eqn:hi; [|discriminate]. cbn in hp. injection hp as hp.
      have -> : nth p (map (scons x E) (List.rev ica)) ∅ = scons x E i.
      { rw (nth_indep _ _ (scons x E 0)); [rw length_map; exact (nth_error_Some_length hi)|].
        rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
      destruct i as [|i'].
      - cbn in hp. injection hp as <-. cbn.
        have hw : tau_free tg 0 (nested_map_names (mvp_rename kn tg) A).
        { have hf := hkfree _ _ hin' hc'. move: hf => /forallb_forall; apply.
          apply nth_error_In with p. exact hB. }
        refine (transpS (fun X => x ∈ X) _ hxE).
        refine (trans (interp_genv g' gt w 0 _ E _ hw (tau_target_genv_at_agree gt tg mt caps)) _).
        exact (interp_closed gt w 0 _ E junk _ hw (fun n hn => match Nat.nlt_0_r n hn with end)).
      - cbn [Nat.eqb] in hp. replace (S i' - 1) with i' in hp by lia. cbn [scons].
        have hii : In i' occ by apply hsub, (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
        have hlt := TauSource.mvp_cap_index_lt occ i' hii.
        have e : nth (#|occ| - 1 - mvp_cap_index occ i') (map E (List.rev occ)) ∅ = E i'.
        { rw (nth_indep _ _ (E 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
          replace (#|occ| - S (#|occ| - 1 - mvp_cap_index occ i')) with (mvp_cap_index occ i') by lia.
          rw TauSource.mvp_cap_index_nth; [exact hii|]. reflexivity. }
        rw -e. apply csfit. exact hp. }
    destruct (proj2 IH na sA sS A B (tInd ind1 u1 args1) eq_refl g (S q) (scons x E) ind1 u1 args1 k' eq_refl hioa ek' hin'
      hγx caplen' csfit' hd') as [hIH].
    rw hnil in hIH.
    destruct ind1 as [C b1]. cbn [inductive_mind inductive_ind] in *.
    have hbl : b1 < #|ind_bodies cdecl| := nth_error_Some_length hb1.
    pose proof (hr := hreal k' cdecl b1 (map (scons x E) (List.rev ica)) [] hin' hk'k hc' hbl
      (eq_trans (eq_trans (length_map _ _) (List.length_rev _)) caplen') csfit').
    have e1 : k'.1.1 = C by rw ek'. have e2 : k'.1.2 = u1 by rw ek'. rw e1 e2 in hr.
    rw hinst hbs hbase' hixn app_nil_r.
    pose proof (h := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs hBs (S #|occ|) (scons x CE)
      (#|ind_bodies md| + (mvp_base_in Σ (mvp_bkeys Tf) k' + b1))
      (mvp_ref_idx 1 occ ica) hγcx).
    rw eu mt_npars in h.
    refine (trans hIH _). refine (trans (sym hr) _). refine (sym (trans h _)).
    rw app_nil_r.
    apply (fequal (fun l => tau_img gt tg mt xpredT caps [] v Bs _ l)).
    rw /mvp_ref_idx !map_map. apply ST.map_eqS. intros i hi. apply in_rev in hi.
    destruct i as [|i']; [reflexivity|].
    cbn [Nat.ltb Nat.leb interp]. replace (S i' - 1) with i' by lia.
    exact (hE i' (hsub i' hi)). }
  destruct ((t' == a) || (t' == mvp_strip_up a)) eqn:hta; [|discriminate].
  destruct t'; try (intros hh; discriminate hh).
  match type of hta with context [tInd ?i0 ?u0 ?l0] => rename i0 into ind1; rename u0 into u1; rename l0 into args1 end.
  have hst : mvp_strip_up a = tInd ind1 u1 args1.
  { move/orP: hta => [he|he]; destruct (eqb_spec (tInd ind1 u1 args1) a) as [e|]; try discriminate; try (by rw -e).
    all: destruct (eqb_spec (tInd ind1 u1 args1) (mvp_strip_up a)) as [e'|]; [by rw -e'|discriminate]. }
  have hnst : forall i, noccur_between i 1 (mvp_strip_up a) = false -> noccur_between i 1 a = false.
  { intros i. clear -i. induction a; cbn [mvp_strip_up]; try (intros h; exact h). cbn. assumption. }
  destruct (mvp_occ_k_ix Σ kn tg md ik g q (tInd ind1 u1 args1)) as [[ind' k']|] eqn:hok; [|discriminate].
  destruct (eqb_spec ind' ind1) as [->|]; [|discriminate].
  destruct (eqb_spec k' (inductive_mind ind1, u1, map (mvp_arg_k_ix Σ kn tg md ik g q (mvp_occ_captures Σ q (tInd ind1 u1 args1)))
    (firstn (mvp_ind_npars Σ ind1 args1) args1))) as [ek'|]; [|discriminate].
  destruct (mvp_inner_occ_ixn Σ kn (tInd ind1 u1 args1) || (#|skipn (mvp_ind_npars Σ ind1 args1) args1| =? 0)) eqn:hix; [|discriminate].
  match goal with |- context [ (?l1 == ?l2) ] => destruct (eqb_spec l1 l2) as [hty|]; [|discriminate] end.
  destruct (existsb (fun k0 => k0 == k') keys) eqn:hkin; [|discriminate].
  destruct (Nat.eqb_spec (mvp_base_in Σ ik k') (mvp_base_in Σ keys k')) as [hbs|]; [|discriminate].
  intros hd'.
  set (ica := mvp_occ_captures Σ q (tInd ind1 u1 args1)) in *.
  have hioa : mvp_iocc_ix Σ kn (tInd ind1 u1 args1).
  { move: hok. cbn [mvp_occ_k_ix]. by destruct (mvp_iocc_ix Σ kn (tInd ind1 u1 args1)). }
  destruct (mvp_iocc_ix_split _ _ _ _ _ hioa) as (cdecl & body & hlk & hb1 & hnp1 & hneq1).
  have hk'k : In k' keys.
  { move: hkin => /existsb_exists [k0 [hk0 he]]. destruct (eqb_spec k0 k') as [<-|]; [exact hk0|discriminate]. }
  have hc' : mvp_container Σ k' = Some cdecl by rw ek'; apply mvp_container_lookup; [exact hlk|exact (mvp_iocc_ix_noletb _ _ _ _ _ _ hioa hlk)].
  have hk'k' := hk'k. rw ekeys eik in hk'k'.
  destruct (mvp_born_oldkeyb_ix_at _ _ _ _ _ _ _ hold hk'k' hc') as [hin' hbase' hcp' _ _].
  rw -eik -ekeys in hbase' hcp'.
  rw hcp' in hty hd'.
  have hsub : forall i, In i ica -> In i occ.
  { intros i hi. destruct (proj1 (mvp_occ_captures_spec Σ q ind1 u1 args1 i) hi) as [hiq (a' & ha' & hn')].
    apply (born_cap_sub q ind0 u0 args0 a i ha hiq). apply hnst. rw hst.
    apply (born_noccur_arg i ind1 u1 args1 a'); [|exact hn'].
    rw -(firstn_skipn (mvp_ind_npars Σ ind1 args1) args1). apply in_or_app. by left. }
  assert (hE : forall i, In i occ -> CE (mvp_cap_index occ i) ≡ E i).
  { intros i hi. have hlt := TauSource.mvp_cap_index_lt occ i hi. unfold CE, tau_cap_env.
    destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
    rw -map_rev List.rev_involutive (nth_indep _ ∅ (E 0)); [rw length_map; lia|].
    rw (map_nth E) TauSource.mvp_cap_index_nth; [exact hi|]. reflexivity. }
  have caplen' : #|ica| = #|mvp_bcaps Tf k'|.
  { apply (f_equal (@length _)) in hty. rw !length_map List.length_rev in hty. exact hty. }
  assert (csfit' : forall p B, nth_error (map nb_type (mvp_bcaps Tf k')) p = Some B ->
     nth p (map E (List.rev ica)) ∅ ∈ interp gt w junk B).
  { intros p B hB.
    have hp : nth_error (map (fun i => nth_error (map nb_type (mvp_bcaps Tf k)) (#|occ| - 1 - mvp_cap_index occ i)) (List.rev ica)) p = Some (Some B)
      by rw hty nth_error_map hB.
    rw nth_error_map in hp.
    destruct (nth_error (List.rev ica) p) as [i|] eqn:hi; [|discriminate]. cbn in hp. injection hp as hp.
    have hii : In i occ by apply hsub, (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
    have hlt := TauSource.mvp_cap_index_lt occ i hii.
    have -> : nth p (map E (List.rev ica)) ∅ = E i.
    { rw (nth_indep _ _ (E 0)); [rw length_map; exact (nth_error_Some_length hi)|].
      rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
    have e : nth (#|occ| - 1 - mvp_cap_index occ i) (map E (List.rev occ)) ∅ = E i.
    { rw (nth_indep _ _ (E 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
      replace (#|occ| - S (#|occ| - 1 - mvp_cap_index occ i)) with (mvp_cap_index occ i) by lia.
      rw TauSource.mvp_cap_index_nth; [exact hii|]. reflexivity. }
    rw -e. apply csfit. exact hp. }
  set (Ia := skipn (mvp_ind_npars Σ ind1 args1) args1) in *.
  set (Isa := map (interp g' w E) (map (nested_map_names (mvp_rename kn tg)) Ia)).
  rw mvp_d1r_strip hst in hd'.
  pose proof (proj1 IH) as IH1. rw hst in IH1.
  destruct (IH1 g q E ind1 u1 args1 k' eq_refl hioa ek' hin' hγ caplen' csfit' hd') as [hIH].
  refine (trans (TauSourceG.tau_interp_strip_names _ _ _ _ _) _). rw hst.
  destruct ind1 as [C b1]. cbn [inductive_mind inductive_ind] in *.
  have hbl : b1 < #|ind_bodies cdecl| := nth_error_Some_length hb1.
  pose proof (hr := hreal k' cdecl b1 (map E (List.rev ica)) Isa hin' hk'k hc' hbl
    (eq_trans (eq_trans (length_map _ _) (List.length_rev _)) caplen') csfit').
  have e1 : k'.1.1 = C by rw ek'. have e2 : k'.1.2 = u1 by rw ek'. rw e1 e2 in hr.
  (* the reference read in the capture environment *)
  rw /mvp_arg_k_ix einn. change (0 + q) with q. rw hok.
  refine (trans _ (sym (TauSourceG.tau_interp_lcs _ _ _ _ _ _ _ _ _ _ _ _))).
  refine (trans _ (sym (TauSourceG.tau_interp_rewrap0 _ _ _ _ _))).
  rw hinst hbs hbase'. change (0 + #|occ|) with #|occ|.
  have eu' := eu. have Bsl : #|Bs| = ind_npars mt by rw mt_npars.
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  assert (hγc : forall i, CE (#|occ| + i) ≡ penv gt w mt Bs i).
  { intros i. unfold CE, tau_cap_env. rw caplen. destruct (Nat.ltb_spec (m + i) m); [lia|].
    replace (m + i - m) with i by lia. reflexivity. }
  set (IX := if mvp_inner_occ_ixn Σ kn (tInd (mkInd C b1) u1 args1) then mvp_ix_idx Σ kn tg (occ) q (tInd (mkInd C b1) u1 args1) else []).
  pose proof (h := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl #|occ| CE
    (#|ind_bodies md| + (mvp_base_in Σ (mvp_bkeys Tf) k' + b1))
    (mvp_ref_idx 0 occ ica ++ IX) hγc).
  rw eu mt_npars in h.
  refine (trans hIH _). refine (trans (sym hr) _). refine (sym (trans h _)).
  rw map_app. apply (fequal (fun l => tau_img gt tg mt xpredT caps [] v Bs _ l)).
  refine (trans (fequal (fun l => l ++ _) _) (fequal (fun l => _ ++ l) _)).
  - rw /mvp_ref_idx !map_map. apply ST.map_eqS. intros i hi. apply in_rev in hi.
    cbn [Nat.ltb Nat.leb interp]. rw Nat.sub_0_r. exact (hE i (hsub i hi)).
  - rw /IX /Isa. destruct (mvp_inner_occ_ixn Σ kn (tInd (mkInd C b1) u1 args1)) eqn:hixn.
    + rw /mvp_ix_idx -/Ia map_map map_map. apply ST.map_eqS. intros X hX. apply sym.
      apply (born_abs_read q occ m E X caplen hγ). intros i hi hn.
      apply (born_cap_sub q ind0 u0 args0 _ i ha hi). apply hnst. rw hst. apply (born_noccur_arg i _ u1 args1 X); [|exact hn].
      rw -(firstn_skipn (mvp_ind_npars Σ (mkInd C b1) args1) args1). apply in_or_app. by right.
    + cbn [orb] in hix. move: hix => /Nat.eqb_spec /length_zero_iff_nil hnil. fold Ia in hnil. rw hnil. reflexivity.
Qed.

Lemma born_occ_rd t : born_rd_stmt t.
Proof.
  induction t as [t IHt] using mvp_occ_ind_u.
  intros g q E ind1 u1 args1 k et hio ek hin hγ caplen csfit hd. subst t. constructor.
  destruct (mvp_iocc_ix_split _ _ _ _ _ hio) as (cdecl & body & hlk & hb & hnp' & hneq').
  set (occ := mvp_occ_captures Σ q (tInd ind1 u1 args1)) in *.
  have hcmd : mvp_container Σ k = Some cdecl by rw ek; apply mvp_container_lookup; [exact hlk|exact (mvp_iocc_ix_noletb _ _ _ _ _ _ hio hlk)].
  have cu := hcu _ _ hin hcmd. rw ek in cu. cbn [fst snd] in cu.
  destruct ind1 as [C b]. cbn [inductive_mind inductive_ind] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  have hCt : (C == tg) = false.
  { destruct (eqb_spec C tg) as [e|]; [|reflexivity]. subst C. congruence. }
  have hrn : mvp_rename kn tg C = C.
  { rw /mvp_rename. move: hneq. by case: eqb_spec. }
  cbn [nested_map_names]. change (GR.rename_to kn tg) with (mvp_rename kn tg).
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rw /nested_map_inductive /= hrn.
  rw hmi.
  refine (trans (TauSourceG.tau_occ_read [] kn tg md gt hgt caps mt mt_npars v C b u1 args1 (mvp_ind_npars Σ (mkInd C b) args1) q
    #|mvp_bcaps Tf k| occ (mvp_arg_k_ix Σ kn tg md ik g q occ) Bs E cu hCt caplen hγ
    (fun i h => proj2 (mvp_occ_captures_spec Σ q (mkInd C b) u1 args1 i) h) _) _).
  - intros a ha.
    destruct (mvp_inner_view_ix Σ kn q a) as [[n' t']|] eqn:einn; [|left; by rw /mvp_arg_k_ix einn].
    right. constructor. intros _.
    have ha' : In a args1 by (rw -(firstn_skipn (mvp_ind_npars Σ (mkInd C b) args1) args1); apply in_or_app; left; exact ha).
    rw mvp_d1r_tInd in hd. move: hd => /forallb_forall /(_ a ha) hd.
    exact (born_inner_arg g q E (mkInd C b) u1 args1 k a n' t' hγ caplen csfit ha einn hd (let H := IHt _ _ _ eq_refl a ha' in conj (proj1 (proj2 (proj2 H))) (proj1 (proj2 H)))).
  - rw ek. reflexivity.
Qed.

Section BornField.
Context (b : one_inductive_body) (hb : In b md.(ind_bodies)) (c : constructor_body) (hc : In c b.(ind_ctors)).
Let Tc := List.rev c.(cstr_args).
Let fo := mvp_first_occ_ix Σ kn Tc.
Let rn := nested_map_names (mvp_rename kn tg).

Lemma born_occ_container g q t ind k : mvp_occurrence_k_ix Σ kn tg md ik g q t = Some (ind, k) ->
  exists cmd, mvp_container Σ k = Some cmd.
Proof.
  rw /mvp_occurrence_k_ix. destruct (mvp_iocc_ix Σ kn t) eqn:hn; [|discriminate].
  destruct (g <=? q); [|discriminate]. destruct t; try discriminate.
  destruct (mvp_iocc_ix_split _ _ _ _ _ hn) as (cdecl & body & hlk & _).
  intros [= <- <-]. rw /mvp_container /=. rw hlk. eexists; reflexivity.
Qed.

Lemma born_field_corr q d Es : nth_error Tc q = Some d ->
  src_occb kn tg #|md.(ind_bodies)| (decl_type d) ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb_ix Σ kn tg md ik fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  (forall ind k, mvp_occurrence_k_ix Σ kn tg md ik fo q d.(decl_type) = Some (ind, k) ->
   (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
   In k (mvp_bkeys Tf) -> #|mvp_occ_captures Σ q d.(decl_type)| = #|mvp_bcaps Tf k| ->
   (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
      nth p (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))) ∅ ∈ interp gt w junk B) ->
   forall ind0 u args a n t', d.(decl_type) = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
     mvp_inner_view_ix Σ kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
          (mvp_abstract (mvp_occ_captures Σ q d.(decl_type)) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
       (mvp_arg_k_ix Σ kn tg md ik fo q (mvp_occ_captures Σ q d.(decl_type)) a)) ->
  interp gs w Es d.(decl_type) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|md.(ind_bodies)|
    (mvp_original_field_sh_ix Σ kn tg md ik keys fo q d.(decl_type))).
Proof.
  intros hq htg hEs capinv hinner.
  destruct (mvp_occurrence_k_ix Σ kn tg md ik fo q (decl_type d)) as [[ind k]|] eqn:hocc.
  - destruct (born_occ_container _ _ _ _ _ hocc) as [cmd hcmd].
    have hk : In k keys.
    { rw ekeys. exact (mvp_keys_k_ix_complete Σ kn tg md ik b c q d ind k hb hc hq hocc). }
    have hk' := hk. rw ekeys eik in hk'.
    destruct (mvp_born_oldkeyb_ix_at _ _ _ _ _ _ _ hold hk' hcmd) as [hin hbase hcp _ _].
    rw -eik -ekeys in hbase hcp.
    move: (hdeps) => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps'.
    have hcaps := mvp_caps_ok_ix_spec Σ kn tg md _ b c q d ind k hcok hb hc hq hocc.
    rw hcp in hcaps.
    refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ htg)) _).
    pose proof (hcore := born_container_field_transfer_core #|md.(ind_bodies)| fo q (decl_type d) ind k Es eq_refl).
    have caplen : #|mvp_occ_captures Σ q d.(decl_type)| = #|mvp_bcaps Tf k|.
    { rw -(mvp_binders_sim_length _ _ hcaps) mvp_cap_binders_length. reflexivity. }
    assert (csfit : forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
      nth p (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))) ∅ ∈ interp gt w junk B).
    { intros p B hp. rw -(proj2 hcaps) /mvp_cap_binders nth_error_map nth_error_mapi in hp.
      destruct (nth_error (List.rev (mvp_occ_captures Σ q (decl_type d))) p) as [i|] eqn:hi; [|discriminate].
      have hin' : In i (mvp_occ_captures Σ q (decl_type d)) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
      destruct (mvp_caps_closed_ix_spec Σ kn tg md _ b c q d (ind, k) hccl hb hc hq hocc i hin') as (e & he & hcl).
      destruct (mvp_depsb_capture_ix Σ kn tg md _ _ _ 0 _ hdeps' q d (ind, k) hq hocc i hin') as (hlt & hfix & _).
      cbn [Nat.add] in hlt, hfix.
      destruct (hfix hlt) as (d' & hd' & hfx). fold Tc in he, hd'. rw he in hd'. injection hd' as <-.
      have eqi : q - 1 - i = q - S i by lia.
      cbn in hp. fold Tc in hp. rw eqi he in hp. cbn in hp. injection hp as <-.
      have elow : mvp_lower (q - S i) (decl_type e) = decl_type e by rw /mvp_lower PCUICClosed.subst_closedn.
      rw elow. fold rn.
      have elift : lift0 p (rn (decl_type e)) = rn (decl_type e).
      { rw /rn -nested_map_names_lift lift_closed //. }
      rw elift.
      have hpl := nth_error_Some_length hi.
      rw (nth_indep _ ∅ (Es 0)); [rw length_map; exact hpl|].
      rw (map_nth Es) (nth_error_nth _ _ _ hi).
      have hpos : q - S i < q by lia.
      pose proof (h := capinv (q - S i) e hpos he hfx hcl).
      have eqj : q - 1 - (q - S i) = i by lia.
      rw eqj in h. exact h. }
    exact (hcore hocc hin hk hbase hEs caplen csfit (hinner ind k eq_refl hEs hin caplen csfit)).
  - rw /mvp_original_field_sh_ix hocc mvp_view_of_term_target.
    exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ htg)).
Qed.

End BornField.

Lemma mvp_orig_sorts_sh_ix_types tbl g q T :
  map decl_type (mvp_orig_sorts_sh_ix Σ kn tg md ik tbl g q T) = map decl_type T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

(** The born constructor view of the emitted block and its correspondence
    with the source constructors ([hsct] of [NewIndG] at the born block). *)
Definition born_cw (tbl : mvp_ctab) (i : nat) (b : one_inductive_body) (c : constructor_body) : constructor_body :=
  nested_declaration_constructor tg (mvp_instance md) #|md.(ind_bodies)| (mvp_params md) i (ind_sort b)
    (mvp_original_constructor_sh_ix Σ kn tg md ik keys tbl c).

(** The born body view of the emitted block and its syntactic facts
    (the [bv]/[cw] equations of [NewIndG]). *)
Definition born_bv (tbl : mvp_ctab) (i : nat) (b : one_inductive_body) : one_inductive_body :=
  nested_declaration_body tg (mvp_instance md) #|md.(ind_bodies)| (mvp_params md) i
    (mvp_original_body_sh_ix Σ kn tg md ik keys tbl b).

Lemma born_bv_ctors tbl i b : (born_bv tbl i b).(ind_ctors) = map (born_cw tbl i b) b.(ind_ctors).
Proof. rw /born_bv /born_cw /= map_map. reflexivity. Qed.

Lemma born_bv_indices tbl i b : List.rev (born_bv tbl i b).(ind_indices) =
  map (fun d => nested_binder_decl (mvp_index_binder kn tg d)) (List.rev b.(ind_indices)).
Proof.
  rw /born_bv /= /nested_body_indices /nested_binders_context /mvp_original_indices /=.
  rw !map_rev map_map List.rev_involutive. reflexivity.
Qed.

Lemma born_bv_sort tbl i b : (born_bv tbl i b).(ind_sort) = b.(ind_sort).
Proof. reflexivity. Qed.

Lemma born_bv_rel tbl i b : (born_bv tbl i b).(ind_relevance) = b.(ind_relevance).
Proof. reflexivity. Qed.

Lemma born_cw_fields tbl i b c : List.rev (born_cw tbl i b c).(cstr_args) =
  nested_constructor_fields tg (mvp_instance md) #|md.(ind_bodies)|
    (mvp_fields (mvp_original_field_sh_ix Σ kn tg md ik keys (mvp_first_occ_ix Σ kn (List.rev c.(cstr_args)))) 0
      (mvp_orig_sorts_sh_ix Σ kn tg md ik tbl (mvp_first_occ_ix Σ kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
Proof. by rw /born_cw /= List.rev_involutive. Qed.

Lemma born_cw_assum tbl i b c : forallb is_assumption (born_cw tbl i b c).(cstr_args).
Proof. rw -forallb_rev born_cw_fields. apply ST.nested_fields_assumptions. Qed.

Lemma born_orig_sorts_length tbl g q T : #|mvp_orig_sorts_sh_ix Σ kn tg md ik tbl g q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

Lemma born_cw_len tbl i b c : forallb is_assumption c.(cstr_args) ->
  context_assumptions (born_cw tbl i b c).(cstr_args) = context_assumptions c.(cstr_args).
Proof.
  intros hall. rw (ST.context_assumptions_forallb _ hall).
  rw (ST.context_assumptions_forallb _ (born_cw_assum tbl i b c)).
  rw -(List.length_rev (cstr_args (born_cw tbl i b c))) born_cw_fields.
  by rw ST.nested_fields_length born_orig_sorts_length List.length_rev.
Qed.

Context (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (hpa : forallb is_assumption md.(ind_params)) (hnp : md.(ind_npars) = #|md.(ind_params)|).

Lemma born_sctors_corr tbl i b : In b md.(ind_bodies) ->
  (forall c, In c b.(ind_ctors) ->
     tau_fields_okb tg mt 0 [] (List.rev (born_cw tbl i b c).(cstr_args)) (born_cw tbl i b c).(cstr_indices) = true) ->
  (forall c q d, In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     src_occb kn tg #|md.(ind_bodies)| (decl_type d)) ->
  (forall c q d Δ ind' u' args' s', In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     decompose_prods (decl_type d) Sort.sProp = (Δ, tInd ind' u' args', s') -> inductive_mind ind' = kn ->
     forallb (no_ind_occ kn) args') ->
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t) ->
  (forall c q d Es, In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
   let fo := mvp_first_occ_ix Σ kn (List.rev c.(cstr_args)) in
   forall ind k, mvp_occurrence_k_ix Σ kn tg md ik fo q d.(decl_type) = Some (ind, k) ->
   (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
   In k (mvp_bkeys Tf) -> #|mvp_occ_captures Σ q d.(decl_type)| = #|mvp_bcaps Tf k| ->
   (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
      nth p (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))) ∅ ∈ interp gt w junk B) ->
   forall ind0 u args a n t', d.(decl_type) = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
     mvp_inner_view_ix Σ kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
          (mvp_abstract (mvp_occ_captures Σ q d.(decl_type)) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
       (mvp_arg_k_ix Σ kn tg md ik fo q (mvp_occ_captures Σ q d.(decl_type)) a)) ->
  sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (map (born_cw tbl i b) b.(ind_ctors)).
Proof.
  intros hbin hokb hsrc hrarg hidx hinner.
  pose (fo := fun c : constructor_body => mvp_first_occ_ix Σ kn (List.rev c.(cstr_args))).
  apply (TauSourceG.tau_sctors_corr_of [] kn tg md g0 gt hgt caps mt mt_params mt_npars (eq_trans eu (eq_sym mono)) tgof sht mono v nopi
    hpa hnp b Bs hl (mvp_instance md) #|md.(ind_bodies)| (born_cw tbl i b)
    (fun c => mvp_original_field_sh_ix Σ kn tg md ik keys (fo c)) (fun c => mvp_fixedb_ix Σ kn tg md ik (fo c))
    (fun c => mvp_orig_sorts_sh_ix Σ kn tg md ik tbl (fo c) 0 (List.rev c.(cstr_args)))
    (fun c q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
  - intros c hc.
    have eidx : (born_cw tbl i b c).(cstr_indices) = map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices).
    { rw /born_cw /= ST.nested_fields_result skipn_app skipn_all2; [by rw mvp_params_at_length /mvp_params List.length_rev length_map|].
      by rw mvp_params_at_length /mvp_params List.length_rev length_map Nat.sub_diag skipn_0. }
    split; [by rw /born_cw /= List.rev_involutive|split; [exact (mvp_orig_sorts_sh_ix_types tbl _ 0 _)|split; [exact eidx|exact (hokb c hc)]]].
  - intros c hc q d Es hq hEs capinv.
    exact (born_field_corr b hbin c hc q d Es hq (hsrc c q d hc hq) hEs capinv (hinner c q d Es hc hq)).
  - intros c hc q d Δ ind' u' args' s' hq hdec hm.
    split; [exact (hrarg c q d Δ ind' u' args' s' hc hq hdec hm)|split; [exact (hsrc c q d hc hq)|]].
    destruct (mvp_occurrence_k_ix Σ kn tg md ik (fo c) q (decl_type d)) as [[ind k]|] eqn:hocc.
    + destruct (mvp_occurrence_k_ix_inv Σ kn tg md ik _ _ _ _ _ hocc) as (args & et & hmi & hne).
      rw et in hdec. cbn in hdec. injection hdec as _ e1 _ _. subst ind'. congruence.
    + by rw /mvp_original_field_sh_ix hocc mvp_view_of_term_target.
  - intros c hc q d hq hfx.
    destruct (andb_prop _ _ hfx) as [hnokn hnone].
    destruct (mvp_occurrence_k_ix Σ kn tg md ik (fo c) q (decl_type d)) as [ik'|] eqn:hocc; [discriminate|].
    destruct (andb_prop _ _ (hsrc c q d hc hq)) as [hnotg _].
    split; [by rw /mvp_original_field_sh_ix hocc mvp_view_of_term_target|].
    exact (no_ind_occ_mvp_rename_target kn tg _ hnokn hnotg).
  - intros c hc t ht. exact (hidx c t hc ht).
Qed.

(** Under [mvp_innerd1_ix] the inner premise is discharged by [born_inner_arg]/[born_occ_rd]. *)
Lemma born_sctors_corr_d1 tbl i b : mvp_innerd1_ix Σ kn tg md ik -> In b md.(ind_bodies) ->
  (forall c, In c b.(ind_ctors) ->
     tau_fields_okb tg mt 0 [] (List.rev (born_cw tbl i b c).(cstr_args)) (born_cw tbl i b c).(cstr_indices) = true) ->
  (forall c q d, In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     src_occb kn tg #|md.(ind_bodies)| (decl_type d)) ->
  (forall c q d Δ ind' u' args' s', In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     decompose_prods (decl_type d) Sort.sProp = (Δ, tInd ind' u' args', s') -> inductive_mind ind' = kn ->
     forallb (no_ind_occ kn) args') ->
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t) ->
  sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (map (born_cw tbl i b) b.(ind_ctors)).
Proof.
  intros hd1 hbin hokb hsrc hrarg hidx. apply (born_sctors_corr tbl i b hbin hokb hsrc hrarg hidx).
  intros c q d Es hc hq fo ind k hocc hEs hin caplen csfit ind0 u args a n t' et ha hv habs.
  destruct (born_occ_container _ _ _ _ _ hocc) as [cmd hcmd].
  have hk : In k (mvp_keys_k_ix Σ kn tg md (mvp_inner_keys_ix Σ kn tg md)).
  { rw -eik. exact (mvp_keys_k_ix_complete Σ kn tg md ik b c q d ind k hbin hc hq hocc). }
  destruct (mvp_born_oldkeyb_ix_at _ _ _ _ _ _ _ hold hk hcmd) as [_ _ hcp _ _].
  rw -eik in hcp.
  have hd := mvp_innerd1_ix_spec Σ kn tg md ik b c q d ind k hd1 hbin hc hq hocc.
  rw hcp -ekeys in hd. rw et in hd caplen csfit |- *.
  rw mvp_d1r_tInd in hd. move: hd => /forallb_forall /(_ a ha) hd.
  exact (born_inner_arg fo q Es ind0 u args k a n t' hEs caplen csfit ha hv hd (conj (born_occ_rd (mvp_strip_up a)) (fun _ _ _ _ _ b _ => born_occ_rd b))).
Qed.

(** Under [mvp_noinner_ix] the inner premise is vacuous. *)
Lemma born_sctors_corr_ni tbl i b : mvp_noinner_ix Σ kn tg md ik -> In b md.(ind_bodies) ->
  (forall c, In c b.(ind_ctors) ->
     tau_fields_okb tg mt 0 [] (List.rev (born_cw tbl i b c).(cstr_args)) (born_cw tbl i b c).(cstr_indices) = true) ->
  (forall c q d, In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     src_occb kn tg #|md.(ind_bodies)| (decl_type d)) ->
  (forall c q d Δ ind' u' args' s', In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     decompose_prods (decl_type d) Sort.sProp = (Δ, tInd ind' u' args', s') -> inductive_mind ind' = kn ->
     forallb (no_ind_occ kn) args') ->
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t) ->
  sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (map (born_cw tbl i b) b.(ind_ctors)).
Proof.
  intros hni. exact (born_sctors_corr_d1 tbl i b (mvp_noinner_innerd1 Σ kn tg md ik hni)).
Qed.


End BornCtor.

End BornCore.

(** ** The born realization in the flat [kx_real] shape
    [born_fam_realization_kb] (BornDen) reads the copies of a table key
    through its index in [born_K]; [born_hreal_of_kb] restates it over
    [In k (mvp_bkeys Tf)] (the shape of [hreal] above). *)
Section BornHreal.
Context {cf : checker_flags} {hxf : mvp_hxf}.
Context (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat) (v : valuation).
Context (Σ : global_declarations) (md : mutual_inductive_body) (Tf : mvp_btab) (dk : mvp_key) (kpm : mvp_key -> option (list nat)) (Bs : list ZFSet).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.
Hypothesis hkb : forall (k : BornDen.born_K Tf) cs b j Is,
  BornCorrR.born_fam_adm gt v [] (BornDen.born_K Tf) (BornDen.born_kcapTs Tf dk kpm) k cs ->
  nth_error (BornDen.born_kcopies Σ md Tf dk k) b = Some j ->
  tau_img gt tg mt xpredT caps [] v Bs j (cs ++ Is)
  ≡ iblock_original gt (BornDen.born_key_of Tf dk k).1.1 b (BornDen.born_key_of Tf dk k).1.2 v
      (BornCorrR.born_fam_Kf gt tg mt caps v [] Bs (BornDen.born_K Tf) (BornDen.born_kkey Tf dk kpm)
         (BornDen.born_kcapTs Tf dk kpm) k cs) Is.

Lemma born_hreal_of_kb k cmd b cs Is : In k (mvp_bkeys Tf) -> BornPermDen.born_ppm Tf kpm k = None -> mvp_container Σ k = Some cmd ->
  b < #|cmd.(ind_bodies)| -> #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)) (cs ++ Is)
  ≡ iblock_original gt k.1.1 b k.1.2 v (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs)) k.2) Is.
Proof.
  intros hin hnone hcmd hb hcs hfit.
  destruct (In_nth _ _ dk hin) as (i & hi & ei).
  have hlt : (i <? #|mvp_bkeys Tf|) = true by apply Nat.ltb_lt.
  pose (kk := @Specif.exist nat (fun i => (i <? #|mvp_bkeys Tf|) = true) i hlt : BornDen.born_K Tf).
  have ek : BornDen.born_key_of Tf dk kk = k by exact ei.
  assert (hadm : BornCorrR.born_fam_adm gt v [] (BornDen.born_K Tf) (BornDen.born_kcapTs Tf dk kpm) kk cs).
  { constructor.
    - rw /BornDen.born_kcapTs /BornPermDen.born_pcapTs ek hnone length_map hcs. exact (eqS_refl _).
    - intros p B hp. rw /BornDen.born_kcapTs /BornPermDen.born_pcapTs ek hnone in hp. exact (hfit p B hp). }
  have hcp : nth_error (BornDen.born_kcopies Σ md Tf dk kk) b = Some (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)).
  { rw /BornDen.born_kcopies /BornDen.born_kcmd ek hcmd /BornDen.mvp_bcopy_idx nth_error_map nth_error_seq.
    case: (Nat.ltb_spec b #|ind_bodies cmd|) => [_|h]; [reflexivity|lia]. }
  pose proof (h := hkb kk cs b _ Is hadm hcp).
  rw /BornCorrR.born_fam_Kf /BornDen.born_kkey /BornPermDen.born_pkey /BornDen.born_kcapTs /BornPermDen.born_pcapTs ek hnone length_map in h.
  exact h.
Qed.

End BornHreal.

(** ** L6a: the born block is a new inductive of the source environment
    The generic [TauNewIndG.tau_env_model_cons] at the born views
    [born_bv] / [born_cw]; its [hsct] is [born_sctors_corr_d1]. *)
Section BornNewInd.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
Context (mt : mutual_inductive_body)
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mt_npars : mt.(ind_npars) = #|md.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md.(ind_universes)).
Context (ik keys : list mvp_key) (tbl : NestedMvpShare.mvp_ctab) (Tf : mvp_btab)
  (eik : ik = mvp_inner_keys_ix rest kn tg md) (ekeys : keys = mvp_keys_k_ix rest kn tg md ik)
  (born_mt_orig : forall j b, nth_error md.(ind_bodies) j = Some b ->
     nth_error mt.(ind_bodies) j = Some (born_bv tg rest kn md ik keys tbl j b)).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (tgof : genv_target_of tg g0 gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (caps0 : forall i, i < #|md.(ind_bodies)| -> caps i = 0)
  (src : mvp_source_okb md)
  (src_asm : forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) -> forallb is_assumption (List.rev c.(cstr_args)))
  (fok : mvp_fields_okb_g (mvp_iocc_ix rest kn) kn tg md)
  (bnd : mvp_bounded_okb kn md) (idx : mvp_indices_okb kn tg md)
  (pnoc : mvp_params_noocb kn tg md) (hpa : forallb is_assumption md.(ind_params))
  (hnp : md.(ind_npars) = #|md.(ind_params)|)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (udecl : on_udecl univs md.(ind_universes))
  (hnov : md.(ind_variance) = None)
  (inoc : forallb (fun b => forallb (fun d => no_ind_occ kn d.(decl_type)) b.(ind_indices)) md.(ind_bodies)).
(** The born side checks. *)
Context (blk : tau_block_okb tg mt) (wd : bool)
  (hold : mvp_born_oldkeyb_ix rest kn tg md Tf) (hcok : mvp_caps_ok_ix rest kn tg md ik)
  (hccl : mvp_caps_closed_ix rest kn tg md ik) (hdeps : mvp_deps_gokb_ix rest kn tg md ik wd)
  (hd1 : mvp_innerd1_ix rest kn tg md ik).
Hypothesis hcu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd -> closedu_instance 0 k.1.2.
Hypothesis hkfree : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true.
(** The born realization of the copies (the [kx_real] shape). *)
Hypothesis hreal : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k cmd b cs Is, In k (mvp_bkeys Tf) -> In k keys -> mvp_container rest k = Some cmd ->
  b < #|cmd.(ind_bodies)| -> #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
     nth p cs ∅ ∈ interp gt (subst_instance_valuation [] v) junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs (#|md.(ind_bodies)| + (mvp_base_in rest (mvp_bkeys Tf) k + b)) (cs ++ Is)
  ≡ iblock_original gt k.1.1 b k.1.2 v
      (map (interp (tau_target_genv_at gt tg mt caps) (subst_instance_valuation [] v)
         (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs)) k.2) Is.

(** The uniform constructor correspondence of the born block (the [hu]
    shape consumed by the np step). *)
Lemma born_hu φ v (hv : satisfies v (global_ext_constraints (Σt, φ))) i b (hb : nth_error md.(ind_bodies) i = Some b)
  Bs (hl : #|Bs| = #|md.(ind_params)|) (fit : pars_fit gt mt (subst_instance_valuation [] v) Bs) :
  sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (map (born_cw tg rest kn md ik keys tbl i b) b.(ind_ctors)).
Proof.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have hlt : lookup_global rest tg = None by (move: ftg => /fresh_global_iff_lookup_global_None; exact).
  have hinst : mvp_instance md = [] by rw /mvp_instance mono.
  have eu : ind_universes mt = Monomorphic_ctx by rw mt_univ mono.
  have hbin := nth_error_In _ _ hb.
  apply (born_sctors_corr_d1 gt hgt tg mt caps nopi sht v rest kn md ik keys Tf mt_npars eu hinst hlt Bs hl hcu
    hkfree (hreal φ v hv Bs hl fit) g0 tgof eik ekeys wd hold hcok hccl hdeps mt_params mono hpa hnp tbl i b hd1 hbin).
  + intros c hc. destruct (andb_prop _ _ blk) as [_ hblk].
    have hb' := born_mt_orig i b hb.
    move: (proj1 (forallb_forall _ _) hblk _ (nth_error_In _ _ hb')) => /forallb_forall; apply.
    rw born_bv_ctors. exact (in_map _ _ _ hc).
  + intros c q d hc hq. have hd : In d c.(cstr_args) by apply List.in_rev; exact (nth_error_In _ _ hq).
    have h := mvp_fields_okb_g_at _ kn tg md b c d fok hbin hc hd.
    rw /src_occb (mvp_bounded_okb_spec kn md bnd b c d hbin hc hd). move: h => /andP [-> _]. reflexivity.
  + intros c q d Δ ind' u' args' s' hc hq hdec hm.
    have hd : In d c.(cstr_args) by apply List.in_rev; exact (nth_error_In _ _ hq).
    exact (proj1 (proj2 (mvp_field_okb_g_rec _ kn tg md _ Δ ind' u' args' _ s' (mvp_iocc_ix_ihead rest kn)
             (mvp_fields_okb_g_at _ kn tg md b c d fok hbin hc hd) hdec hm))).
  + intros c t hc ht. exact (mvp_indices_okb_spec kn tg md idx b c t hbin hc ht).
Qed.

Theorem born_newind_env_model_cons (clo : mvp_closedb (declared_name Σc) md) :
  realized_env_model Σc gs.
Proof.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have hlt : lookup_global rest tg = None by (move: ftg => /fresh_global_iff_lookup_global_None; exact).
  have hinst : mvp_instance md = [] by rw /mvp_instance mono.
  have eu : ind_universes mt = Monomorphic_ctx by rw mt_univ mono.
  apply (TauNewIndG.tau_env_model_cons univs retro rest kn md g0 gt caps mt mt_params mt_npars mt_univ
    (born_bv tg rest kn md ik keys tbl) (born_cw tg rest kn md ik keys tbl))
    with (io := mvp_iocc_ix rest kn) (io_hd := mvp_iocc_ix_ihead rest kn).
  all: try assumption.
  - exact (born_bv_ctors tg rest kn md ik keys tbl).
  - exact (born_bv_indices tg rest kn md ik keys tbl).
  - intros i b. right. discriminate.
  - intros i b. reflexivity.
  - intros i b. reflexivity.
  - exact (born_cw_assum tg rest kn md ik keys tbl).
  - intros i b c hb hc. apply born_cw_len. rw -forallb_rev. exact (src_asm b c hb hc).
  - intros φ v hv i b hb Bs hl fit.
    rw born_bv_ctors. exact (born_hu φ v hv i b hb Bs hl fit).
Qed.

End BornNewInd.

End BornHcorr.
End ModelNestedBornHcorr.
