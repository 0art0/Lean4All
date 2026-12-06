(* Distributed under the terms of the MIT license. *)
(** * Decision F, τ for born keys (run 67): a born occurrence denotes the
    reference to the copy of its key

    The born analogue of [tau_container_field_transfer_core]
    ([ModelNestedTauSource.v], Section TContainer), for an ARBITRARY target
    block [mt] whose copy of a born key [k] (with telescope
    [mvp_bcaps Tf k]) sits at the indices [mvp_bcopy_idx Tf k cmd] (the
    layout of [mvp_copies_T], [mvp_copies_T_nth]).  The model facts on [mt]
    are section hypotheses, the per-key gate facts (copy certificate, key
    arguments, instance) are per-key hypotheses [hk_*]; nothing here reads
    [mvp_compile].  The environment [E] holds the target parameters at
    depth [d] ([hγ]) and inhabits the capture types read by [cty] ([hcty]).

    - [born_tau_key]: the per-key statement [mvp_born_key_den_in] for
      [den := interp g' w E], [R := Box (≡)];
    - [born_tau_norm]: [mvp_born_norm] preserves the denotation in the
      target environment (via [mvp_born_norm_den_in]).

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDen NestedMvpBornDenIn.
(* run 72: based on [ModelNestedTauNewIndG] so that [TauSource] is included once in the [ModelNestedEnv] chain. *)
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG ModelNestedTauNp.

Set Default Goal Selector "!".

(** The telescope read by [mvp_born_binders]. *)
Lemma mvp_born_binders_nth cty p0 l bs : mvp_born_binders cty p0 l = Some bs ->
  #|bs| = #|l| /\ forall p b, nth_error bs p = Some b ->
    exists i b', nth_error l p = Some i /\ cty i = Some b' /\ b.(nb_type) = lift0 (p0 + p) b'.(nb_type).
Proof.
  induction l as [|i l IH] in p0, bs |- *; cbn.
  - intros e; injection e as <-. split; [reflexivity|]. intros [|p] b h; discriminate h.
  - destruct (cty i) as [b'|] eqn:hc; [|discriminate]. destruct mvp_born_binders as [bs'|] eqn:hr; [|discriminate].
    intros e; injection e as <-. destruct (IH _ _ hr) as [hl hn]. split; [cbn; lia|].
    intros [|p] b h; cbn in h.
    + injection h as <-. exists i, b'. cbn. split; [reflexivity|split; [exact hc|]]. by rw Nat.add_0_r.
    + destruct (hn p b h) as (i0 & b0 & h1 & h2 & h3). exists i0, b0. split; [exact h1|split; [exact h2|]].
      rw h3. f_equal. lia.
Qed.

Module ModelNestedBornTau (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNp.ModelNestedTauNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.

Module BornTau.

Lemma interp_tInd_cong g w E ind u l l' :
  Forall2 (fun a a' => Box (interp g w E a ≡ interp g w E a')) l l' ->
  Box (interp g w E (tInd ind u l) ≡ interp g w E (tInd ind u l')).
Proof.
  intros h. cbn [interp]. constructor. apply fequal.
  induction h as [|a a' l l' [e] _ IH]; [reflexivity|]. cbn. exact (fequal2 (fun x y => x :: y) e IH).
Qed.

Section BornTau.
Context {cf : checker_flags} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context {orc : NestedMvpInfer.mvp_orc}.
(** The model of the target block. *)
Context (Σt : global_env) {Σ0 : global_env} (wfr : wf Σ0) (heq0 : Σ0.(universes) = Σt.(universes))
  {hup : NestedMvpInfer.mvp_up_sound (global_constraints Σt)}
  (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT) (blk : tau_block_okb tg mt = true)
  (modeled : realized_env_model Σt gt) (dt : declared_minductive Σt tg mt)
  φ (instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [])
  v (valid : satisfies v (global_ext_constraints (Σt, φ))).
(** The born block over the source declarations [Σ] at the final table [Tf]. *)
Context (Σ : global_declarations) (md : mutual_inductive_body) (Tf : mvp_btab)
  (hinst : (abstract_instance mt.(ind_universes) : Instance.t) = mvp_instance md)
  (hnp : mt.(ind_npars) = mvp_npars md)
  (hnd : NoDup (mvp_bkeys Tf)).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.

(** The target indices of the copies of a key of the table. *)
Definition mvp_bcopy_idx (k : mvp_key) (cmd : mutual_inductive_body) : list nat :=
  map (fun b => #|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)) (seq 0 #|cmd.(ind_bodies)|).

(** The per-key facts, for every key of the table with its container. *)
Context (xokf : mvp_key -> list term -> term -> term -> term -> bool)
  (nokf : mvp_key -> list term -> term -> term -> bool).
Context (Bs : list ZFSet) (Bsl : #|Bs| = mt.(ind_npars)) (fit : pars_fit gt mt w Bs).
Hypothesis hk_xok : forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g' w junk B) ->
  xokf k D X x A = true -> interp g' w γ x ∈ interp g' w γ A.
Hypothesis hk_nok : forall k D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt w mt Bs i) ->
  nokf k D t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Hypothesis hk_decl : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  container_decl_z Σt k.1.1 cmd.
Hypothesis hk_cu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd -> closedu_instance 0 k.1.2.
Hypothesis hk_inst : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  consistent_instance_ext (Σt, φ) cmd.(ind_universes) k.1.2.
Hypothesis hk_free : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true.
Hypothesis hk_args : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    tau_key_args Σt tg mt φ #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) ue k.1.2 k.2 (List.rev cmd.(ind_params)).
Hypothesis hk_cert : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_bcopy_idx k cmd) #|mvp_bcaps Tf k| k.2
    (map nb_type (mvp_bcaps Tf k)) (xokf k) (nokf k) = true.
Hypothesis hk_caps : forall k cmd b j, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  nth_error (mvp_bcopy_idx k cmd) b = Some j -> caps j = #|mvp_bcaps Tf k|.

(** The local environment. *)
Context (d : nat) (cty : nat -> option nested_binder) (E : nat -> ZFSet).
Hypothesis hγ : forall i, E (d + i) ≡ penv gt w mt Bs i.
Hypothesis hcty : forall i b p, cty i = Some b -> E i ∈ interp gt w junk (lift0 p b.(nb_type)).

(** Run 163: the block reading of [born_tau_key_den_cs] for any key
    arguments [K] of the table read over any environment [Ec] that agrees
    with the parameters of the occurrence (the moved-argument keys of
    [mvp_bixn_key_b] are read through it, ModelNestedBornDenMv.v). *)
Lemma born_tau_key_den_gK ind u args c b0 K Ec :
  ind.(inductive_mind) <> tg -> mvp_bcontainer Σ ind = Some (c, b0) ->
  In (ind.(inductive_mind), u, K) (mvp_bkeys Tf) ->
  map (interp g' w E) (firstn c.(ind_npars) args) ≡ map (interp g' w Ec) K ->
  Box (interp g' w E (tInd ind u args) ≡
    iblock_original gt ind.(inductive_mind) ind.(inductive_ind) u v
      (map (interp g' w Ec) K) (map (interp g' w E) (skipn c.(ind_npars) args))).
Proof.
  intros hCt' hbc1 hinp hK.
  destruct ind as [C b]. cbn [inductive_mind inductive_ind] in *.
  move: hbc1. rw /mvp_bcontainer /=. destruct (lookup_global Σ C) as [[|cdecl]|] eqn:hlk; try discriminate.
  destruct (nth_error (ind_bodies cdecl) b) as [b1|] eqn:hb; [|discriminate]. intros e; injection e as -> ->.
  have hcmd : mvp_container Σ (C, u, K) = Some (NestedMvpZeta.mvp_zeta_gd C c) by rw /mvp_container /= hlk.
  have cu := hk_cu _ _ hinp hcmd. cbn [fst snd] in cu |- *.
  set (P := firstn (ind_npars c) args) in *.
  set (I := skipn (ind_npars c) args).
  have hsplit : args = P ++ I by rw /P /I firstn_skipn.
  pose (Is := map (interp g' w E) I).
  have hok := rm_ok _ _ modeled.
  assert (e3u : forall ind l, g_ind gt ind u w l ≡ g_ind gt ind u v l).
  { intros ind l. destruct hok as [_ [hi _]]. apply (hi ind u u w v l). split; [reflexivity|]. intros i.
    rw -subst_instance_universe_val'. f_equal.
    destruct (nth_in_or_default i u Universe.zero) as [hui| ->]; [|apply closedu_subst_instance_universe; reflexivity].
    apply closedu_subst_instance_universe. move/forallb_forall: cu. now apply. }
  have hCt : (C == tg) = false by destruct (eqb_spec C tg).
  constructor.
  cbn [interp]. unfold g' at 1, tau_target_genv_at. cbn [g_ind inductive_mind inductive_ind]. rw hCt.
  unfold iblock_original.
  refine (trans (e3u _ _) _).
  rw {1}hsplit !map_app. fold Is.
  exact (fequal (fun l => g_ind gt (mkInd C b) u v (l ++ Is)) hK).
Qed.

(** Run 137 (L6): the denotational half of [born_tau_key]. The occurrence
    of a key of the table reads as the original container block at the
    key arguments evaluated over the capture values [map E (rev cs)]; the
    capture values fit the capture telescope. No copy certificate is used,
    so the ranked born links (L6) read their containers through it. *)
Lemma born_tau_key_den_cs ind u args cs bs c b0 :
  ind.(inductive_mind) <> tg -> mvp_bcontainer Σ ind = Some (c, b0) ->
  mvp_born_binders cty 0 (List.rev cs) = Some bs ->
  (forall i, i < d /\ (exists a, In a (firstn c.(ind_npars) args) /\ noccur_between i 1 a = false) -> In i cs) ->
  In (ind.(inductive_mind), u, map (mvp_abstract cs d) (firstn c.(ind_npars) args)) (mvp_bkeys Tf) ->
  #|map E (List.rev cs)| = #|bs| /\
  (forall p B, nth_error (map nb_type bs) p = Some B -> Box (nth p (map E (List.rev cs)) ∅ ∈ interp gt w junk B)) /\
  Box (interp g' w E (tInd ind u args) ≡
    iblock_original gt ind.(inductive_mind) ind.(inductive_ind) u v
      (map (interp g' w (tau_cap_env gt mt v [] #|bs| Bs (map E (List.rev cs)))) (map (mvp_abstract cs d) (firstn c.(ind_npars) args)))
      (map (interp g' w E) (skipn c.(ind_npars) args))).
Proof.
  intros hCt' hbc1 hbb hcomp hinp.
  set (occ := cs) in *. set (bs1 := bs) in *.
  have hbc0 := hbc1.
  destruct ind as [C b]. cbn [inductive_mind inductive_ind] in *.
  move: hbc1. rw /mvp_bcontainer /=. destruct (lookup_global Σ C) as [[|cdecl]|] eqn:hlk; try discriminate.
  destruct (nth_error (ind_bodies cdecl) b) as [b1|] eqn:hb; [|discriminate]. intros e; injection e as -> ->.
  set (k2 := map (mvp_abstract occ d) (firstn (ind_npars c) args)) in *.
  have hcmd : mvp_container Σ (C, u, k2) = Some (NestedMvpZeta.mvp_zeta_gd C c) by rw /mvp_container /= hlk.
  have hin : In (C, u, k2) (mvp_bkeys Tf) := hinp.
  destruct (mvp_born_binders_nth _ _ _ _ hbb) as [hbl hbn]. rw List.length_rev in hbl.
  have cu := hk_cu _ _ hin hcmd. cbn [fst snd] in cu |- *.
  set (P := firstn (ind_npars c) args) in *.
  set (I := skipn (ind_npars c) args).
  have hsplit : args = P ++ I by rw /P /I firstn_skipn.
  set (m := #|bs1|).
  have hbl' : m = #|occ| := hbl.
  set (csv := map E (List.rev occ)).
  have csl : #|csv| = m by rw /csv length_map List.length_rev /m hbl.
  split; [exact csl|split].
  { intros p B hp. constructor. rw nth_error_map in hp. destruct (nth_error bs1 p) as [bp|] eqn:hbp; [|discriminate].
    injection hp as <-. destruct (hbn p bp hbp) as (i & b' & hi & hc & ht). rw ht.
    rw /csv (nth_indep _ ∅ (E 0)); [rw length_map; apply nth_error_Some_length in hi; exact hi|].
    rw map_nth. erewrite nth_error_nth; [|exact hi]. exact (hcty i b' (0 + p) hc). }
  apply (born_tau_key_den_gK (mkInd C b) u args c _ k2 (tau_cap_env gt mt v [] m Bs csv) hCt' hbc0 hinp).
  rw /k2 map_map. apply ST.map_eqS. intros a ha. cbv beta.
  apply interp_abstract.
  - intros i hi hni. destruct (noccur_between i 1 a) eqn:hna; [reflexivity|].
    exfalso. apply hni. apply hcomp. split; [exact hi|]. exists a. split; [exact ha|exact hna].
  - intros i hin' hi. unfold tau_cap_env. have hlt := mvp_cap_index_lt occ i hin'.
    destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|rw hbl' in H; lia].
    rw /csv -map_rev List.rev_involutive.
    rw (nth_indep _ ∅ (E 0)); [rw ?length_map ?List.length_rev; lia|].
    rw (map_nth E). rw mvp_cap_index_nth; [exact hin'|]. reflexivity.
  - intros i. unfold tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [rw hbl' in H; lia|].
    assert (e : #|occ| + i - m = i) by (rw hbl'; lia). rw e. exact (sym (hγ i)).
Qed.

(** The run 137 statement: the plain born key (captures [mvp_occ_captures]). *)
Lemma born_tau_key_den ind u args ind' k' cs bs c b0 :
  mvp_born_key Σ tg d cty (tInd ind u args) = Some (ind', k', cs, bs) ->
  mvp_bcontainer Σ ind' = Some (c, b0) -> In k' (mvp_bkeys Tf) ->
  #|map E (List.rev cs)| = #|bs| /\
  (forall p B, nth_error (map nb_type bs) p = Some B -> Box (nth p (map E (List.rev cs)) ∅ ∈ interp gt w junk B)) /\
  Box (interp g' w E (tInd ind u args) ≡
    iblock_original gt ind'.(inductive_mind) ind'.(inductive_ind) k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|bs| Bs (map E (List.rev cs)))) k'.2)
      (map (interp g' w E) (skipn c.(ind_npars) args))).
Proof.
  intros hbk hbc hinp.
  move: hbk. rw /mvp_born_key.
  destruct (eqb_spec ind.(inductive_mind) tg) as [_|hCt']; [discriminate|].
  destruct (mvp_bcontainer Σ ind) as [[c1 b1]|] eqn:hbc1; [|discriminate].
  destruct (_ && _ && _ && _) eqn:hcond; [|discriminate].
  destruct mvp_born_binders as [bs1|] eqn:hbb; [|discriminate].
  intros e. injection e as <- <- <- <-. fold (mvp_occ_captures_old Σ d (tInd ind u args)) in hinp, hbb |- *. fold (mvp_occ_captures Σ d (tInd ind u args)) in hinp, hbb |- *.
  rw hbc1 in hbc. injection hbc as -> ->.
  apply (born_tau_key_den_cs ind u args _ _ c _ hCt' hbc1 hbb); [|exact hinp].
  intros i. have hnpa : mvp_ind_npars Σ ind args = ind_npars c.
  { move: hbc1. rw /mvp_bcontainer /mvp_ind_npars. destruct lookup_global as [[|cd]|]; try discriminate.
    destruct nth_error; [|discriminate]. by intros e; injection e as -> _. }
  rw -hnpa. exact (proj2 (mvp_occ_captures_spec Σ d ind u args i)).
Qed.

Theorem born_tau_key :
  mvp_born_key_den_in Σ tg md (fun a b => Box (a ≡ b)) (interp g' w E) Tf d cty.
Proof.
  intros ind u args ind' k' cs bs c b0 hbk hbc hinp.
  destruct (born_tau_key_den _ _ _ _ _ _ _ _ _ hbk hbc (in_map fst _ _ hinp)) as [_ [csfit0 [eS]]].
  move: hbk. rw /mvp_born_key.
  destruct (eqb_spec ind.(inductive_mind) tg) as [_|hCt']; [discriminate|].
  destruct (mvp_bcontainer Σ ind) as [[c1 b1]|] eqn:hbc1; [|discriminate].
  destruct (_ && _ && _ && _) eqn:hcond; [|discriminate].
  destruct mvp_born_binders as [bs1|] eqn:hbb; [|discriminate].
  intros e. injection e as <- <- <- <-. fold (mvp_occ_captures_old Σ d (tInd ind u args)) in hinp, hbb. fold (mvp_occ_captures Σ d (tInd ind u args)) in hinp, hbb.
  rw hbc1 in hbc. injection hbc as -> ->.
  set (occ := mvp_occ_captures Σ d (tInd ind u args)).
  have eocc : occ = mvp_occ_captures Σ d (tInd ind u args) := eq_refl.
  destruct ind as [C b]. cbn [inductive_mind inductive_ind] in *.
  move: hbc1. rw /mvp_bcontainer /=. destruct (lookup_global Σ C) as [[|cdecl]|] eqn:hlk; try discriminate.
  destruct (nth_error (ind_bodies cdecl) b) as [b1|] eqn:hb; [|discriminate]. intros e; injection e as -> ->.
  set (k2 := map (mvp_abstract occ d) (firstn (ind_npars c) args)) in *.
  have hin : In (C, u, k2) (mvp_bkeys Tf) by (apply in_map_iff; exists (C, u, k2, bs1); exact (conj eq_refl hinp)).
  have hbcaps : mvp_bcaps Tf (C, u, k2) = bs1 := mvp_bcaps_nodup Tf _ _ hnd hinp.
  destruct (mvp_born_binders_nth _ _ _ _ hbb) as [hbl hbn]. rw List.length_rev in hbl.
  have hcmd : mvp_container Σ (C, u, k2) = Some c.
  { move: hcond => /andP [/andP [/andP [hic0 _] _] _]. apply mvp_container_lookup; [exact hlk|exact (mvp_icontainer_noletb _ hic0)]. }
  have cu := hk_cu _ _ hin hcmd. have instc := hk_inst _ _ hin hcmd. have dc := hk_decl _ _ hin hcmd.
  have capfree := hk_free _ _ hin hcmd. destruct (hk_args _ _ hin hcmd) as (ue & hue & hF2).
  have cert := hk_cert _ _ hin hcmd. have capscopies := fun b j => hk_caps _ _ b j hin hcmd.
  cbn [fst snd] in cu, instc, dc, hF2, cert, capscopies.
  rw hbcaps in capfree hF2 cert capscopies.
  move: hcond => /andP [/andP [/andP [hic hlen0] _] _].
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have count := ics_count _ hics. have hpar0 := ics_parameters _ hics.
  have ishc : iblock_shape c xpredT := mvp_icontainer_iblock_shape c xpredT hic.
  apply Nat.eqb_eq in hlen0.
  set (P := firstn (ind_npars c) args) in *.
  set (I := skipn (ind_npars c) args).
  have hsplit : args = P ++ I by rw /P /I firstn_skipn.
  set (m := #|bs1|).
  have hbl' : m = #|occ| := hbl.
  set (csv := map E (List.rev occ)).
  have csl : #|csv| = m by rw /csv length_map List.length_rev /m hbl.
  have ctl : #|map nb_type bs1| = m by rw length_map.
  assert (csfit : forall p B, nth_error (map nb_type bs1) p = Some B -> nth p csv ∅ ∈ interp gt w junk B).
  { intros p B hp. destruct (csfit0 p B hp) as [h]. exact h. }
  pose (Ecap := tau_cap_env gt mt v [] m Bs csv).
  pose (Ks := map (interp g' w Ecap) k2).
  have hlen : #|k2| = ind_npars c by rw /k2 length_map /P length_firstn; lia.
  have hKs : #|Ks| = ind_npars c by rw /Ks length_map.
  assert (fitK : pars_fit gt c (subst_instance_valuation u v) Ks).
  { exact (tau_key_pars_fit_any Σt wfr heq0 gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid m _ Bs csv
      ctl csl Bsl fit capfree csfit ue hue u cu c k2 count hF2). }
  set (J := #|ind_bodies md| + (mvp_base_in Σ (mvp_bkeys Tf) (C, u, k2) + b)).
  have hnth : nth_error (mvp_bcopy_idx (C, u, k2) c) b = Some J.
  { rw /mvp_bcopy_idx nth_error_map nth_error_seq.
    have := nth_error_Some_length hb. destruct (Nat.ltb_spec b #|ind_bodies c|); [|lia]. reflexivity. }
  assert (hpen : forall i, i < ind_npars c ->
     penv gt (subst_instance_valuation u v) c Ks i ≡ interp g' w Ecap (nth i (List.rev k2) (tRel 0))).
  { intros i hi. unfold penv, ptel.
    have hKl : #|Ks| = #|ind_params c| by rw hKs count.
    have hi' : i < #|ind_params c| by rw count.
    refine (trans (tenv_assumption_context gt _ c.(ind_params) junk Ks (bodies_assumption_context _ hpar0) hKl i hi') _).
    rw /Ks -map_rev.
    rw (nth_indep _ ∅ (interp g' w Ecap (tRel 0))); [rw length_map List.length_rev; lia|].
    rw (map_nth (interp g' w Ecap)). reflexivity. }
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| := consistent_instance_length instt.
  pose proof (tb := tau_icopies_corr gt hgt tg mt caps nopi sht C c xpredT v u [] cu utl _ m k2 _ Ks Bs csv
    hlen ctl csl Bsl capfree csfit hpen (xokf (C, u, k2)) (hk_xok (C, u, k2)) (nokf (C, u, k2)) (hk_nok (C, u, k2)) blk cert).
  pose (Is := map (interp g' w E) I).
  pose proof (e4 := tau_copy_realization Σt gt modeled wfr heq0 C c xpredT ishc tg mt xpredT sht dt φ v valid u (container_model_decl_z Σt gt modeled C c dc φ u instc v valid)
    [] instt caps nopi _ m Ks Bs csv capscopies csl hKs fitK Bsl fit b J Is tb hnth).
  constructor. refine (trans eS _). refine (trans (sym e4) _).
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  pose proof (h := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl d E J
    (map tRel (List.rev occ) ++ I) hγ).
  rw map_app map_map in h. apply sym.
  refine (trans _ (trans h _)); [|reflexivity].
  rw /mvp_born_ref -hinst -hnp. cbn [interp]. unfold g' at 1, tau_target_genv_at. cbn [g_ind inductive_mind inductive_ind]. rw eqb_refl. reflexivity.
Qed.

Theorem born_tau_norm t T : (exists E', Tf = (mvp_born_norm Σ tg md T d cty t).1 ++ E') ->
  interp g' w E t ≡ interp g' w E (mvp_born_norm Σ tg md T d cty t).2.
Proof.
  intros hpre.
  have h := mvp_born_norm_den_in Σ tg md (fun a b => Box (a ≡ b)) (fun x => box (eqS_refl x))
    (fun x y z h1 h2 => match h1, h2 with box e1, box e2 => box (trans e1 e2) end)
    (interp g' w E) (interp_tInd_cong g' w E) Tf d cty born_tau_key t T hpre.
  exact (match h with box e => e end).
Qed.

End BornTau.
End BornTau.
End ModelNestedBornTau.
