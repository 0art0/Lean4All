(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.SetModel.Core.SetTheory.
Require MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets.
Require MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp MetaRocq.SetModel.Core.ModelSound.
Require MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization.
Require MetaRocq.SetModel.Nested.ModelNestedIndexedRealization MetaRocq.SetModel.Nested.ModelNestedNewInd.
Require MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpXOracle.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornRealBwd.

Module ModelNestedBornPk.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelNestedIndexedRealization MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelNestedTau MetaRocq.SetModel.Nested.ModelNestedTauCopy MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornRealBwd.

Module ModelNestedBornPk (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornRealBwd.ModelNestedBornRealBwd Z C.
Import L Tau TauCopy TauGenv TauCorr TauSource.

(** * Run 145: key arguments with an extra argument predicate

    The born chain ([BornDen] ... [BornCert]) states [hk_args] with the
    TauSource argument arms [tau_arg_g]. Run 145 generalises it over an
    extra per-key argument predicate [P] (the born arities arm
    [born_aopen_arg] in [ModelNestedBornPkAr]), with the semantic property
    [born_pk_ok] it needs: bodyless parameters and membership of the
    argument, read in the key capture environment.  [P := born_pk_none]
    gives back the old statements ([born_kargs_of_key_args]). *)
Module BornPk.
Section BornPk.
Context {cf : checker_flags} {orc : mvp_orc}.

Definition born_pk_none (ui : Instance.t) (a : term) (p : context_decl) : Prop := False.

Definition born_kargs (Σt : global_env) (tg : kername) (mt : mutual_inductive_body) φ m capTs ue
  (P : Instance.t -> term -> context_decl -> Prop) ui args ps : Prop :=
  tau_key_argsg tg (fun ui a p => tau_arg_g Σt tg mt φ m capTs ue ui a p \/ P ui a p) ui args ps.

Definition born_pk_ok (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (v : valuation) (ut : Instance.t) (Bs : list ZFSet) (m : nat) (capTs : list term)
  (P : Instance.t -> term -> context_decl -> Prop) : SProp :=
  (forall cs, #|cs| = m ->
   (forall p B, nth_error capTs p = Some B -> nth p cs ∅ ∈ interp gt (subst_instance_valuation ut v) junk B) ->
   forall ui a p γ, P ui a p ->
   interp (tau_target_genv_at gt tg mt caps) (subst_instance_valuation ut v) (tau_cap_env gt mt v ut m Bs cs) a
   ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type)).

Definition born_pk_nb (P : Instance.t -> term -> context_decl -> Prop) : Prop :=
  forall ui a p, P ui a p -> p.(decl_body) = None.

Lemma born_pk_none_nb : born_pk_nb born_pk_none.
Proof. intros ? ? ? []. Qed.

Lemma born_pk_none_ok gt tg mt caps v ut Bs m capTs : born_pk_ok gt tg mt caps v ut Bs m capTs born_pk_none.
Proof. intros ? ? ? ? ? ? ? []. Qed.

Lemma tau_dargsf_impl tg (P Q : Instance.t -> term -> context_decl -> Prop) (hPQ : forall ui a p, P ui a p -> Q ui a p)
  ui prev args ps : tau_dargsf tg P ui prev args ps -> tau_dargsf tg Q ui prev args ps.
Proof.
  induction args as [|a args IH] in prev, ps |- *; destruct ps as [|p ps]; cbn; try (intros []; fail); [trivial|].
  intros (hb & ha & hs & h). exact (conj hb (conj (hPQ _ _ _ ha) (conj hs (IH _ _ h)))).
Qed.

Lemma born_kargs_impl Σt tg mt φ m capTs ue (P Q : Instance.t -> term -> context_decl -> Prop)
  (hPQ : forall ui a p, P ui a p -> Q ui a p) ui args ps :
  born_kargs Σt tg mt φ m capTs ue P ui args ps -> born_kargs Σt tg mt φ m capTs ue Q ui args ps.
Proof.
  have h : forall ui a p, tau_arg_g Σt tg mt φ m capTs ue ui a p \/ P ui a p -> tau_arg_g Σt tg mt φ m capTs ue ui a p \/ Q ui a p.
  { intros ui' a p [x|x]; [left; exact x|right; exact (hPQ _ _ _ x)]. }
  intros [x|x]; [left; exact (Forall2_impl x (h ui))|right; exact (tau_dargsf_impl tg _ _ h _ _ _ _ x)].
Qed.

Lemma born_kargs_of_key_args Σt tg mt φ m capTs ue P ui args ps :
  tau_key_args Σt tg mt φ m capTs ue ui args ps -> born_kargs Σt tg mt φ m capTs ue P ui args ps.
Proof.
  intros [x|x].
  - left. exact (Forall2_impl x (fun a p h => or_introl h)).
  - right. exact (tau_dargsf_impl tg _ _ (fun ui a p h => or_introl h) _ _ _ _ (tau_dargs_f _ _ _ _ _ _ _ _ _ _ _ x)).
Qed.
End BornPk.
End BornPk.
End ModelNestedBornPk.
End ModelNestedBornPk.

(* ---- run 212: host file ModelNestedBornCorrR.v ---- *)
(** * Run 137 (L6 item 8, bridge): the ranked born correspondence from
    per-key copy certificates.

    [born_blocks_corr_r] ([ModelNestedBornRealBwd.v]) asks, for every key
    [k] and every admissible capture [cs], the block-wise correspondence
    of the container of [k] with the target at the ranked link
    [blink_r (rk k)].  [tau_icopies_corr_l] ([ModelNestedTauCorr.v], run 137
    stage B) gives exactly that correspondence at ANY link [frec], from the
    decidable certificate [tau_icopies_certb_l lok], provided
    - [frec] contains the τ-image ([hfrec]): here the right disjunct of
      [blink_r], the target being read at [xpredT];
    - the born-link oracle [lok] is sound for [frec] ([hlok]).
    [born_blocks_corr_r_of_cert] packages this for a family of keys; the
    soundness of [lok] at the ranked link is its one semantic premise
    ([hk_lok], L6 field "born link"), everything else is the per-key data
    of [ModelNestedBornTau.born_tau_key].
    [born_copy_realization_of_cert] is then [born_copy_realization_r]: the
    [kx_real] shape (L6 item 10) for every key of the family.

    Nothing here is used by a gate.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICLiftSubst.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy NestedMvpInfer NestedMvpXOracle NestedMvpTarget ModelNestedBornRealBwd.
Import ModelNestedBornCorrR.ModelNestedBornPk.

Module ModelNestedBornCorrR (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornPk.ModelNestedBornPk Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import BornRealBwd.

Module BornCorrR.

Section CorrR.
Context {cf : checker_flags} (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body)
 (caps : nat -> nat) (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT)
 (v : valuation) (ut : Instance.t) (ut_length : #|ut| = #|abstract_instance mt.(ind_universes)|)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars))
 (blk : tau_block_okb tg mt = true).
Let g' := tau_target_genv_at gt tg mt caps.
Let wt := subst_instance_valuation ut v.
(** The family of keys. *)
Context (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (uc : K -> Instance.t) (closed_uc : forall k, closedu_instance 0 (uc k))
 (copies : K -> list nat) (m : K -> nat)
 (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp) (rk : K -> nat).
(** The syntactic data of a key: its arguments over the captures, the
    capture types, and the three oracles of its certificate. *)
Context (key capTs : K -> list term)
 (xokf : K -> list term -> term -> term -> term -> bool)
 (nokf : K -> list term -> term -> term -> bool)
 (lokf : K -> list term -> nat -> term -> term -> bool).
Hypothesis hk_key_length : forall k, #|key k| = (cmd k).(ind_npars).
Hypothesis hk_capTs_length : forall k, #|capTs k| = m k.
Hypothesis hk_cs_length : forall k cs, adm k cs -> #|cs| = m k.
Hypothesis hk_free : forall k, forallb (tau_free tg 0) (capTs k) = true.
Hypothesis hk_fit : forall k cs, adm k cs ->
  forall p B, nth_error (capTs k) p = Some B -> nth p cs ∅ ∈ interp gt wt junk B.
Hypothesis hk_Kf : forall k cs, adm k cs -> forall i, i < (cmd k).(ind_npars) ->
  penv gt (subst_instance_valuation (uc k) v) (cmd k) (Kf k cs) i ≡
  interp g' wt (tau_cap_env gt mt v ut (m k) Bs cs) (nth i (List.rev (key k)) (tRel 0)).
Hypothesis hk_xok : forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g' wt junk B) ->
  xokf k D X x A = true -> interp g' wt γ x ∈ interp g' wt γ A.
Hypothesis hk_nok : forall k D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' wt junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt wt mt Bs i) ->
  nokf k D t t' = true -> interp g' wt γ t ≡ interp g' wt γ t'.
Hypothesis hk_cert : forall k,
  tau_icopies_certb_l tg mt (kc k) (cmd k) (selc k) (uc k) (copies k) (m k) (key k) (capTs k)
    (xokf k) (nokf k) (lokf k) = true.
(** The one semantic premise: a born link certified by [lokf k] denotes the
    container of a key of smaller rank (or the τ-image of a body). *)
Hypothesis hk_lok : forall k cs, adm k cs ->
  forall fd q R Ec Et tc tt j it,
  tau_ienv_rel gt mt (cmd k) v (uc k) ut (m k) (Kf k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v ut fd Ec ->
  tau_field_okb tg mt (q + m k) R tt = true ->
  classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m k) tt = ik_rec j it ->
  tau_free tg (q + (cmd k).(ind_npars)) tc = true -> lokf k fd q tc tt = true ->
  blink_r gt tg mt xpredT v ut caps Bs K kc cmd selc uc copies m Kf adm rk k (rk k) j
    (map (interp gt wt Et) it) (interp gt (subst_instance_valuation (uc k) v) Ec tc).

Theorem born_blocks_corr_r_of_cert :
  born_blocks_corr_r gt tg mt xpredT v ut caps Bs K kc cmd selc uc copies m Kf adm rk.
Proof.
  intros k cs ad.
  refine (tau_icopies_corr_l gt hgt tg mt caps nopi sht (kc k) (cmd k) (selc k) v (uc k) ut (closed_uc k)
    ut_length (copies k) (m k) (key k) (capTs k) (Kf k cs) Bs cs (hk_key_length k) (hk_capTs_length k)
    (hk_cs_length k cs ad) Bs_length (hk_free k) (hk_fit k cs ad) (hk_Kf k cs ad)
    (xokf k) (hk_xok k) (nokf k) (hk_nok k) _ _ (lokf k) (hk_lok k cs ad) blk (hk_cert k)).
  intros j Is X e. right. left. split; [exact ttS|exact e].
Qed.

(** The realization (L6 item 10, [kx_real] shape): every copy of every key
    is, at an admissible capture, the container read at the key arguments. *)
Context (Σ : global_env) (modeled : realized_env_model Σ gt) {Σ0 : global_env} (wellformed : wf Σ0)
 (heq0 : Σ0.(universes) = Σ.(universes)) (declared_t : declared_minductive Σ tg mt)
 φ (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (Bs_fit : pars_fit gt mt wt Bs)
 (shc : forall k, iblock_shape (cmd k) (selc k))
 (instc : forall k, consistent_instance_ext (Σ,φ) (cmd k).(ind_universes) (uc k))
 (cm_c : forall k, container_model gt (kc k) (cmd k) (uc k) v)
 (caps_copies : forall k b j, nth_error (copies k) b = Some j -> caps j = m k)
 (adm_length : forall k cs, adm k cs -> #|cs| ≡ m k)
 (Kf_length : forall k cs, adm k cs -> #|Kf k cs| ≡ (cmd k).(ind_npars))
 (Kf_fit : forall k cs, adm k cs -> pars_fit gt (cmd k) (subst_instance_valuation (uc k) v) (Kf k cs)).

Theorem born_copy_realization_of_cert k cs b j Is : adm k cs -> nth_error (copies k) b = Some j ->
  tau_img gt tg mt xpredT caps ut v Bs j (cs ++ Is) ≡ iblock_original gt (kc k) b (uc k) v (Kf k cs) Is.
Proof.
  exact (born_copy_realization_r Σ gt modeled wellformed heq0 tg mt xpredT sht declared_t φ v valid ut instt
    caps nopi Bs Bs_length Bs_fit K kc cmd selc shc uc instc cm_c copies m caps_copies Kf adm adm_length
    Kf_length Kf_fit rk k cs b j Is born_blocks_corr_r_of_cert).
Qed.

End CorrR.
(** L6 item 7 (semantic half): the key family of a born table.  A capture
    is admissible when it has the length and the types of the captures;
    the container arguments are the key arguments read in the capture
    environment ([tau_cap_env]), as in [born_tau_key]. *)
Section BornFamily.
Context {cf : checker_flags} (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (v : valuation) (ut : Instance.t) (Bs : list ZFSet).
Context (K : Set) (key capTs : K -> list term).
Let g' := tau_target_genv_at gt tg mt caps.
Let wt := subst_instance_valuation ut v.

Definition born_fam_adm (k : K) (cs : list ZFSet) : SProp :=
  (#|cs| ≡ #|capTs k|) ∧ (forall p B, nth_error (capTs k) p = Some B -> nth p cs ∅ ∈ interp gt wt junk B).

Definition born_fam_Kf (k : K) (cs : list ZFSet) : list ZFSet :=
  map (interp g' wt (tau_cap_env gt mt v ut #|capTs k| Bs cs)) (key k).

Lemma born_fam_adm_length k cs : born_fam_adm k cs -> #|cs| = #|capTs k|.
Proof. intros h. exact (eqS_nat _ _ (fstS h)). Qed.

Lemma born_fam_adm_fit k cs : born_fam_adm k cs ->
  forall p B, nth_error (capTs k) p = Some B -> nth p cs ∅ ∈ interp gt wt junk B.
Proof. intros [_ f]. exact f. Qed.

Lemma born_fam_Kf_length k cs : #|born_fam_Kf k cs| = #|key k|.
Proof. by rw /born_fam_Kf length_map. Qed.

Lemma born_fam_Kf_key (cmd : K -> mutual_inductive_body) (uc : K -> Instance.t) k cs :
  assumption_context (cmd k).(ind_params) -> #|(cmd k).(ind_params)| = (cmd k).(ind_npars) ->
  #|key k| = (cmd k).(ind_npars) ->
  forall i, i < (cmd k).(ind_npars) ->
  penv gt (subst_instance_valuation (uc k) v) (cmd k) (born_fam_Kf k cs) i ≡
  interp g' wt (tau_cap_env gt mt v ut #|capTs k| Bs cs) (nth i (List.rev (key k)) (tRel 0)).
Proof.
  intros hpar count hkl i hi. unfold penv, ptel.
  have hKl : #|born_fam_Kf k cs| = #|ind_params (cmd k)| by rw born_fam_Kf_length hkl count.
  have hi' : i < #|ind_params (cmd k)| by rw count.
  refine (trans (tenv_assumption_context gt _ (cmd k).(ind_params) junk _ hpar hKl i hi') _).
  rw /born_fam_Kf -map_rev.
  rw (nth_indep _ ∅ (interp g' wt (tau_cap_env gt mt v ut #|capTs k| Bs cs) (tRel 0)));
    [rw length_map List.length_rev; lia|].
  rw (map_nth (interp g' wt (tau_cap_env gt mt v ut #|capTs k| Bs cs))). reflexivity.
Qed.
End BornFamily.

(** The realization at the key family of a born table: what remains are the
    per-key data of [born_tau_key] and the born-link premise [hk_lok]. *)
Section BornFamilyReal.
Context {cf : checker_flags} (Σ : global_env) {Σ0 : global_env} (wellformed : wf Σ0)
 (heq0 : Σ0.(universes) = Σ.(universes))
 (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body)
 (caps : nat -> nat) (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT)
 (modeled : realized_env_model Σ gt) (declared_t : declared_minductive Σ tg mt)
 φ (ut : Instance.t) (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars)) (Bs_fit : pars_fit gt mt (subst_instance_valuation ut v) Bs)
 (blk : tau_block_okb tg mt = true)
 {orc : NestedMvpInfer.mvp_orc} {hup : NestedMvpInfer.mvp_up_sound (global_constraints Σ)}.
Let g' := tau_target_genv_at gt tg mt caps.
Let wt := subst_instance_valuation ut v.
Context (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (shc : forall k, iblock_shape (cmd k) (selc k))
 (uc : K -> Instance.t) (closed_uc : forall k, closedu_instance 0 (uc k))
 (instc : forall k, consistent_instance_ext (Σ,φ) (cmd k).(ind_universes) (uc k))
 (cm_c : forall k, container_model gt (kc k) (cmd k) (uc k) v)
 (copies : K -> list nat) (rk : K -> nat) (key capTs : K -> list term)
 (xokf : K -> list term -> term -> term -> term -> bool)
 (nokf : K -> list term -> term -> term -> bool)
 (lokf : K -> list term -> nat -> term -> term -> bool).
Let m k := #|capTs k|.
Let adm := born_fam_adm gt v ut K capTs.
Let Kf := born_fam_Kf gt tg mt caps v ut Bs K key capTs.
Hypothesis hk_caps : forall k b j, nth_error (copies k) b = Some j -> caps j = m k.
Hypothesis hk_pasm : forall k, assumption_context (cmd k).(ind_params).
Hypothesis hk_count : forall k, #|(cmd k).(ind_params)| = (cmd k).(ind_npars).
Hypothesis hk_key_length : forall k, #|key k| = (cmd k).(ind_npars).
Hypothesis hk_free : forall k, forallb (tau_free tg 0) (capTs k) = true.
(** Run 145: the key arguments may also use an extra per-key argument
    predicate [Pk] (bodyless, with the membership [born_pk_ok]); the run 144
    statement is [Pk := fun _ => born_pk_none]. *)
Context (Pk : K -> Instance.t -> term -> context_decl -> Prop).
Hypothesis hk_pnb : forall k, BornPk.born_pk_nb (Pk k).
Hypothesis hk_pm : forall k, BornPk.born_pk_ok gt tg mt caps v ut Bs (m k) (capTs k) (Pk k).
Hypothesis hk_args : forall k, exists ue, NestedMvpInfer.mvp_ue_ok ue (global_ext_levels (Σ, φ)) /\
  BornPk.born_kargs Σ tg mt φ (m k) (capTs k) ue (Pk k) (uc k) (key k) (List.rev (cmd k).(ind_params)).
Hypothesis hk_xok : forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g' wt junk B) ->
  xokf k D X x A = true -> interp g' wt γ x ∈ interp g' wt γ A.
Hypothesis hk_nok : forall k D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' wt junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt wt mt Bs i) ->
  nokf k D t t' = true -> interp g' wt γ t ≡ interp g' wt γ t'.
Hypothesis hk_cert : forall k,
  tau_icopies_certb_l tg mt (kc k) (cmd k) (selc k) (uc k) (copies k) (m k) (key k) (capTs k)
    (xokf k) (nokf k) (lokf k) = true.
Hypothesis hk_lok : forall k cs, adm k cs ->
  forall fd q R Ec Et tc tt j it,
  tau_ienv_rel gt mt (cmd k) v (uc k) ut (m k) (Kf k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v ut fd Ec ->
  tau_field_okb tg mt (q + m k) R tt = true ->
  classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m k) tt = ik_rec j it ->
  tau_free tg (q + (cmd k).(ind_npars)) tc = true -> lokf k fd q tc tt = true ->
  blink_r gt tg mt xpredT v ut caps Bs K kc cmd selc uc copies m Kf adm rk k (rk k) j
    (map (interp gt wt Et) it) (interp gt (subst_instance_valuation (uc k) v) Ec tc).

Lemma born_fam_Kf_fit k cs : adm k cs -> pars_fit gt (cmd k) (subst_instance_valuation (uc k) v) (Kf k cs).
Proof.
  intros ad. destruct (hk_args k) as (ue & hue & ha).
  have hl := born_fam_adm_length gt v ut K capTs _ _ ad.
  have hf := born_fam_adm_fit gt v ut K capTs _ _ ad.
  refine (tau_key_pars_fit_anyg Σ gt tg mt caps sht modeled φ ut instt v (m k) (capTs k) Bs cs eq_refl hl Bs_length
    _ (uc k) (closed_uc k) _ _ (cmd k) (key k) (hk_count k) ha).
  - intros a p [h|h]; [exact (proj1 h)|exact (hk_pnb k _ _ _ h)].
  - intros a p γ [h|h].
    + exact (tau_arg_mem Σ wellformed heq0 gt hgt tg mt caps nopi sht modeled declared_t φ ut instt v valid
        (m k) (capTs k) Bs cs eq_refl hl Bs_length Bs_fit (hk_free k) hf ue hue (uc k) (closed_uc k) a p γ h).
    + exact (hk_pm k cs hl hf (uc k) a p γ h).
Qed.

Theorem born_fam_realization k cs b j Is : adm k cs -> nth_error (copies k) b = Some j ->
  tau_img gt tg mt xpredT caps ut v Bs j (cs ++ Is) ≡ iblock_original gt (kc k) b (uc k) v (Kf k cs) Is.
Proof.
  intros ad hb.
  refine (born_copy_realization_of_cert gt hgt tg mt caps nopi sht v ut (consistent_instance_length instt)
    Bs Bs_length blk K kc cmd selc uc closed_uc copies m Kf adm rk key capTs xokf nokf lokf hk_key_length
    (fun _ => eq_refl) (fun k cs ad => born_fam_adm_length gt v ut K capTs _ _ ad) hk_free
    (fun k cs ad => born_fam_adm_fit gt v ut K capTs _ _ ad)
    (fun k cs _ => born_fam_Kf_key gt tg mt caps v ut Bs K key capTs cmd uc k cs (hk_pasm k) (hk_count k) (hk_key_length k))
    hk_xok hk_nok hk_cert hk_lok Σ modeled wellformed heq0 declared_t φ valid instt Bs_fit shc instc cm_c
    hk_caps _ _ born_fam_Kf_fit k cs b j Is ad hb).
  - intros k0 cs0 ad0. rw (born_fam_adm_length gt v ut K capTs _ _ ad0). exact (eqS_refl _).
  - intros k0 cs0 _. rw /Kf born_fam_Kf_length hk_key_length. exact (eqS_refl _).
Qed.
End BornFamilyReal.

(** The ranked born-link oracle: a container-fixed field facing a target
    reference [j] is accepted when the key read off the container field
    ([bky], with its body and the expected target indices) has a smaller
    rank, [j] is its copy of that body, and the target indices are the
    expected ones.  The rank part of [blink_r] is then decided; what
    remains of [hk_lok] is the denotation of the key read off the
    container field ([hk_den], L6 field "born link"); it no longer
    mentions the target field. *)
(** The position of [j] in a list of indices. *)
Fixpoint born_pos (j : nat) (l : list nat) : option nat :=
  match l with [] => None | x :: l => if Nat.eqb j x then Some 0 else option_map S (born_pos j l) end.

Lemma born_pos_some j l b : born_pos j l = Some b -> nth_error l b = Some j.
Proof.
  induction l as [|x l IH] in b |- *; cbn; [discriminate|].
  destruct (Nat.eqb_spec j x) as [->|]; [intros e; injection e as <-; reflexivity|].
  destruct (born_pos j l) as [b0|]; cbn; [|discriminate]. intros e; injection e as <-. exact (IH _ eq_refl).
Qed.

Lemma born_pos_none j l : existsb (Nat.eqb j) l = true -> born_pos j l = None -> False.
Proof.
  induction l as [|x l IH]; cbn; [discriminate|].
  destruct (Nat.eqb_spec j x); [discriminate|]. cbn. intros h. destruct (born_pos j l); [discriminate|]. intros _. exact (IH h eq_refl).
Qed.

Section RankedLink.
Context {cf : checker_flags} (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (v : valuation) (ut : Instance.t) (Bs : list ZFSet).
Let wt := subst_instance_valuation ut v.
Context (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (uc : K -> Instance.t) (copies : K -> list nat) (m : K -> nat)
 (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp) (rk : K -> nat).

(** [bky k fd q tc]: the key, body and target indices read off the container
    field [tc] at depth [q] of a copy of [k]. *)
Context (bky : K -> list term -> nat -> term -> option (K * nat * list term)).
(** Run 139 (D138-1): a key may also link to its own copies (at another
    admissible capture), provided the decidable [born_gselfb] holds; such
    links are the copy's own recursion, not a rank step.  [keqb] decides
    key equality. *)
Context (keqb : K -> K -> bool) (keqb_spec : forall a b, keqb a b = true -> a = b).

Definition born_lok (k : K) (fd : list term) (q : nat) (tc tt : term) : bool :=
  match classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m k) tt with
  | ik_rec j it =>
    match bky k fd q tc with
    | Some (k', b', itx) =>
      if (rk k' <? rk k) || (keqb k' k && born_gselfb tg mt xpredT K kc cmd selc copies m k)
      then if nth_error (copies k') b' == Some j then it == itx else false else false
    | None => false
    end
  | _ => false
  end.

Hypothesis hk_den : forall k cs, adm k cs ->
  forall fd q R Ec Et tc k' b' itx,
  tau_ienv_rel gt mt (cmd k) v (uc k) ut (m k) (Kf k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v ut fd Ec ->
  classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
  tau_free tg (q + (cmd k).(ind_npars)) tc = true -> bky k fd q tc = Some (k', b', itx) ->
  forallb (tau_noR R) itx = true ->
  exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
    adm k' cs' ∧ (map (interp gt wt Et) itx ≡ cs' ++ Is' ∧
    interp gt (subst_instance_valuation (uc k) v) Ec tc ≡ iblock_original gt (kc k') b' (uc k') v (Kf k' cs') Is'))).

Lemma born_lok_sound k cs : adm k cs ->
  forall fd q R Ec Et tc tt j it,
  tau_ienv_rel gt mt (cmd k) v (uc k) ut (m k) (Kf k cs) Bs cs q R Ec Et -> #|fd| = q ->
  tau_fd_inv gt tg mt caps v ut fd Ec ->
  tau_field_okb tg mt (q + m k) R tt = true ->
  classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m k) tt = ik_rec j it ->
  tau_free tg (q + (cmd k).(ind_npars)) tc = true -> born_lok k fd q tc tt = true ->
  blink_r gt tg mt xpredT v ut caps Bs K kc cmd selc uc copies m Kf adm rk k (rk k) j
    (map (interp gt wt Et) it) (interp gt (subst_instance_valuation (uc k) v) Ec tc).
Proof.
  intros ad fd q R Ec Et tc tt j it rel fl fi ok kc0 kt0 fr lk.
  move: lk. rw /born_lok kt0.
  destruct (bky k fd q tc) as [[[k' b'] itx]|] eqn:hb; [|discriminate].
  destruct ((rk k' <? rk k) || (keqb k' k && born_gselfb tg mt xpredT K kc cmd selc copies m k)) eqn:hg;
    [|discriminate].
  destruct (eqb_spec (nth_error (copies k') b') (Some j)) as [hb'|]; [|discriminate].
  destruct (eqb_spec it itx) as [<-|]; [intros _|discriminate].
  have hnoR : forallb (tau_noR R) it = true.
  { apply andb_prop in ok as [noR _]. destruct (classify_irec_spec _ _ _ _ _ _ _ _ kt0) as [ett _]. subst tt.
    apply forallb_forall. intros t hin. exact (tau_noR_ind R _ _ _ t noR (in_or_app _ _ _ (or_intror hin))). }
  destruct (hk_den k cs ad fd q R Ec Et tc k' b' it rel fl fi kc0 fr hb hnoR) as [cs' [Is' [a' [eI eX]]]].
  destruct (rk k' <? rk k) eqn:hr; cbn [orb] in hg.
  - apply Nat.ltb_lt in hr.
    left. exists k'. exists b'. exists cs'. exists Is'.
    split; [|split; [|split; [exact a'|split; [exact eI|exact eX]]]].
    + replace (S (rk k') - rk k) with 0 by lia. exact (eqS_refl _).
    + rw /icopy_rel hb' Nat.eqb_refl. exact ttS.
  - apply andb_prop in hg as [hkq hgs].
    have ek := keqb_spec _ _ hkq. subst k'.
    right. right. rw hgs. split; [exact ttS|].
    exists b'. exists cs'. exists Is'.
    split; [|split; [exact a'|split; [exact eI|exact eX]]].
    rw /icopy_rel hb' Nat.eqb_refl. exact ttS.
Qed.
End RankedLink.

End BornCorrR.
End ModelNestedBornCorrR.
