(* Distributed under the terms of the MIT license. *)
(** * The born group on the model side, part 2 (run 237)

    Continues [ModelNestedBornJoint.v] (run 236):
    - G2 ([born_orig_cstep], [born_group_orig_step]): the original-node
      bridge.  A member of the born inductive of a group is, after one
      τ step of the original body, a constructor of the born declaration
      read as a container, whose recursive fields are again members and
      whose born-linked fields carry their τ point ([jlinks]).
    - G1 ([group_kcont_agree], [group_real_T]): a later step whose key
      containers are those of a group (same names and instances, parameters
      equal to the group's at a parameter map [β], captures through [σ])
      reads the group's realization.
    - The four-case link [blink_rg] (the ranked link [blink_r] plus a
      group link between keys of one strongly connected set [inS]) and the
      group version of the backward realization [born_copy_bwd_rg].

    Nothing here is used by a gate.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelWfRec ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedBornTau ModelNestedBornReal ModelNestedBornRealBwd
  ModelNestedBornCorrR ModelNestedBornJoint.

Module ModelNestedBornGroupBwd (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornJoint.ModelNestedBornJoint Z C.
Import L.
Import Tau.
Import TauCopy.
Import BornReal.
Import TauGenv.
Set Default Goal Selector "!".

(** * G2: the original-node bridge.

    The born declaration [cmd] (name [kn], all bodies selected) is read as
    a container whose "copies" are the original bodies of the translated
    block [mt] ([seq 0 nb]: body [b] is its own copy, no capture).  The
    τ relation is the one of the frozen snapshot [gt]; one τ step is moved
    to the current genv [g] by [tstep] (the snapshot and [g] agree on the
    fixed fields and parameters of [mt]: a hypothesis, discharged where the
    agreement of the two genvs is known).  The field correspondence
    [corr] (born declaration vs original bodies, links [frec]) is the
    per-step certificate, taken as a hypothesis. *)
Section OrigBridge.
Context {cf : checker_flags} (g gt : genv) (kn : kername) (cmd : mutual_inductive_body)
 (shc : iblock_shape cmd xpredT)
 (tg : kername) (mt : mutual_inductive_body) (sht : iblock_shape mt xpredT)
 (caps : nat -> nat) (nb : nat) (caps0 : forall j, j < nb -> caps j = 0)
 (u : Instance.t) (v : valuation) (Ks Bs : list ZFSet)
 (frec : nat -> list ZFSet -> ZFSet -> SProp).
Let trelt := tau_rel gt tg mt xpredT caps u v Bs.

Context
 (tstep : forall P p, tau_operator gt tg mt xpredT caps u v Bs P p -> tau_operator g tg mt xpredT caps u v Bs P p)
 (hfrec : forall j Is a a' X, frec j Is X -> trelt (j,(Is,(a,a'))) -> a' ∈ X)
 (corr : TauCopy.bblocks_corr g kn cmd xpredT tg mt xpredT v u u (seq 0 nb) 0 Ks Bs [] frec).

Lemma seq0_nth b j : nth_error (seq 0 nb) b = Some j -> j = b /\ b < nb.
Proof.
 intro e. have lt : b < #|seq 0 nb| by (apply nth_error_Some; rw e; discriminate).
 rw length_seq in lt. rw nth_error_seq in e. destruct (Nat.ltb_spec b nb) as [l|l]; [|lia].
 injection e as <-. split; [lia|exact l].
Qed.

(** The τ point of a linked node. *)
Definition orig_qn (j : nat) (Is : list ZFSet) (a' : ZFSet) : SProp := exS ZFSet (fun x => trelt (j,(Is,(x,a')))).

(** One τ step of an original node, read as a step of the born
    declaration ([joint_cstep]: the container decomposition; recursive
    fields satisfy any [Pc] that holds at the τ points of the original
    bodies; born-linked fields at their τ point). *)
Theorem born_orig_cstep (Pc : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall b Is a a', b < nb -> trelt (b,(Is,(a,a'))) -> Pc (b,(Is,a'))) ->
 forall b Is x y, b < nb -> trelt (b,(Is,(x,y))) ->
 joint_cstep g kn cmd xpredT tg mt xpredT v u 0 Ks frec Pc orig_qn b b Is y.
Proof.
 intros hpc b Is x y lt r.
 have st := tstep _ _ (nested_lfp_unfold _ (tau_operator_mono gt tg mt xpredT caps u v Bs) _ r).
 refine (bkey_joint_step g kn cmd xpredT shc tg mt xpredT sht v u u caps (seq 0 nb) 0 Ks Bs [] _ eq_refl frec
   trelt Pc orig_qn _ hfrec _ corr b Is x y b Is st _ (eqS_refl _)).
 - intros b0 j0 e. destruct (seq0_nth b0 j0 e) as [-> l]. exact (caps0 b0 l).
 - intros j0 Is0 a a' h b0 Is1 e eI. destruct (seq0_nth b0 j0 e) as [-> l].
   exact (hpc b0 Is1 a a' l (transpS (fun l => trelt (b0,(l,(a,a')))) eI h)).
 - intros j0 Is0 a a' h. exists a. exact h.
 - rw nth_error_seq. destruct (Nat.ltb_spec b nb) as [_|l]; [reflexivity|lia].
Qed.

(** Membership form (G2), through the alias of the born name
    ([born_group_field] part 1) and the introduction rule [tintro] of the
    τ-image of the snapshot. *)
Context (alias : forall j u' v' a, j < nb -> g.(g_ind) (mkInd kn j) u' v' a ≡ tau_ind gt tg mt caps j u' v' a)
 (Bs_length : #|Bs| = mt.(ind_npars))
 (tintro : forall j I x y, trelt (j,(I,(x,y))) -> y ∈ tau_img gt tg mt xpredT caps u v Bs j I).

Lemma orig_ind_img j Is : j < nb -> g.(g_ind) (mkInd kn j) u v (Bs ++ Is) ≡ tau_img gt tg mt xpredT caps u v Bs j Is.
Proof.
 intro lt. refine (trans (alias j u v _ lt) _). unfold tau_ind. rw -Bs_length firstn_app_len skipn_app_len. reflexivity.
Qed.

Definition orig_mem (p : nat * (list ZFSet * ZFSet)) : SProp :=
 p.2.2 ∈ g.(g_ind) (mkInd kn p.1) u v (Bs ++ p.2.1).

Theorem born_orig_step b Is y : b < nb -> y ∈ g.(g_ind) (mkInd kn b) u v (Bs ++ Is) ->
 joint_cstep g kn cmd xpredT tg mt xpredT v u 0 Ks frec orig_mem orig_qn b b Is y.
Proof.
 intros lt h. have h' := transpS (fun X => y ∈ X) (orig_ind_img b Is lt) h.
 destruct (timg_elim_sep gt tg mt xpredT caps u v Bs b Is y h') as [x r].
 refine (born_orig_cstep orig_mem _ b Is x y lt r).
 intros b0 Is0 a a' l r0. unfold orig_mem; cbn.
 exact (transpS (fun X => a' ∈ X) (sym (orig_ind_img b0 Is0 l)) (tintro _ _ _ _ r0)).
Qed.

Corollary born_orig_iblock b Is y : b < nb -> y ∈ g.(g_ind) (mkInd kn b) u v (Bs ++ Is) ->
 iblock_operator g kn cmd xpredT u v Ks orig_mem (b,(Is,y)).
Proof.
 intros lt h. exact (joint_cstep_iblock g kn cmd xpredT tg mt xpredT v u 0 Ks frec orig_mem orig_qn b b Is y
   (born_orig_step b Is y lt h)).
Qed.
End OrigBridge.

(** G2 for a born group of the fold: the alias is the group's field. The
    born declaration [cmd] of [bgr_kn G] (not stored in the record), its
    shape, the step transport [tstep], the original field correspondence
    [corr] and [tintro] are per-use-site hypotheses. *)
Theorem born_group_orig_step {cf : checker_flags} (P : kername -> bool) (g : genv) (G : born_group P g)
 (cmd : mutual_inductive_body) (shc : iblock_shape cmd xpredT) (sht : iblock_shape (bgr_mt G) xpredT)
 (caps0 : forall j, j < bgr_nb G -> bgr_caps G j = 0)
 (u : Instance.t) (v : valuation) (Ks Bs : list ZFSet) (frec : nat -> list ZFSet -> ZFSet -> SProp)
 (tstep : forall P p, tau_operator (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs P p ->
    tau_operator g (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs P p)
 (hfrec : forall j Is a a' X, frec j Is X ->
    tau_rel (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs (j,(Is,(a,a'))) -> a' ∈ X)
 (corr : TauCopy.bblocks_corr g (bgr_kn G) cmd xpredT (bgr_tg G) (bgr_mt G) xpredT v u u (seq 0 (bgr_nb G)) 0 Ks Bs [] frec)
 (Bs_length : #|Bs| = (bgr_mt G).(ind_npars))
 (tintro : forall j I x y, tau_rel (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs (j,(I,(x,y))) ->
    y ∈ tau_img (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs j I)
 (b : nat) (Is : list ZFSet) (y : ZFSet) :
 b < bgr_nb G -> y ∈ g.(g_ind) (mkInd (bgr_kn G) b) u v (Bs ++ Is) ->
 iblock_operator g (bgr_kn G) cmd xpredT u v Ks (orig_mem g (bgr_kn G) u v Bs) (b,(Is,y)).
Proof.
 intros lt h. destruct (bgr_field P g G) as [al _].
 exact (born_orig_iblock g (bgr_gt G) (bgr_kn G) cmd shc (bgr_tg G) (bgr_mt G) sht (bgr_caps G) (bgr_nb G) caps0
   u v Ks Bs frec tstep hfrec corr al Bs_length tintro b Is y lt h).
Qed.

(** * Monotonicity of the field correspondence in its link [frec]. *)
Section CorrMono.
Context {cf : checker_flags} (g : genv) (kc : kername) (cmd : mutual_inductive_body) (selc : nat -> bool)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (v : valuation) (uc ut : Instance.t)
 (copies : list nat) (m : nat) (Ks Bs cs : list ZFSet) (f1 f2 : nat -> list ZFSet -> ZFSet -> SProp)
 (sub : forall j Is X, f1 j Is X -> f2 j Is X).

Lemma bfields_corr_frec_mono q Tc Tt ic it Ec Et :
 TauCopy.bfields_corr g kc cmd selc kt mt selt v uc ut copies m cs f1 q Tc Tt ic it Ec Et ->
 TauCopy.bfields_corr g kc cmd selc kt mt selt v uc ut copies m cs f2 q Tc Tt ic it Ec Et.
Proof.
 revert q Tt Ec Et. induction Tc as [|c Tc IH]; intros q [|t Tt] Ec Et h; cbn in h |- *; try exact h.
 destruct h as [h1 h2]. split.
 - unfold TauCopy.bfield_corr in h1 |- *.
   destruct (classify_ifield kc selc _ _ q _) eqn:e1; destruct (classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) t.(decl_type)) eqn:e2;
     first [exact h1 | exact (sub _ _ _ h1) | destruct h1].
 - intros a a' l. exact (IH _ _ _ _ (h2 a a' l)).
Qed.

Lemma bctors_corr_frec_mono Cc Ct :
 TauCopy.bctors_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs f1 Cc Ct ->
 TauCopy.bctors_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs f2 Cc Ct.
Proof.
 revert Ct. induction Cc as [|c Cc IH]; intros [|t Ct] h; cbn in h |- *; try exact h.
 destruct h as [[h1 [h2 [h3 h4]]] h5]. split; [|exact (IH _ h5)].
 split; [exact h1|split; [exact h2|split; [exact h3|exact (bfields_corr_frec_mono _ _ _ _ _ _ _ h4)]]].
Qed.

Lemma bblocks_corr_frec_mono :
 TauCopy.bblocks_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs f1 ->
 TauCopy.bblocks_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs f2.
Proof.
 intros h b j e. have hb := h b j e. revert hb.
 destruct (selc b && selt j); [|exact (fun x => x)].
 destruct (nth_error cmd.(ind_bodies) b); [|exact (fun x => x)].
 destruct (nth_error mt.(ind_bodies) j); [|exact (fun x => x)].
 exact (bctors_corr_frec_mono _ _).
Qed.
End CorrMono.

(** * G1: cross-step agreement.

    A later born step [T] (keys [KT], containers [kcT], instances [ucT],
    copies [copiesT], parameters [KfT], admissible captures [admT]) and a
    group [G] of the fold.  The key map [ρ] sends a key of [T] either to a
    key of [G] ([Some k']) or to the original born declaration [bgr_kn G]
    itself ([None], the key resolution that run 233 measured missing for
    the link 19 → 26).  The argument maps: [β k cs] are the parameters of
    [G]'s translated block, [σ k cs] the captures of [G]'s key; [π k] maps the target body of a copy of [k] (in
    [T]'s block) to the target body of the same container body in [G]'s
    block (run 235: typing 25 ↦ convSpec0 2).  The
    agreement hypotheses are equalities a syntactic check can later
    establish: the names, instances and copy lists coincide, and the
    parameters of the container of [k] are those of [ρ k] at the
    instantiated parameters [β] and reindexed captures [σ]. *)
Section GroupAgree.
Context {cf : checker_flags} (P : kername -> bool) (g : genv) (G : born_group P g)
 (KT : Set) (kcT : KT -> kername) (ucT : KT -> Instance.t) (copiesT : KT -> list nat)
 (KfT : KT -> list ZFSet -> list ZFSet) (admT : KT -> list ZFSet -> SProp)
 (v : valuation) (uG : Instance.t)
 (ρ : KT -> option (bgr_K G)) (π : KT -> nat -> nat) (β σ : KT -> list ZFSet -> list ZFSet).

Definition gkey_names (k : KT) : Prop :=
 match ρ k with
 | Some k' => kcT k = bgr_kc G k' /\ ucT k = bgr_uc G k' /\
    forall b j, nth_error (copiesT k) b = Some j -> nth_error (bgr_copies G k') b = Some (π k j)
 | None => kcT k = bgr_kn G /\ ucT k = uG /\ forall b j, nth_error (copiesT k) b = Some j -> π k j = b /\ b < bgr_nb G
 end.
Definition gkey_args (k : KT) (cs : list ZFSet) : SProp :=
 match ρ k with
 | Some k' => (KfT k cs ≡ bgr_Kf G v uG (β k cs) k' (σ k cs)) ∧ bgr_adm G v uG k' (σ k cs)
 | None => (KfT k cs ≡ β k cs) ∧ (σ k cs ≡ [])
 end.

(** (a) The container of a key of [T] is the container of its image. *)
Theorem group_kcont_agree k k' cs b Is : ρ k = Some k' -> gkey_names k -> gkey_args k cs ->
 kcont g v KT kcT ucT KfT k cs b Is ≡
 kcont g v (bgr_K G) (bgr_kc G) (bgr_uc G) (bgr_Kf G v uG (β k cs)) k' (σ k cs) b Is.
Proof.
 intros e. unfold gkey_names, gkey_args. rw e. intros [ek [eu _]] [ef _].
 unfold kcont, iblock_original. rw ek eu. exact (transpS (fun l => g_ind g _ _ v (KfT k cs ++ Is) ≡ g_ind g _ _ v (l ++ Is)) ef (eqS_refl _)).
Qed.

(** (b) The realization of [T]'s containers read from [G]: the snapshot
    τ-image of [G]'s block at [(β, σ)] is the container of [T]'s key. *)
Context (φ : universes_decl)
 (instG : consistent_instance_ext (bgr_Σ G, φ) (bgr_mt G).(ind_universes) uG)
 (satG : satisfies v (global_ext_constraints (bgr_Σ G, φ)))
 (β_length : forall k cs, admT k cs -> #|β k cs| = (bgr_mt G).(ind_npars))
 (β_fit : forall k cs, admT k cs -> pars_fit (bgr_gt G) (bgr_mt G) (subst_instance_valuation uG v) (β k cs)).

Theorem group_real_T k cs b j Is : gkey_names k -> gkey_args k cs -> admT k cs -> nth_error (copiesT k) b = Some j ->
 tau_img (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) uG v (β k cs) (π k j) (σ k cs ++ Is) ≡
 kcont g v KT kcT ucT KfT k cs b Is.
Proof.
 intros hn ha ad eb. destruct (bgr_field P g G) as [al re].
 destruct (ρ k) as [k'|] eqn:e.
 - have ag := group_kcont_agree k k' cs b Is e hn ha.
   unfold gkey_names, gkey_args in hn, ha. rw e in hn ha. destruct hn as [_ [_ ec]]. destruct ha as [_ ad'].
   have eb' := ec b j eb.
   exact (trans (re φ uG v instG satG (β k cs) (β_length k cs ad) (β_fit k cs ad) k' (σ k cs) b (π k j) Is ad' eb') (sym ag)).
 - unfold gkey_names, gkey_args in hn, ha. rw e in hn ha. destruct hn as [ek [eu ec]]. destruct ha as [ef es].
   destruct (ec b j eb) as [ep lt]. rw ep.
   unfold kcont, iblock_original. rw ek eu.
   refine (transpS (fun l => _ ≡ g_ind g _ _ v (l ++ Is)) (sym ef) _).
   refine (transpS (fun l => tau_img _ _ _ _ _ _ _ _ b (l ++ Is) ≡ _) (sym es) _). cbn [app].
   refine (trans _ (sym (al b uG v (β k cs ++ Is) lt))). unfold tau_ind.
   rw -(β_length k cs ad) firstn_app_len skipn_app_len. reflexivity.
Qed.
End GroupAgree.

(** * The four-case link.

    [blink_rg] adds to the ranked link [blink_r] a group arm: inside a
    strongly connected set of keys [inS] (one rank), a born field may point
    to the container of any key of the set, at any admissible capture.  The
    existing [blink_r] and its theorems are unchanged. *)
Section LinkG.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
 (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet)
 (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (uc : K -> Instance.t) (copies : K -> list nat) (m : K -> nat)
 (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp) (rk : K -> nat) (inS : K -> bool).
Let timg := tau_img g kt mt selt caps ut v Bs.
Let blink := BornRealBwd.blink_r g kt mt selt v ut caps Bs K kc cmd selc uc copies m Kf adm rk.

Definition blink_group (k0 : K) (j : nat) (Is : list ZFSet) (X : ZFSet) : SProp :=
 (if inS k0 then TrueS else FalseS) ∧
 exS K (fun k' => exS nat (fun b' => exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   (if inS k' then TrueS else FalseS) ∧ (icopy_rel (copies k') b' j ∧ (adm k' cs' ∧ (Is ≡ cs' ++ Is' ∧
   X ≡ iblock_original g (kc k') b' (uc k') v (Kf k' cs') Is'))))))).

Definition blink_rg (k0 : K) (n j : nat) (Is : list ZFSet) (X : ZFSet) : SProp :=
 blink k0 n j Is X ∨ blink_group k0 j Is X.

Lemma blink_r_rg k0 n j Is X : blink k0 n j Is X -> blink_rg k0 n j Is X.
Proof. intro h. left. exact h. Qed.

Definition born_blocks_corr_rg : SProp := forall k cs (h : adm k cs),
 TauCopy.bblocks_corr g (kc k) (cmd k) (selc k) kt mt selt v (uc k) ut (copies k) (m k) (Kf k cs) Bs cs (blink_rg k (rk k)).

(** The old certificate implies the new one. *)
Theorem born_blocks_corr_r_rg :
 BornRealBwd.born_blocks_corr_r g kt mt selt v ut caps Bs K kc cmd selc uc copies m Kf adm rk -> born_blocks_corr_rg.
Proof.
 intros h k cs ad. exact (bblocks_corr_frec_mono g (kc k) (cmd k) (selc k) kt mt selt v (uc k) ut (copies k) (m k) (Kf k cs) Bs cs
   _ _ (blink_r_rg k (rk k)) (h k cs ad)).
Qed.

(** * The group arm, resolved by the group's own realization.

    [group_real_S]: every key of the set reads, through its copies, the
    τ-image of the target ([Is ≡ cs' ++ Is']).  Under it, a group link is
    a link of the second arm of [blink_r]. *)
Definition group_real_S : SProp := forall k' cs' b' j Is', (if inS k' then TrueS else FalseS) -> adm k' cs' ->
 nth_error (copies k') b' = Some j ->
 (if selt j then TrueS else FalseS) ∧ timg j (cs' ++ Is') ≡ iblock_original g (kc k') b' (uc k') v (Kf k' cs') Is'.

Lemma blink_rg_r k0 n j Is X : group_real_S -> blink_rg k0 n j Is X -> blink k0 n j Is X.
Proof.
 intros hr [h|[_ [k' [b' [cs' [Is' [ik [cr [ad [ei ex]]]]]]]]]]; [exact h|].
 refine (icopy_rel_elim (copies k') b' j _ cr (fun eb => _)).
 destruct (hr k' cs' b' j Is' ik ad eb) as [sj er].
 right. left. split; [exact sj|]. refine (trans ex (sym _)).
 exact (transpS (fun l => timg j l ≡ _) (sym ei) er).
Qed.

Theorem born_blocks_corr_rg_r : group_real_S -> born_blocks_corr_rg ->
 BornRealBwd.born_blocks_corr_r g kt mt selt v ut caps Bs K kc cmd selc uc copies m Kf adm rk.
Proof.
 intros hr h k cs ad. exact (bblocks_corr_frec_mono g (kc k) (cmd k) (selc k) kt mt selt v (uc k) ut (copies k) (m k) (Kf k cs) Bs cs
   _ _ (fun j Is X => blink_rg_r k (rk k) j Is X hr) (h k cs ad)).
Qed.
End LinkG.

(** * The group version of the backward realization.

    Over the four-case certificate [born_blocks_corr_rg], given the
    realization of the keys of the set ([group_real_S], discharged from a
    group of the fold by [group_real_S_of_G] below), every key's container
    is included in the τ-image of its copy.  Proved by reduction to the
    existing [born_copy_bwd_r] (whose statement is unchanged). *)
Section JointRG.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (sht : iblock_shape mt selt)
 (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (ut : Instance.t) (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars))
 (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs)
 (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (shc : forall k, iblock_shape (cmd k) (selc k))
 (uc : K -> Instance.t) (instc : forall k, consistent_instance_ext (Σ,φ) (cmd k).(ind_universes) (uc k))
 (cm_c : forall k, container_model g (kc k) (cmd k) (uc k) v)
 (copies : K -> list nat) (m : K -> nat)
 (caps_copies : forall k b j, nth_error (copies k) b = Some j -> caps j = m k)
 (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp)
 (adm_length : forall k cs, adm k cs -> #|cs| ≡ m k)
 (Kf_length : forall k cs, adm k cs -> #|Kf k cs| ≡ (cmd k).(ind_npars))
 (Kf_fit : forall k cs, adm k cs -> pars_fit g (cmd k) (subst_instance_valuation (uc k) v) (Kf k cs))
 (rk : K -> nat).
Context (inS : K -> bool).

Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.

Theorem born_copy_bwd_rg :
 born_blocks_corr_rg g kt mt selt v ut caps Bs K kc cmd selc uc copies m Kf adm rk inS ->
 group_real_S g kt mt selt v ut caps Bs K kc uc copies Kf adm inS ->
 forall n k, rk k < n -> forall cs b j Is y, adm k cs ->
 nth_error (copies k) b = Some j -> y ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is ->
 exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros corr hr. exact (BornRealBwd.born_copy_bwd_r Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt
   caps nopi Bs Bs_length K kc cmd selc shc uc instc cm_c copies m caps_copies Kf adm adm_length Kf_length Kf_fit rk
   (born_blocks_corr_rg_r g kt mt selt v ut caps Bs K kc cmd selc uc copies m Kf adm rk inS hr corr)).
Qed.

Theorem born_copy_realization_rg k cs b j Is :
 born_blocks_corr_rg g kt mt selt v ut caps Bs K kc cmd selc uc copies m Kf adm rk inS ->
 group_real_S g kt mt selt v ut caps Bs K kc uc copies Kf adm inS -> adm k cs ->
 nth_error (copies k) b = Some j -> timg j (cs ++ Is) ≡ iblock_original g (kc k) b (uc k) v (Kf k cs) Is.
Proof.
 intros corr hr. exact (BornRealBwd.born_copy_realization_r Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt
   caps nopi Bs Bs_length Bs_fit K kc cmd selc shc uc instc cm_c copies m caps_copies Kf adm adm_length Kf_length Kf_fit rk k cs b j Is
   (born_blocks_corr_rg_r g kt mt selt v ut caps Bs K kc cmd selc uc copies m Kf adm rk inS hr corr)).
Qed.
End JointRG.

(** * τ simulation between two translated blocks.

    [Θ j1 I1 j2 I2] relates points of the τ relation of block 1 to points
    of block 2 (here: the later step [T] and the snapshot of a group [G],
    related by the copy index and the reindexed captures).  A one-step
    simulation gives the inclusion of the τ-images; both directions give
    their equality. *)
Section TauSim.
Context {cf : checker_flags} (g1 : genv) (k1 : kername) (m1 : mutual_inductive_body) (s1 : nat -> bool) (c1 : nat -> nat)
 (u1 : Instance.t) (v1 : valuation) (A1 : list ZFSet)
 (g2 : genv) (k2 : kername) (m2 : mutual_inductive_body) (s2 : nat -> bool) (c2 : nat -> nat)
 (u2 : Instance.t) (v2 : valuation) (A2 : list ZFSet)
 (Θ : nat -> list ZFSet -> nat -> list ZFSet -> SProp).
Let R1 := tau_rel g1 k1 m1 s1 c1 u1 v1 A1.
Let R2 := tau_rel g2 k2 m2 s2 c2 u2 v2 A2.

Definition sim_target (p : tau_point) : SProp :=
 forall j2 I2, Θ p.1 p.2.1 j2 I2 -> exS ZFSet (fun x2 => R2 (j2,(I2,(x2,p.2.2.2)))).

Definition tau_sim_step : SProp :=
 nested_le (tau_operator g1 k1 m1 s1 c1 u1 v1 A1 (fun p => R1 p ∧ sim_target p)) sim_target.

Theorem tau_rel_sim : tau_sim_step -> forall p, R1 p -> sim_target p.
Proof. intro st. exact (nested_lfp_ind _ (tau_operator_mono g1 k1 m1 s1 c1 u1 v1 A1) sim_target st). Qed.

Theorem tau_img_sim (tintro2 : forall j I x y, R2 (j,(I,(x,y))) -> y ∈ tau_img g2 k2 m2 s2 c2 u2 v2 A2 j I) :
 tau_sim_step -> forall j1 I1 j2 I2, Θ j1 I1 j2 I2 ->
 forall y, y ∈ tau_img g1 k1 m1 s1 c1 u1 v1 A1 j1 I1 -> y ∈ tau_img g2 k2 m2 s2 c2 u2 v2 A2 j2 I2.
Proof.
 intros st j1 I1 j2 I2 th y h. destruct (timg_elim_sep g1 k1 m1 s1 c1 u1 v1 A1 j1 I1 y h) as [x r].
 destruct (tau_rel_sim st _ r j2 I2 th) as [x2 r2]. exact (tintro2 _ _ _ _ r2).
Qed.
End TauSim.

(** * Discharge of [group_real_S] from a group of the fold (G1 + τ
    simulation): for every key of the set, [T]'s τ-image at the copy is
    the snapshot τ-image of [G] at [(β, σ)] ([himg], e.g. from
    [tau_img_sim] in both directions), which is [T]'s container by
    [group_real_T]. *)
Section GroupDischarge.
Context {cf : checker_flags} (P : kername -> bool) (g : genv) (G : born_group P g)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (caps : nat -> nat) (ut : Instance.t) (v : valuation)
 (Bs : list ZFSet)
 (K : Set) (kc : K -> kername) (uc : K -> Instance.t) (copies : K -> list nat)
 (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp) (inS : K -> bool)
 (uG : Instance.t) (ρ : K -> option (bgr_K G)) (π : K -> nat -> nat) (β σ : K -> list ZFSet -> list ZFSet)
 (φ : universes_decl)
 (instG : consistent_instance_ext (bgr_Σ G, φ) (bgr_mt G).(ind_universes) uG)
 (satG : satisfies v (global_ext_constraints (bgr_Σ G, φ)))
 (β_length : forall k cs, adm k cs -> #|β k cs| = (bgr_mt G).(ind_npars))
 (β_fit : forall k cs, adm k cs -> pars_fit (bgr_gt G) (bgr_mt G) (subst_instance_valuation uG v) (β k cs))
 (names : forall k, inS k = true -> gkey_names P g G K kc uc copies uG ρ π k)
 (args : forall k cs, inS k = true -> adm k cs -> gkey_args P g G K Kf v uG ρ β σ k cs)
 (sel : forall k b j, inS k = true -> nth_error (copies k) b = Some j -> selt j = true)
 (himg : forall k cs b j Is, inS k = true -> adm k cs -> nth_error (copies k) b = Some j ->
    tau_img g kt mt selt caps ut v Bs j (cs ++ Is) ≡
    tau_img (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) uG v (β k cs) (π k j) (σ k cs ++ Is)).

Theorem group_real_S_of_G : group_real_S g kt mt selt v ut caps Bs K kc uc copies Kf adm inS.
Proof.
 intros k cs b j Is ik ad eb. destruct (inS k) eqn:e; [|destruct ik].
 split; [rw (sel k b j e eb); exact ttS|].
 exact (trans (himg k cs b j Is e ad eb)
   (group_real_T P g G K kc uc copies Kf adm v uG ρ π β σ φ instG satG β_length β_fit k cs b j Is
     (names k e) (args k cs e ad) ad eb)).
Qed.
End GroupDischarge.

End ModelNestedBornGroupBwd.
