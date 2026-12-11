(* Distributed under the terms of the MIT license. *)
(** * The joint recursor of a born group (run 236; prototypes R232/R234)

    Two functors:
    - [ModelNestedJointLfp]: the joint least fixed point of a strongly
      connected set of keys, at the level of families (R232): the
      decidable SCC condition [scc_links_okb], the joint backward
      transport [joint_copy_bwd], Bekić's per-key reading and the no-go
      [perkey_bwd_refutes_pair] for a pure per-key backward proof.
    - [ModelNestedBornJoint]: the joint recursor of a born step's target
      block on the real records (R234): [tau_joint_rec] (all bodies of a
      translated block), [born_alias_joint_rec] (through the born alias),
      [key_joint_rec] (container form, given the copies' realization), the
      simulation [bkey_joint_step] (a τ step of a copy is a container step
      whose born-linked fixed fields carry the hypothesis, [jlinks]), the
      group recursor [group_joint_rec], and the fold component
      [born_group_field] / [born_group] / [born_groups] with its
      transport along [genv_agree]. *)
From Stdlib Require Import ssreflect ssrbool List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelWfRec ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedBornTau ModelNestedBornReal ModelNestedBornRealBwd
  ModelNestedBornCorrR.

Module ModelNestedJointLfp (Import Z : IZFU).
Include ModelWfRec.ModelWfRec Z.
Import L.

Set Default Goal Selector "!".

Definition fam_and (R P : fam) : fam := fun j a x => R j a x ∧ P j a x.

Definition fmono (Φ : fam -> fam) : SProp :=
  forall R R', fam_le R R' -> fam_le (Φ R) (Φ R').

(** * Part 0: the decidable part of the hypothesis (what the gate checks)

    [comp k] is the SCC of key [k], [crk c] the rank of component [c] in the
    condensation.  A link [(k, k')] (container of [k] holds a field realized
    by the container of [k']) is accepted iff it stays inside the component
    or goes to a component of smaller rank. *)

Definition scc_link_okb (comp crk : nat -> nat) (l : nat * nat) : bool :=
  let '(k, k') := l in (comp k' =? comp k) || (crk (comp k') <? crk (comp k)).

Definition scc_links_okb comp crk (ls : list (nat * nat)) : bool :=
  forallb (scc_link_okb comp crk) ls.

Lemma scc_links_okb_spec comp crk ls : scc_links_okb comp crk ls = true ->
  forall k k', In (k, k') ls -> comp k' = comp k \/ crk (comp k') < crk (comp k).
Proof.
  move=> h k k' hin. move: (proj1 (forallb_forall _ _) h _ hin) => /= /orP [e|e].
  - left. exact (proj1 (Nat.eqb_eq _ _) e).
  - right. exact (proj1 (Nat.ltb_lt _ _) e).
Qed.

(** * Part 1: the abstract joint backward theorem

    Codes [j] range over the blocks of all containers of the component
    (j = code of (key, block)); [args] is [cs ++ Is].  [Φ] is the joint
    container operator of the component: inside-component fields read the
    family argument, links leaving the component are constant sets (the
    containers of smaller-rank keys).  [Ψ] is the target (τ) operator and
    [cp j] the copy block of container block [j]. *)

Section JointBwd.
  Context (Φ Ψ : fam -> fam) (hΨ : fmono Ψ) (cp : nat -> nat).

  Definition trel : fam := lfp_fam Ψ.

  (** [y] has a preimage in the copy. *)
  Definition bimg : fam := fun j a y => exS ZFSet (fun x => trel (cp j) a ⟨ x ; y ⟩).

  (** The joint induction principle of the container family: the semantic
      hypothesis that the model must supply. *)
  Definition joint_rec (C : fam) : SProp :=
    forall P : fam, fam_le (Φ (fam_and C P)) P -> fam_le C P.

  (** The joint step: one constructor layer of the joint operator, whose
      inside-component fields already have copy preimages, has a copy
      preimage.  Links leaving the component are discharged inside this
      step by the rank induction hypothesis, as in [bkey_bwd_step_R]. *)
  Definition joint_step (C : fam) : SProp := fam_le (Φ (fam_and C bimg)) bimg.

  Theorem joint_copy_bwd C : joint_rec C -> joint_step C -> fam_le C bimg.
  Proof. intros hrec hstep. exact (hrec bimg hstep). Qed.

  (** [joint_rec] holds of the least fixed point of a monotone [Φ]. *)
  Lemma joint_rec_lfp (hΦ : fmono Φ) : joint_rec (lfp_fam Φ).
  Proof. intros P hP. exact (lfp_ind Φ hΦ P hP). Qed.

  (** ... and of any family equal to it pointwise. *)
  Lemma joint_rec_ext (hΦ : fmono Φ) C :
    fam_le C (lfp_fam Φ) -> fam_le (lfp_fam Φ) C -> joint_rec C.
  Proof.
    intros h1 h2 P hP j a x hx.
    refine (joint_rec_lfp hΦ P _ j a x (h1 j a x hx)).
    intros j' a' x' hx'. apply hP. refine (hΦ _ _ _ j' a' x' hx').
    intros j'' a'' x'' [h3 h4]. split; [exact (h2 _ _ _ h3)|exact h4].
  Qed.
End JointBwd.

(** * Part 2: joint induction implies the per-key induction (Bekić)

    [inB j] selects the blocks of one key.  The per-key operator reads its
    own blocks from the family argument and the other blocks of the
    component from the fixed point [C]; its induction principle is the
    [cm_rec] the model provides today.  So a model invariant giving
    [joint_rec] subsumes the current per-key one. *)

Section Bekic.
  Context (Φ : fam -> fam) (hΦ : fmono Φ) (inB : nat -> bool).

  Definition upd (X C : fam) : fam := fun j a x => if inB j then X j a x else C j a x.

  Lemma perkey_of_joint C : joint_rec Φ C ->
    forall P : fam, (forall j a x, inB j = true -> Φ (upd (fam_and C P) C) j a x -> P j a x) ->
    forall j a x, inB j = true -> C j a x -> P j a x.
  Proof.
    intros hrec P hP.
    set Q : fam := fun j a x => if inB j then P j a x else TrueS.
    assert (hQ : fam_le C Q).
    { apply hrec. intros j a x hx. unfold Q. destruct (inB j) eqn:e; [|exact ttS].
      apply (hP j a x e). refine (hΦ _ _ _ j a x hx).
      intros j' a' x' [h1 h2]. unfold upd. unfold Q in h2. destruct (inB j'); [split; assumption|exact h1]. }
    intros j a x e hx. move: (hQ j a x hx). unfold Q. rw e. exact (fun h => h).
  Qed.
End Bekic.

(** * Part 3: per-key least fixed points do not give the joint induction

    Two non-recursive containers, each with one constructor holding a value
    of the other (tags 0 and 1).  The joint lfp is empty.  Any pair
    [a ≡ ⟨0;b⟩], [b ≡ ⟨1;a⟩] gives a family that is a fixed point and, for
    each key, the least one given the other: so a theorem "per-key data ⇒
    container ⊆ copy" for a cycle would refute such pairs, which is an
    instance of ∈-foundation.  [IZFU] has no foundation axiom. *)

Section NoGo.
  Definition Φ2 (R : fam) : fam := fun j a x =>
    match j with
    | 0 => exS ZFSet (fun y => x ≡ ⟨ tag 0 ; y ⟩ ∧ R 1 a y)
    | 1 => exS ZFSet (fun y => x ≡ ⟨ tag 1 ; y ⟩ ∧ R 0 a y)
    | _ => FalseS
    end.

  Lemma Φ2_mono : fmono Φ2.
  Proof.
    intros R R' h [|[|j]] a x; cbn; [| |intros []].
    all: intros [y [e hy]]; exact (exS_intro _ _ y (mkAndS e (h _ _ _ hy))).
  Qed.

  Lemma Φ2_lfp_empty j a x : lfp_fam Φ2 j a x -> FalseS.
  Proof.
    refine (lfp_ind Φ2 Φ2_mono (fun _ _ _ => FalseS) _ j a x).
    intros [|[|j']] a' x'; cbn; [| |intros []]; intros [y [_ [_ []]]].
  Qed.

  (** Per-key data: fixed point, and per-key induction with IH only at the
      key's own blocks (here [inB j = (j =? 0)] and [(j =? 1)]). *)
  Definition perkey_ok (C : fam) : SProp :=
    fam_le (Φ2 C) C ∧ fam_le C (Φ2 C) ∧
    (forall k, k <= 1 -> forall P : fam,
      (forall j a x, (j =? k) = true -> Φ2 (fun j a x => if j =? k then C j a x ∧ P j a x else C j a x) j a x -> P j a x) ->
      forall j a x, (j =? k) = true -> C j a x -> P j a x).

  Section Pair.
    Context (s0 s1 : ZFSet) (e0 : s0 ≡ ⟨ tag 0 ; s1 ⟩) (e1 : s1 ≡ ⟨ tag 1 ; s0 ⟩).

    Definition Csing : fam := fun j _ x =>
      match j with 0 => x ≡ s0 | 1 => x ≡ s1 | _ => FalseS end.

    Lemma Csing_perkey : perkey_ok Csing.
    Proof.
      split; [|split].
      - intros [|[|j]] a x; cbn; [| |intros []]; intros [y [e h]]; destruct (sym h);
          [exact (trans e (sym e0))|exact (trans e (sym e1))].
      - intros [|[|j]] a x; cbn; [| |intros []]; intros e.
        + exact (exS_intro _ _ s1 (mkAndS (trans e e0) (eqS_refl _))).
        + exact (exS_intro _ _ s0 (mkAndS (trans e e1) (eqS_refl _))).
      - intros k hk P hP j a x ejk hx. apply (hP j a x ejk).
        move: (proj1 (Nat.eqb_eq _ _) ejk) => ?; subst j.
        destruct k as [|[|k]]; [| |exfalso; lia]; cbn in hx |- *.
        + refine (exS_intro _ _ s1 (mkAndS (trans hx e0) (eqS_refl _))).
        + refine (exS_intro _ _ s0 (mkAndS (trans hx e1) (eqS_refl _))).
    Qed.
  End Pair.

  (** The generic per-key statement, instantiated with the identity copy
      ([Ψ := Φ2] up to relabelling, here the joint lfp itself), refutes the
      pair. *)
  Theorem perkey_bwd_refutes_pair :
    (forall C : fam, perkey_ok C -> fam_le C (lfp_fam Φ2)) ->
    forall s0 s1, s0 ≡ ⟨ tag 0 ; s1 ⟩ -> s1 ≡ ⟨ tag 1 ; s0 ⟩ -> FalseS.
  Proof.
    intros H s0 s1 e0 e1.
    refine (Φ2_lfp_empty 0 nil s0 (H (Csing s0 s1) (Csing_perkey s0 s1 e0 e1) 0 nil s0 _)).
    exact (eqS_refl _).
  Qed.
End NoGo.

(** * Part 4: the 2-cycle shape, GO under the joint lfp

    Block 0: a recursive container (list-like: nil | cons of a block-1
    value and a block-0 value).  Block 1: prod of a block-0 value and an
    element of an external set [T] (a link of smaller rank).  The copy uses
    other tags (2, 3) and copies [T] by a total relation [E] (the rank
    induction hypothesis for the external link). *)

Section TwoCycle.
  Context (T : ZFSet) (E : ZFSet -> ZFSet -> SProp)
          (hE : forall p, p ∈ T -> exS ZFSet (fun p' => E p' p)).

  Definition Φc (R : fam) : fam := fun j a x =>
    match j with
    | 0 => (x ≡ ⟨ tag 0 ; ∅ ⟩) ∨
           exS ZFSet (fun h => exS ZFSet (fun t => x ≡ ⟨ tag 1 ; ⟨ h ; t ⟩ ⟩ ∧ R 1 a h ∧ R 0 a t))
    | 1 => exS ZFSet (fun u => exS ZFSet (fun p => x ≡ ⟨ u ; p ⟩ ∧ R 0 a u ∧ p ∈ T))
    | _ => FalseS
    end.

  Definition Ψc (R : fam) : fam := fun j a z =>
    match j with
    | 0 => (z ≡ ⟨ ⟨ tag 2 ; ∅ ⟩ ; ⟨ tag 0 ; ∅ ⟩ ⟩) ∨
           exS ZFSet (fun h' => exS ZFSet (fun h => exS ZFSet (fun t' => exS ZFSet (fun t =>
             z ≡ ⟨ ⟨ tag 3 ; ⟨ h' ; t' ⟩ ⟩ ; ⟨ tag 1 ; ⟨ h ; t ⟩ ⟩ ⟩ ∧
             R 1 a ⟨ h' ; h ⟩ ∧ R 0 a ⟨ t' ; t ⟩))))
    | 1 => exS ZFSet (fun u' => exS ZFSet (fun u => exS ZFSet (fun p' => exS ZFSet (fun p =>
             z ≡ ⟨ ⟨ u' ; p' ⟩ ; ⟨ u ; p ⟩ ⟩ ∧ R 0 a ⟨ u' ; u ⟩ ∧ E p' p))))
    | _ => FalseS
    end.

  Lemma Φc_mono : fmono Φc.
  Proof.
    intros R R' hR [|[|j]] a x; cbn; [| |intros []].
    - intros [e|[h [t [e [h1 h2]]]]]; [left; exact e|right].
      exact (exS_intro _ _ h (exS_intro _ _ t (mkAndS e (mkAndS (hR _ _ _ h1) (hR _ _ _ h2))))).
    - intros [u [p [e [h1 h2]]]].
      exact (exS_intro _ _ u (exS_intro _ _ p (mkAndS e (mkAndS (hR _ _ _ h1) h2)))).
  Qed.

  Lemma Ψc_mono : fmono Ψc.
  Proof.
    intros R R' hR [|[|j]] a x; cbn; [| |intros []].
    - intros [e|[h' [h [t' [t [e [h1 h2]]]]]]]; [left; exact e|right].
      refine (exS_intro _ _ h' (exS_intro _ _ h (exS_intro _ _ t' (exS_intro _ _ t _)))).
      exact (mkAndS e (mkAndS (hR _ _ _ h1) (hR _ _ _ h2))).
    - intros [u' [u [p' [p [e [h1 h2]]]]]].
      refine (exS_intro _ _ u' (exS_intro _ _ u (exS_intro _ _ p' (exS_intro _ _ p _)))).
      exact (mkAndS e (mkAndS (hR _ _ _ h1) h2)).
  Qed.

  Definition Cc : fam := lfp_fam Φc.

  Lemma twocycle_step : joint_step Φc Ψc id Cc.
  Proof.
    intros [|[|j]] a y; cbn; [| |intros []].
    - intros [e|[h [t [e [[_ [h' hh]] [_ [t' ht]]]]]]].
      + destruct (sym e). refine (exS_intro _ _ ⟨ tag 2 ; ∅ ⟩ _).
        apply (lfp_closed Ψc Ψc_mono 0 a). cbn. left. exact (eqS_refl _).
      + destruct (sym e). refine (exS_intro _ _ ⟨ tag 3 ; ⟨ h' ; t' ⟩ ⟩ _).
        apply (lfp_closed Ψc Ψc_mono 0 a). cbn. right.
        refine (exS_intro _ _ h' (exS_intro _ _ h (exS_intro _ _ t' (exS_intro _ _ t _)))).
        exact (mkAndS (eqS_refl _) (mkAndS hh ht)).
    - intros [u [p [e [[_ [u' hu]] hp]]]]. destruct (sym e).
      destruct (hE p hp) as [p' hp'].
      refine (exS_intro _ _ ⟨ u' ; p' ⟩ _).
      apply (lfp_closed Ψc Ψc_mono 1 a). cbn.
      refine (exS_intro _ _ u' (exS_intro _ _ u (exS_intro _ _ p' (exS_intro _ _ p _)))).
      exact (mkAndS (eqS_refl _) (mkAndS hu hp')).
  Qed.

  Theorem twocycle_copy_bwd : fam_le Cc (bimg Ψc id).
  Proof. exact (joint_copy_bwd Φc Ψc id Cc (joint_rec_lfp Φc Φc_mono) twocycle_step). Qed.

  (** Per-key: block 0 alone (the recursive container with block 1 fixed)
      has the usual [cm_rec]-style induction, derived from the joint one. *)
  Corollary twocycle_perkey0 (P : fam) :
    (forall j a x, (j =? 0) = true -> Φc (upd (fun j => j =? 0) (fam_and Cc P) Cc) j a x -> P j a x) ->
    forall a x, Cc 0 a x -> P 0 a x.
  Proof.
    intros hP a x hx.
    exact (perkey_of_joint Φc Φc_mono (fun j => j =? 0) Cc
      (joint_rec_lfp Φc Φc_mono) P hP 0 a x eq_refl hx).
  Qed.
End TwoCycle.

End ModelNestedJointLfp.

Module ModelNestedBornJoint (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornCorrR.ModelNestedBornCorrR Z C.
Import L.
Import Tau.
Import TauCopy.
Import BornReal.
Import TauGenv.
Set Default Goal Selector "!".

(** * Part 1: the τ-image of a translated block has a JOINT recursor
    (all bodies at once: originals and container copies). *)
Section TauJoint.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
 (caps : nat -> nat) (ut : Instance.t) (v : valuation) (As : list ZFSet).
Let trel := tau_rel g kt mt selt caps ut v As.
Let timg := tau_img g kt mt selt caps ut v As.

Lemma timg_elim_sep j Is y : y ∈ timg j Is -> exS ZFSet (fun x => trel (j,(Is,(x,y)))).
Proof.
 unfold timg, tau_img. destruct (nth_error mt.(ind_bodies) j) as [body|].
 - intro h. destruct (sndS (fstS (ZFincomp _ _ y) h)) as [x [_ r]]. exact (exS_intro _ _ x r).
 - intro h. destruct (ZFinempty y h).
Qed.

(** The joint recursor of the block: a predicate on τ points closed under
    one τ step (recursive arguments: in the relation AND satisfying Q)
    holds on every point of the τ-image. *)
Theorem tau_joint_rec (Q : nested_pred tau_point) :
 nested_le (tau_operator g kt mt selt caps ut v As (fun p => trel p ∧ Q p)) Q ->
 forall j Is y, y ∈ timg j Is -> exS ZFSet (fun x => Q (j,(Is,(x,y)))).
Proof.
 intros step j Is y h. destruct (timg_elim_sep j Is y h) as [x r]. exists x.
 exact (nested_lfp_ind _ (tau_operator_mono g kt mt selt caps ut v As) Q step _ r).
Qed.
End TauJoint.

(** * Part 1b: the born mib itself, through the alias ALREADY exported by
    [born_step_model] ([born_alias], component discarded by the fold). *)
Section BornAliasJoint.
Context {cf : checker_flags} (g' gt : genv) (kn tg : kername) (mt : mutual_inductive_body)
 (caps : nat -> nat) (nb : nat)
 (alias : forall j u v a, j < nb -> g'.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a).

Theorem born_alias_joint_rec u v (Q : list ZFSet -> nested_pred tau_point) :
 (forall As, nested_le (tau_operator gt tg mt xpredT caps u v As
     (fun p => tau_rel gt tg mt xpredT caps u v As p ∧ Q As p)) (Q As)) ->
 forall j args y, j < nb -> y ∈ g'.(g_ind) (mkInd kn j) u v args ->
 exS ZFSet (fun x => Q (firstn mt.(ind_npars) args) (j,(skipn mt.(ind_npars) args,(x,y)))).
Proof.
 intros step j args y lt h. rw (alias j u v args lt) in h. unfold tau_ind in h.
 exact (tau_joint_rec gt tg mt xpredT caps u v _ (Q _) (step _) _ _ _ h).
Qed.
End BornAliasJoint.

(** * Part 2: the key-indexed (container) view of the joint recursor, given
    the realization of the copies (the NEW invariant field, [I]). *)
Section KeyJoint.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
 (caps : nat -> nat) (ut : Instance.t) (v : valuation) (Bs : list ZFSet)
 (K : Set) (kc : K -> kername) (uc : K -> Instance.t)
 (copies : K -> list nat) (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp).
Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.
Definition kcont k cs b Is := iblock_original g (kc k) b (uc k) v (Kf k cs) Is.

(** The new field: the copies are realized (container ⊆ τ-image suffices
    for the recursor; the equality is [born_copy_realization_r]). *)
Definition copies_realized : SProp :=
 forall k cs b j Is, adm k cs -> nth_error (copies k) b = Some j -> kcont k cs b Is ⊂ timg j (cs ++ Is).

(** A node of the block reads: [Po] (originals / any body), and [P] at
    every key copy that the node is a copy of. *)
Definition node_read (P : K -> list ZFSet -> nat -> list ZFSet -> ZFSet -> SProp)
 (Po : nat -> list ZFSet -> ZFSet -> SProp) (p : tau_point) : SProp :=
 Po p.1 p.2.1 p.2.2.2 ∧
 (forall k cs b Is, adm k cs -> nth_error (copies k) b = Some p.1 -> p.2.1 ≡ cs ++ Is -> P k cs b Is p.2.2.2).

Theorem key_joint_rec (real : copies_realized) P Po :
 nested_le (tau_operator g kt mt selt caps ut v Bs (fun p => trel p ∧ node_read P Po p)) (node_read P Po) ->
 forall k cs b j Is y, adm k cs -> nth_error (copies k) b = Some j -> y ∈ kcont k cs b Is -> P k cs b Is y.
Proof.
 intros step k cs b j Is y ad eb h.
 destruct (tau_joint_rec g kt mt selt caps ut v Bs (node_read P Po) step j (cs ++ Is) y (real k cs b j Is ad eb y h))
   as [x [_ hP]].
 exact (hP k cs b Is ad eb (eqS_refl _)).
Qed.
End KeyJoint.

(** * Part 3: the simulation on the real records.  A τ step of a COPY body
    whose arguments satisfy [Pt] is a container step of the key whose
    recursive fields satisfy [Pc] AND whose born-linked fixed fields carry
    [Qn] at the linked target node ([jlinks]).  This is [bkey_fwd_step]
    without the final [cm_iblock_closed]: the container decomposition is
    kept, with the link information that the joint recursor needs. *)
Section BKeyJoint.
Context {cf : checker_flags} (g : genv)
 (kc : kername) (cmd : mutual_inductive_body) (selc : nat -> bool) (shc : iblock_shape cmd selc)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (sht : iblock_shape mt selt)
 (v : valuation) (uc : Instance.t) (ut : Instance.t) (caps : nat -> nat)
 (copies : list nat) (m : nat) (Ks Bs cs : list ZFSet)
 (caps_copies : forall b j, nth_error copies b = Some j -> caps j = m)
 (cs_length : #|cs| = m)
 (frec : nat -> list ZFSet -> ZFSet -> SProp).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.

Local Abbreviation bfields_corr := (TauCopy.bfields_corr g kc cmd selc kt mt selt v uc ut copies m cs frec).
Local Abbreviation bblocks_corr := (TauCopy.bblocks_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).
Local Abbreviation bctors_corr_right := (TauCopy.bctors_corr_right g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).

Definition jlink (Qn : nat -> list ZFSet -> ZFSet -> SProp) q (Ec : nat -> ZFSet) (tc tt : term) (a' : ZFSet) : SProp :=
 match classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc with
 | ik_fixed =>
   match classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt with
   | ik_rec j _ => exS (list ZFSet) (fun Is => frec j Is (interp g wc Ec tc) ∧ Qn j Is a')
   | _ => TrueS
   end
 | _ => TrueS
 end.
Fixpoint jlinks Qn q (Tc Tt : context) (Ec : nat -> ZFSet) (vs : list ZFSet) : SProp :=
 match Tc, Tt, vs with
 | d :: Tc, e :: Tt, a' :: vs => jlink Qn q Ec d.(decl_type) e.(decl_type) a' ∧ jlinks Qn (S q) Tc Tt (scons a' Ec) vs
 | _, _, _ => TrueS
 end.

Lemma bfields_transport_joint (Pt : nested_pred tau_point) (Pc : nested_pred (nat * (list ZFSet * ZFSet)))
 (Qn : nat -> list ZFSet -> ZFSet -> SProp) :
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> forall b Is0, nth_error copies b = Some j -> Is ≡ cs ++ Is0 -> Pc (b,(Is0,a'))) ->
 (forall j Is a a' X, frec j Is X -> Pt (j,(Is,(a,a'))) -> a' ∈ X) ->
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> Qn j Is a') ->
 forall Tc Tt ic it q Ec Et values values',
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 bfields_corr q Tc Tt ic it Ec Et ->
 tau_fields g kt mt selt ut v Pt (q + m) Et Tt values values' ->
 (iblock_fields g kc cmd selc uc v Pc q Ec Tc values' ∧ jlinks Qn q Tc Tt Ec values') ∧
 skipn m (map (interp g wt (tenv g wt Tt Et values)) it) ≡ map (interp g wc (tenv g wc Tc Ec values')) ic.
Proof.
 intros step hfrec hq Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values values' nc nt corr fields.
 - destruct values; destruct values'; cbn in fields; try (destruct fields; fail).
   split; [split; [constructor|constructor]|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; destruct values' as [|a' values']; cbn in fields; try (destruct fields; fail).
   have bd := Forall_inv nc. have nc' := Forall_inv_tail nc. have be := Forall_inv nt. have nt' := Forall_inv_tail nt.
   cbn. rw bd be. cbn.
   destruct corr as [fc rest]. destruct fields as [ff fr].
   assert (fld : iblock_field g kc cmd selc uc v Pc q Ec d.(decl_type) a' ∧ jlink Qn q Ec d.(decl_type) e.(decl_type) a').
   { unfold TauCopy.bfield_corr, jlink, iblock_field, tau_field in *. fold wc wt in ff |- *.
     destruct (classify_ifield kc selc _ _ q _) as [b ic'|na s1 s2 X b ic'|] eqn:ecl;
       destruct (classify_ifield kt selt _ _ (q + m) _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
     + destruct fc as [cr ei]. split; [|exact ttS].
       exact (icopy_rel_elim copies b j _ cr (fun eb => step j _ a a' ff b _ eb ei)).
     + split; [exact (hfrec j _ a a' _ fc ff)|]. exists (map (interp g wt Et) it'). split; [exact fc|exact (hq _ _ _ _ ff)].
     + destruct ff as [ha ea]. split; [|exact ttS]. apply (transpS (fun x => x ∈ _) (sym ea)).
       exact (transpS (fun X => a ∈ X) (sym fc) ha). }
   assert (lk : TauCopy.bfield_link g kc cmd selc kt mt selt v uc m q Ec d.(decl_type) e.(decl_type) a a').
   { have fld1 := fstS fld.
     unfold TauCopy.bfield_link, iblock_field, tau_field in *. fold wc in fld1.
     destruct (classify_ifield kc selc _ _ q _); [constructor|constructor|].
     split; [exact fld1|].
     destruct (classify_ifield kt selt _ _ (q + m) _); try constructor. exact (sndS ff). }
   destruct (IH Tt ic it (S q) _ _ values values' nc' nt' (rest a a' lk) fr) as [[fr' jl'] hi'].
   split; [split; [split; [exact (fstS fld)|exact fr']|split; [exact (sndS fld)|exact jl']]|exact hi'].
Qed.

(** The joint step of one key: from a τ step of the copy body [j] of the
    container body [b], a container constructor decomposition of [y] whose
    recursive fields satisfy [Pc] and whose linked fields carry [Qn]. *)
Definition joint_cstep (Pc : nested_pred (nat * (list ZFSet * ZFSet))) (Qn : nat -> list ZFSet -> ZFSet -> SProp)
 (b j : nat) (Is : list ZFSet) (y : ZFSet) : SProp :=
 if selc b then
   match nth_error cmd.(ind_bodies) b, nth_error mt.(ind_bodies) j with
   | Some bc, Some bt => exS nat (fun k => match nth_error bc.(ind_ctors) k, nth_error bt.(ind_ctors) k with
     | Some cc, Some ct => exS (list ZFSet) (fun values' =>
        (iblock_fields g kc cmd selc uc v Pc 0 (penv g wc cmd Ks) (List.rev cc.(cstr_args)) values' ∧
         jlinks Qn 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) (penv g wc cmd Ks) values') ∧
        (cindices g wc cmd cc Ks values' ≡ Is ∧ y ≡ ⟨tag k;enc values'⟩))
     | _, _ => FalseS
     end)
   | _, _ => FalseS
   end
 else FalseS.

Lemma joint_cstep_iblock Pc Qn b j Is y : joint_cstep Pc Qn b j Is y -> iblock_operator g kc cmd selc uc v Ks Pc (b,(Is,y)).
Proof.
 unfold joint_cstep, iblock_operator; cbn. destruct (selc b); [|intros []].
 destruct (nth_error cmd.(ind_bodies) b) as [bc|]; [|intros []]. destruct (nth_error mt.(ind_bodies) j) as [bt|]; [|intros []].
 intros [k h]. exists k. destruct (nth_error bc.(ind_ctors) k) as [cc|]; [|destruct h].
 destruct (nth_error bt.(ind_ctors) k); [|destruct h].
 destruct h as [vs [[f _] [hi hy]]]. exists vs. split; [exact f|split; [exact hi|exact hy]].
Qed.

Lemma bkey_joint_step (Pt : nested_pred tau_point) (Pc : nested_pred (nat * (list ZFSet * ZFSet)))
 (Qn : nat -> list ZFSet -> ZFSet -> SProp) :
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> forall b Is0, nth_error copies b = Some j -> Is ≡ cs ++ Is0 -> Pc (b,(Is0,a'))) ->
 (forall j Is a a' X, frec j Is X -> Pt (j,(Is,(a,a'))) -> a' ∈ X) ->
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> Qn j Is a') ->
 bblocks_corr -> forall j I x y b Is, tau_operator g kt mt selt caps ut v Bs Pt (j,(I,(x,y))) ->
 nth_error copies b = Some j -> I ≡ cs ++ Is -> joint_cstep Pc Qn b j Is y.
Proof.
 intros hstep hfrec hq corr j I x y b Is step eb eI. unfold tau_operator in step; cbn in step.
 have c := corr b j eb. revert c. unfold joint_cstep.
 destruct (selt j) eqn:st; [|destruct step]. destruct (selc b) eqn:sb; cbn; intro c; [|destruct c].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct step].
 destruct (nth_error cmd.(ind_bodies) b) as [bc|] eqn:fb; [|destruct c].
 destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
 destruct step as [values [values' [fields [hi [cx cy]]]]].
 have c' := bctors_corr_right _ _ k ct c tk. revert c'.
 destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; intro c'; [|destruct c'].
 destruct c' as [capfix [capfit [capidx fcorr]]].
 have nc := proj2 (ibs_bodies _ _ shc b bc fb) k cc fk sb.
 have nt := proj2 (ibs_bodies _ _ sht j bt ft) k ct tk st.
 destruct (bcopy_tele g kt mt selt v ut m Bs cs cs_length _ nt capfit) as [Tl [n1 n2]].
 destruct (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ fields) as [lv lv'].
 assert (ecap : firstn m values ≡ cs).
 { refine (trans (sym (capidx values lv)) _). refine (trans (fequal (firstn m) (trans hi eI)) _).
   rw (bcopy_firstn m cs cs_length). reflexivity. }
 have fields2 := fields. rw -(firstn_skipn m (List.rev ct.(cstr_args))) in fields2.
 destruct (tau_fields_split g kt mt selt ut v _ _ n1 _ 0 _ values values' fields2) as [f1 f2].
 rw -Tl in f1. rw -Tl Nat.add_0_r in f2.
 have f2' := transpS (fun l => tau_fields g kt mt selt ut v _ m
   (tenv g wt (firstn m (List.rev ct.(cstr_args))) (penv g wt mt Bs) l) (skipn m (List.rev ct.(cstr_args)))
   (skipn m values) (skipn m values')) ecap f2.
 destruct (bfields_transport_joint Pt Pc Qn hstep hfrec hq _ _ _ _ 0 _ _ _ _ nc n2 fcorr f2') as [[fields' jl] hi'].
 exists k. rw fk tk. exists (skipn m values').
 split; [split; [exact fields'|exact jl]|split].
 - refine (trans (sym hi') _).
   apply (transpS (fun l => skipn m (map (interp g wt (tenv g wt (skipn m (List.rev ct.(cstr_args)))
      (tenv g wt (firstn m (List.rev ct.(cstr_args))) (penv g wt mt Bs) l) (skipn m values))) ct.(cstr_indices)) ≡ Is) ecap).
   rw -(bcopy_tenv g mt v ut m Bs _ values n1 Tl).
   refine (trans (fequal (skipn m) (trans hi eI)) _). rw (bcopy_skipn m cs cs_length). reflexivity.
 - rw (caps_copies b j eb) in cy. exact cy.
Qed.
End BKeyJoint.

(** * Part 3b (run 236, G3): the backward key step whose field invariant
    sees the indices supplied by the born links.  [bkey_bwd_step_RE]
    (BornRealBwd) at [R := jlink Qn]: in the fixed/rec case, [hfrec] gets
    [∃ Is', frec j Is' (interp g wc Ec tc) ∧ Qn j Is' a'] for the field's
    own container environment [Ec]; the walk supplies [jlinks]. *)
Section BKeyBwdJoint.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 (kc : kername) (cmd : mutual_inductive_body) (selc : nat -> bool) (shc : iblock_shape cmd selc)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (sht : iblock_shape mt selt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) cmd.(ind_universes) uc)
 (ut : Instance.t) (caps : nat -> nat)
 (copies : list nat) (m : nat) (Ks Bs cs : list ZFSet)
 (caps_copies : forall b j, nth_error copies b = Some j -> caps j = m)
 (cs_length : #|cs| = m)
 (Ks_length : #|Ks| = cmd.(ind_npars)) (Ks_fit : pars_fit g cmd (subst_instance_valuation uc v) Ks)
 (frec : nat -> list ZFSet -> ZFSet -> SProp).
Let wc := subst_instance_valuation uc v.
Let trel := tau_rel g kt mt selt caps ut v Bs.
Local Abbreviation jlinkQ := (jlink g kc cmd selc kt mt selt v uc m frec).
Local Abbreviation jlinksQ := (jlinks g kc cmd selc kt mt selt v uc m frec).
Local Abbreviation bblocks_corr := (TauCopy.bblocks_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).

Lemma jlinks_RE Qn Tc : forall Tt Ec vs q,
 jlinksQ Qn q Tc Tt Ec vs -> BornRealBwd.bfields_RE (jlinkQ Qn) q Tc Tt Ec vs.
Proof.
 induction Tc as [|d Tc IH]; intros [|e Tt] Ec [|a vs] q h; cbn in h |- *; try exact ttS.
 destruct h as [h0 h1]. split; [exact h0|exact (IH _ _ _ _ h1)].
Qed.

Lemma bkey_bwd_step_jlinks (Pc : nested_pred (nat * (list ZFSet * ZFSet))) (Qn : nat -> list ZFSet -> ZFSet -> SProp) :
 (forall q Ec tc tt b ic Is a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_rec b ic ->
    jlinkQ Qn q Ec tc tt a' -> Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall q Ec tc tt j it Is X a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_fixed ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt = ik_rec j it ->
    exS (list ZFSet) (fun Is' => frec j Is' (interp g wc Ec tc) ∧ Qn j Is' a') ->
    frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 bblocks_corr -> forall b Is y j,
 (forall bc bt k cc ct values', nth_error cmd.(ind_bodies) b = Some bc -> nth_error mt.(ind_bodies) j = Some bt ->
    nth_error bc.(ind_ctors) k = Some cc -> nth_error bt.(ind_ctors) k = Some ct ->
    iblock_fields g kc cmd selc uc v Pc 0 (penv g wc cmd Ks) (List.rev cc.(cstr_args)) values' ->
    y ≡ ⟨tag k;enc values'⟩ -> jlinksQ Qn 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) (penv g wc cmd Ks) values') ->
 iblock_operator g kc cmd selc uc v Ks Pc (b,(Is,y)) ->
 nth_error copies b = Some j -> exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros hstep hfrec corr b Is y j walk.
 refine (BornRealBwd.bkey_bwd_step_RE g kc cmd selc shc kt mt selt sht v uc ut caps
   copies m Ks Bs cs caps_copies cs_length frec Pc (jlinkQ Qn) hstep _ corr b Is y j
   (fun bc bt k cc ct values' f1 f2 f3 f4 f5 f6 => jlinks_RE Qn _ _ _ _ 0 (walk bc bt k cc ct values' f1 f2 f3 f4 f5 f6))).
 intros q Ec tc tt j' it Is' X a' c1 c2 r.
 refine (hfrec q Ec tc tt j' it Is' X a' c1 c2 _).
 move: r. rw /jlink c1 c2. exact (fun x => x).
Qed.
End BKeyBwdJoint.

(** * Part 4: (a) on the real records — the joint recursor of a born
    group in CONTAINER form.  For every key copy, membership in the key's
    container is provable by a container-level step whose recursive fields
    AND born-linked fixed fields (any key, or a τ-image node) carry the
    induction hypothesis.  Inputs: the step's own per-key [bblocks_corr]
    (already in [born_blocks_corr_r]), the copies' realization (equality,
    [born_copy_realization_r] at the SAME step — the new invariant field),
    and [timg_intro] (a real lemma under the model context). *)
Section GroupJoint.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
 (sht : iblock_shape mt selt)
 (caps : nat -> nat) (ut : Instance.t) (v : valuation) (Bs : list ZFSet)
 (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (shc : forall k, iblock_shape (cmd k) (selc k)) (uc : K -> Instance.t)
 (copies : K -> list nat) (m : K -> nat)
 (caps_copies : forall k b j, nth_error (copies k) b = Some j -> caps j = m k)
 (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp)
 (adm_length : forall k cs, adm k cs -> #|cs| = m k)
 (frec : nat -> list ZFSet -> ZFSet -> SProp).
Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.
Let kcont := kcont g v K kc uc Kf.

Context
 (tintro : forall j I x y, trel (j,(I,(x,y))) -> y ∈ timg j I)
 (real_eq : forall k cs b j Is, adm k cs -> nth_error (copies k) b = Some j -> timg j (cs ++ Is) ≡ kcont k cs b Is)
 (frec_img : forall j I X a', frec j I X -> a' ∈ timg j I -> a' ∈ X)
 (corr : forall k cs, adm k cs ->
    TauCopy.bblocks_corr g (kc k) (cmd k) (selc k) kt mt selt v (uc k) ut (copies k) (m k) (Kf k cs) Bs cs frec).

(** The joint induction hypothesis at a linked node. *)
Definition gQn P Po (j : nat) (I : list ZFSet) (a' : ZFSet) : SProp :=
 a' ∈ timg j I ∧ node_read K copies adm P Po (j,(I,(∅,a'))).
Definition gPc P k cs (bx : nat * (list ZFSet * ZFSet)) : SProp :=
 bx.2.2 ∈ kcont k cs bx.1 bx.2.1 ∧ P k cs bx.1 bx.2.1 bx.2.2.

Theorem group_joint_rec (P : K -> list ZFSet -> nat -> list ZFSet -> ZFSet -> SProp)
 (Po : nat -> list ZFSet -> ZFSet -> SProp) :
 (** the container-level step, for every key copy *)
 (forall k cs b j Is y, adm k cs -> nth_error (copies k) b = Some j ->
    joint_cstep g (kc k) (cmd k) (selc k) kt mt selt v (uc k) (m k) (Kf k cs) frec
      (gPc P k cs) (gQn P Po) b j Is y -> P k cs b Is y) ->
 (** the τ-level step, for the other nodes (originals: their own τ step) *)
 (forall p, tau_operator g kt mt selt caps ut v Bs (fun p => trel p ∧ node_read K copies adm P Po p) p -> Po p.1 p.2.1 p.2.2.2) ->
 forall k cs b j Is y, adm k cs -> nth_error (copies k) b = Some j -> y ∈ kcont k cs b Is -> P k cs b Is y.
Proof.
 intros cstep ostep.
 assert (real : copies_realized g kt mt selt caps ut v Bs K kc uc copies Kf adm).
 { intros k cs b j Is ad eb y h. exact (transpS (fun X => y ∈ X) (sym (real_eq k cs b j Is ad eb)) h). }
 apply (key_joint_rec g kt mt selt caps ut v Bs K kc uc copies Kf adm real P Po).
 intros [j [I [x y]]] st. split; [exact (ostep _ st)|]. cbn. intros k cs b Is ad eb eI.
 apply (cstep k cs b j Is y ad eb).
 refine (bkey_joint_step g (kc k) (cmd k) (selc k) (shc k) kt mt selt sht v (uc k) ut caps (copies k) (m k) (Kf k cs) Bs cs
   (caps_copies k) (adm_length k cs ad) frec (fun p => trel p ∧ node_read K copies adm P Po p) (gPc P k cs) (gQn P Po)
   _ _ _ (corr k cs ad) j I x y b Is st eb eI).
 - intros j' I' a a' [r nr] b' Is0 eb' eI'. split; cbn.
   + have h := tintro _ _ _ _ r. have h' := transpS (fun l => a' ∈ timg j' l) eI' h.
     exact (transpS (fun X => a' ∈ X) (real_eq k cs b' j' Is0 ad eb') h').
   + exact (sndS nr k cs b' Is0 ad eb' eI').
 - intros j' I' a a' X fr [r _]. exact (frec_img j' I' X a' fr (tintro _ _ _ _ r)).
 - intros j' I' a a' [r nr]. split; [exact (tintro _ _ _ _ r)|exact nr].
Qed.
End GroupJoint.

(** * Part 5: the fold component.  Per born step: the alias of the
    originals and the realization of the key copies, at every instance,
    valuation and parameter list allowed by the step (the side conditions
    of [born_fam_realization]: [consistent_instance_ext], [satisfies],
    [Bs_length], [Bs_fit]).  The step data ([Σt], the frozen snapshot
    [gt], [tg], [mt], [caps]) do not move along the fold; only the current
    genv [g] does.  The key data [Kf]/[adm] depend on the valuation, the
    instance and the parameters, as [born_fam_Kf]/[born_fam_adm]. *)
(** g_ind-only agreement: all a born group reads of the current genv. *)
Definition gind_agree {cf : checker_flags} (P : kername -> bool) (g g' : genv) : SProp :=
 forall ind u v args, P ind.(inductive_mind) -> g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args.

Lemma gind_agree_of_genv {cf : checker_flags} (P : kername -> bool) g g' : genv_agree P g g' -> gind_agree P g g'.
Proof. intros [_ [ai _]]. exact ai. Qed.

Lemma gind_agree_trans {cf : checker_flags} (P : kername -> bool) g1 g2 g3 :
 gind_agree P g1 g2 -> gind_agree P g2 g3 -> gind_agree P g1 g3.
Proof. intros a b ind u v args h. exact (trans (a ind u v args h) (b ind u v args h)). Qed.

Lemma gind_agree_mono {cf : checker_flags} (P Q : kername -> bool) g1 g2 :
 (forall c, Q c = true -> P c = true) -> gind_agree P g1 g2 -> gind_agree Q g1 g2.
Proof. intros s a ind u v args h. exact (a ind u v args (s _ h)). Qed.

Section GroupField.
Context {cf : checker_flags} (Σt : global_env) (kn : kername) (gt : genv) (tg : kername)
 (mt : mutual_inductive_body) (caps : nat -> nat) (nb : nat)
 (K : Set) (kc : K -> kername) (uc : K -> Instance.t) (copies : K -> list nat)
 (Kf : valuation -> Instance.t -> list ZFSet -> K -> list ZFSet -> list ZFSet)
 (adm : valuation -> Instance.t -> K -> list ZFSet -> SProp).

Definition born_group_field (g : genv) : SProp :=
 (forall j u v a, j < nb -> g.(g_ind) (mkInd kn j) u v a ≡ tau_ind gt tg mt caps j u v a) ∧
 (forall φ ut v, consistent_instance_ext (Σt, φ) mt.(ind_universes) ut ->
    satisfies v (global_ext_constraints (Σt, φ)) ->
    forall Bs, #|Bs| = mt.(ind_npars) -> pars_fit gt mt (subst_instance_valuation ut v) Bs ->
    forall k cs b j Is, adm v ut k cs -> nth_error (copies k) b = Some j ->
    tau_img gt tg mt xpredT caps ut v Bs j (cs ++ Is) ≡ kcont g v K kc uc (Kf v ut Bs) k cs b Is).

(** (b) The field is preserved by any step that keeps the interpretation
    of the born name and of the container names. *)
Lemma born_group_field_transport (g1 g2 : genv) (P : kername -> bool) :
 P kn = true -> (forall k, P (kc k) = true) -> gind_agree P g1 g2 ->
 born_group_field g1 -> born_group_field g2.
Proof.
 intros pk pc ai [al re]. split.
 - intros j u v a lt. exact (trans (sym (ai (mkInd kn j) u v a pk)) (al j u v a lt)).
 - intros φ ut v ins val Bs hl fit k cs b j Is ad eb. refine (trans (re φ ut v ins val Bs hl fit k cs b j Is ad eb) _).
   unfold kcont, iblock_original. exact (ai (mkInd (kc k) b) (uc k) v _ (pc k)).
Qed.
End GroupField.

(** A born group in the current genv [g]: the step data, the key data with
    the structural facts [group_joint_rec] reads ([bgr_shc],
    [bgr_caps_copies], [bgr_adm_length]), the names of the group (born
    name and containers) in the scope [P] of the fold (the names the later
    steps keep), and the field. *)
Record born_group {cf : checker_flags} (P : kername -> bool) (g : genv) : Type := {
 bgr_Σ : global_env; bgr_kn : kername; bgr_gt : genv; bgr_tg : kername;
 bgr_mt : mutual_inductive_body; bgr_caps : nat -> nat; bgr_nb : nat;
 bgr_K : Set; bgr_kc : bgr_K -> kername; bgr_cmd : bgr_K -> mutual_inductive_body;
 bgr_selc : bgr_K -> nat -> bool; bgr_uc : bgr_K -> Instance.t;
 bgr_copies : bgr_K -> list nat; bgr_m : bgr_K -> nat;
 bgr_Kf : valuation -> Instance.t -> list ZFSet -> bgr_K -> list ZFSet -> list ZFSet;
 bgr_adm : valuation -> Instance.t -> bgr_K -> list ZFSet -> SProp;
 bgr_shc : forall k, iblock_shape (bgr_cmd k) (bgr_selc k);
 bgr_caps_copies : forall k b j, nth_error (bgr_copies k) b = Some j -> bgr_caps j = bgr_m k;
 bgr_adm_length : forall v ut k cs, bgr_adm v ut k cs -> #|cs| = bgr_m k;
 bgr_names : P bgr_kn = true /\ forall k, P (bgr_kc k) = true;
 bgr_field : born_group_field bgr_Σ bgr_kn bgr_gt bgr_tg bgr_mt bgr_caps bgr_nb bgr_K bgr_kc bgr_uc bgr_copies
   bgr_Kf bgr_adm g }.
Arguments bgr_Σ {cf P g}. Arguments bgr_kn {cf P g}. Arguments bgr_gt {cf P g}. Arguments bgr_tg {cf P g}.
Arguments bgr_mt {cf P g}. Arguments bgr_caps {cf P g}. Arguments bgr_nb {cf P g}. Arguments bgr_K {cf P g}.
Arguments bgr_kc {cf P g}. Arguments bgr_cmd {cf P g}. Arguments bgr_selc {cf P g}. Arguments bgr_uc {cf P g}.
Arguments bgr_copies {cf P g}. Arguments bgr_m {cf P g}. Arguments bgr_Kf {cf P g}. Arguments bgr_adm {cf P g}.

(** The fold component: one group per born step so far. *)
Definition born_groups {cf : checker_flags} (P : kername -> bool) (g : genv) : Type := list (born_group P g).

Definition born_group_transport {cf : checker_flags} (P P' : kername -> bool) (g1 g2 : genv)
 (sub : forall c, P c = true -> P' c = true) (ag : ModelSets.Box (gind_agree P g1 g2)) (G : born_group P g1) :
 born_group P' g2.
Proof.
 destruct ag as [ag]. destruct G as [Σt kn gt tg mt caps nb K kc cmd selc uc copies m Kf adm shc cc al [pk pc] fld].
 refine {| bgr_Σ := Σt; bgr_kn := kn; bgr_gt := gt; bgr_tg := tg; bgr_mt := mt; bgr_caps := caps; bgr_nb := nb;
   bgr_K := K; bgr_kc := kc; bgr_cmd := cmd; bgr_selc := selc; bgr_uc := uc; bgr_copies := copies; bgr_m := m;
   bgr_Kf := Kf; bgr_adm := adm; bgr_shc := shc; bgr_caps_copies := cc; bgr_adm_length := al |}.
 - split; [exact (sub _ pk)|intros k; exact (sub _ (pc k))].
 - exact (born_group_field_transport Σt kn gt tg mt caps nb K kc uc copies Kf adm g1 g2 P pk pc ag fld).
Defined.

Definition born_groups_transport {cf : checker_flags} (P P' : kername -> bool) (g1 g2 : genv)
 (sub : forall c, P c = true -> P' c = true) (ag : ModelSets.Box (gind_agree P g1 g2)) (Gs : born_groups P g1) :
 born_groups P' g2 := map (born_group_transport P P' g1 g2 sub ag) Gs.

End ModelNestedBornJoint.
