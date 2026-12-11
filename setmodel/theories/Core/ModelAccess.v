(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelWfRec.

(** * Accessible operators on tuples of small sets

    The library behind the direct route for nested inductive types (run 241,
    from the prototypes of runs 239-240, design note R239-R240): a nested
    field is read with the container's own least fixed point, and the size of
    a least fixed point is bounded by ACCESSIBILITY instead of by an encoding
    of the nesting as a mutual block.

    A TUPLE is a family of sets indexed by sets ([ZFSet -> ZFSet]); an
    OCCURRENCE in a tuple [X] is a pair [⟨ i ; y ⟩] with [y ∈ X i].  The index
    of a block's family (a body index and a list of arguments) is coded as the
    set [fcode j args] (section [Families]).  An operator [Φ] on tuples is
    [A]-accessible with the canonical support [B], [g] ([AccC]) when every
    element [x] of a fibre [Φ X j] has the occurrences [g j x b], [b ∈ B j x ⊂ A],
    in [X], and is in [Φ X' j] for every tuple [X'] holding these occurrences.

    - [AccC_mono]: accessible operators are monotone.
    - [closed_of_accC]: an [A]-accessible operator mapping small tuples to
      small tuples, with [A] small, has a small least tuple: the least fixed
      point is bounded by the stages of the well-founded trees over [𝒫 A]
      ([ZFuniv_W]), each tree read canonically from an element by
      well-founded recursion ([WfRec] of [ModelWfRec]).
    - [lfpP_acc]: the nested case.  The least tuple of a joint operator
      [Θ X Y] in [Y] is accessible in the parameter [X], with the small set of
      paths [Paths] as bound.
    - Closure lemmas on readings ([AccR], one fibre): a constant, a hole at an
      index, an arrow and a dependent Π over a hole-free domain, a Σ over a
      hole-free first component, a product, a tagged sum over constructors,
      composition with an accessible tuple operator.
    - [AllC], the induction principle [T_ind], the well-founded subterm
      relation [subC_wf] and recursion [recC] on the least tuple.
    - Section [Families]: the same induction for operators on the families
      [fam] of [ModelWfRec] ([lfp_fam]), the form the blocks use.

    Plain IZFU: no choice, no excluded middle. *)

Module ModelAccess (Import Z : IZFU).
Include ModelWfRec.ModelWfRec Z.
Import L.

Set Default Goal Selector "!".

(** ** Helpers *)

Lemma in_prod A B x : x ∈ A ⨯ B ↔ (∃ a ∈ A, (∃ b ∈ B, x ≡ ⟨ a ; b ⟩)).
Proof.
  split.
  - intros h. apply ZFincomp in h. exact (sndS h).
  - intros [a [ha [b [hb e]]]]. exact (transpS (fun x => x ∈ A ⨯ B) (sym e) (setMkPair_typing ha hb)).
Qed.

Lemma repl_ext A f f' : (∀ a ∈ A, f a ≡ f' a) -> repl A f ≡ repl A f'.
Proof.
  intros e. apply ZFext.
  - intros y hy. apply in_repl in hy. destruct hy as [a [ha ey]].
    apply in_repl. exists a. split; [exact ha|exact (trans ey (e a ha))].
  - intros y hy. apply in_repl in hy. destruct hy as [a [ha ey]].
    apply in_repl. exists a. split; [exact ha|exact (trans ey (sym (e a ha)))].
Qed.

Lemma empty_not_one : ∅ ≡ oneS -> FalseS.
Proof. intros e. apply (ZFinempty ∅). exact (transpS (fun s => ∅ ∈ s) (sym e) empty_in_oneS). Qed.

Lemma pair_eta r p i : r ≡ ⟨ p ; i ⟩ -> r ≡ ⟨ pfst r ; psnd r ⟩.
Proof.
  intros e. refine (trans e _). apply fequal2.
  - exact (sym (trans (fequal pfst e) (pfst_pair p i))).
  - exact (sym (trans (fequal psnd e) (psnd_pair p i))).
Qed.

Lemma pfst_eq r p i : r ≡ ⟨ p ; i ⟩ -> pfst r ≡ p.
Proof. intros e. exact (trans (fequal pfst e) (pfst_pair p i)). Qed.

Lemma psnd_eq r p i : r ≡ ⟨ p ; i ⟩ -> psnd r ≡ i.
Proof. intros e. exact (trans (fequal psnd e) (psnd_pair p i)). Qed.

Lemma pow_small n A B : A ∈ 𝕍 n -> B ⊂ A -> B ∈ 𝕍 n.
Proof. intros hA h. apply (ZFuniv_trans _ _ (𝒫 A)); [apply ZFinpower; exact h|exact (ZFuniv_power _ _ hA)]. Qed.

Lemma one_in_singl : oneS ∈ setSingl oneS.
Proof. exact (sndS (inSetSingl oneS oneS) (eqS_refl _)). Qed.

(** Sets of pairs [⟨ a ; b ⟩], [a ∈ A], [b ∈ F a]. *)
Definition dpairs (A : ZFSet) (F : ZFSet -> ZFSet) : ZFSet :=
  ⋃ (repl A (fun a => repl (F a) (fun b => ⟨ a ; b ⟩))).

Lemma in_dpairs A F p : p ∈ dpairs A F ↔ (∃ a ∈ A, (∃ b ∈ F a, p ≡ ⟨ a ; b ⟩)).
Proof.
  split.
  - intros h. apply ZFinunion in h. destruct h as [s [hs hp]]. apply in_repl in hs.
    destruct hs as [a [ha e]]. exists a. split; [exact ha|].
    apply (transpS (fun s => p ∈ s) e) in hp. apply in_repl in hp. exact hp.
  - intros [a [ha [b [hb e]]]]. apply ZFinunion. exists (repl (F a) (fun b => ⟨ a ; b ⟩)).
    split; [exact (repl_in _ _ _ ha)|]. apply in_repl. exists b. now split.
Qed.

Lemma dpairs_sub A F C : (∀ a ∈ A, F a ⊂ C) -> dpairs A F ⊂ A ⨯ C.
Proof.
  intros h p hp. apply in_dpairs in hp. destruct hp as [a [ha [b [hb e]]]].
  exact (transpS (fun p => p ∈ _) (sym e) (setMkPair_typing ha (h a ha b hb))).
Qed.

(** ** Tuples and occurrences *)

Definition TSp (n : nat) (X : ZFSet -> ZFSet) : SProp := forall i, X i ∈ 𝕍 n.

Definition tle (X X' : ZFSet -> ZFSet) : SProp := forall i, X i ⊂ X' i.

(** [o] is an occurrence in [X]. *)
Definition InT (X : ZFSet -> ZFSet) (o : ZFSet) : SProp :=
  exS ZFSet (fun i => exS ZFSet (fun y => o ≡ ⟨ i ; y ⟩ ∧ y ∈ X i)).

Lemma InT_pair X i y : InT X ⟨ i ; y ⟩ ↔ y ∈ X i.
Proof.
  split.
  - intros [i' [y' [e h]]]. destruct (pair_inj _ _ _ _ e) as [e1 e2].
    exact (transpS (fun y => y ∈ X i) (sym e2) (transpS (fun i => y' ∈ X i) (sym e1) h)).
  - intros h. exists i, y. split; [reflexivity|exact h].
Qed.

Lemma InT_eta X o : InT X o -> o ≡ ⟨ pfst o ; psnd o ⟩ ∧ psnd o ∈ X (pfst o).
Proof.
  intros [i [y [e h]]]. split; [exact (pair_eta _ _ _ e)|].
  exact (transpS (fun y => y ∈ X (pfst o)) (sym (psnd_eq _ _ _ e))
    (transpS (fun i => y ∈ X i) (sym (pfst_eq _ _ _ e)) h)).
Qed.

Lemma InT_mono X X' o : tle X X' -> InT X o -> InT X' o.
Proof. intros hle [i [y [e h]]]. exists i, y. split; [exact e|exact (hle i y h)]. Qed.

Lemma InT_univ n X o : TSp n X -> InT X o -> psnd o ∈ 𝕍 n.
Proof. intros hX h. exact (ZFuniv_trans _ _ _ (sndS (InT_eta X o h)) (hX _)). Qed.

Lemma InT_of X Y o : InT X o -> psnd o ∈ Y (pfst o) -> InT Y o.
Proof.
  intros h hy. exists (pfst o), (psnd o). split; [exact (fstS (InT_eta X o h))|exact hy].
Qed.

(** ** Accessibility *)

Section Acc.
Context (n : nat).

(** A READING: one fibre, a set computed from a tuple. *)
Definition AccR (F : (ZFSet -> ZFSet) -> ZFSet) (A : ZFSet) (B : ZFSet -> ZFSet)
    (g : ZFSet -> ZFSet -> ZFSet) : SProp :=
  forall X, TSp n X -> forall x, x ∈ F X ->
    B x ⊂ A ∧ (forall b, b ∈ B x -> InT X (g x b)) ∧
    (forall X', TSp n X' -> (forall b, b ∈ B x -> InT X' (g x b)) -> x ∈ F X').

(** Canonical [A]-accessibility of an operator on tuples: every fibre. *)
Definition AccC (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (A : ZFSet)
    (B : ZFSet -> ZFSet -> ZFSet) (g : ZFSet -> ZFSet -> ZFSet -> ZFSet) : SProp :=
  forall j, AccR (fun X => Φ X j) A (B j) (g j).

(** ConLeche's [AccTuple]: SOME support per element. *)
Definition AccE (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (A : ZFSet) : SProp :=
  forall X, TSp n X -> forall j x, x ∈ Φ X j ->
    exS ZFSet (fun B => B ⊂ A ∧ exS (ZFSet -> ZFSet) (fun g =>
      (forall b, b ∈ B -> InT X (g b)) ∧
      (forall X', TSp n X' -> (forall b, b ∈ B -> InT X' (g b)) -> x ∈ Φ X' j))).

Definition Maps (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) : SProp :=
  forall X, TSp n X -> TSp n (Φ X).

Definition Mono (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) : SProp :=
  forall X X', TSp n X -> TSp n X' -> tle X X' -> tle (Φ X) (Φ X').

Lemma AccC_E Φ A B g : AccC Φ A B g -> AccE Φ A.
Proof.
  intros h X hX j x hx. destruct (h j X hX x hx) as [h1 [h2 h3]].
  exists (B j x). split; [exact h1|]. exists (g j x). split; [exact h2|exact h3].
Qed.

Lemma AccE_mono Φ A : AccE Φ A -> Mono Φ.
Proof.
  intros h X X' hX hX' hsub j x hx.
  destruct (h X hX j x hx) as [B [_ [g [hg hs]]]].
  apply (hs X' hX'). intros b hb. exact (InT_mono _ _ _ hsub (hg b hb)).
Qed.

Lemma AccC_mono Φ A B g : AccC Φ A B g -> Mono Φ.
Proof. intros h. exact (AccE_mono Φ A (AccC_E Φ A B g h)). Qed.

Lemma AccR_mono F A B g : AccR F A B g ->
  forall X X', TSp n X -> TSp n X' -> tle X X' -> F X ⊂ F X'.
Proof.
  intros h X X' hX hX' hsub x hx. destruct (h X hX x hx) as [_ [hg hs]].
  apply (hs X' hX'). intros b hb. exact (InT_mono _ _ _ hsub (hg b hb)).
Qed.

(** Readings may be replaced by equal ones. *)
Lemma AccR_ext F F' A B B' g g' :
  (forall X, F X ≡ F' X) -> (forall x, B x ≡ B' x) -> (forall x b, g x b ≡ g' x b) ->
  AccR F A B g -> AccR F' A B' g'.
Proof.
  intros eF eB eg h X hX x hx.
  destruct (h X hX x (transpS (fun s => x ∈ s) (sym (eF X)) hx)) as [h1 [h2 h3]].
  split; [|split].
  - exact (transpS (fun s => s ⊂ A) (eB x) h1).
  - intros b hb. apply (transpS (fun s => b ∈ s) (sym (eB x))) in hb.
    exact (transpS (InT X) (eg x b) (h2 b hb)).
  - intros X' hX' hit. apply (transpS (fun s => x ∈ s) (eF X')). apply (h3 X' hX').
    intros b hb. exact (transpS (InT X') (sym (eg x b)) (hit b (transpS (fun s => b ∈ s) (eB x) hb))).
Qed.

(** ** The least tuple, impredicatively (no size assumed) *)

Section Lfp.
Context (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet).

Definition clP (P : ZFSet -> ZFSet -> SProp) : SProp :=
  forall X, TSp n X -> (forall i z, z ∈ X i -> P i z) -> forall j x, x ∈ Φ X j -> P j x.

Definition Lp (j x : ZFSet) : SProp := forall P, clP P -> P j x.

Lemma Lp_closed : clP Lp.
Proof. intros X hX hz j x hx P hP. apply (hP X hX); [|exact hx]. intros i z h. exact (hz i z h P hP). Qed.

Lemma Lp_ind (P : ZFSet -> ZFSet -> SProp) :
  (forall X, TSp n X -> (forall i z, z ∈ X i -> Lp i z ∧ P i z) -> forall j x, x ∈ Φ X j -> P j x) ->
  forall j x, Lp j x -> P j x.
Proof.
  intros hP j x hx.
  enough (h : Lp j x ∧ P j x) by exact (sndS h).
  apply hx. intros X hX hz j' y hy. split.
  - apply (Lp_closed X hX); [|exact hy]. intros i z h. exact (fstS (hz i z h)).
  - exact (hP X hX hz j' y hy).
Qed.

Lemma Lp_inv j x : Lp j x ->
  exS (ZFSet -> ZFSet) (fun X => TSp n X ∧ (forall i z, z ∈ X i -> Lp i z) ∧ x ∈ Φ X j).
Proof.
  revert j x.
  apply (Lp_ind (fun j x => exS (ZFSet -> ZFSet) (fun X => TSp n X ∧ (forall i z, z ∈ X i -> Lp i z) ∧ x ∈ Φ X j))).
  intros X hX hz j y hy. exists X. split; [exact hX|split; [|exact hy]].
  intros i z h. exact (fstS (hz i z h)).
Qed.

Lemma Lp_univ j x : Maps Φ -> Lp j x -> x ∈ 𝕍 n.
Proof.
  intros hm hx. destruct (Lp_inv j x hx) as [X [hX [_ h]]].
  exact (ZFuniv_trans _ _ _ h (hm X hX j)).
Qed.

(** The least tuple: each fibre is a subset of [𝕍 n]; [mu_small_C] shows
    it is an element of [𝕍 n]. *)
Definition mu (j : ZFSet) : ZFSet := { x ϵ 𝕍 n ∣ Lp j x }.

Lemma in_mu j x : Maps Φ -> x ∈ mu j ↔ Lp j x.
Proof.
  intros hm. split.
  - intros h. apply ZFincomp in h. exact (sndS h).
  - intros h. apply ZFincomp. split; [exact (Lp_univ j x hm h)|exact h].
Qed.

Section LfpLaws.
  Context (hmaps : Maps Φ) (hmono : Mono Φ) (hsmall : TSp n mu).

  Lemma mu_closed : tle (Φ mu) mu.
  Proof.
    intros j x hx. apply (in_mu j x hmaps). apply (Lp_closed mu hsmall); [|exact hx].
    intros i z hz. exact (fstS (in_mu i z hmaps) hz).
  Qed.

  Lemma mu_unfold : tle mu (Φ mu).
  Proof.
    intros j x hx. apply (in_mu j x hmaps) in hx. destruct (Lp_inv j x hx) as [X [hX [hz h]]].
    refine (hmono X mu hX hsmall _ j x h). intros i z h'. exact (sndS (in_mu i z hmaps) (hz i z h')).
  Qed.

  Lemma mu_least C : TSp n C -> tle (Φ C) C -> tle mu C.
  Proof.
    intros hC hcl j x hx. apply (in_mu j x hmaps) in hx. revert j x hx. apply Lp_ind.
    intros X hX hz j x hx. apply hcl. refine (hmono X C hX hC _ j x hx).
    intros i z h. exact (sndS (hz i z h)).
  Qed.
End LfpLaws.

(** The support relation is well founded on the least tuple: induction on
    occurrence codes [t = ⟨ j ; x ⟩]. *)
Section LpWf.
  Context (B : ZFSet -> ZFSet -> ZFSet) (g : ZFSet -> ZFSet -> ZFSet -> ZFSet).
  Context (hsupp : forall X, TSp n X -> forall j x, x ∈ Φ X j -> forall b, b ∈ B j x -> InT X (g j x b)).

  Definition supChild (c t : ZFSet) : SProp :=
    exS ZFSet (fun b => b ∈ B (pfst t) (psnd t) ∧ c ≡ g (pfst t) (psnd t) b).

  Definition Lpc (t : ZFSet) : SProp := Lp (pfst t) (psnd t).

  Lemma Lp_wf (P : ZFSet -> SProp) :
    (forall t, Lpc t -> (forall c, supChild c t -> P c) -> P t) -> forall t, Lpc t -> P t.
  Proof.
    intros hP.
    enough (h : forall j x, Lp j x -> forall t, pfst t ≡ j -> psnd t ≡ x -> P t)
      by (intros t ht; exact (h _ _ ht t (eqS_refl _) (eqS_refl _))).
    refine (Lp_ind (fun j x => forall t, pfst t ≡ j -> psnd t ≡ x -> P t) _).
    intros X hX hz j x hx t e1 e2. destruct e1, e2. apply hP.
    - unfold Lpc. apply (Lp_closed X hX); [|exact hx]. intros i z h. exact (fstS (hz i z h)).
    - intros c [b [hb e]]. destruct (InT_eta X _ (hsupp X hX _ _ hx b hb)) as [ec hin].
      apply (transpS P (sym e)).
      exact (sndS (hz _ _ hin) _ (eqS_refl _) (eqS_refl _)).
  Qed.
End LpWf.

End Lfp.

(** ** A small bound for the least tuple

    Trees are sets: the W-type of [ZFuniv_W] with shapes [𝒫 A] and arity
    [s ↦ s].  The stage of a tree is the impredicative relation [Rel]; its
    smallness is proved by W-induction.  Each element of the least tuple
    has a canonical tree ([ct]), by well-founded recursion along its
    support. *)

Section Trees.
  Context (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet).
  Context (A : ZFSet) (hA : A ∈ 𝕍 n) (hmaps : Maps Φ) (hmono : Mono Φ).
  Context (W : ZFSet) (hW1 : W ∈ 𝕍 n)
    (hW2 : forall w, w ∈ W ↔ (∃ a ∈ 𝒫 A, exS ZFSet (fun f => ZFgraph f a W ∧ w ≡ ZFpair a f)))
    (hW3 : forall P : ZFSet -> SProp,
         (forall a f, a ∈ 𝒫 A -> ZFgraph f a W ->
            (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
         ∀ w ∈ W, P w).

  Definition childOf (f c : ZFSet) : SProp := exS ZFSet (fun b => ZFpair b c ∈ f).

  Definition clR (R : ZFSet -> ZFSet -> ZFSet -> SProp) : SProp :=
    forall s f X j y, s ∈ 𝒫 A -> ZFgraph f s W -> TSp n X ->
      (forall i z, z ∈ X i -> exS ZFSet (fun c => childOf f c ∧ R c i z)) -> y ∈ Φ X j ->
      R (ZFpair s f) j y.

  (** [Rel t j y]: [y] is in the fibre at [j] of the stage of the tree [t]. *)
  Definition Rel (t j y : ZFSet) : SProp := forall R, clR R -> R t j y.

  Lemma Rel_closed : clR Rel.
  Proof.
    intros s f X j y hs hf hX hz hy R hR. apply (hR s f X j y hs hf hX); [|exact hy].
    intros i z h. destruct (hz i z h) as [c [hc hr]]. exists c. split; [exact hc|exact (hr R hR)].
  Qed.

  Definition RelStep (t j y : ZFSet) : SProp :=
    exS ZFSet (fun s => exS ZFSet (fun f => exS (ZFSet -> ZFSet) (fun X =>
      t ≡ ZFpair s f ∧ TSp n X ∧
      (forall i z, z ∈ X i -> exS ZFSet (fun c => childOf f c ∧ Rel c i z)) ∧ y ∈ Φ X j))).

  Lemma Rel_inv t j y : Rel t j y -> RelStep t j y.
  Proof.
    intros h.
    enough (h' : Rel t j y ∧ RelStep t j y) by exact (sndS h').
    apply h. intros s f X j' y' hs hf hX hz hy. split.
    - apply (Rel_closed s f X j' y' hs hf hX); [|exact hy].
      intros i z hzX. destruct (hz i z hzX) as [c [hc hr]]. exists c. split; [exact hc|exact (fstS hr)].
    - exists s, f, X. split; [reflexivity|split; [exact hX|split; [|exact hy]]].
      intros i z hzX. destruct (hz i z hzX) as [c [hc hr]]. exists c. split; [exact hc|exact (fstS hr)].
  Qed.

  Lemma Rel_univ t j y : Rel t j y -> y ∈ 𝕍 n.
  Proof.
    intros h. destruct (Rel_inv t j y h) as [s [f [X [_ [hX [_ hy]]]]]].
    exact (ZFuniv_trans _ _ _ hy (hmaps X hX j)).
  Qed.

  Definition Stage (t j : ZFSet) : ZFSet := { y ϵ 𝕍 n ∣ Rel t j y }.

  Definition Ch (f j : ZFSet) : ZFSet := ⋃ (repl f (fun p => Stage (psnd p) j)).

  Lemma graph_sub_prod f s : s ∈ 𝒫 A -> ZFgraph f s W -> f ⊂ (A ⨯ W).
  Proof.
    intros hs [hf _] p hp. destruct (hf p hp) as [x [hx [y [hy e]]]].
    apply ZFinpower in hs.
    refine (transpS (fun q => q ∈ A ⨯ W) (sym e) _). exact (setMkPair_typing (hs x hx) hy).
  Qed.

  Lemma graph_univ f s : s ∈ 𝒫 A -> ZFgraph f s W -> f ∈ 𝕍 n.
  Proof.
    intros hs hf. apply (pow_small _ (A ⨯ W)); [|exact (graph_sub_prod f s hs hf)].
    apply setProd_typing; [exact hA|exact hW1].
  Qed.

  Lemma Stage_small : ∀ t ∈ W, TSp n (Stage t).
  Proof.
    apply hW3. intros s f hs hf IH.
    assert (hfs : f ∈ 𝕍 n) by exact (graph_univ f s hs hf).
    assert (hU : TSp n (Ch f)).
    { intros j.
      assert (hrep : forall q, q ∈ repl f (fun p => Stage (psnd p) j) -> q ∈ 𝕍 n).
      { intros q hq. apply in_repl in hq. destruct hq as [p [hp e]].
        destruct ((fstS hf) p hp) as [x [_ [y [_ e']]]].
        refine (transpS (fun q => q ∈ 𝕍 n) (sym e) _).
        refine (transpS (fun p => Stage (psnd p) j ∈ 𝕍 n) (sym e') _).
        refine (transpS (fun y => Stage y j ∈ 𝕍 n) (sym (psnd_pair x y)) _).
        apply (IH x y). exact (transpS (fun p => p ∈ f) e' hp). }
      apply union_in_univ; [|exact hrep]. apply repl_in_univ; [exact hfs|].
      intros p hp. apply hrep. exact (repl_in _ _ p hp). }
    intros j.
    apply (pow_small _ (Φ (Ch f) j)); [exact (hmaps _ hU j)|].
    intros y hy. apply ZFincomp in hy. destruct hy as [_ hy].
    destruct (Rel_inv _ _ _ hy) as [s' [f' [X [e [hX [hz hyX]]]]]].
    destruct (pair_inj _ _ _ _ e) as [_ ef]. destruct ef.
    refine (hmono X (Ch f) hX hU _ j y hyX).
    intros i z hzX. destruct (hz i z hzX) as [c [[b hbc] hr]].
    apply ZFinunion. exists (Stage c i). split.
    - apply in_repl. exists (ZFpair b c). split; [exact hbc|]. exact (fequal (fun c => Stage c i) (sym (psnd_pair b c))).
    - apply ZFincomp. split; [exact (ZFuniv_trans _ _ _ hzX (hX i))|exact hr].
  Qed.

  Definition Lim (j : ZFSet) : ZFSet := ⋃ (repl W (fun t => Stage t j)).

  Lemma Lim_small : TSp n Lim.
  Proof.
    intros j. apply union_in_univ.
    - apply repl_in_univ; [exact hW1|]. intros t ht. exact (Stage_small t ht j).
    - intros q hq. apply in_repl in hq. destruct hq as [t [ht e]].
      exact (transpS (fun q => q ∈ 𝕍 n) (sym e) (Stage_small t ht j)).
  Qed.

  Lemma in_Lim t j y : t ∈ W -> Rel t j y -> y ∈ Lim j.
  Proof.
    intros ht hr. apply ZFinunion. exists (Stage t j). split; [exact (repl_in _ _ _ ht)|].
    apply ZFincomp. split; [exact (Rel_univ t j y hr)|exact hr].
  Qed.

  (** The tuple of the occurrences [g b], [b ∈ Bs]. *)
  Definition sup (Bs : ZFSet) (g : ZFSet -> ZFSet) (i : ZFSet) : ZFSet :=
    { z ϵ repl Bs (fun b => psnd (g b)) ∣ ∃ b ∈ Bs, g b ≡ ⟨ i ; z ⟩ }.

  Lemma sup_small Bs g : Bs ⊂ A -> (forall b, b ∈ Bs -> psnd (g b) ∈ 𝕍 n) -> TSp n (sup Bs g).
  Proof.
    intros hB hg i. apply (pow_small _ (repl Bs (fun b => psnd (g b)))).
    - apply repl_in_univ; [exact (pow_small _ _ _ hA hB)|exact hg].
    - intros z hz. apply ZFincomp in hz. exact (fstS hz).
  Qed.

  Lemma sup_InT Bs g Y b : b ∈ Bs -> InT Y (g b) -> InT (sup Bs g) (g b).
  Proof.
    intros hb h. destruct (InT_eta Y _ h) as [e _]. apply (InT_of Y); [exact h|].
    apply ZFincomp. split.
    - apply in_repl. exists b. split; [exact hb|reflexivity].
    - exists b. split; [exact hb|exact e].
  Qed.

  (** The node step. *)
  Lemma node_rel (Bs : ZFSet) (g F : ZFSet -> ZFSet) j y :
    Bs ⊂ A ->
    (forall b, b ∈ Bs -> psnd (g b) ∈ 𝕍 n ∧ F b ∈ W ∧ (forall i z, g b ≡ ⟨ i ; z ⟩ -> Rel (F b) i z)) ->
    y ∈ Φ (sup Bs g) j ->
    ZFpair Bs (lam Bs F) ∈ W ∧ Rel (ZFpair Bs (lam Bs F)) j y.
  Proof.
    intros hB hb hy.
    assert (hBs : Bs ∈ 𝒫 A) by (apply ZFinpower; exact hB).
    assert (hgr : ZFgraph (lam Bs F) Bs W).
    { split.
      - intros p hp. apply in_lam in hp. destruct hp as [x [hx e]].
        exists x. split; [exact hx|]. exists (F x). split; [exact (fstS (sndS (hb x hx)))|exact e].
      - intros x hx. exists (F x). split; [split; [exact (fstS (sndS (hb x hx)))|exact (pair_in_lam _ _ _ hx)]|].
        intros y' [_ hy']. apply in_lam in hy'. destruct hy' as [x' [_ e]].
        destruct (pair_inj _ _ _ _ e) as [e1 e2]. destruct e1. exact (sym e2). }
    split.
    - apply hW2. exists Bs. split; [exact hBs|]. exists (lam Bs F). split; [exact hgr|reflexivity].
    - apply (Rel_closed Bs (lam Bs F) (sup Bs g) j y hBs hgr); [| |exact hy].
      + apply sup_small; [exact hB|]. intros b h. exact (fstS (hb b h)).
      + intros i z hz. apply ZFincomp in hz. destruct hz as [_ [b [hbB e]]].
        exists (F b). split; [exists b; exact (pair_in_lam _ _ _ hbB)|].
        exact (sndS (sndS (hb b hbB)) i z e).
  Qed.

  Lemma mu_small_of_trees :
    (forall j y, Lp Φ j y -> exS ZFSet (fun t => t ∈ W ∧ Rel t j y)) -> TSp n (mu Φ).
  Proof.
    intros h j. apply (pow_small _ (Lim j)); [exact (Lim_small j)|].
    intros y hy. apply (in_mu Φ j y hmaps) in hy.
    destruct (h j y hy) as [t [ht hr]]. exact (in_Lim t j y ht hr).
  Qed.

  (** Choice-free: the canonical tree of an occurrence, by well-founded
      recursion along its canonical support. *)
  Section Canonical.
    Context (B : ZFSet -> ZFSet -> ZFSet) (g : ZFSet -> ZFSet -> ZFSet -> ZFSet) (hacc : AccC Φ A B g).

    Lemma acc_supp : forall X, TSp n X -> forall j x, x ∈ Φ X j -> forall b, b ∈ B j x -> InT X (g j x b).
    Proof. intros X hX j x hx b hb. exact (fstS (sndS (hacc j X hX x hx)) b hb). Qed.

    Definition ctStep (t : ZFSet) (f : ZFSet -> ZFSet) : ZFSet :=
      ZFpair (B (pfst t) (psnd t)) (lam (B (pfst t) (psnd t)) (fun b => f (g (pfst t) (psnd t) b))).

    Definition ct : ZFSet -> ZFSet := rval (Lpc Φ) (supChild B g) ctStep.

    Lemma ct_spec : forall t, Lpc Φ t -> ct t ∈ W ∧ Rel (ct t) (pfst t) (psnd t).
    Proof.
      refine (rval_in (Lpc Φ) (supChild B g) (Lp_wf Φ B g acc_supp) ctStep (fun _ _ => TrueS)
        (fun _ _ _ _ => ttS) _ (fun t v => v ∈ W ∧ Rel v (pfst t) (psnd t)) _).
      - intros t f f' _ _ e. unfold ctStep. apply fequal.
        apply lam_ext; [reflexivity|]. intros b hb. apply e. exists b. now split.
      - intros t f ht IH. destruct (Lp_inv Φ _ _ ht) as [X0 [hX0 [_ hyX]]].
        destruct (hacc _ X0 hX0 _ hyX) as [hB [hg hs]].
        apply (node_rel _ (g (pfst t) (psnd t)) (fun b => f (g (pfst t) (psnd t) b))); [exact hB| |].
        + intros b hb. split; [exact (InT_univ n X0 _ hX0 (hg b hb))|].
          assert (hc : supChild B g (g (pfst t) (psnd t) b) t) by (exists b; now split).
          destruct (IH _ hc) as [h1 h2]. split; [exact h1|].
          intros i z e. exact (transpS (fun z => Rel _ i z) (psnd_eq _ _ _ e)
            (transpS (fun i => Rel _ i _) (pfst_eq _ _ _ e) h2)).
        + apply hs; [|intros b hb; exact (sup_InT _ _ X0 b hb (hg b hb))].
          apply sup_small; [exact hB|]. intros b hb. exact (InT_univ n X0 _ hX0 (hg b hb)).
    Qed.
  End Canonical.
End Trees.

Lemma W_trees A : A ∈ 𝕍 n -> exS ZFSet (fun W => W ∈ 𝕍 n ∧
  (forall w, w ∈ W ↔ (∃ a ∈ 𝒫 A, exS ZFSet (fun f => ZFgraph f a W ∧ w ≡ ZFpair a f))) ∧
  (forall P : ZFSet -> SProp,
     (forall a f, a ∈ 𝒫 A -> ZFgraph f a W -> (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
     ∀ w ∈ W, P w)).
Proof.
  intros hA. apply (ZFuniv_W n (𝒫 A) (fun s => s)); [exact (ZFuniv_power _ _ hA)|].
  intros a ha. exact (ZFuniv_trans _ _ _ ha (ZFuniv_power _ _ hA)).
Qed.

(** [closed_of_acc], choice-free: a canonically accessible operator mapping
    small tuples to small tuples has a small least tuple. *)
Theorem mu_small_C Φ A B g : A ∈ 𝕍 n -> Maps Φ -> AccC Φ A B g -> TSp n (mu Φ).
Proof.
  intros hA hmaps hacc. destruct (W_trees A hA) as [W [hW1 [hW2 hW3]]].
  pose proof (AccC_mono Φ A B g hacc) as hmono.
  eapply (mu_small_of_trees Φ A hA hmaps hmono W hW1 hW3).
  intros j y hy. exists (ct Φ B g ⟨ j ; y ⟩).
  assert (ht : Lpc Φ ⟨ j ; y ⟩).
  { unfold Lpc. exact (transpS (fun y => Lp Φ _ y) (sym (psnd_pair j y))
      (transpS (fun j => Lp Φ j y) (sym (pfst_pair j y)) hy)). }
  destruct (ct_spec Φ A hA W hW2 B g hacc _ ht) as [h1 h2]. split; [exact h1|].
  exact (transpS (fun y => Rel Φ A W _ j y) (psnd_pair j y)
    (transpS (fun j => Rel Φ A W _ j _) (pfst_pair j y) h2)).
Qed.

Corollary closed_of_accC Φ A B g : A ∈ 𝕍 n -> Maps Φ -> AccC Φ A B g ->
  TSp n (mu Φ) ∧ tle (Φ (mu Φ)) (mu Φ) ∧ tle (mu Φ) (Φ (mu Φ)) ∧
  (forall C, TSp n C -> tle (Φ C) C -> tle (mu Φ) C).
Proof.
  intros hA hmaps hacc. pose proof (mu_small_C Φ A B g hA hmaps hacc) as hs.
  pose proof (AccC_mono Φ A B g hacc) as hmono.
  split; [exact hs|split; [exact (mu_closed Φ hmaps hs)|split; [exact (mu_unfold Φ hmaps hmono hs)|]]].
  intros C hC hcl. exact (mu_least Φ hmaps hmono C hC hcl).
Qed.

End Acc.

(** ** Paths: a small set of [AY]-lists ending in an [AX]-tag, itself a least
    tuple (constant in its index) obtained from [mu_small_C]. *)

Section Paths.
Context (n : nat) (AX AY : ZFSet) (hAX : AX ∈ 𝕍 n) (hAY : AY ∈ 𝕍 n).

Definition PathOp (Z : ZFSet -> ZFSet) (_ : ZFSet) : ZFSet :=
  (oneS ⨯ AX) ∪ (setSingl oneS ⨯ (AY ⨯ Z ∅)).
Definition BP (_ p : ZFSet) : ZFSet := { z ϵ oneS ∣ pfst p ≡ oneS }.
Definition gP (_ p _ : ZFSet) : ZFSet := ⟨ ∅ ; psnd (psnd p) ⟩.

Lemma PathOp_maps : Maps n PathOp.
Proof.
  intros Z hZ j. apply setUnion_typing; apply setProd_typing.
  - exact (oneS_in_univ n).
  - exact hAX.
  - exact (setSingl_sorting (oneS_in_univ n)).
  - exact (setProd_typing n hAY (hZ ∅)).
Qed.

Lemma path_left a Z j : a ∈ AX -> ⟨ ∅ ; a ⟩ ∈ PathOp Z j.
Proof. intros ha. apply inSetUnion. left. exact (setMkPair_typing empty_in_oneS ha). Qed.

Lemma path_right b q Z j : b ∈ AY -> q ∈ Z ∅ -> ⟨ oneS ; ⟨ b ; q ⟩ ⟩ ∈ PathOp Z j.
Proof.
  intros hb hq. apply inSetUnion. right.
  exact (setMkPair_typing one_in_singl (setMkPair_typing hb hq)).
Qed.

Lemma PathOp_acc : AccC n PathOp oneS BP gP.
Proof.
  intros j Z hZ p hp.
  assert (hcase : (exS ZFSet (fun a => p ≡ ⟨ ∅ ; a ⟩ ∧ a ∈ AX)) ∨
                  (exS ZFSet (fun b => exS ZFSet (fun q => p ≡ ⟨ oneS ; ⟨ b ; q ⟩ ⟩ ∧ b ∈ AY ∧ q ∈ Z ∅)))).
  { apply inSetUnion in hp. destruct hp as [h|h].
    - left. apply in_prod in h. destruct h as [o [ho [a [ha e]]]].
      apply in_oneS in ho. exists a. split; [exact (trans e (fequal2 setMkPair ho (eqS_refl _)))|exact ha].
    - right. apply in_prod in h. destruct h as [o [ho [r [hr e]]]].
      apply inSetSingl in ho.
      apply in_prod in hr. destruct hr as [b [hb [q [hq e']]]].
      exists b, q. split; [|now split]. exact (trans e (fequal2 setMkPair ho e')). }
  split; [|split].
  - intros z hz. apply ZFincomp in hz. exact (fstS hz).
  - intros z hz. apply ZFincomp in hz. destruct hz as [_ hpf]. apply InT_pair.
    destruct hcase as [[a [e _]]|[b [q [e [_ hq]]]]].
    + destruct (empty_not_one (trans (sym (pfst_eq _ _ _ e)) hpf)).
    + refine (transpS (fun q => q ∈ Z ∅) _ hq).
      exact (sym (psnd_eq _ _ _ (psnd_eq _ _ _ e))).
  - intros Z' hZ' hit. destruct hcase as [[a [e ha]]|[b [q [e [hb hq]]]]].
    + exact (transpS (fun p => p ∈ PathOp Z' j) (sym e) (path_left a Z' j ha)).
    + assert (h0 : ∅ ∈ BP j p) by (apply ZFincomp; split; [exact empty_in_oneS|exact (pfst_eq _ _ _ e)]).
      pose proof (hit ∅ h0) as hq'. unfold gP in hq'. apply InT_pair in hq'.
      apply (transpS (fun p => p ∈ PathOp Z' j) (sym e)).
      exact (path_right b q Z' j hb (transpS (fun x => x ∈ Z' ∅) (psnd_eq _ _ _ (psnd_eq _ _ _ e)) hq')).
Qed.

Definition Paths : ZFSet := mu n PathOp ∅.

Lemma Paths_tsmall : TSp n (mu n PathOp).
Proof. exact (mu_small_C n PathOp oneS BP gP (oneS_in_univ n) PathOp_maps PathOp_acc). Qed.

Lemma Paths_small : Paths ∈ 𝕍 n.
Proof. exact (Paths_tsmall ∅). Qed.

Lemma paths_left a : a ∈ AX -> ⟨ ∅ ; a ⟩ ∈ Paths.
Proof. intros ha. apply (mu_closed n PathOp PathOp_maps Paths_tsmall ∅). exact (path_left a _ _ ha). Qed.

Lemma paths_right b q : b ∈ AY -> q ∈ Paths -> ⟨ oneS ; ⟨ b ; q ⟩ ⟩ ∈ Paths.
Proof.
  intros hb hq. apply (mu_closed n PathOp PathOp_maps Paths_tsmall ∅). exact (path_right b q _ _ hb hq).
Qed.
End Paths.

(** ** [lfpP_acc]: the nested case

    [Θ X Y] has canonical supports in the parameter [X] ([BX]/[gX], bound
    [AX]) and in the recursive argument [Y] ([BY]/[gY], bound [AY]).  Then
    [X ↦ μ Y. Θ X Y] is canonically accessible with the bound [Paths]: the
    support of an element is the graph [V] from its paths to the parameter
    occurrences at their ends, by well-founded recursion. *)

Section Nested.
Context (n : nat) (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : ZFSet) (hAX : AX ∈ 𝕍 n) (hAY : AY ∈ 𝕍 n)
  (BX BY : ZFSet -> ZFSet -> ZFSet) (gX gY : ZFSet -> ZFSet -> ZFSet -> ZFSet).

Definition JMaps : SProp := forall X Y, TSp n X -> TSp n Y -> TSp n (Θ X Y).

Definition JAcc : SProp :=
  forall X Y, TSp n X -> TSp n Y -> forall j x, x ∈ Θ X Y j ->
    BX j x ⊂ AX ∧ BY j x ⊂ AY ∧
    (forall a, a ∈ BX j x -> InT X (gX j x a)) ∧ (forall b, b ∈ BY j x -> InT Y (gY j x b)) ∧
    (forall X' Y', TSp n X' -> TSp n Y' -> (forall a, a ∈ BX j x -> InT X' (gX j x a)) ->
       (forall b, b ∈ BY j x -> InT Y' (gY j x b)) -> x ∈ Θ X' Y' j).

Context (hmaps : JMaps) (hacc : JAcc).

Lemma inner_maps X : TSp n X -> Maps n (Θ X).
Proof. intros hX Y hY. exact (hmaps X Y hX hY). Qed.

Lemma inner_acc X : TSp n X -> AccC n (Θ X) AY BY gY.
Proof.
  intros hX j Y hY x hx. destruct (hacc X Y hX hY j x hx) as [_ [hB [hgX [hgY hs]]]].
  split; [exact hB|split; [exact hgY|]].
  intros Y' hY' h. exact (hs X Y' hX hY' hgX h).
Qed.

Definition Nest (X : ZFSet -> ZFSet) : ZFSet -> ZFSet := mu n (Θ X).

Lemma Nest_maps : Maps n Nest.
Proof. intros X hX. exact (mu_small_C n (Θ X) AY BY gY hAY (inner_maps X hX) (inner_acc X hX)). Qed.

Definition Lall (t : ZFSet) : SProp := exS (ZFSet -> ZFSet) (fun X => TSp n X ∧ Lpc n (Θ X) t).
Definition childY : ZFSet -> ZFSet -> SProp := supChild BY gY.

Lemma Lall_wf (P : ZFSet -> SProp) :
  (forall t, Lall t -> (forall c, childY c t -> P c) -> P t) -> forall t, Lall t -> P t.
Proof.
  intros hP t [X [hX ht]]. revert t ht.
  apply (Lp_wf n (Θ X) BY gY).
  - intros Y hY j x hx b hb. exact (fstS (sndS (sndS (sndS (hacc X Y hX hY j x hx)))) b hb).
  - intros t ht IH. apply hP; [|exact IH]. exists X. split; [exact hX|exact ht].
Qed.

Definition Hjy (j y : ZFSet) (f : ZFSet -> ZFSet) : ZFSet :=
  repl (BX j y) (fun a => ⟨ ⟨ ∅ ; a ⟩ ; gX j y a ⟩) ∪
  ⋃ (repl (BY j y) (fun b => repl (f (gY j y b)) (fun r => ⟨ ⟨ oneS ; ⟨ b ; pfst r ⟩ ⟩ ; psnd r ⟩))).

Definition Hstep (t : ZFSet) (f : ZFSet -> ZFSet) : ZFSet := Hjy (pfst t) (psnd t) f.

Lemma Hstep_ext t f f' : Lall t -> (forall c, childY c t -> TrueS) ->
  (forall c, childY c t -> f c ≡ f' c) -> Hstep t f ≡ Hstep t f'.
Proof.
  intros _ _ e. unfold Hstep, Hjy. apply fequal, fequal, repl_ext.
  intros b hb. apply (fequal (fun s => repl s _)). apply e. exists b. now split.
Qed.

Definition V : ZFSet -> ZFSet := rval Lall childY Hstep.

Lemma V_eq t : Lall t -> V t ≡ Hstep t V.
Proof.
  exact (rval_eq Lall childY Lall_wf Hstep (fun _ _ => TrueS) (fun _ _ _ _ => ttS) Hstep_ext t).
Qed.

Lemma in_Hjy j y f q : q ∈ Hjy j y f ↔
  ((∃ a ∈ BX j y, q ≡ ⟨ ⟨ ∅ ; a ⟩ ; gX j y a ⟩) ∨
   (∃ b ∈ BY j y, (∃ r ∈ f (gY j y b), q ≡ ⟨ ⟨ oneS ; ⟨ b ; pfst r ⟩ ⟩ ; psnd r ⟩))).
Proof.
  split.
  - intros h. apply inSetUnion in h. destruct h as [h|h].
    + left. apply in_repl in h. exact h.
    + right. apply ZFinunion in h. destruct h as [s [hs hq]]. apply in_repl in hs.
      destruct hs as [b [hb e]]. exists b. split; [exact hb|].
      apply (transpS (fun s => q ∈ s) e) in hq. apply in_repl in hq. exact hq.
  - intros [h|h]; apply inSetUnion.
    + left. apply in_repl. exact h.
    + right. destruct h as [b [hb [r [hr e]]]]. apply ZFinunion.
      exists (repl (f (gY j y b)) (fun r => ⟨ ⟨ oneS ; ⟨ b ; pfst r ⟩ ⟩ ; psnd r ⟩)).
      split; [exact (repl_in _ _ _ hb)|]. apply in_repl. exists r. now split.
Qed.

Lemma Lpc_pair Φ j y : Lp n Φ j y -> Lpc n Φ ⟨ j ; y ⟩.
Proof.
  intros h. unfold Lpc. exact (transpS (fun y => Lp n Φ _ y) (sym (psnd_pair j y))
    (transpS (fun j => Lp n Φ j y) (sym (pfst_pair j y)) h)).
Qed.

Lemma V_pair j y : Lall ⟨ j ; y ⟩ -> V ⟨ j ; y ⟩ ≡ Hjy j y V.
Proof.
  intros h. refine (trans (V_eq _ h) _). unfold Hstep.
  exact (fequal2 (fun a b => Hjy a b V) (pfst_pair j y) (psnd_pair j y)).
Qed.

Definition Qinv (X : ZFSet -> ZFSet) (j y v : ZFSet) : SProp :=
  (forall q, q ∈ v -> exS ZFSet (fun p => exS ZFSet (fun o => q ≡ ⟨ p ; o ⟩ ∧ p ∈ Paths n AX AY ∧ InT X o))) ∧
  (forall p o o', ⟨ p ; o ⟩ ∈ v -> ⟨ p ; o' ⟩ ∈ v -> o ≡ o') ∧
  (forall X', TSp n X' -> (forall p o, ⟨ p ; o ⟩ ∈ v -> InT X' o) -> Lp n (Θ X') j y).

Lemma V_inv X : TSp n X -> forall j y, Lp n (Θ X) j y -> Qinv X j y (V ⟨ j ; y ⟩).
Proof.
  intros hX. refine (Lp_ind n (Θ X) (fun j y => Qinv X j y (V ⟨ j ; y ⟩)) _).
  intros Y hY hz j y hy.
  assert (hL : Lall ⟨ j ; y ⟩).
  { exists X. split; [exact hX|]. apply Lpc_pair.
    apply (Lp_closed n (Θ X) Y hY); [|exact hy]. intros i z h. exact (fstS (hz i z h)). }
  destruct (hacc X Y hX hY j y hy) as [hBX [hBY [hgX [hgY hs]]]].
  assert (hch : forall b, b ∈ BY j y -> Qinv X (pfst (gY j y b)) (psnd (gY j y b)) (V (gY j y b))).
  { intros b hb. destruct (InT_eta Y _ (hgY b hb)) as [eo hin].
    refine (transpS (fun v => Qinv X _ _ v) (fequal V (sym eo)) _).
    exact (sndS (hz _ _ hin)). }
  apply (transpS (fun v => Qinv X j y v) (sym (V_pair j y hL))).
  split; [|split].
  - intros q hq. apply in_Hjy in hq. destruct hq as [[a [ha e]]|[b [hb [r [hr e]]]]].
    + exists ⟨ ∅ ; a ⟩, (gX j y a). split; [exact e|split; [|exact (hgX a ha)]].
      exact (paths_left n AX AY hAX hAY a (hBX a ha)).
    + destruct (fstS (hch b hb) r hr) as [p [o [er [hp ho]]]].
      exists ⟨ oneS ; ⟨ b ; pfst r ⟩ ⟩, (psnd r). split; [exact e|split].
      * apply (paths_right n AX AY hAX hAY b (pfst r) (hBY b hb)).
        exact (transpS (fun p => p ∈ _) (sym (pfst_eq _ _ _ er)) hp).
      * exact (transpS (InT X) (sym (psnd_eq _ _ _ er)) ho).
  - intros p o o' h h'. apply in_Hjy in h, h'.
    destruct h as [[a [ha e]]|[b [hb [r [hr e]]]]]; destruct h' as [[a' [ha' e']]|[b' [hb' [r' [hr' e']]]]].
    + destruct (pair_inj _ _ _ _ e) as [e1 e2]. destruct (pair_inj _ _ _ _ e') as [e1' e2'].
      destruct (pair_inj _ _ _ _ (trans (sym e1) e1')) as [_ ea].
      exact (trans e2 (trans (fequal (gX j y) ea) (sym e2'))).
    + destruct (pair_inj _ _ _ _ e) as [e1 _]. destruct (pair_inj _ _ _ _ e') as [e1' _].
      destruct (empty_not_one (fstS (pair_inj _ _ _ _ (trans (sym e1) e1')))).
    + destruct (pair_inj _ _ _ _ e) as [e1 _]. destruct (pair_inj _ _ _ _ e') as [e1' _].
      destruct (empty_not_one (fstS (pair_inj _ _ _ _ (trans (sym e1') e1)))).
    + destruct (pair_inj _ _ _ _ e) as [e1 e2]. destruct (pair_inj _ _ _ _ e') as [e1' e2'].
      destruct (pair_inj _ _ _ _ (sndS (pair_inj _ _ _ _ (trans (sym e1) e1')))) as [eb ep].
      destruct eb.
      pose proof (hch b hb) as [h1 [h2 _]].
      destruct (h1 r hr) as [p0 [i0 [er _]]]. destruct (h1 r' hr') as [p1 [i1 [er' _]]].
      assert (hr0 : ⟨ pfst r ; psnd r ⟩ ∈ V (gY j y b)) by exact (transpS (fun x => x ∈ _) (pair_eta _ _ _ er) hr).
      assert (hr1 : ⟨ pfst r ; psnd r' ⟩ ∈ V (gY j y b)).
      { refine (transpS (fun x => x ∈ _) _ hr'). refine (trans (pair_eta _ _ _ er') _).
        exact (fequal2 setMkPair (sym ep) (eqS_refl _)). }
      exact (trans e2 (trans (h2 _ _ _ hr0 hr1) (sym e2'))).
  - intros X' hX' hit.
    pose (Y' := sup (BY j y) (gY j y)).
    assert (hY' : TSp n Y').
    { apply (sup_small n AY hAY); [exact hBY|]. intros b hb. exact (InT_univ n Y _ hY (hgY b hb)). }
    apply (Lp_closed n (Θ X') Y' hY').
    + intros i z hzY. apply ZFincomp in hzY. destruct hzY as [_ [b [hb e]]].
      assert (hl : Lp n (Θ X') (pfst (gY j y b)) (psnd (gY j y b))).
      { apply (sndS (sndS (hch b hb)) X' hX').
        intros p o hpo. apply (hit ⟨ oneS ; ⟨ b ; p ⟩ ⟩ o). apply in_Hjy. right.
        exists b. split; [exact hb|]. exists ⟨ p ; o ⟩. split; [exact hpo|].
        exact (fequal2 setMkPair (fequal (setMkPair oneS) (fequal (setMkPair b) (sym (pfst_pair p o))))
                                  (sym (psnd_pair p o))). }
      exact (transpS (fun z => Lp n _ i z) (psnd_eq _ _ _ e)
        (transpS (fun i => Lp n _ i _) (pfst_eq _ _ _ e) hl)).
    + apply (hs X' Y' hX' hY').
      * intros a ha. apply (hit ⟨ ∅ ; a ⟩ (gX j y a)). apply in_Hjy. left. exists a. now split.
      * intros b hb. exact (sup_InT _ _ Y b hb (hgY b hb)).
Qed.

Definition Bmu (j y : ZFSet) : ZFSet := repl (V ⟨ j ; y ⟩) pfst.
Definition gmu (j y p : ZFSet) : ZFSet := app (V ⟨ j ; y ⟩) p.

Theorem lfpP_acc : AccC n Nest (Paths n AX AY) Bmu gmu.
Proof.
  intros j X hX y hy.
  apply (in_mu n (Θ X) j y (inner_maps X hX)) in hy.
  destruct (V_inv X hX j y hy) as [h1 [h2 h3]].
  assert (happ : forall p o, ⟨ p ; o ⟩ ∈ V ⟨ j ; y ⟩ -> gmu j y p ≡ o).
  { intros p o h. apply app_unique; [exact h|]. intros o' h'. exact (h2 _ _ _ h' h). }
  assert (hB : forall p, p ∈ Bmu j y ->
    exS ZFSet (fun o => ⟨ p ; o ⟩ ∈ V ⟨ j ; y ⟩ ∧ InT X o ∧ p ∈ Paths n AX AY)).
  { intros p hp. apply in_repl in hp. destruct hp as [q [hq e]].
    destruct (h1 q hq) as [p0 [o [eq [hp0 ho]]]].
    assert (ep : p ≡ p0) by exact (trans e (pfst_eq _ _ _ eq)).
    exists o. split; [|split; [exact ho|exact (transpS (fun x => x ∈ _) (sym ep) hp0)]].
    exact (transpS (fun x => ⟨ x ; o ⟩ ∈ _) (sym ep) (transpS (fun x => x ∈ _) eq hq)). }
  split; [|split].
  - intros p hp. destruct (hB p hp) as [o [_ [_ h]]]. exact h.
  - intros p hp. destruct (hB p hp) as [o [h [ho _]]].
    exact (transpS (InT X) (sym (happ p o h)) ho).
  - intros X' hX' hit. apply (in_mu n (Θ X') j y (inner_maps X' hX')).
    apply (h3 X' hX'). intros p o h.
    assert (hp : p ∈ Bmu j y).
    { apply in_repl. exists ⟨ p ; o ⟩. split; [exact h|exact (sym (pfst_pair p o))]. }
    exact (transpS (InT X') (happ p o h) (hit p hp)).
Qed.

(** Hence the nested operator is itself accessible: [μ X. μ Y. Θ X Y] is
    small. *)
Corollary nested_small : TSp n (mu n Nest).
Proof.
  exact (mu_small_C n Nest (Paths n AX AY) Bmu gmu (Paths_small n AX AY hAX hAY) Nest_maps lfpP_acc).
Qed.
End Nested.

(** ** Closure of accessible readings

    A reading [F : tuple -> set] is the interpretation of a type in which
    the tuple (the inductive family) may occur.  Each lemma below builds the
    canonical support of a compound reading from the supports of its
    components.  The bounds are explicit sets, so a small bound for each
    component gives a small bound for the compound. *)

Lemma dpairs_eta A F x : x ∈ dpairs A F ->
  pfst x ∈ A ∧ psnd x ∈ F (pfst x) ∧ x ≡ ⟨ pfst x ; psnd x ⟩.
Proof.
  intros h. apply in_dpairs in h. destruct h as [a [ha [b [hb e]]]].
  pose proof (pfst_eq _ _ _ e) as e1. pose proof (psnd_eq _ _ _ e) as e2.
  split; [exact (transpS (fun a => a ∈ A) (sym e1) ha)|split; [|exact (pair_eta _ _ _ e)]].
  refine (transpS (fun a => psnd x ∈ F a) (sym e1) _). exact (transpS (fun b => b ∈ F a) (sym e2) hb).
Qed.

Lemma dpairs_intro A F a b : a ∈ A -> b ∈ F a -> ⟨ a ; b ⟩ ∈ dpairs A F.
Proof. intros ha hb. apply in_dpairs. exists a. split; [exact ha|]. exists b. split; [exact hb|reflexivity]. Qed.

Lemma dpairs_back A F x : pfst x ∈ A -> psnd x ∈ F (pfst x) -> x ≡ ⟨ pfst x ; psnd x ⟩ -> x ∈ dpairs A F.
Proof. intros h1 h2 e. exact (transpS (fun x => x ∈ _) (sym e) (dpairs_intro A F _ _ h1 h2)). Qed.

Lemma dpairs_const A B : dpairs A (fun _ => B) ≡ A ⨯ B.
Proof.
  apply ZFext.
  - intros x hx. apply in_dpairs in hx. destruct hx as [a [ha [b [hb e]]]].
    exact (transpS (fun x => x ∈ _) (sym e) (setMkPair_typing ha hb)).
  - intros x hx. apply in_prod in hx. destruct hx as [a [ha [b [hb e]]]].
    exact (transpS (fun x => x ∈ _) (sym e) (dpairs_intro A (fun _ => B) a b ha hb)).
Qed.

(** Tagged injections and tag-based choice. *)
Definition tsumS (A1 A2 : ZFSet) : ZFSet := (oneS ⨯ A1) ∪ (setSingl oneS ⨯ A2).
Definition tinj (B1 B2 : ZFSet) : ZFSet :=
  repl B1 (fun b => ⟨ ∅ ; b ⟩) ∪ repl B2 (fun b => ⟨ oneS ; b ⟩).

Lemma tinj_l B1 B2 b : b ∈ B1 -> ⟨ ∅ ; b ⟩ ∈ tinj B1 B2.
Proof. intros h. apply inSetUnion. left. exact (repl_in _ _ _ h). Qed.

Lemma tinj_r B1 B2 b : b ∈ B2 -> ⟨ oneS ; b ⟩ ∈ tinj B1 B2.
Proof. intros h. apply inSetUnion. right. exact (repl_in _ _ _ h). Qed.

Lemma tinj_cases B1 B2 p : p ∈ tinj B1 B2 ->
  (pfst p ≡ ∅ ∧ psnd p ∈ B1 ∧ p ≡ ⟨ ∅ ; psnd p ⟩) ∨ (pfst p ≡ oneS ∧ psnd p ∈ B2 ∧ p ≡ ⟨ oneS ; psnd p ⟩).
Proof.
  intros h. apply inSetUnion in h. destruct h as [h|h]; apply in_repl in h; destruct h as [b [hb e]].
  - left. pose proof (psnd_eq _ _ _ e) as e2. split; [exact (pfst_eq _ _ _ e)|split].
    + exact (transpS (fun b => b ∈ B1) (sym e2) hb).
    + exact (trans e (fequal (setMkPair ∅) (sym e2))).
  - right. pose proof (psnd_eq _ _ _ e) as e2. split; [exact (pfst_eq _ _ _ e)|split].
    + exact (transpS (fun b => b ∈ B2) (sym e2) hb).
    + exact (trans e (fequal (setMkPair oneS) (sym e2))).
Qed.

Lemma tinj_sub B1 B2 A1 A2 : B1 ⊂ A1 -> B2 ⊂ A2 -> tinj B1 B2 ⊂ tsumS A1 A2.
Proof.
  intros h1 h2 p hp. apply inSetUnion. destruct (tinj_cases _ _ _ hp) as [[_ [hb e]]|[_ [hb e]]].
  - left. exact (transpS (fun p => p ∈ _) (sym e) (setMkPair_typing empty_in_oneS (h1 _ hb))).
  - right. exact (transpS (fun p => p ∈ _) (sym e) (setMkPair_typing one_in_singl (h2 _ hb))).
Qed.

Lemma tsumS_small n A1 A2 : A1 ∈ 𝕍 n -> A2 ∈ 𝕍 n -> tsumS A1 A2 ∈ 𝕍 n.
Proof.
  intros h1 h2. apply setUnion_typing; apply setProd_typing; try assumption.
  - exact (oneS_in_univ n).
  - exact (setSingl_sorting (oneS_in_univ n)).
Qed.

Definition pick (c t e : ZFSet) : ZFSet :=
  ⋃ ({ z ϵ setSingl t ∣ c ≡ ∅ } ∪ { z ϵ setSingl e ∣ c ≡ oneS }).

Lemma pick_l c t e : c ≡ ∅ -> pick c t e ≡ t.
Proof.
  intros hc. unfold pick. refine (trans _ (union_singl t)). apply fequal. apply ZFext.
  - intros z hz. apply inSetUnion in hz. destruct hz as [hz|hz]; apply ZFincomp in hz.
    + exact (fstS hz).
    + destruct (empty_not_one (trans (sym hc) (sndS hz))).
  - intros z hz. apply inSetUnion. left. apply ZFincomp. split; [exact hz|exact hc].
Qed.

Lemma pick_r c t e : c ≡ oneS -> pick c t e ≡ e.
Proof.
  intros hc. unfold pick. refine (trans _ (union_singl e)). apply fequal. apply ZFext.
  - intros z hz. apply inSetUnion in hz. destruct hz as [hz|hz]; apply ZFincomp in hz.
    + destruct (empty_not_one (trans (sym (sndS hz)) hc)).
    + exact (fstS hz).
  - intros z hz. apply inSetUnion. right. apply ZFincomp. split; [exact hz|exact hc].
Qed.

(** Selection by constructor tag along a list (the shape of [ind_carrier]). *)
Definition selk {T : Type} (l : list T) (h : nat -> T -> ZFSet) (c : ZFSet) : ZFSet :=
  ⋃ (union_list (mapi (fun k t => { z ϵ setSingl (h k t) ∣ c ≡ tag k }) l)).

Definition at_nth {T : Type} (l : list T) (k : nat) (P : T -> SProp) : SProp :=
  match nth_error l k with Some t => P t | None => FalseS end.

Lemma at_nth_intro {T : Type} (l : list T) k t (P : T -> SProp) : nth_error l k = Some t -> P t -> at_nth l k P.
Proof. intros hk h. unfold at_nth. now rw hk. Qed.

Lemma in_union_list_mapi_inv {T : Type} (f : nat -> T -> ZFSet) l m x :
  x ∈ union_list (mapi_rec f l m) -> exS nat (fun k => at_nth l k (fun t => x ∈ f (m + k) t)).
Proof.
  induction l as [|t l IH] in m |- *; cbn; intros h.
  - destruct (ZFinempty x h).
  - apply inSetUnion in h. destruct h as [h|h].
    + exists 0. unfold at_nth. cbn. now rw Nat.add_0_r.
    + destruct (IH (S m) h) as [k hk]. exists (S k). unfold at_nth in *. cbn.
      destruct (nth_error l k); [|exact hk]. now rw Nat.add_succ_r.
Qed.

Lemma selk_tag {T : Type} (l : list T) h k t : nth_error l k = Some t -> selk l h (tag k) ≡ h k t.
Proof.
  intros hk. unfold selk. refine (trans _ (union_singl (h k t))). apply fequal. apply ZFext.
  - intros z hz. apply in_union_list_mapi_inv in hz. destruct hz as [k' hz].
    unfold at_nth in hz. destruct (nth_error l k') as [t'|] eqn:hk'; [|destruct hz].
    apply ZFincomp in hz. destruct hz as [hz e]. pose proof (tag_inj _ _ e) as ek.
    cbn in ek. destruct ek. rw hk in hk'. injection hk' as ->. exact hz.
  - intros z hz. apply (in_union_list_mapi_rec _ _ k t _ 0 hk). cbn.
    apply ZFincomp. split; [exact hz|reflexivity].
Qed.

Definition tagsum {T : Type} (l : list T) (F : nat -> T -> (ZFSet -> ZFSet) -> ZFSet)
    (X : ZFSet -> ZFSet) : ZFSet :=
  union_list (mapi (fun k t => repl (F k t X) (fun e => ⟨ tag k ; e ⟩)) l).

Lemma in_tagsum {T : Type} (l : list T) F X x : x ∈ tagsum l F X ->
  exS nat (fun k => at_nth l k (fun t => pfst x ≡ tag k ∧
    psnd x ∈ F k t X ∧ x ≡ ⟨ tag k ; psnd x ⟩)).
Proof.
  intros h. apply in_union_list_mapi_inv in h. destruct h as [k h]. exists k.
  unfold at_nth in *. destruct (nth_error l k) as [t|]; [|exact h].
  apply in_repl in h. destruct h as [e [he ex]].
  pose proof (psnd_eq _ _ _ ex) as e2. split; [exact (pfst_eq _ _ _ ex)|split].
  - exact (transpS (fun e => e ∈ _) (sym e2) he).
  - exact (trans ex (fequal (setMkPair (tag k)) (sym e2))).
Qed.

Lemma tagsum_intro {T : Type} (l : list T) F X k t e :
  nth_error l k = Some t -> e ∈ F k t X -> ⟨ tag k ; e ⟩ ∈ tagsum l F X.
Proof. intros hk he. apply (in_union_list_mapi_rec _ _ k t _ 0 hk). exact (repl_in _ _ _ he). Qed.

Section Closure.
Context (n : nat).

Lemma acc_const C : AccR n (fun _ => C) ∅ (fun _ => ∅) (fun _ _ => ∅).
Proof.
  intros X hX x hx. split; [exact (fun z hz => hz)|split].
  - intros b hb. destruct (ZFinempty b hb).
  - intros X' _ _. exact hx.
Qed.

Lemma acc_hole i : AccR n (fun X => X i) oneS (fun _ => oneS) (fun x _ => ⟨ i ; x ⟩).
Proof.
  intros X hX x hx. split; [exact (fun z hz => hz)|split].
  - intros _ _. apply InT_pair. exact hx.
  - intros X' _ hit. apply InT_pair. exact (hit ∅ empty_in_oneS).
Qed.

(** Dependent product over a hole-free domain [D], as interpreted by
    [setPi] (the arrow is its constant case). *)
Lemma acc_pi m D (F : ZFSet -> (ZFSet -> ZFSet) -> ZFSet) A (B : ZFSet -> ZFSet -> ZFSet)
    (g : ZFSet -> ZFSet -> ZFSet -> ZFSet) :
  (forall d, d ∈ D -> AccR n (F d) A (B d) (g d)) ->
  AccR n (fun X => setPi m D (fun d => F d X)) (D ⨯ A)
    (fun f => dpairs D (fun d => B d (setAppArr D (𝕍 m) f d)))
    (fun f p => g (pfst p) (setAppArr D (𝕍 m) f (pfst p)) (psnd p)).
Proof.
  intros hF X hX f hf. apply ZFincomp in hf. destruct hf as [hfD hfa].
  split; [|split].
  - intros p hp. destruct (dpairs_eta _ _ _ hp) as [hd [hb e]].
    refine (transpS (fun p => p ∈ _) (sym e) (setMkPair_typing hd _)).
    exact (fstS (hF _ hd X hX _ (hfa _ hd)) _ hb).
  - intros p hp. destruct (dpairs_eta _ _ _ hp) as [hd [hb _]].
    exact (fstS (sndS (hF _ hd X hX _ (hfa _ hd))) _ hb).
  - intros X' hX' hit. apply ZFincomp. split; [exact hfD|].
    intros d hd. apply (sndS (sndS (hF d hd X hX _ (hfa d hd))) X' hX').
    intros b hb. pose proof (hit ⟨ d ; b ⟩ (dpairs_intro _ _ d b hd hb)) as h.
    refine (transpS (InT X') _ h).
    exact (fequal2 (fun d b => g d (setAppArr D (𝕍 m) f d) b) (pfst_pair d b) (psnd_pair d b)).
Qed.

Corollary acc_arr m D (F : (ZFSet -> ZFSet) -> ZFSet) A B g :
  AccR n F A B g ->
  AccR n (fun X => setPi m D (fun _ => F X)) (D ⨯ A)
    (fun f => dpairs D (fun d => B (setAppArr D (𝕍 m) f d)))
    (fun f p => g (setAppArr D (𝕍 m) f (pfst p)) (psnd p)).
Proof. intros h. exact (acc_pi m D (fun _ => F) A (fun _ => B) (fun _ => g) (fun _ _ => h)). Qed.

(** Dependent pairs (the shape of [tset]): the hole may occur in both
    components; the supports are tagged left/right. *)
Lemma acc_sigma F1 A1 B1 g1 (F2 : ZFSet -> (ZFSet -> ZFSet) -> ZFSet) A2
    (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) :
  AccR n F1 A1 B1 g1 -> (forall a, AccR n (F2 a) A2 (B2 a) (g2 a)) ->
  AccR n (fun X => dpairs (F1 X) (fun a => F2 a X)) (tsumS A1 A2)
    (fun x => tinj (B1 (pfst x)) (B2 (pfst x) (psnd x)))
    (fun x p => pick (pfst p) (g1 (pfst x) (psnd p)) (g2 (pfst x) (psnd x) (psnd p))).
Proof.
  intros h1 h2 X hX x hx. destruct (dpairs_eta _ _ _ hx) as [ha [he ex]].
  destruct (h1 X hX _ ha) as [hB1 [hg1 hc1]]. destruct (h2 _ X hX _ he) as [hB2 [hg2 hc2]].
  split; [exact (tinj_sub _ _ _ _ hB1 hB2)|split].
  - intros p hp. destruct (tinj_cases _ _ _ hp) as [[ep [hb _]]|[ep [hb _]]].
    + exact (transpS (InT X) (sym (pick_l _ _ _ ep)) (hg1 _ hb)).
    + exact (transpS (InT X) (sym (pick_r _ _ _ ep)) (hg2 _ hb)).
  - intros X' hX' hit. refine (dpairs_back _ _ _ _ _ ex).
    + apply (hc1 X' hX'). intros b hb. pose proof (hit _ (tinj_l _ _ _ hb)) as h.
      refine (transpS (InT X') _ h). refine (trans (pick_l _ _ _ (pfst_pair _ _)) _).
      exact (fequal (g1 (pfst x)) (psnd_pair _ _)).
    + apply (hc2 X' hX'). intros b hb. pose proof (hit _ (tinj_r _ _ _ hb)) as h.
      refine (transpS (InT X') _ h). refine (trans (pick_r _ _ _ (pfst_pair _ _)) _).
      exact (fequal (g2 (pfst x) (psnd x)) (psnd_pair _ _)).
Qed.

(** Σ over a hole-free first component [C]: no tagging needed. *)
Lemma acc_sig_free C (F : ZFSet -> (ZFSet -> ZFSet) -> ZFSet) A (B : ZFSet -> ZFSet -> ZFSet)
    (g : ZFSet -> ZFSet -> ZFSet -> ZFSet) :
  (forall c, c ∈ C -> AccR n (F c) A (B c) (g c)) ->
  AccR n (fun X => dpairs C (fun c => F c X)) A (fun x => B (pfst x) (psnd x))
    (fun x b => g (pfst x) (psnd x) b).
Proof.
  intros h X hX x hx. destruct (dpairs_eta _ _ _ hx) as [hc [he ex]].
  destruct (h _ hc X hX _ he) as [hB [hg hcl]].
  split; [exact hB|split; [exact hg|]].
  intros X' hX' hit. apply (dpairs_back _ _ _ hc (hcl X' hX' hit) ex).
Qed.

Corollary acc_prod F1 A1 B1 g1 F2 A2 B2 g2 :
  AccR n F1 A1 B1 g1 -> AccR n F2 A2 B2 g2 ->
  AccR n (fun X => F1 X ⨯ F2 X) (tsumS A1 A2)
    (fun x => tinj (B1 (pfst x)) (B2 (psnd x)))
    (fun x p => pick (pfst p) (g1 (pfst x) (psnd p)) (g2 (psnd x) (psnd p))).
Proof.
  intros h1 h2.
  refine (AccR_ext n _ _ _ _ _ _ _ (fun X => dpairs_const (F1 X) (F2 X)) (fun _ => eqS_refl _)
    (fun _ _ => eqS_refl _) _).
  exact (acc_sigma F1 A1 B1 g1 (fun _ => F2) A2 (fun _ => B2) (fun _ => g2) h1 (fun _ => h2)).
Qed.

(** Composition: a container [C] (an accessible tuple operator) applied to
    a tuple [Ψ X] of accessible readings of the hole, read at index [j].
    This is the shape of a nested occurrence [list (rose A)]. *)
Lemma acc_comp (C Ψ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) A1 B1 g1 A2 B2 g2 j :
  AccC n C A1 B1 g1 -> Maps n Ψ -> AccC n Ψ A2 B2 g2 ->
  AccR n (fun X => C (Ψ X) j) (A1 ⨯ A2)
    (fun x => dpairs (B1 j x) (fun a => B2 (pfst (g1 j x a)) (psnd (g1 j x a))))
    (fun x p => g2 (pfst (g1 j x (pfst p))) (psnd (g1 j x (pfst p))) (psnd p)).
Proof.
  intros hC hΨ hA X hX x hx.
  destruct (hC j (Ψ X) (hΨ X hX) x hx) as [hB1 [hg1 hc1]].
  assert (hin : forall a, a ∈ B1 j x -> psnd (g1 j x a) ∈ Ψ X (pfst (g1 j x a))).
  { intros a ha. exact (sndS (InT_eta _ _ (hg1 a ha))). }
  split; [|split].
  - intros p hp. destruct (dpairs_eta _ _ _ hp) as [ha [hb e]].
    refine (transpS (fun p => p ∈ _) (sym e) (setMkPair_typing (hB1 _ ha) _)).
    exact (fstS (hA _ X hX _ (hin _ ha)) _ hb).
  - intros p hp. destruct (dpairs_eta _ _ _ hp) as [ha [hb _]].
    exact (fstS (sndS (hA _ X hX _ (hin _ ha))) _ hb).
  - intros X' hX' hit. apply (hc1 (Ψ X') (hΨ X' hX')). intros a ha.
    apply (InT_of (Ψ X) (Ψ X') _ (hg1 a ha)).
    apply (sndS (sndS (hA _ X hX _ (hin _ ha))) X' hX').
    intros b hb. pose proof (hit ⟨ a ; b ⟩ (dpairs_intro _ _ a b ha hb)) as h.
    refine (transpS (InT X') _ h).
    exact (fequal2 (fun a b => g2 (pfst (g1 j x a)) (psnd (g1 j x a)) b) (pfst_pair a b) (psnd_pair a b)).
Qed.

(** Tagged sum over the constructors of a body (the shape of [ind_carrier]). *)
Lemma acc_tagsum {T : Type} (l : list T) (F : nat -> T -> (ZFSet -> ZFSet) -> ZFSet) A
    (B : nat -> T -> ZFSet -> ZFSet) (g : nat -> T -> ZFSet -> ZFSet -> ZFSet) :
  (forall k t, nth_error l k = Some t -> AccR n (F k t) A (B k t) (g k t)) ->
  AccR n (tagsum l F) A (fun x => selk l (fun k t => B k t (psnd x)) (pfst x))
    (fun x b => selk l (fun k t => g k t (psnd x) b) (pfst x)).
Proof.
  intros h X hX x hx. destruct (in_tagsum l F X x hx) as [k hx'].
  unfold at_nth in hx'. destruct (nth_error l k) as [t|] eqn:hk; [|destruct hx'].
  destruct hx' as [ek [he ex]].
  assert (eB : selk l (fun k t => B k t (psnd x)) (pfst x) ≡ B k t (psnd x)).
  { refine (trans (fequal (selk l _) ek) _). exact (selk_tag l (fun k t => B k t (psnd x)) k t hk). }
  assert (eg : forall b, selk l (fun k t => g k t (psnd x) b) (pfst x) ≡ g k t (psnd x) b).
  { intros b. refine (trans (fequal (selk l _) ek) _). exact (selk_tag l (fun k t => g k t (psnd x) b) k t hk). }
  destruct (h k t hk X hX _ he) as [hB [hg hc]].
  split; [|split].
  - exact (transpS (fun s => s ⊂ A) (sym eB) hB).
  - intros b hb. apply (transpS (fun s => b ∈ s) eB) in hb.
    exact (transpS (InT X) (sym (eg b)) (hg b hb)).
  - intros X' hX' hit. refine (transpS (fun x => x ∈ _) (sym ex) _).
    apply (tagsum_intro l F X' k t _ hk). apply (hc X' hX').
    intros b hb. exact (transpS (InT X') (eg b) (hit b (transpS (fun s => b ∈ s) (sym eB) hb))).
Qed.

(** Tuples of readings: an operator whose components are accessible
    readings with a common bound is accessible. *)
Lemma accC_of_readings (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) A B g :
  (forall j, AccR n (fun X => Φ X j) A (B j) (g j)) -> AccC n Φ A B g.
Proof. intros h. exact h. Qed.
End Closure.

(** ** Induction and recursion on the least tuple of an accessible operator *)

Section Tind.
Context (n : nat) (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (A : ZFSet)
  (B : ZFSet -> ZFSet -> ZFSet) (g : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hA : A ∈ 𝕍 n) (hmaps : Maps n Φ) (hacc : AccC n Φ A B g).

Definition T : ZFSet -> ZFSet := mu n Φ.

Lemma T_small : TSp n T.
Proof. exact (mu_small_C n Φ A B g hA hmaps hacc). Qed.

Lemma T_fix j : T j ≡ Φ T j.
Proof.
  destruct (closed_of_accC n Φ A B g hA hmaps hacc) as [_ [hcl [hun _]]].
  apply ZFext; [exact (hun j)|exact (hcl j)].
Qed.

(** [P] holds at every occurrence in the support. *)
Definition AllC (P : ZFSet -> ZFSet -> SProp) (j x : ZFSet) : SProp :=
  forall b, b ∈ B j x -> P (pfst (g j x b)) (psnd (g j x b)).

Theorem T_ind (P : ZFSet -> ZFSet -> SProp) :
  (forall j x, x ∈ Φ T j -> AllC P j x -> P j x) -> forall j x, x ∈ T j -> P j x.
Proof.
  intros hP j x hx. apply (in_mu n Φ j x hmaps) in hx. revert j x hx.
  apply (Lp_ind n Φ P). intros X hX hz j x hx.
  assert (hle : tle X T).
  { intros i z h. apply (in_mu n Φ i z hmaps). exact (fstS (hz i z h)). }
  apply hP.
  - exact (AccC_mono n Φ A B g hacc X T hX T_small hle j x hx).
  - intros b hb. destruct (InT_eta X _ (fstS (sndS (hacc j X hX x hx)) b hb)) as [_ hin].
    exact (sndS (hz _ _ hin)).
Qed.

(** The immediate-subterm relation on occurrence codes [⟨ j ; x ⟩]. *)
Definition LT (t : ZFSet) : SProp := psnd t ∈ T (pfst t).
Definition subC : ZFSet -> ZFSet -> SProp := supChild B g.

Lemma hsupp_of_acc : forall X, TSp n X -> forall j x, x ∈ Φ X j -> forall b, b ∈ B j x -> InT X (g j x b).
Proof. intros X hX j x hx b hb. exact (fstS (sndS (hacc j X hX x hx)) b hb). Qed.

Lemma subC_in_T c t : LT t -> subC c t -> LT c.
Proof.
  intros ht [b [hb e]]. unfold LT in *.
  pose proof (transpS (fun s => psnd t ∈ s) (T_fix (pfst t)) ht) as hx.
  destruct (InT_eta T _ (hsupp_of_acc T T_small _ _ hx b hb)) as [_ hin].
  refine (transpS (fun c => psnd c ∈ T (pfst c)) (sym e) hin).
Qed.

Theorem subC_wf (P : ZFSet -> SProp) :
  (forall t, LT t -> (forall c, subC c t -> P c) -> P t) -> forall t, LT t -> P t.
Proof.
  intros hP t ht. apply (in_mu n Φ _ _ hmaps) in ht. revert t ht.
  apply (Lp_wf n Φ B g hsupp_of_acc). intros t ht IH. apply hP; [|exact IH].
  exact (sndS (in_mu n Φ _ _ hmaps) ht).
Qed.

(** Structural recursion over the support: existence and uniqueness. *)
Section Rec.
Context (H : ZFSet -> (ZFSet -> ZFSet) -> ZFSet).
Context (hext : forall t f f', LT t -> (forall c, subC c t -> f c ≡ f' c) -> H t f ≡ H t f').

Definition recC : ZFSet -> ZFSet := rval LT subC H.

Lemma hext' t f f' : LT t -> (forall c, subC c t -> TrueS) ->
  (forall c, subC c t -> f c ≡ f' c) -> H t f ≡ H t f'.
Proof. intros ht _ e. exact (hext t f f' ht e). Qed.

Theorem recC_eq t : LT t -> recC t ≡ H t recC.
Proof. exact (rval_eq LT subC subC_wf H (fun _ _ => TrueS) (fun _ _ _ _ => ttS) hext' t). Qed.

Theorem recC_unique (F : ZFSet -> ZFSet) :
  (forall t, LT t -> F t ≡ H t F) -> forall t, LT t -> F t ≡ recC t.
Proof. exact (rval_unique LT subC subC_wf H (fun _ _ => TrueS) (fun _ _ _ _ => ttS) hext' F). Qed.

Theorem recC_in (Q : ZFSet -> ZFSet -> SProp) :
  (forall t f, LT t -> (forall c, subC c t -> Q c (f c)) -> Q t (H t f)) ->
  forall t, LT t -> Q t (recC t).
Proof.
  intros hQ. enough (h : forall t, LT t -> Q t (recC t)) by exact h.
  apply subC_wf. intros t ht IH. apply (transpS (Q t) (sym (recC_eq t ht))).
  apply (hQ t recC ht IH).
Qed.

Corollary recC_exists_unique :
  exS (ZFSet -> ZFSet) (fun F => (forall t, LT t -> F t ≡ H t F) ∧
    (forall F', (forall t, LT t -> F' t ≡ H t F') -> forall t, LT t -> F' t ≡ F t)).
Proof. exists recC. split; [exact recC_eq|exact recC_unique]. Qed.
End Rec.
End Tind.

(** ** Families: bridge to [fam] (body index, argument list)

    A family [R : fam] is represented by the tuple at the codes
    [fcode j a = ⟨ tag j ; enc a ⟩]; codes are injective. *)

Lemma enc_inj_any l l' : enc l ≡ enc l' -> l ≡ l'.
Proof.
  induction l as [|a l IH] in l' |- *; destruct l' as [|a' l']; cbn; intros e.
  - reflexivity.
  - destruct (pair_not_empty _ _ (sym e)).
  - destruct (pair_not_empty _ _ e).
  - destruct (pair_inj _ _ _ _ e) as [e1 e2]. exact (fequal2 (@cons ZFSet) e1 (IH _ e2)).
Qed.

Definition fcode (j : nat) (a : list ZFSet) : ZFSet := ⟨ tag j ; enc a ⟩.

Lemma fcode_inj j a j' a' : fcode j a ≡ fcode j' a' -> j ≡ j' ∧ a ≡ a'.
Proof.
  intros e. destruct (pair_inj _ _ _ _ e) as [e1 e2].
  split; [exact (tag_inj _ _ e1)|exact (enc_inj_any _ _ e2)].
Qed.

(** The family read off a tuple. *)
Definition famT (X : ZFSet -> ZFSet) : fam := fun j a x => x ∈ X (fcode j a).

(** A predicate on families, transported to occurrence codes. *)
Definition onCode (P : fam) (i y : ZFSet) : SProp :=
  forall j a, i ≡ fcode j a -> P j a y.

Section FamBridge.
Context (n : nat) (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (A : ZFSet)
  (B : ZFSet -> ZFSet -> ZFSet) (g : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hA : A ∈ 𝕍 n) (hmaps : Maps n Φ) (hacc : AccC n Φ A B g).

(** Induction in the [fam] indexing. *)
Theorem T_ind_fam (P : fam) :
  (forall j a x, x ∈ Φ (T n Φ) (fcode j a) -> AllC B g (onCode P) (fcode j a) x -> P j a x) ->
  forall j a x, x ∈ T n Φ (fcode j a) -> P j a x.
Proof.
  intros hP.
  enough (h : forall i x, x ∈ T n Φ i -> onCode P i x) by (intros j a x hx; exact (h _ x hx j a (eqS_refl _))).
  apply (T_ind n Φ A B g hA hmaps hacc). intros i x hx hall j a e.
  exact (hP j a x (transpS (fun i => x ∈ Φ _ i) e hx) (transpS (fun i => AllC B g (onCode P) i x) e hall)).
Qed.

(** A [fam] operator that reads its argument only through [famT] and
    agrees with [Φ] at the codes has [lfp_fam] = the least tuple. *)
Theorem lfp_fam_T (Ψ : fam -> fam) :
  (forall R R', fam_le R R' -> fam_le (Ψ R) (Ψ R')) ->
  (forall X, TSp n X -> forall j a x, Ψ (famT X) j a x ↔ x ∈ Φ X (fcode j a)) ->
  forall j a x, lfp_fam Ψ j a x ↔ x ∈ T n Φ (fcode j a).
Proof.
  intros hmono hag.
  pose proof (T_small n Φ A B g hA hmaps hacc) as hs.
  destruct (closed_of_accC n Φ A B g hA hmaps hacc) as [_ [hcl _]].
  intros j a x. split.
  - revert j a x. apply (lfp_least Ψ (famT (T n Φ))).
    intros j a x h. apply (hcl (fcode j a)). exact (fstS (hag _ hs j a x) h).
  - intros hx. apply (in_mu n Φ _ _ hmaps) in hx.
    enough (h : forall i x, Lp n Φ i x -> onCode (lfp_fam Ψ) i x) by exact (h _ x hx j a (eqS_refl _)).
    apply (Lp_ind n Φ). intros X hX hz i y hy j' a' e.
    apply (lfp_closed Ψ hmono).
    apply (hmono (famT X)).
    + intros j0 a0 z hz0. exact (sndS (hz _ _ hz0) j0 a0 (eqS_refl _)).
    + apply (sndS (hag X hX j' a' y)). exact (transpS (fun i => y ∈ Φ X i) e hy).
Qed.
End FamBridge.

End ModelAccess.
