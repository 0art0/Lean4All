(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFNat ModelSets ModelRecursive.

(** * A small bound for the values of a recursive block

    The values of a recursive block in [Type] are built by kinds of nodes
    (one per constructor of one of its types, possibly also recording where
    in the tree the node is): a node has a datum from a small set, and for
    each of finitely many recursive positions, a family of children indexed
    by a small set, each child a value of a type of the block determined by
    the kind, the datum and the index.  The nodes are the trees of a W-type,
    [ZFuniv_W], and their values are read off by recursion on the trees.
    When the kinds form a small set and a node's value determines its kind
    among the kinds of the same type, its datum and its children, the values
    of each type form a small set closed under the nodes. *)

Module ModelW (Import Z : IZFU).
Include ModelRecursive.ModelRecursive Z.
Import L.
Module ZN := ZFNat.ZFNat Z.

Set Default Goal Selector "!".

(** ** Finite unions over [seq] *)

Lemma in_union_seq (F : nat -> ZFSet) m k x :
  x ∈ union_list (map F (seq k m)) ↔ exS nat (fun c => (if (k <=? c) && (c <? k + m) then TrueS else FalseS) ∧ x ∈ F c).
Proof.
  induction m as [|m IH] in k |- *; cbn.
  - split; [intros h; destruct (ZFinempty x h)|].
    intros [c [hc _]]. destruct (Nat.leb_spec k c), (Nat.ltb_spec c (k + 0)); cbn in hc; try destruct hc; lia.
  - split.
    + intros h. apply inSetUnion in h. destruct h as [h|h].
      * exists k. split; [|exact h]. destruct (Nat.leb_spec k k), (Nat.ltb_spec k (k + S m)); try lia. exact ttS.
      * apply IH in h. destruct h as [c [hc h]]. exists c. split; [|exact h].
        destruct (Nat.leb_spec (S k) c), (Nat.ltb_spec c (S k + m)); cbn in hc; try destruct hc.
        destruct (Nat.leb_spec k c), (Nat.ltb_spec c (k + S m)); try lia. exact ttS.
    + intros [c [hc h]]. apply inSetUnion.
      destruct (Nat.eqb_spec c k) as [->|hne]; [left; exact h|right].
      apply IH. exists c. split; [|exact h].
      destruct (Nat.leb_spec k c), (Nat.ltb_spec c (k + S m)); cbn in hc; try destruct hc.
      destruct (Nat.leb_spec (S k) c), (Nat.ltb_spec c (S k + m)); try lia. exact ttS.
Qed.

Definition ltS (p m : nat) : SProp := if p <? m then TrueS else FalseS.

Lemma ltS_lt p m : ltS p m -> p < m.
Proof. unfold ltS. destruct (Nat.ltb_spec p m); [easy|intros []]. Qed.

Lemma lt_ltS p m : p < m -> ltS p m.
Proof. unfold ltS. destruct (Nat.ltb_spec p m); [intros; exact ttS|lia]. Qed.

(** ** Graphs *)

Lemma graph_snd f X Y x y : ZFgraph f X Y -> ZFpair x y ∈ f -> y ∈ Y.
Proof.
  intros [hp _] h. destruct (hp _ h) as [x' [hx' [y' [hy' e]]]].
  destruct (pair_inj _ _ _ _ e) as [_ e2]. exact (transpS (fun z => z ∈ Y) (sym e2) hy').
Qed.

Lemma graph_app f X Y x : ZFgraph f X Y -> x ∈ X -> app f x ∈ Y ∧ ZFpair x (app f x) ∈ f.
Proof.
  intros hg hx. pose proof hg as [_ hu]. destruct (hu x hx) as [y [[hy hyf] huy]].
  assert (e : app f x ≡ y).
  { apply app_unique; [exact hyf|]. intros y' hy'.
    exact (sym (huy y' (mkAndS (graph_snd f X Y x y' hg hy') hy'))). }
  split; [exact (transpS (fun z => z ∈ Y) (sym e) hy)|exact (transpS (fun z => ZFpair x z ∈ f) (sym e) hyf)].
Qed.

Lemma graph_ext f f' X Y : ZFgraph f X Y -> ZFgraph f' X Y ->
  (forall x, x ∈ X -> app f x ≡ app f' x) -> f ≡ f'.
Proof.
  intros hg hg' e.
  assert (h : forall g g', ZFgraph g X Y -> ZFgraph g' X Y -> (forall x, x ∈ X -> app g x ≡ app g' x) ->
            forall q, q ∈ g -> q ∈ g').
  { intros g g' hg1 hg2 e' q hq. pose proof hg1 as [hp _].
    destruct (hp q hq) as [x [hx [y [hy eq]]]].
    have hxy := transpS (fun z => z ∈ g) eq hq.
    assert (ey : app g x ≡ y).
    { apply app_unique; [exact hxy|]. intros y' hy'. pose proof hg1 as [_ hu].
      destruct (hu x hx) as [y0 [[hy0 _] hu0]].
      exact (trans (sym (hu0 y' (mkAndS (graph_snd g X Y x y' hg1 hy') hy')))
                   (hu0 y (mkAndS hy hxy))). }
    refine (transpS (fun z => z ∈ g') (sym eq) _).
    refine (transpS (fun z => ZFpair x z ∈ g') (trans (sym (e' x hx)) ey) _).
    exact (sndS (graph_app g' X Y x hg2 hx)). }
  apply ZFext; [exact (h f f' hg hg' e)|].
  exact (h f' f hg' hg (fun x hx => sym (e x hx))).
Qed.

Section Small.
  Context (n : nat).

  Lemma union_seq_in_univ (F : nat -> ZFSet) m k :
    (forall c, k <= c -> c < k + m -> F c ∈ 𝕍 n) -> union_list (map F (seq k m)) ∈ 𝕍 n.
  Proof.
    induction m as [|m IH] in k |- *; cbn; intros h; [apply empty_in_univ|].
    apply setUnion_typing; [apply h; lia|]. apply IH. intros c h1 h2. apply h; lia.
  Qed.

  Lemma sub_in_univ X Y : X ⊂ Y -> Y ∈ 𝕍 n -> X ∈ 𝕍 n.
  Proof.
    intros h hY. apply (ZFuniv_trans _ _ (𝒫 Y)); [apply ZFinpower; exact h|].
    exact (ZFuniv_power _ _ hY).
  Qed.

  (** A countable union of small sets is small. *)
  Lemma union_nat_in_univ (F : nat -> ZFSet) : (forall k, F k ∈ 𝕍 n) ->
    exS ZFSet (fun U => U ∈ 𝕍 n ∧ forall x, x ∈ U ↔ exS nat (fun k => x ∈ F k)).
  Proof.
    intros hF.
    set (Sx := fun i => ZFcomp (𝕍 n) (fun y => exS nat (fun k => i ≡ ZN.nat_to_ω k ∧ y ≡ F k))).
    set (G := fun i => ⋃ (Sx i)).
    assert (hG : forall i k x, i ≡ ZN.nat_to_ω k -> x ∈ G i ↔ x ∈ F k).
    { intros i k x e. unfold G. split.
      - intros hx. apply ZFinunion in hx. destruct hx as [y [hy hx]]. apply ZFincomp in hy.
        destruct hy as [_ [k' [e' ey]]]. destruct (ZN.nat_to_ω_inj (trans (sym e') e)).
        exact (transpS (fun Y => x ∈ Y) ey hx).
      - intros hx. apply ZFinunion. exists (F k). split; [|exact hx].
        apply ZFincomp. split; [exact (hF k)|]. exists k. split; [exact e|reflexivity]. }
    assert (hGs : forall i, i ∈ ω -> G i ∈ 𝕍 n).
    { intros i hi.
      assert (hk : exS nat (fun k => i ≡ ZN.nat_to_ω k)).
      { apply (ZN.nat_ind hi (fun x => exS nat (fun k => x ≡ ZN.nat_to_ω k))).
        - exists 0. reflexivity.
        - intros x _ [k e]. exists (S k). exact (fequal ZFsuc e). }
      destruct hk as [k e].
      assert (eG : G i ≡ F k).
      { apply ZFext; intros x hx; [exact (fstS (hG i k x e) hx)|exact (sndS (hG i k x e) hx)]. }
      exact (transpS (fun X => X ∈ 𝕍 n) (sym eG) (hF k)). }
    exists (⋃ (repl ω G)). split.
    - apply union_in_univ.
      + apply repl_in_univ; [exact (ZFuniv_uncountable n)|]. intros i hi. exact (hGs i hi).
      + intros a ha. apply in_repl in ha. destruct ha as [i [hi e]].
        exact (transpS (fun Y => Y ∈ 𝕍 n) (sym e) (hGs i hi)).
    - intros x. split.
      + intros hx. apply ZFinunion in hx. destruct hx as [a [ha hx]].
        apply in_repl in ha. destruct ha as [i [_ e]].
        have hx' := transpS (fun Y => x ∈ Y) e hx.
        apply ZFinunion in hx'. destruct hx' as [y [hy hxy]].
        apply ZFincomp in hy. destruct hy as [_ [k [_ ey]]].
        exists k. exact (transpS (fun Y => x ∈ Y) ey hxy).
      + intros [k hx]. apply ZFinunion. exists (G (ZN.nat_to_ω k)). split.
        * apply repl_in. exact (ZN.nat_to_ω_typing k).
        * apply ZFinunion. exists (F k). split; [|exact hx].
          apply ZFincomp. split; [exact (hF k)|]. exists k. split; reflexivity.
  Qed.
End Small.

(** ** The bound, for a small set of kinds *)

Section WBoundGen.
  Context (n : nat).
  (** The kinds of nodes, the type each builds, its data, its recursive
      positions with the index set of each family of children and the type
      of each child, and the value of a node.  Types are named by sets. *)
  Context (K : ZFSet) (bd : ZFSet -> ZFSet) (NR : ZFSet -> ZFSet) (npos : ZFSet -> nat)
    (Dom : ZFSet -> nat -> ZFSet -> ZFSet) (cb : ZFSet -> nat -> ZFSet -> ZFSet -> ZFSet)
    (mkv : ZFSet -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet).

  Context (hK : K ∈ 𝕍 n).
  Context (hNR : forall c, c ∈ K -> NR c ∈ 𝕍 n).
  Context (hDom : forall c p nr, c ∈ K -> p < npos c -> nr ∈ NR c -> Dom c p nr ∈ 𝕍 n).
  (** Only nodes whose children are small are ever compared. *)
  Context (hext : forall c nr h h', c ∈ K -> nr ∈ NR c ->
    (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
    (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d) -> mkv c nr h ≡ mkv c nr h').
  Context (hsmall : forall c nr h, c ∈ K -> nr ∈ NR c ->
    (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) -> mkv c nr h ∈ 𝕍 n).
  Context (hinj : forall c c' nr nr' h h', c ∈ K -> c' ∈ K -> bd c ≡ bd c' ->
    nr ∈ NR c -> nr' ∈ NR c' ->
    (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
    (forall p d, p < npos c' -> d ∈ Dom c' p nr' -> h' p d ∈ 𝕍 n) -> mkv c nr h ≡ mkv c' nr' h' ->
    c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d)).

  Definition lab c nr : ZFSet := ⟨ c ; nr ⟩.
  Definition pos p d : ZFSet := ⟨ tag p ; d ⟩.

  Definition Aset : ZFSet := ⋃ (repl K (fun c => repl (NR c) (lab c))).

  Definition Bset (a : ZFSet) : ZFSet :=
    union_list (map (fun p => repl (Dom (pfst a) p (psnd a)) (pos p)) (seq 0 (npos (pfst a)))).

  Lemma in_Aset a : a ∈ Aset ↔ exS ZFSet (fun c => c ∈ K ∧ exS ZFSet (fun nr => nr ∈ NR c ∧ a ≡ lab c nr)).
  Proof.
    unfold Aset. split.
    - intros h. apply ZFinunion in h. destruct h as [X [hX h]]. apply in_repl in hX.
      destruct hX as [c [hc e]]. exists c. split; [exact hc|].
      have h' := transpS (fun Y => a ∈ Y) e h. apply in_repl in h'.
      destruct h' as [nr [hnr e']]. exists nr. split; [exact hnr|exact e'].
    - intros [c [hc [nr [hnr e]]]]. apply ZFinunion. exists (repl (NR c) (lab c)). split.
      + exact (repl_in K (fun c => repl (NR c) (lab c)) c hc).
      + apply in_repl. exists nr. split; [exact hnr|exact e].
  Qed.

  Lemma lab_inj c c' nr nr' : lab c nr ≡ lab c' nr' -> c ≡ c' ∧ nr ≡ nr'.
  Proof. intros e. exact (pair_inj _ _ _ _ e). Qed.

  Lemma pos_inj p p' d d' : pos p d ≡ pos p' d' -> p ≡ p' ∧ d ≡ d'.
  Proof. intros e. destruct (pair_inj _ _ _ _ e) as [e1 e2]. split; [exact (tag_inj _ _ e1)|exact e2]. Qed.

  Lemma Bset_lab c nr :
    Bset (lab c nr) ≡ union_list (map (fun p => repl (Dom c p nr) (pos p)) (seq 0 (npos c))).
  Proof.
    exact (fequal2 (fun x y => union_list (map (fun p => repl (Dom x p y) (pos p)) (seq 0 (npos x))))
             (pfst_pair c nr) (psnd_pair c nr)).
  Qed.

  Lemma in_Bset c nr b :
    b ∈ Bset (lab c nr) ↔ exS nat (fun p => ltS p (npos c) ∧ exS ZFSet (fun d => d ∈ Dom c p nr ∧ b ≡ pos p d)).
  Proof.
    refine (bi_trans (transpS (fun X => b ∈ Bset (lab c nr) ↔ b ∈ X) (Bset_lab c nr) (mkAndS (fun h => h) (fun h => h))) _).
    refine (bi_trans (in_union_seq _ _ _ _) _). split.
    - intros [p [hp h]]. apply in_repl in h. destruct h as [d [hd ed]].
      exists p. split.
      + apply lt_ltS. destruct (Nat.leb_spec 0 p), (Nat.ltb_spec p (0 + npos c)); cbn in hp; try destruct hp; lia.
      + exists d. split; [exact hd|exact ed].
    - intros [p [hp [d [hd e]]]]. exists p. split.
      + apply ltS_lt in hp. destruct (Nat.leb_spec 0 p), (Nat.ltb_spec p (0 + npos c)); try lia. exact ttS.
      + apply in_repl. exists d. split; [exact hd|exact e].
  Qed.

  Lemma Bset_in_univ c nr : c ∈ K -> nr ∈ NR c -> Bset (lab c nr) ∈ 𝕍 n.
  Proof.
    intros hc hnr. refine (transpS (fun X => X ∈ 𝕍 n) (sym (Bset_lab c nr)) _).
    apply union_seq_in_univ. intros p _ hp.
    apply repl_in_univ; [apply hDom; [exact hc|lia|exact hnr]|].
    intros d hd. unfold pos. apply setMkPair_sorting; [apply tag_in_univ|].
    exact (ZFuniv_trans _ _ _ hd (hDom c p nr hc ltac:(lia) hnr)).
  Qed.

  (** ** The values of the trees *)

  Section Trees.
    Context (W : ZFSet) (hWn : W ∈ 𝕍 n).
    Context (hWchar : forall w, w ∈ W ↔ ∃ a ∈ Aset, exS ZFSet (fun f => ZFgraph f (Bset a) W ∧ w ≡ ZFpair a f)).

    Definition Dcl (R : ZFSet -> ZFSet -> ZFSet -> SProp) : SProp :=
      forall c nr f h, c ∈ K -> nr ∈ NR c -> ZFgraph f (Bset (lab c nr)) W ->
        (forall p d, p < npos c -> d ∈ Dom c p nr -> R (cb c p nr d) (app f (pos p d)) (h p d)) ->
        R (bd c) (ZFpair (lab c nr) f) (mkv c nr h).

    Definition D (j t y : ZFSet) : SProp := forall R, Dcl R -> R j t y.

    Lemma D_intro : Dcl D.
    Proof. intros c nr f h hc hnr hf hch R hR. apply hR; [exact hc|exact hnr|exact hf|]. intros p d hp hd. exact (hch p d hp hd R hR). Qed.

    Definition Dinv (j t y : ZFSet) : SProp :=
      ∃ c ∈ K, bd c ≡ j ∧ exS ZFSet (fun nr => nr ∈ NR c ∧
        exS ZFSet (fun f => ZFgraph f (Bset (lab c nr)) W ∧
          exS (nat -> ZFSet -> ZFSet) (fun h =>
            (forall p d, p < npos c -> d ∈ Dom c p nr -> D (cb c p nr d) (app f (pos p d)) (h p d)) ∧
            t ≡ ZFpair (lab c nr) f ∧ y ≡ mkv c nr h))).

    Lemma D_inv j t y : D j t y -> Dinv j t y.
    Proof.
      intros hd. refine (sndS (hd (fun j t y => D j t y ∧ Dinv j t y) _)).
      intros c nr f h hc hnr hf hch. split.
      - apply D_intro; [exact hc|exact hnr|exact hf|]. intros p d hp hdd. exact (fstS (hch p d hp hdd)).
      - exists c. split; [exact hc|]. split; [reflexivity|].
        exists nr. split; [exact hnr|]. exists f. split; [exact hf|]. exists h.
        split; [intros p d hp hdd; exact (fstS (hch p d hp hdd))|]. split; reflexivity.
    Qed.

    Lemma D_small j t y : D j t y -> y ∈ 𝕍 n.
    Proof.
      intros hd. apply (hd (fun _ _ y => y ∈ 𝕍 n)).
      intros c nr f h hc hnr hf hch. exact (hsmall c nr h hc hnr hch).
    Qed.

    Lemma D_func j t y : D j t y -> forall y', D j t y' -> y ≡ y'.
    Proof.
      intros hd. refine (sndS (hd (fun j t y => y ∈ 𝕍 n ∧ forall y', D j t y' -> y ≡ y') _)).
      intros c nr f h hc hnr hf IH. split.
      { apply (hsmall c nr h hc hnr). intros p d hp hdd. exact (fstS (IH p d hp hdd)). }
      intros y' hy'.
      destruct (D_inv _ _ _ hy') as [c' [hc' [_ [nr' [hnr' [f' [hf' [h' [hch' [et ey]]]]]]]]]].
      destruct (pair_inj _ _ _ _ et) as [el ef].
      destruct (lab_inj _ _ _ _ el) as [ec enr].
      destruct ec. destruct enr. destruct ef.
      refine (trans _ (sym ey)).
      apply hext; [exact hc|exact hnr| |].
      - intros p d hp hdd. exact (fstS (IH p d hp hdd)).
      - intros p d hp hdd. apply (sndS (IH p d hp hdd)). exact (hch' p d hp hdd).
    Qed.

    Lemma D_inj j t y : D j t y -> forall t', D j t' y -> t ≡ t'.
    Proof.
      intros hd. refine (sndS (hd (fun j t y => y ∈ 𝕍 n ∧ forall t', D j t' y -> t ≡ t') _)).
      intros c nr f h hc hnr hf IH. split.
      { apply (hsmall c nr h hc hnr). intros p d hp hdd. exact (fstS (IH p d hp hdd)). }
      intros t' ht'.
      destruct (D_inv _ _ _ ht') as [c' [hc' [eb [nr' [hnr' [f' [hf' [h' [hch' [et ey]]]]]]]]]].
      destruct (hinj c c' nr nr' h h' hc hc' (sym eb) hnr hnr' (fun p d hp hdd => fstS (IH p d hp hdd))
                  (fun p d hp hdd => D_small _ _ _ (hch' p d hp hdd)) ey) as [ec [enr eh]].
      destruct ec. destruct enr.
      refine (trans _ (sym et)).
      apply (fequal (ZFpair (lab c nr))).
      apply (graph_ext f f' _ W hf hf').
      intros b hb. apply (in_Bset c nr b) in hb. destruct hb as [p [hp [d [hdd eb2]]]].
      refine (transpS (fun z => app f z ≡ app f' z) (sym eb2) _).
      apply (sndS (IH p d (ltS_lt _ _ hp) hdd)).
      exact (transpS (fun z => D (cb c p nr d) (app f' (pos p d)) z) (sym (eh p d (ltS_lt _ _ hp) hdd))
               (hch' p d (ltS_lt _ _ hp) hdd)).
    Qed.

    (** ** The values of each type *)

    Definition Wj (j : ZFSet) : ZFSet := ZFcomp W (fun t => exS ZFSet (fun y => D j t y)).

    Definition valj (j t : ZFSet) : ZFSet := ι (ZFcomp (𝕍 n) (fun y => D j t y)).

    Definition Sj (j : ZFSet) : ZFSet := repl (Wj j) (valj j).

    Lemma valj_spec j t y : D j t y -> valj j t ≡ y.
    Proof.
      intros hd.
      assert (h : valj j t ∈ ZFcomp (𝕍 n) (fun y => D j t y)).
      { apply ZFindescr. exists y. split.
        - apply ZFincomp. split; [exact (D_small _ _ _ hd)|exact hd].
        - intros y' hy'. apply ZFincomp in hy'. exact (D_func _ _ _ hd _ (sndS hy')). }
      apply ZFincomp in h. exact (D_func _ _ _ (sndS h) _ hd).
    Qed.

    Lemma in_Sj j y : y ∈ Sj j ↔ exS ZFSet (fun t => t ∈ W ∧ D j t y).
    Proof.
      unfold Sj. split.
      - intros h. apply in_repl in h. destruct h as [t [ht e]]. apply ZFincomp in ht.
        destruct ht as [ht [y0 hy0]]. exists t. split; [exact ht|].
        exact (transpS (fun z => D j t z) (trans (sym (valj_spec _ _ _ hy0)) (sym e)) hy0).
      - intros [t [ht hd]]. apply in_repl. exists t. split.
        + apply ZFincomp. split; [exact ht|]. exists y. exact hd.
        + exact (sym (valj_spec _ _ _ hd)).
    Qed.

    Lemma Sj_in_univ j : Sj j ∈ 𝕍 n.
    Proof.
      unfold Sj. apply repl_in_univ.
      - apply (sub_in_univ _ _ W); [|exact hWn]. intros t ht. apply ZFincomp in ht. exact (fstS ht).
      - intros t ht. apply ZFincomp in ht. destruct ht as [_ [y hy]].
        exact (transpS (fun z => z ∈ 𝕍 n) (sym (valj_spec _ _ _ hy)) (D_small _ _ _ hy)).
    Qed.

    (** The tree a value of a type comes from. *)
    Definition tree_of (j y : ZFSet) : ZFSet := ι (ZFcomp W (fun t => D j t y)).

    Lemma tree_of_spec j y : y ∈ Sj j -> tree_of j y ∈ W ∧ D j (tree_of j y) y.
    Proof.
      intros hy. apply in_Sj in hy. destruct hy as [t [ht hd]].
      assert (h : tree_of j y ∈ ZFcomp W (fun t => D j t y)).
      { apply ZFindescr. exists t. split.
        - apply ZFincomp. split; [exact ht|exact hd].
        - intros t' ht'. apply ZFincomp in ht'. exact (D_inj _ _ _ hd _ (sndS ht')). }
      apply ZFincomp in h. exact h.
    Qed.

    Lemma Sj_closed c nr h : c ∈ K -> nr ∈ NR c ->
      (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ Sj (cb c p nr d)) -> mkv c nr h ∈ Sj (bd c).
    Proof.
      intros hc hnr hch.
      set (φ := fun b x => exS nat (fun p => exS ZFSet (fun d =>
                  ltS p (npos c) ∧ d ∈ Dom c p nr ∧ b ≡ pos p d ∧
                  x ≡ ZFpair b (tree_of (cb c p nr d) (h p d))))).
      assert (hex : forall b, b ∈ Bset (lab c nr) -> exU ZFSet (φ b)).
      { intros b hb. apply (in_Bset c nr b) in hb. destruct hb as [p [hp [d [hdd eb]]]].
        exists (ZFpair b (tree_of (cb c p nr d) (h p d))). split.
        - exists p. exists d. split; [exact hp|]. split; [exact hdd|]. split; [exact eb|reflexivity].
        - intros x [p' [d' [_ [_ [eb' ex]]]]]. refine (trans _ (sym ex)).
          destruct (pos_inj _ _ _ _ (trans (sym eb) eb')) as [ep ed].
          destruct ep. destruct ed. reflexivity. }
      set (f := ZFreplacement (Bset (lab c nr)) φ).
      have hinf := fun x => ZFinreplacement (Bset (lab c nr)) φ x hex.
      assert (happ : forall p d, p < npos c -> d ∈ Dom c p nr ->
                ZFpair (pos p d) (tree_of (cb c p nr d) (h p d)) ∈ f).
      { intros p d hp hdd. apply hinf. exists (pos p d). split.
        - apply (in_Bset c nr). exists p. split; [exact (lt_ltS _ _ hp)|]. exists d. split; [exact hdd|reflexivity].
        - exists p. exists d. split; [exact (lt_ltS _ _ hp)|]. split; [exact hdd|]. split; reflexivity. }
      assert (hgraph : ZFgraph f (Bset (lab c nr)) W).
      { split.
        - intros q hq. apply hinf in hq. destruct hq as [b [hb [p [d [hp [hdd [eb eq]]]]]]].
          exists b. split; [exact hb|]. exists (tree_of (cb c p nr d) (h p d)). split; [|exact eq].
          exact (fstS (tree_of_spec _ _ (hch p d (ltS_lt _ _ hp) hdd))).
        - intros b hb. pose proof hb as hb'. apply (in_Bset c nr b) in hb'.
          destruct hb' as [p [hp [d [hdd eb]]]].
          exists (tree_of (cb c p nr d) (h p d)). split.
          + split; [exact (fstS (tree_of_spec _ _ (hch p d (ltS_lt _ _ hp) hdd)))|].
            exact (transpS (fun z => ZFpair z _ ∈ f) (sym eb) (happ p d (ltS_lt _ _ hp) hdd)).
          + intros t [_ ht]. apply hinf in ht. destruct ht as [b' [_ [p' [d' [_ [_ [eb' eq]]]]]]].
            destruct (pair_inj _ _ _ _ eq) as [e1 e2].
            destruct (pos_inj _ _ _ _ (trans (trans (sym eb) e1) eb')) as [ep ed].
            destruct ep. destruct ed. exact (sym e2). }
      assert (hat : forall p d, p < npos c -> d ∈ Dom c p nr -> app f (pos p d) ≡ tree_of (cb c p nr d) (h p d)).
      { intros p d hp hdd.
        assert (hb : pos p d ∈ Bset (lab c nr)).
        { apply (in_Bset c nr). exists p. split; [exact (lt_ltS _ _ hp)|]. exists d. split; [exact hdd|reflexivity]. }
        destruct (graph_app f _ W (pos p d) hgraph hb) as [_ hpa].
        pose proof hgraph as [_ hu]. destruct (hu _ hb) as [y [[hy hyf] huy]].
        exact (trans (sym (huy _ (mkAndS (graph_snd _ _ _ _ _ hgraph hpa) hpa)))
                     (huy _ (mkAndS (fstS (tree_of_spec _ _ (hch p d hp hdd))) (happ p d hp hdd)))). }
      apply in_Sj. exists (ZFpair (lab c nr) f). split.
      - apply hWchar. exists (lab c nr). split.
        + apply in_Aset. exists c. split; [exact hc|]. exists nr. split; [exact hnr|reflexivity].
        + exists f. split; [exact hgraph|reflexivity].
      - apply D_intro; [exact hc|exact hnr|exact hgraph|]. intros p d hp hdd.
        exact (transpS (fun z => D (cb c p nr d) z (h p d)) (sym (hat p d hp hdd))
                 (sndS (tree_of_spec _ _ (hch p d hp hdd)))).
    Qed.
  End Trees.

  Lemma Aset_in_univ : Aset ∈ 𝕍 n.
  Proof.
    unfold Aset. apply union_in_univ.
    - apply repl_in_univ; [exact hK|]. intros c hc.
      apply repl_in_univ; [exact (hNR c hc)|]. intros nr hnr. unfold lab.
      apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hc hK)|exact (ZFuniv_trans _ _ _ hnr (hNR c hc))].
    - intros X hX. apply in_repl in hX. destruct hX as [c [hc e]].
      refine (transpS (fun Y => Y ∈ 𝕍 n) (sym e) _).
      apply repl_in_univ; [exact (hNR c hc)|]. intros nr hnr. unfold lab.
      apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hc hK)|exact (ZFuniv_trans _ _ _ hnr (hNR c hc))].
  Qed.

  Lemma Bset_small a : a ∈ Aset -> Bset a ∈ 𝕍 n.
  Proof.
    intros ha. apply in_Aset in ha. destruct ha as [c [hc [nr [hnr e]]]].
    exact (transpS (fun z => Bset z ∈ 𝕍 n) (sym e) (Bset_in_univ c nr hc hnr)).
  Qed.

  (** The small bound. *)
  Theorem W_bound_gen :
    exS (ZFSet -> ZFSet) (fun S => (forall j, S j ∈ 𝕍 n) ∧
      (forall c nr h, c ∈ K -> nr ∈ NR c ->
         (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ S (cb c p nr d)) -> mkv c nr h ∈ S (bd c))).
  Proof.
    destruct (ZFuniv_W n Aset Bset Aset_in_univ Bset_small) as [W [hWn [hWchar _]]].
    exists (Sj W). split.
    - intros j. exact (Sj_in_univ W hWn j).
    - intros c nr h hc hnr hch. exact (Sj_closed W hWchar c nr h hc hnr hch).
  Qed.
End WBoundGen.

(** ** Kinds by depth

    When the type of a child is computed from where the child is in the
    tree, the kinds are naturally indexed by the depth of the node: a node
    at depth [k] has its children at depth [S k].  The depth is recorded in
    the kinds by a tag, and read off by a selection among small sets. *)

Section WBoundNat.
  Context (n : nat).
  (** The kinds at each depth; the positions are bounded uniformly. *)
  Context (Kd : nat -> ZFSet) (bdd : nat -> ZFSet -> ZFSet) (NRd : nat -> ZFSet -> ZFSet) (P : nat)
    (Domd : nat -> ZFSet -> nat -> ZFSet -> ZFSet) (cbd : nat -> ZFSet -> nat -> ZFSet -> ZFSet -> ZFSet)
    (mkvd : nat -> ZFSet -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet).

  Context (hKd : forall k, Kd k ∈ 𝕍 n).
  Context (hbdd : forall k c, c ∈ Kd k -> bdd k c ∈ 𝕍 n).
  Context (hNRd : forall k c, c ∈ Kd k -> NRd k c ∈ 𝕍 n).
  Context (hDomd : forall k c p nr, c ∈ Kd k -> p < P -> nr ∈ NRd k c -> Domd k c p nr ∈ 𝕍 n).
  Context (hcbd : forall k c p nr d, c ∈ Kd k -> p < P -> nr ∈ NRd k c -> d ∈ Domd k c p nr ->
    cbd k c p nr d ∈ 𝕍 n).
  Context (hextd : forall k c nr h h', c ∈ Kd k -> nr ∈ NRd k c ->
    (forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n) ->
    (forall p d, p < P -> d ∈ Domd k c p nr -> h p d ≡ h' p d) -> mkvd k c nr h ≡ mkvd k c nr h').
  Context (hsmalld : forall k c nr h, c ∈ Kd k -> nr ∈ NRd k c ->
    (forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n) -> mkvd k c nr h ∈ 𝕍 n).
  Context (hinjd : forall k c c' nr nr' h h', c ∈ Kd k -> c' ∈ Kd k -> bdd k c ≡ bdd k c' ->
    nr ∈ NRd k c -> nr' ∈ NRd k c' ->
    (forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n) ->
    (forall p d, p < P -> d ∈ Domd k c' p nr' -> h' p d ∈ 𝕍 n) -> mkvd k c nr h ≡ mkvd k c' nr' h' ->
    c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < P -> d ∈ Domd k c p nr -> h p d ≡ h' p d)).

  (** The value of [F k] for [x ≡ tag k], when it is small. *)
  Definition csel (x : ZFSet) (F : nat -> ZFSet) : ZFSet :=
    ⋃ (ZFcomp (𝕍 n) (fun y => exS nat (fun k => x ≡ tag k ∧ y ≡ F k))).

  Lemma csel_tag k F : F k ∈ 𝕍 n -> csel (tag k) F ≡ F k.
  Proof.
    intros hF. unfold csel. apply ZFext.
    - intros z hz. apply ZFinunion in hz. destruct hz as [y [hy hz]]. apply ZFincomp in hy.
      destruct hy as [_ [k' [e ey]]]. destruct (tag_inj _ _ e). exact (transpS (fun Y => z ∈ Y) ey hz).
    - intros z hz. apply ZFinunion. exists (F k). split; [|exact hz].
      apply ZFincomp. split; [exact hF|]. exists k. split; reflexivity.
  Qed.

  Definition dtok (k : nat) (c : ZFSet) : ZFSet := ⟨ tag k ; c ⟩.

  Lemma csel_dtok k c (F : nat -> ZFSet -> ZFSet) : F k c ∈ 𝕍 n ->
    csel (pfst (dtok k c)) (fun k' => F k' (psnd (dtok k c))) ≡ F k c.
  Proof.
    intros h. refine (trans (fequal2 (fun x y => csel x (fun k' => F k' y)) (pfst_pair _ _) (psnd_pair _ _)) _).
    exact (csel_tag k (fun k' => F k' c) h).
  Qed.

  Definition nbd (x : ZFSet) : ZFSet := ⟨ pfst x ; csel (pfst x) (fun k => bdd k (psnd x)) ⟩.
  Definition nNR (x : ZFSet) : ZFSet := csel (pfst x) (fun k => NRd k (psnd x)).
  Definition nDom (x : ZFSet) (p : nat) (nr : ZFSet) : ZFSet := csel (pfst x) (fun k => Domd k (psnd x) p nr).
  Definition ncb (x : ZFSet) (p : nat) (nr d : ZFSet) : ZFSet :=
    ⟨ setSingl (pfst x) ; csel (pfst x) (fun k => cbd k (psnd x) p nr d) ⟩.
  Definition nmkv (x nr : ZFSet) (h : nat -> ZFSet -> ZFSet) : ZFSet := csel (pfst x) (fun k => mkvd k (psnd x) nr h).

  Lemma nNR_eq k c : c ∈ Kd k -> nNR (dtok k c) ≡ NRd k c.
  Proof. intros hc. exact (csel_dtok k c NRd (hNRd k c hc)). Qed.

  Lemma nDom_eq k c p nr : c ∈ Kd k -> p < P -> nr ∈ NRd k c -> nDom (dtok k c) p nr ≡ Domd k c p nr.
  Proof. intros hc hp hnr. exact (csel_dtok k c (fun k c => Domd k c p nr) (hDomd k c p nr hc hp hnr)). Qed.

  Lemma nbd_eq k c : c ∈ Kd k -> nbd (dtok k c) ≡ dtok k (bdd k c).
  Proof. intros hc. exact (fequal2 ZFpair (pfst_pair _ _) (csel_dtok k c bdd (hbdd k c hc))). Qed.

  Lemma ncb_eq k c p nr d : c ∈ Kd k -> p < P -> nr ∈ NRd k c -> d ∈ Domd k c p nr ->
    ncb (dtok k c) p nr d ≡ dtok (S k) (cbd k c p nr d).
  Proof.
    intros hc hp hnr hd.
    exact (fequal2 ZFpair (fequal setSingl (pfst_pair _ _))
             (csel_dtok k c (fun k c => cbd k c p nr d) (hcbd k c p nr d hc hp hnr hd))).
  Qed.

  Lemma nmkv_eq k c nr h : c ∈ Kd k -> nr ∈ NRd k c ->
    (forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n) -> nmkv (dtok k c) nr h ≡ mkvd k c nr h.
  Proof. intros hc hnr hh. exact (csel_dtok k c (fun k c => mkvd k c nr h) (hsmalld k c nr h hc hnr hh)). Qed.

  (** The small bound. *)
  Theorem W_bound_nat :
    exS (nat -> ZFSet -> ZFSet) (fun Sb => (forall k j, Sb k j ∈ 𝕍 n) ∧
      (forall k c nr h, c ∈ Kd k -> nr ∈ NRd k c ->
         (forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ Sb (S k) (cbd k c p nr d)) ->
         mkvd k c nr h ∈ Sb k (bdd k c))).
  Proof.
    destruct (union_nat_in_univ n (fun k => repl (Kd k) (dtok k))) as [K [hK hinK]].
    { intros k. apply repl_in_univ; [exact (hKd k)|]. intros c hc.
      apply setMkPair_sorting; [apply tag_in_univ|exact (ZFuniv_trans _ _ _ hc (hKd k))]. }
    assert (hK' : forall x, x ∈ K -> exS nat (fun k => ∃ c ∈ Kd k, dtok k c ≡ x)).
    { intros x hx. apply hinK in hx. destruct hx as [k hx]. apply in_repl in hx. destruct hx as [c [hc e]].
      exists k. exists c. split; [exact hc|exact (sym e)]. }
    assert (hdK : forall k c, c ∈ Kd k -> dtok k c ∈ K).
    { intros k c hc. apply hinK. exists k. exact (repl_in (Kd k) (dtok k) c hc). }
    assert (hdom : forall k c p nr d, c ∈ Kd k -> p < P -> nr ∈ NRd k c -> d ∈ Domd k c p nr -> d ∈ nDom (dtok k c) p nr).
    { intros k c p nr d hc hp hnr hd. exact (transpS (fun X => d ∈ X) (sym (nDom_eq k c p nr hc hp hnr)) hd). }
    assert (hdom' : forall k c p nr d, c ∈ Kd k -> p < P -> nr ∈ NRd k c -> d ∈ nDom (dtok k c) p nr -> d ∈ Domd k c p nr).
    { intros k c p nr d hc hp hnr hd. exact (transpS (fun X => d ∈ X) (nDom_eq k c p nr hc hp hnr) hd). }
    destruct (W_bound_gen n K nbd nNR (fun _ => P) nDom ncb nmkv hK) as [Sg [hS hcl]].
    - intros x hx. destruct (hK' x hx) as [k [c [hc e]]]. destruct e.
      refine (transpS (fun X => X ∈ 𝕍 n) (sym (nNR_eq k c hc)) _). exact (hNRd k c hc).
    - intros x p nr hx hp hnr. destruct (hK' x hx) as [k [c [hc e]]]. destruct e.
      have hnr' := transpS (fun X => nr ∈ X) (nNR_eq k c hc) hnr.
      refine (transpS (fun X => X ∈ 𝕍 n) (sym (nDom_eq k c p nr hc hp hnr')) _). exact (hDomd k c p nr hc hp hnr').
    - intros x nr h h' hx hnr hsm he. destruct (hK' x hx) as [k [c [hc e]]]. destruct e.
      have hnr' := transpS (fun X => nr ∈ X) (nNR_eq k c hc) hnr.
      assert (hsm' : forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n)
        by (intros p d hp hd; exact (hsm p d hp (hdom k c p nr d hc hp hnr' hd))).
      assert (he' : forall p d, p < P -> d ∈ Domd k c p nr -> h p d ≡ h' p d)
        by (intros p d hp hd; exact (he p d hp (hdom k c p nr d hc hp hnr' hd))).
      assert (hsm'' : forall p d, p < P -> d ∈ Domd k c p nr -> h' p d ∈ 𝕍 n)
        by (intros p d hp hd; exact (transpS (fun X => X ∈ 𝕍 n) (he' p d hp hd) (hsm' p d hp hd))).
      refine (trans (nmkv_eq k c nr h hc hnr' hsm') (trans _ (sym (nmkv_eq k c nr h' hc hnr' hsm'')))).
      exact (hextd k c nr h h' hc hnr' hsm' he').
    - intros x nr h hx hnr hsm. destruct (hK' x hx) as [k [c [hc e]]]. destruct e.
      have hnr' := transpS (fun X => nr ∈ X) (nNR_eq k c hc) hnr.
      assert (hsm' : forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n)
        by (intros p d hp hd; exact (hsm p d hp (hdom k c p nr d hc hp hnr' hd))).
      refine (transpS (fun X => X ∈ 𝕍 n) (sym (nmkv_eq k c nr h hc hnr' hsm')) _).
      exact (hsmalld k c nr h hc hnr' hsm').
    - intros x x' nr nr' h h' hx hx' hbd hnr hnr' hsm hsm2 e.
      destruct (hK' x hx) as [k [c [hc ex]]]. destruct ex.
      destruct (hK' x' hx') as [k' [c' [hc' ex']]]. destruct ex'.
      destruct (pair_inj _ _ _ _ (trans (sym (nbd_eq k c hc)) (trans hbd (nbd_eq k' c' hc')))) as [ek eb].
      destruct (tag_inj _ _ ek).
      have hnr1 := transpS (fun X => nr ∈ X) (nNR_eq k c hc) hnr.
      have hnr2 := transpS (fun X => nr' ∈ X) (nNR_eq k c' hc') hnr'.
      assert (hs1 : forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n)
        by (intros p d hp hd; exact (hsm p d hp (hdom k c p nr d hc hp hnr1 hd))).
      assert (hs2 : forall p d, p < P -> d ∈ Domd k c' p nr' -> h' p d ∈ 𝕍 n)
        by (intros p d hp hd; exact (hsm2 p d hp (hdom k c' p nr' d hc' hp hnr2 hd))).
      have e' := trans (sym (nmkv_eq k c nr h hc hnr1 hs1)) (trans e (nmkv_eq k c' nr' h' hc' hnr2 hs2)).
      destruct (hinjd k c c' nr nr' h h' hc hc' eb hnr1 hnr2 hs1 hs2 e') as [ec [enr eh]].
      split; [exact (fequal (dtok k) ec)|]. split; [exact enr|].
      intros p d hp hd. exact (eh p d hp (hdom' k c p nr d hc hp hnr1 hd)).
    - exists (fun k j => Sg (dtok k j)). split; [intros k j; exact (hS _)|].
      intros k c nr h hc hnr hch.
      have hnr' := transpS (fun X => nr ∈ X) (sym (nNR_eq k c hc)) hnr.
      assert (hsm : forall p d, p < P -> d ∈ Domd k c p nr -> h p d ∈ 𝕍 n)
        by (intros p d hp hd; exact (ZFuniv_trans _ _ _ (hch p d hp hd) (hS _))).
      have hm := hcl (dtok k c) nr h (hdK k c hc) hnr'.
      refine (transp2S (fun X Y => X ∈ Sg Y) (nmkv_eq k c nr h hc hnr hsm) (nbd_eq k c hc) (hm _)).
      intros p d hp hd. have hd' := hdom' k c p nr d hc hp hnr hd.
      refine (transpS (fun X => h p d ∈ Sg X) (sym (ncb_eq k c p nr d hc hp hnr hd')) _).
      exact (hch p d hp hd').
  Qed.
End WBoundNat.

(** ** Finitely many kinds, numbered *)

(** The value of [F c] for the [c < m] with [x ≡ tag c]. *)
Definition tsel (m : nat) (x : ZFSet) (F : nat -> ZFSet) : ZFSet :=
  choose (map (fun c => (x ≡ tag c, F c)) (seq 0 m)).

Lemma tsel_tag m c F : c < m -> tsel m (tag c) F ≡ F c.
Proof.
  intros hc. apply choose_eq.
  - generalize (seq 0 m). intros l. induction l as [|c' l IH]; cbn; [exact ttS|].
    split; [|exact IH]. intros e. destruct (tag_inj _ _ e). reflexivity.
  - assert (h : forall l k, k <= c -> c < k + l ->
              some_guard (map (fun c' => (tag c ≡ tag c', F c')) (seq k l)) (F c)).
    { intros l. induction l as [|l IH]; intros k h1 h2; [lia|].
      cbn. destruct (Nat.eqb_spec c k) as [->|hne].
      - left. split; reflexivity.
      - right. apply (IH (S k)); lia. }
    exact (h m 0 ltac:(lia) ltac:(lia)).
Qed.
End ModelW.
