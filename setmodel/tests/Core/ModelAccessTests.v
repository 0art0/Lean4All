(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelAccess.

(** * Rose trees through the accessibility library ([ModelAccess])

    Example for the direct route to nested inductives: [Rose = μ R. List R]
    where [List X = μ Y. 1 + X × Y] is itself a least tuple.  The tuples here
    are constant (one index, [∅]).  Ported from the run-239/240 prototypes
    ([design/r239], [design/r240]). *)

Module AccessRoseTests (Import Z : IZFU).
Include ModelAccess.ModelAccess Z.
Import L.
Set Default Goal Selector "!".

Section Rose.
Context (n : nat).

Definition ListF (X Y : ZFSet -> ZFSet) (_ : ZFSet) : ZFSet := setSingl ∅ ∪ (X ∅ ⨯ Y ∅).
Definition isCons (_ l : ZFSet) : ZFSet :=
  { z ϵ oneS ∣ exS ZFSet (fun a => exS ZFSet (fun b => l ≡ ⟨ a ; b ⟩)) }.
Definition Lgx (_ l _ : ZFSet) : ZFSet := ⟨ ∅ ; pfst l ⟩.
Definition Lgy (_ l _ : ZFSet) : ZFSet := ⟨ ∅ ; psnd l ⟩.

Lemma ListF_maps : JMaps n ListF.
Proof.
  intros X Y hX hY j. apply setUnion_typing.
  - exact (setSingl_sorting (empty_in_univ n)).
  - exact (setProd_typing n (hX ∅) (hY ∅)).
Qed.

Lemma ListF_acc : JAcc n ListF oneS oneS isCons isCons Lgx Lgy.
Proof.
  intros X Y hX hY j l hl.
  assert (hsub : isCons j l ⊂ oneS) by (intros z h; apply ZFincomp in h; exact (fstS h)).
  apply inSetUnion in hl. destruct hl as [hl|hl].
  - apply inSetSingl in hl.
    assert (hno : forall z, z ∈ isCons j l -> FalseS).
    { intros z h. apply ZFincomp in h. destruct h as [_ [a [b e]]]. exact (pair_not_empty a b (trans (sym e) hl)). }
    split; [exact hsub|split; [exact hsub|split; [|split]]].
    + intros a h. destruct (hno a h).
    + intros b h. destruct (hno b h).
    + intros X' Y' _ _ _ _. apply inSetUnion. left. apply inSetSingl. exact hl.
  - apply in_prod in hl. destruct hl as [a [ha [b [hb e]]]].
    assert (ea : pfst l ≡ a) by exact (pfst_eq _ _ _ e).
    assert (eb : psnd l ≡ b) by exact (psnd_eq _ _ _ e).
    assert (h0 : ∅ ∈ isCons j l) by (apply ZFincomp; split; [exact empty_in_oneS|exists a, b; exact e]).
    split; [exact hsub|split; [exact hsub|split; [|split]]].
    + intros ? _. apply InT_pair. exact (transpS (fun y => y ∈ X ∅) (sym ea) ha).
    + intros ? _. apply InT_pair. exact (transpS (fun y => y ∈ Y ∅) (sym eb) hb).
    + intros X' Y' _ _ hx hy. apply inSetUnion. right.
      apply (transpS (fun l => l ∈ _) (sym e)). apply setMkPair_typing.
      * pose proof (hx ∅ h0) as h. unfold Lgx in h. apply InT_pair in h.
        exact (transpS (fun y => y ∈ X' ∅) ea h).
      * pose proof (hy ∅ h0) as h. unfold Lgy in h. apply InT_pair in h.
        exact (transpS (fun y => y ∈ Y' ∅) eb h).
Qed.

Definition List (X : ZFSet -> ZFSet) : ZFSet -> ZFSet := Nest n ListF X.
Definition Rose : ZFSet := mu n List ∅.
Definition RB := Bmu n ListF isCons isCons Lgx Lgy.
Definition Rg := gmu n ListF isCons isCons Lgx Lgy.
Definition RA := Paths n oneS oneS.

Lemma List_maps : Maps n List.
Proof.
  exact (Nest_maps n ListF oneS oneS (oneS_in_univ n) isCons isCons Lgx Lgy ListF_maps ListF_acc).
Qed.

Lemma List_acc : AccC n List RA RB Rg.
Proof.
  exact (lfpP_acc n ListF oneS oneS (oneS_in_univ n) (oneS_in_univ n) isCons isCons Lgx Lgy
    ListF_maps ListF_acc).
Qed.

Lemma RA_small : RA ∈ 𝕍 n.
Proof. exact (Paths_small n oneS oneS (oneS_in_univ n) (oneS_in_univ n)). Qed.

Theorem Rose_small : Rose ∈ 𝕍 n.
Proof.
  exact (nested_small n ListF oneS oneS (oneS_in_univ n) (oneS_in_univ n) isCons isCons Lgx Lgy
    ListF_maps ListF_acc ∅).
Qed.

Theorem Rose_fix : Rose ≡ List (mu n List) ∅.
Proof. exact (T_fix n List RA RB Rg RA_small List_maps List_acc ∅). Qed.

Lemma List_small X : TSp n X -> TSp n (List X).
Proof. exact (List_maps X). Qed.

Lemma ListF_mapsX X : TSp n X -> Maps n (ListF X).
Proof. intros hX Y hY. exact (ListF_maps X Y hX hY). Qed.

Lemma nil_in_List X : TSp n X -> ∅ ∈ List X ∅.
Proof.
  intros hX. apply (mu_closed n (ListF X) (ListF_mapsX X hX) (List_small X hX)).
  apply inSetUnion. left. apply inSetSingl. exact (eqS_refl _).
Qed.

Lemma cons_in_List X x l : TSp n X -> x ∈ X ∅ -> l ∈ List X ∅ -> ⟨ x ; l ⟩ ∈ List X ∅.
Proof.
  intros hX hx hl. apply (mu_closed n (ListF X) (ListF_mapsX X hX) (List_small X hX)).
  apply inSetUnion. right. exact (setMkPair_typing hx hl).
Qed.

Lemma Rose_tsmall : TSp n (mu n List).
Proof. exact (T_small n List RA RB Rg RA_small List_maps List_acc). Qed.

Lemma leaf_in_Rose : ∅ ∈ Rose.
Proof. apply (mu_closed n List List_maps Rose_tsmall). exact (nil_in_List _ Rose_tsmall). Qed.

Lemma node_in_Rose : ⟨ ∅ ; ∅ ⟩ ∈ Rose.
Proof.
  apply (mu_closed n List List_maps Rose_tsmall).
  exact (cons_in_List _ ∅ ∅ Rose_tsmall leaf_in_Rose (nil_in_List _ Rose_tsmall)).
Qed.

(** Induction on rose trees: the hypothesis is [AllC] over the canonical
    support (the paths through the list to its elements). *)
Theorem Rose_ind (P : ZFSet -> SProp) :
  (forall j x, x ∈ List (mu n List) j -> (forall p, p ∈ RB j x -> P (psnd (Rg j x p))) -> P x) ->
  forall x, x ∈ Rose -> P x.
Proof.
  intros hP x hx. exact (T_ind n List RA RB Rg RA_small List_maps List_acc (fun _ x => P x) hP ∅ x hx).
Qed.

(** Recursion over the support exists and is unique on rose trees. *)
Theorem Rose_rec (H : ZFSet -> (ZFSet -> ZFSet) -> ZFSet) :
  (forall t f f', LT n List t -> (forall c, subC RB Rg c t -> f c ≡ f' c) -> H t f ≡ H t f') ->
  exS (ZFSet -> ZFSet) (fun F => (forall t, LT n List t -> F t ≡ H t F) ∧
    (forall F', (forall t, LT n List t -> F' t ≡ H t F') -> forall t, LT n List t -> F' t ≡ F t)).
Proof. intros hext. exact (recC_exists_unique n List RA RB Rg List_maps List_acc H hext). Qed.
End Rose.
End AccessRoseTests.
