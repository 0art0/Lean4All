(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary.

(** * Set-theoretic constructions the model is built from

    Graphs of meta-level functions, dependent and impredicative products,
    projections of pairs, encoded lists, and the selection of one of finitely
    many guarded values, which is how a match picks its branch. *)

(** A proposition, packed in [Prop] so that it can be the motive of an
    induction principle over [Type]. *)
Inductive Box (P : SProp) : Prop := box : P -> Box P.
Arguments box {P}.

(** Two propositions, packed the same way; destructing it with one name
    gives the first. *)
Inductive Box2 (P Q : SProp) : Prop := box2 : P -> Q -> Box2 P Q.
Arguments box2 {P Q}.

Lemma bi_trans {A B C : SProp} : (A ↔ B) -> (B ↔ C) -> (A ↔ C).
Proof. intros [h1 h2] [h3 h4]. split; intros h; [exact (h3 (h1 h))|exact (h2 (h4 h))]. Qed.

Lemma and_iff {A A' B B' : SProp} : (A ↔ A') -> (B ↔ B') -> (A ∧ B ↔ A' ∧ B').
Proof.
  intros [h1 h2] [h3 h4]. split; intros [ha hb]; split;
    [exact (h1 ha)|exact (h3 hb)|exact (h2 ha)|exact (h4 hb)].
Qed.

Module ModelSets (Import Z : IZFU).
Module Import L := ZFLibrary.ZFLibrary Z.

Set Default Goal Selector "!".

(** ** Sets *)

Definition oneS : ZFSet := setSingl ∅.

Lemma in_oneS x : x ∈ oneS ↔ x ≡ ∅.
Proof. apply inSetSingl. Qed.

Lemma empty_in_oneS : ∅ ∈ oneS.
Proof. apply in_oneS. reflexivity. Qed.

Lemma oneS_unique A x y : A ⊂ oneS -> x ∈ A -> y ∈ A -> x ≡ y.
Proof.
  intros hA hx hy.
  apply hA, in_oneS in hx. apply hA, in_oneS in hy.
  exact (trans hx (sym hy)).
Qed.

Lemma oneS_in_univ n : oneS ∈ 𝕍 n.
Proof. apply setSingl_sorting, empty_in_univ. Qed.

Lemma prop_in_univ n : 𝒫 oneS ∈ 𝕍 n.
Proof. apply ZFuniv_power, oneS_in_univ. Qed.

Lemma sub_oneS_in_univ n A : A ⊂ oneS -> A ∈ 𝕍 n.
Proof.
  intros h. apply (ZFuniv_trans _ _ (𝒫 oneS)); [|apply prop_in_univ].
  now apply ZFinpower.
Qed.

Lemma empty_sub A : ∅ ⊂ A.
Proof. intros x hx. destruct (ZFinempty x hx). Qed.

Lemma empty_in_power A : ∅ ∈ 𝒫 A.
Proof. apply ZFinpower, empty_sub. Qed.

(** Kuratowski pairs are injective. *)
Lemma pair_inj a b c d : ⟨ a ; b ⟩ ≡ ⟨ c ; d ⟩ -> a ≡ c ∧ b ≡ d.
Proof.
  intros e.
  assert (ha : a ∈ (ZFpairing a c)) by (apply ZFinpairing; now left).
  assert (hc : c ∈ (ZFpairing a c)) by (apply ZFinpairing; now right).
  assert (hb : b ∈ (ZFpairing b d)) by (apply ZFinpairing; now left).
  assert (hd : d ∈ (ZFpairing b d)) by (apply ZFinpairing; now right).
  split.
  - refine (trans (sym (setPairβ1 ha hb)) _).
    refine (trans _ (setPairβ1 hc hd)).
    exact (fequal (setFstPair (ZFpairing a c) (ZFpairing b d)) e).
  - refine (trans (sym (setPairβ2 ha hb)) _).
    refine (trans _ (setPairβ2 hc hd)).
    exact (fequal (setSndPair (ZFpairing a c) (ZFpairing b d)) e).
Qed.

Lemma snd_in_union_union a b F : ⟨ a ; b ⟩ ∈ F -> b ∈ ⋃ (⋃ F).
Proof.
  intros h. apply ZFinunion. exists (ZFpairing a b). split.
  - apply ZFinunion. exists ⟨ a ; b ⟩. split; [exact h|].
    apply ZFinpairing. now right.
  - apply ZFinpairing. now right.
Qed.

(** *** Graphs of functions, given by a meta-level function *)

Definition lam (A : ZFSet) (f : ZFSet -> ZFSet) : ZFSet :=
  ZFreplacement A (fun x y => y ≡ ⟨ x ; f x ⟩).

Lemma in_lam A f p : p ∈ lam A f ↔ (∃ x ∈ A, p ≡ ⟨ x ; f x ⟩).
Proof.
  apply ZFinreplacement. intros x _. exists ⟨ x ; f x ⟩. split; [reflexivity|].
  intros y e. exact (sym e).
Qed.

Lemma pair_in_lam A f a : a ∈ A -> ⟨ a ; f a ⟩ ∈ lam A f.
Proof. intros ha. apply in_lam. exists a. now split. Qed.

Lemma union_singl x : ⋃ (setSingl x) ≡ x.
Proof.
  apply ZFext.
  - intros y hy. apply ZFinunion in hy. destruct hy as [z [hz hy]].
    apply inSetSingl in hz. exact (transpS (fun X => y ∈ X) hz hy).
  - intros y hy. apply ZFinunion. exists x. split; [apply inSetSingl; reflexivity|exact hy].
Qed.

(** Application of a graph, which does not need to know its codomain.  It
    is the union of the values the graph gives its argument, so that it is
    [∅] outside of the graph's domain. *)
Definition app (F a : ZFSet) : ZFSet := ⋃ (ZFcomp (⋃ (⋃ F)) (fun b => ⟨ a ; b ⟩ ∈ F)).

Lemma app_unique F a b :
  ⟨ a ; b ⟩ ∈ F -> (forall b', ⟨ a ; b' ⟩ ∈ F -> b' ≡ b) -> app F a ≡ b.
Proof.
  intros hb huniq.
  assert (h : ZFcomp (⋃ (⋃ F)) (fun b => ⟨ a ; b ⟩ ∈ F) ≡ setSingl b).
  { apply ZFext.
    - intros b' hb'. apply ZFincomp in hb'. apply inSetSingl. exact (huniq b' (sndS hb')).
    - intros b' hb'. apply inSetSingl in hb'. apply ZFincomp.
      refine (transpS (fun y => y ∈ _ ∧ _) (sym hb') _).
      split; [exact (snd_in_union_union _ _ _ hb)|exact hb]. }
  unfold app. refine (trans (fequal ⋃ h) _). apply union_singl.
Qed.

(** Outside of the domain, [app] is [∅]. *)
Lemma app_out F a : (forall b, ⟨ a ; b ⟩ ∈ F -> FalseS) -> app F a ≡ ∅.
Proof.
  intros h. apply ZFext; [|apply empty_sub].
  intros y hy. apply ZFinunion in hy. destruct hy as [b [hb _]].
  apply ZFincomp in hb. destruct (h b (sndS hb)).
Qed.

Lemma app_empty a : app ∅ a ≡ ∅.
Proof. apply app_out. intros b hb. exact (ZFinempty _ hb). Qed.

Lemma app_lam A f a : a ∈ A -> app (lam A f) a ≡ f a.
Proof.
  intros ha. apply app_unique; [now apply pair_in_lam|].
  intros b' hb'. apply in_lam in hb'. destruct hb' as [x [hx e]].
  destruct (pair_inj _ _ _ _ e) as [e1 e2].
  refine (trans e2 _). exact (fequal f (sym e1)).
Qed.

Lemma lam_ext A A' f f' :
  A ≡ A' -> (∀ a ∈ A, f a ≡ f' a) -> lam A f ≡ lam A' f'.
Proof.
  intros eA ef. destruct eA. apply ZFext.
  - intros p hp. apply in_lam in hp. destruct hp as [x [hx e]].
    apply in_lam. exists x. split; [exact hx|].
    refine (trans e _). exact (fequal (setMkPair x) (ef x hx)).
  - intros p hp. apply in_lam in hp. destruct hp as [x [hx e]].
    apply in_lam. exists x. split; [exact hx|].
    refine (trans e _). exact (fequal (setMkPair x) (sym (ef x hx))).
Qed.

(** On a graph of a function, [app] is the library's application. *)
Lemma app_graph A B F a : F ∈ setArr A B -> a ∈ A -> app F a ≡ setAppArr A B F a.
Proof.
  intros hF ha. apply app_unique; [exact (setAppArr_inRel hF ha)|].
  pose proof hF as hF'. apply ZFincomp in hF'. destruct hF' as [hsub _].
  apply ZFinpower in hsub.
  intros b' hb'.
  exact (funRel_unique (graphToRel_typing hF) ha (sndS (setMkPair_detyping (hsub _ hb')))
           (setAppArr_typing hF ha) hb' (setAppArr_inRel hF ha)).
Qed.

Lemma lam_in_arr n A f : (∀ a ∈ A, f a ∈ 𝕍 n) -> lam A f ∈ setArr A (𝕍 n).
Proof.
  intros hf. apply ZFincomp. split.
  - apply ZFinpower. intros p hp. apply in_lam in hp. destruct hp as [x [hx e]].
    refine (transpS (fun p => p ∈ setProd A (𝕍 n)) (sym e) _).
    apply setMkPair_typing; [exact hx|exact (hf x hx)].
  - intros a ha. exists (f a). split.
    + split; [exact (hf a ha)|]. exact (pair_in_lam A f a ha).
    + intros b' [_ hb']. unfold graphToRel in hb'.
      apply in_lam in hb'. destruct hb' as [x [hx e]].
      destruct (pair_inj _ _ _ _ e) as [e1 e2].
      refine (trans (fequal f e1) (sym e2)).
Qed.

(** *** Dependent products *)

Lemma lam_in_pi n A B f :
  (∀ a ∈ A, B a ∈ 𝕍 n) -> (∀ a ∈ A, f a ∈ B a) -> lam A f ∈ setPi n A B.
Proof.
  intros hB hf.
  assert (hV : ∀ a ∈ A, f a ∈ 𝕍 n).
  { intros a ha. exact (ZFuniv_trans _ _ _ (hf a ha) (hB a ha)). }
  pose proof (lam_in_arr n A f hV) as harr.
  apply ZFincomp. split; [exact harr|].
  intros a ha.
  refine (transpS (fun x => x ∈ B a) _ (hf a ha)).
  refine (trans (sym (app_lam A f a ha)) _).
  exact (app_graph _ _ _ _ harr ha).
Qed.

Lemma app_in_pi n A B F a : F ∈ setPi n A B -> a ∈ A -> app F a ∈ B a.
Proof.
  intros hF ha. apply ZFincomp in hF. destruct hF as [harr happ].
  refine (transpS (fun x => x ∈ B a) (sym (app_graph _ _ _ _ harr ha)) _).
  exact (happ a ha).
Qed.

Lemma pi_funext n A B F G :
  F ∈ setPi n A B -> G ∈ setPi n A B -> (∀ a ∈ A, app F a ≡ app G a) -> F ≡ G.
Proof.
  intros hF hG e. apply ZFincomp in hF, hG.
  destruct hF as [hF _], hG as [hG _].
  apply (setArr_funext hF hG). intros a ha.
  refine (trans (sym (app_graph _ _ _ _ hF ha)) _).
  refine (trans (e a ha) _).
  exact (app_graph _ _ _ _ hG ha).
Qed.

Lemma setPi_ext n A A' B B' :
  A ≡ A' -> (∀ a ∈ A, B a ≡ B' a) -> setPi n A B ≡ setPi n A' B'.
Proof. intros eA eB. destruct eA. now apply setPi_cong. Qed.

(** A function into [B] is a function into any superset [C] of [B], with the
    same values; conversely a function into [C] whose values are in [D ⊂ C]
    is a function into [D].  Hence [setPi] does not depend on the level it is
    formed at, as long as the codomains fit in it. *)
Lemma setArr_cod_mono {A B C f : ZFSet} : B ⊂ C -> f ∈ A ⇒ B -> f ∈ A ⇒ C.
Proof.
  intros hBC hf. apply ZFincomp in hf. destruct hf as [hp hr].
  apply ZFincomp. split.
  - apply ZFinpower. intros x hx. apply ZFinpower in hp.
    exact (setProd_incl (fun a h => h) hBC x (hp x hx)).
  - intros a ha. destruct (hr a ha) as [b [[hb hab] hu]]. exists b.
    split; [split; [exact (hBC b hb)|exact hab]|].
    intros b' [hb' hab']. apply hu. split; [|exact hab'].
    apply ZFinpower in hp. exact (sndS (setMkPair_detyping (hp _ hab'))).
Qed.

Lemma setAppArr_cod_mono {A B C f a : ZFSet} : B ⊂ C -> f ∈ A ⇒ B -> a ∈ A ->
  setAppArr A B f a ≡ setAppArr A C f a.
Proof.
  intros hBC hf ha. pose proof (setArr_cod_mono hBC hf) as hf'.
  apply (funRel_unique (graphToRel_typing hf') ha).
  - exact (hBC _ (setAppArr_typing hf ha)).
  - exact (setAppArr_typing hf' ha).
  - exact (setAppArr_inRel hf ha).
  - exact (setAppArr_inRel hf' ha).
Qed.

Lemma setArr_cod_restrict {A C D f : ZFSet} : f ∈ A ⇒ C -> (∀ a ∈ A, setAppArr A C f a ∈ D) ->
  D ⊂ C -> f ∈ A ⇒ D.
Proof.
  intros hf hD hDC. pose proof hf as hf0. apply ZFincomp in hf. destruct hf as [hp hr].
  apply ZFincomp. split.
  - apply ZFinpower. intros x hx. apply ZFinpower in hp. pose proof (hp x hx) as hxp.
    refine (transpS (fun X => X ∈ A ⨯ D) (sym (setPairη hxp)) _).
    apply setMkPair_typing; [exact (setFstPair_typing hxp)|].
    refine (transpS (fun X => X ∈ D) (sym (inSetArr_l hf0 hx)) _).
    exact (hD _ (setFstPair_typing hxp)).
  - intros a ha. destruct (hr a ha) as [b [[hb hab] hu]]. exists b. split.
    + split; [|exact hab]. refine (transpS (fun X => X ∈ D) _ (hD a ha)).
      exact (funRel_unique (graphToRel_typing hf0) ha (setAppArr_typing hf0 ha) hb
               (setAppArr_inRel hf0 ha) hab).
    + intros b' [hb' hab']. apply hu. split; [exact (hDC _ hb')|exact hab'].
Qed.

Lemma setPi_level n m A B : n <= m -> (∀ a ∈ A, B a ⊂ 𝕍 n) -> setPi n A B ≡ setPi m A B.
Proof.
  intros hnm hB. pose proof (@univ_le_incl n m hnm) as hV. apply ZFext.
  - intros f hf. apply ZFincomp in hf. destruct hf as [hf hb]. apply ZFincomp. split.
    + exact (setArr_cod_mono hV hf).
    + intros a ha. exact (transpS (fun X => X ∈ B a) (setAppArr_cod_mono hV hf ha) (hb a ha)).
  - intros f hf. apply ZFincomp in hf. destruct hf as [hf hb].
    pose proof (setArr_cod_restrict hf (fun a ha => hB a ha _ (hb a ha)) hV) as hf'.
    apply ZFincomp. split; [exact hf'|].
    intros a ha. exact (transpS (fun X => X ∈ B a) (sym (setAppArr_cod_mono hV hf' ha)) (hb a ha)).
Qed.

(** Products are monotone in their codomains, at any two levels the
    codomains fit in: the two levels need not be ordered. *)
Lemma setPi_incl n m A B B' :
  (∀ a ∈ A, B a ⊂ B' a) -> (∀ a ∈ A, B a ⊂ 𝕍 n) -> (∀ a ∈ A, B' a ⊂ 𝕍 m) ->
  setPi n A B ⊂ setPi m A B'.
Proof.
  intros hBB hB hB' f hf.
  pose proof (transpS (fun X => f ∈ X) (setPi_level n (Nat.max n m) A B (Nat.le_max_l n m) hB) hf) as hf1.
  refine (transpS (fun X => f ∈ X) (sym (setPi_level m (Nat.max n m) A B' (Nat.le_max_r n m) hB')) _).
  apply ZFincomp in hf1. destruct hf1 as [hf1 hb]. apply ZFincomp. split; [exact hf1|].
  intros a ha. exact (hBB a ha _ (hb a ha)).
Qed.

(** *** Impredicative products *)

Definition propPi (A : ZFSet) (B : ZFSet -> ZFSet) : ZFSet :=
  ZFcomp oneS (fun x => ∀ a ∈ A, ∅ ∈ B a).

Lemma propPi_sub A B : propPi A B ⊂ oneS.
Proof. intros x hx. apply ZFincomp in hx. exact (fstS hx). Qed.

Lemma propPi_in_prop A B : propPi A B ∈ 𝒫 oneS.
Proof. apply ZFinpower, propPi_sub. Qed.

Lemma empty_in_propPi A B : (∀ a ∈ A, ∅ ∈ B a) -> ∅ ∈ propPi A B.
Proof. intros h. apply ZFincomp. split; [exact empty_in_oneS|exact h]. Qed.

Lemma propPi_app A B x a : x ∈ propPi A B -> a ∈ A -> ∅ ∈ B a.
Proof. intros hx ha. apply ZFincomp in hx. exact (sndS hx a ha). Qed.

Lemma propPi_ext A A' B B' :
  A ≡ A' -> (∀ a ∈ A, B a ≡ B' a) -> propPi A B ≡ propPi A' B'.
Proof.
  intros eA eB. destruct eA. apply ZFext.
  - intros x hx. apply ZFincomp in hx. destruct hx as [hx h].
    apply ZFincomp. split; [exact hx|].
    intros a ha. exact (transpS (fun X => ∅ ∈ X) (eB a ha) (h a ha)).
  - intros x hx. apply ZFincomp in hx. destruct hx as [hx h].
    apply ZFincomp. split; [exact hx|].
    intros a ha. exact (transpS (fun X => ∅ ∈ X) (sym (eB a ha)) (h a ha)).
Qed.

(** A proposition has at most one element, [∅]. *)
Lemma in_prop_empty P x : P ∈ 𝒫 oneS -> x ∈ P -> x ≡ ∅.
Proof. intros hP hx. apply ZFinpower in hP. apply in_oneS. exact (hP x hx). Qed.

(** *** Images of a set under a meta-level function *)

Definition repl (A : ZFSet) (f : ZFSet -> ZFSet) : ZFSet :=
  ZFreplacement A (fun x y => y ≡ f x).

Lemma in_repl A f y : y ∈ repl A f ↔ (∃ x ∈ A, y ≡ f x).
Proof.
  apply ZFinreplacement. intros x _. exists (f x). split; [reflexivity|].
  intros y' e. exact (sym e).
Qed.

Lemma repl_in A f a : a ∈ A -> f a ∈ repl A f.
Proof. intros ha. apply in_repl. exists a. now split. Qed.

Lemma repl_in_univ n A f : A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> repl A f ∈ 𝕍 n.
Proof.
  intros hA hf.
  assert (h : repl A f ≡ ⋃ { x ϵ 𝕍 n ∣ ∃ i ∈ A, x ≡ setSingl (f i) }).
  { apply ZFext.
    - intros y hy. apply in_repl in hy. destruct hy as [a [ha e]].
      apply ZFinunion. exists (setSingl (f a)). split.
      + apply ZFincomp. split; [exact (setSingl_sorting (hf a ha))|].
        exists a. split; [exact ha|reflexivity].
      + apply inSetSingl. exact e.
    - intros y hy. apply ZFinunion in hy. destruct hy as [x [hx hy]].
      apply ZFincomp in hx. destruct hx as [_ [a [ha e]]].
      apply in_repl. exists a. split; [exact ha|].
      apply inSetSingl. exact (transpS (fun X => y ∈ X) e hy). }
  refine (transpS (fun X => X ∈ 𝕍 n) (sym h) _).
  apply ZFuniv_union; [exact hA|].
  intros i hi. exists (setSingl (f i)). split.
  - split; [exact (setSingl_sorting (hf i hi))|reflexivity].
  - intros x' [_ e]. exact (sym e).
Qed.

Lemma union_in_univ n A : A ∈ 𝕍 n -> (∀ a ∈ A, a ∈ 𝕍 n) -> ⋃ A ∈ 𝕍 n.
Proof.
  intros hA hsub.
  assert (h : ⋃ A ≡ ⋃ { x ϵ 𝕍 n ∣ ∃ i ∈ A, x ≡ i }).
  { apply fequal. apply ZFext.
    - intros x hx. apply ZFincomp. split; [exact (hsub x hx)|]. exists x. now split.
    - intros x hx. apply ZFincomp in hx. destruct hx as [_ [i [hi e]]].
      exact (transpS (fun X => X ∈ A) (sym e) hi). }
  refine (transpS (fun X => X ∈ 𝕍 n) (sym h) _).
  apply ZFuniv_union; [exact hA|].
  intros i hi. exists i. split; [split; [exact (hsub i hi)|reflexivity]|].
  intros x' [_ e]. exact (sym e).
Qed.

(** *** Projections of pairs *)

Lemma fst_in_union a b : a ∈ ⋃ ⟨ a ; b ⟩.
Proof.
  apply ZFinunion. exists (setSingl a). split.
  - apply ZFinpairing. now left.
  - apply inSetSingl. reflexivity.
Qed.

Lemma snd_in_union a b : b ∈ ⋃ ⟨ a ; b ⟩.
Proof.
  apply ZFinunion. exists (ZFpairing a b). split.
  - apply ZFinpairing. now right.
  - apply ZFinpairing. now right.
Qed.

Definition pfst (x : ZFSet) : ZFSet := ι { a ϵ ⋃ x ∣ exS ZFSet (fun b => x ≡ ⟨ a ; b ⟩) }.
Definition psnd (x : ZFSet) : ZFSet := ι { b ϵ ⋃ x ∣ exS ZFSet (fun a => x ≡ ⟨ a ; b ⟩) }.

Lemma pfst_pair a b : pfst ⟨ a ; b ⟩ ≡ a.
Proof.
  assert (h : pfst ⟨ a ; b ⟩ ∈ { a' ϵ ⋃ ⟨ a ; b ⟩ ∣ exS ZFSet (fun b' => ⟨ a ; b ⟩ ≡ ⟨ a' ; b' ⟩) }).
  { apply ZFindescr. exists a. split.
    - apply ZFincomp. split; [apply fst_in_union|]. exists b. reflexivity.
    - intros a' ha'. apply ZFincomp in ha'. destruct ha' as [_ [b' e]].
      exact (fstS (pair_inj _ _ _ _ e)). }
  apply ZFincomp in h. destruct h as [_ [b' e]]. exact (sym (fstS (pair_inj _ _ _ _ e))).
Qed.

Lemma psnd_pair a b : psnd ⟨ a ; b ⟩ ≡ b.
Proof.
  assert (h : psnd ⟨ a ; b ⟩ ∈ { b' ϵ ⋃ ⟨ a ; b ⟩ ∣ exS ZFSet (fun a' => ⟨ a ; b ⟩ ≡ ⟨ a' ; b' ⟩) }).
  { apply ZFindescr. exists b. split.
    - apply ZFincomp. split; [apply snd_in_union|]. exists a. reflexivity.
    - intros b' hb'. apply ZFincomp in hb'. destruct hb' as [_ [a' e]].
      exact (sndS (pair_inj _ _ _ _ e)). }
  apply ZFincomp in h. destruct h as [_ [a' e]]. exact (sym (sndS (pair_inj _ _ _ _ e))).
Qed.

Lemma pair_not_empty a b : ⟨ a ; b ⟩ ≡ ∅ -> FalseS.
Proof.
  intros e. apply (ZFinempty (setSingl a)).
  refine (transpS (fun X => setSingl a ∈ X) e _).
  apply ZFinpairing. now left.
Qed.

(** *** Tags: distinct sets for the constructors of a block *)

Fixpoint tag (k : nat) : ZFSet :=
  match k with
  | 0 => ∅
  | S k => setSingl (tag k)
  end.

Lemma singl_not_empty x : setSingl x ≡ ∅ -> FalseS.
Proof.
  intros e. apply (ZFinempty x). refine (transpS (fun X => x ∈ X) e _).
  apply inSetSingl. reflexivity.
Qed.

Lemma singl_inj x y : setSingl x ≡ setSingl y -> x ≡ y.
Proof.
  intros e. apply inSetSingl. refine (transpS (fun X => x ∈ X) e _).
  apply inSetSingl. reflexivity.
Qed.

Lemma tag_inj k m : tag k ≡ tag m -> k ≡ m.
Proof.
  induction k as [|k IH] in m |- *; destruct m as [|m]; cbn; intros e.
  - reflexivity.
  - destruct (singl_not_empty _ (sym e)).
  - destruct (singl_not_empty _ e).
  - exact (fequal S (IH m (singl_inj _ _ e))).
Qed.

Lemma tag_in_univ n k : tag k ∈ 𝕍 n.
Proof. induction k; cbn; [apply empty_in_univ|now apply setSingl_sorting]. Qed.

(** *** Lists of sets *)

Fixpoint all_in (P : ZFSet -> SProp) (l : list ZFSet) : SProp :=
  match l with
  | [] => TrueS
  | a :: l => P a ∧ all_in P l
  end.

Fixpoint enc (l : list ZFSet) : ZFSet :=
  match l with
  | [] => ∅
  | a :: l => ⟨ a ; enc l ⟩
  end.

Fixpoint dec (n : nat) (x : ZFSet) : list ZFSet :=
  match n with
  | 0 => []
  | S n => pfst x :: dec n (psnd x)
  end.

Lemma dec_enc l : dec #|l| (enc l) ≡ l.
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn.
  refine (trans (fequal2 (fun x y => x :: y) (pfst_pair _ _) _) _); [|reflexivity].
  refine (trans (fequal (dec #|l|) (psnd_pair _ _)) IH).
Qed.

Lemma enc_inj l l' : #|l| = #|l'| -> enc l ≡ enc l' -> l ≡ l'.
Proof.
  intros hl e. refine (trans (sym (dec_enc l)) _). rw hl.
  refine (trans (fequal (dec #|l'|) e) (dec_enc l')).
Qed.

Lemma enc_in_univ n l : all_in (fun a => a ∈ 𝕍 n) l -> enc l ∈ 𝕍 n.
Proof.
  induction l as [|a l IH]; cbn; intros h; [apply empty_in_univ|].
  apply setMkPair_sorting; [exact (fstS h)|exact (IH (sndS h))].
Qed.

(** *** Selecting one of finitely many guarded values *)

Fixpoint union_list (l : list ZFSet) : ZFSet :=
  match l with
  | [] => ∅
  | a :: l => a ∪ union_list l
  end.

Definition guard_set (P : SProp) (x : ZFSet) : ZFSet := { y ϵ setSingl x ∣ P }.

(** The value of the first guard that holds, provided every guard that holds
    agrees with it. *)
Fixpoint select (cs : list (SProp * ZFSet)) : ZFSet :=
  match cs with
  | [] => ∅
  | (P, x) :: cs => guard_set P x ∪ select cs
  end.

Fixpoint some_guard (cs : list (SProp * ZFSet)) (x : ZFSet) : SProp :=
  match cs with
  | [] => FalseS
  | (P, y) :: cs => (P ∧ y ≡ x) ∨ some_guard cs x
  end.

Fixpoint guards_agree (cs : list (SProp * ZFSet)) (x : ZFSet) : SProp :=
  match cs with
  | [] => TrueS
  | (P, y) :: cs => (P -> y ≡ x) ∧ guards_agree cs x
  end.

Lemma in_select cs x y :
  guards_agree cs x -> some_guard cs x -> (y ∈ select cs ↔ y ≡ x).
Proof.
  intros hag hsome. split.
  - induction cs as [|[P z] cs IH]; cbn in *; intros hy; [destruct (ZFinempty _ hy)|].
    destruct hag as [hz hag]. apply inSetUnion in hy. destruct hy as [hy|hy].
    + apply ZFincomp in hy. destruct hy as [hy hP].
      apply inSetSingl in hy. exact (trans hy (hz hP)).
    + destruct hsome as [[hP e]|hsome].
      * clear IH. induction cs as [|[Q w] cs IH']; cbn in *; [destruct (ZFinempty _ hy)|].
        destruct hag as [hw hag]. apply inSetUnion in hy. destruct hy as [hy|hy].
        -- apply ZFincomp in hy. destruct hy as [hy hQ]. apply inSetSingl in hy.
           exact (trans hy (hw hQ)).
        -- exact (IH' hag hy).
      * exact (IH hag hsome hy).
  - intros e. induction cs as [|[P z] cs IH]; cbn in *; [destruct hsome|].
    destruct hag as [hz hag]. apply inSetUnion.
    destruct hsome as [[hP e']|hsome].
    + left. apply ZFincomp. split; [|exact hP]. apply inSetSingl. exact (trans e (sym e')).
    + right. exact (IH hag hsome).
Qed.

(** The selected value itself, as the union of the selection. *)
Definition choose (cs : list (SProp * ZFSet)) : ZFSet := ⋃ (select cs).

Lemma choose_eq cs x : guards_agree cs x -> some_guard cs x -> choose cs ≡ x.
Proof.
  intros hag hsome. unfold choose.
  refine (trans (fequal ZFunion _) (union_singl x)).
  apply ZFext.
  - intros y hy. apply inSetSingl. exact (fstS (in_select cs x y hag hsome) hy).
  - intros y hy. apply inSetSingl in hy. exact (sndS (in_select cs x y hag hsome) hy).
Qed.

Fixpoint dnth (i : nat) (x : ZFSet) : ZFSet :=
  match i with
  | 0 => pfst x
  | S i => dnth i (psnd x)
  end.

Lemma dnth_enc i l : i < #|l| -> dnth i (enc l) ≡ nth i l ∅.
Proof.
  induction l as [|a l IH] in i |- *; cbn; [lia|]. intros h.
  destruct i as [|i]; cbn.
  - apply pfst_pair.
  - refine (trans (fequal (dnth i) (psnd_pair _ _)) _). apply IH. lia.
Qed.

(** *** The branch a match takes

    A value of an inductive type in [Type] is [⟨ tag k ; e ⟩], [k] its
    constructor and [e] the encoded arguments; a proof is [∅], and a match on
    a proof can only take a branch when there is one constructor. *)

Definition ctor_guard (k : nat) (cv : ZFSet) : SProp :=
  exS ZFSet (fun e => cv ≡ ⟨ tag k ; e ⟩) ∨ match k with 0 => cv ≡ ∅ | S _ => FalseS end.

Definition case_sel (cv : ZFSet) (vals : list ZFSet) : ZFSet :=
  choose (mapi (fun k x => (ctor_guard k cv, x)) vals).

Lemma ctor_guard_pair k j e : ctor_guard j ⟨ tag k ; e ⟩ -> j ≡ k.
Proof.
  intros [[e' h]|h].
  - exact (sym (tag_inj _ _ (fstS (pair_inj _ _ _ _ h)))).
  - destruct j; [destruct (pair_not_empty _ _ h)|destruct h].
Qed.

Lemma ctor_guard_empty j : ctor_guard j ∅ -> j ≡ 0.
Proof.
  intros [[e h]|h].
  - destruct (pair_not_empty _ _ (sym h)).
  - destruct j; [reflexivity|destruct h].
Qed.

Lemma mapi_rec_guards (P : nat -> SProp) cv vals x n :
  (forall j, ctor_guard j cv -> P j) ->
  (forall j, P j -> n <= j -> j < n + #|vals| -> nth (j - n) vals ∅ ≡ x) ->
  guards_agree (mapi_rec (fun k y => (ctor_guard k cv, y)) vals n) x.
Proof.
  induction vals as [|y vals IH] in n |- *; cbn; intros hP hval; [exact ttS|].
  split.
  - intros hg. refine (trans _ (hval n (hP n hg) (le_n n) ltac:(lia))).
    now rw Nat.sub_diag.
  - apply IH; [exact hP|]. intros j hj h1 h2.
    refine (trans _ (hval j hj ltac:(lia) ltac:(lia))).
    destruct (j - n) as [|m] eqn:e; [lia|]. now replace (j - S n) with m by lia.
Qed.

Lemma mapi_rec_some cv vals x n k :
  ctor_guard k cv -> n <= k -> k < n + #|vals| -> nth (k - n) vals ∅ ≡ x ->
  some_guard (mapi_rec (fun k y => (ctor_guard k cv, y)) vals n) x.
Proof.
  induction vals as [|y vals IH] in n |- *; cbn; intros hk h1 h2 hx; [lia|].
  destruct (Nat.eq_dec k n) as [->|hne].
  - left. split; [exact hk|]. now rw Nat.sub_diag in hx.
  - right. apply IH; [exact hk|lia|lia|].
    destruct (k - n) as [|m] eqn:e; [lia|]. now replace (k - S n) with m by lia.
Qed.

Lemma case_sel_ctor k e vals :
  k < #|vals| -> case_sel ⟨ tag k ; e ⟩ vals ≡ nth k vals ∅.
Proof.
  intros hk. unfold case_sel, mapi. apply choose_eq.
  - apply (mapi_rec_guards (fun j => j ≡ k)).
    + intros j hj. exact (ctor_guard_pair _ _ _ hj).
    + intros j hj _ _. rw Nat.sub_0_r. destruct hj. reflexivity.
  - apply (mapi_rec_some _ _ _ 0 k); [|lia|lia|now rw Nat.sub_0_r].
    left. exists e. reflexivity.
Qed.

Lemma case_sel_empty x vals : case_sel ∅ (x :: vals) ≡ x.
Proof.
  unfold case_sel, mapi. apply choose_eq.
  - apply (mapi_rec_guards (fun j => j ≡ 0)).
    + intros j hj. exact (ctor_guard_empty _ hj).
    + intros j hj _ _.
      refine (transpS (fun j => nth (j - 0) (x :: vals) ∅ ≡ x) (sym hj) _). reflexivity.
  - apply (mapi_rec_some _ _ _ 0 0); [|lia|cbn; lia|reflexivity].
    right. reflexivity.
Qed.

(** ** Quotients

    The quotient of [A] by a relation [R], given as a function from [A] to
    functions from [A] to propositions, so that [a] is related to [b] when
    [∅ ∈ app (app R a) b].  Two elements are equivalent when no saturated
    subset of [A] separates them, which makes the equivalence the least one
    containing the relation, without choice.  The quotient is the set of
    the classes. *)

Definition qrel (R a b : ZFSet) : SProp := ∅ ∈ app (app R a) b.

Definition qsat (A R S : ZFSet) : SProp :=
  forall x y, x ∈ A -> y ∈ A -> qrel R x y -> (x ∈ S ↔ y ∈ S).

Definition qeqv (A R a b : ZFSet) : SProp :=
  forall S, S ∈ 𝒫 A -> qsat A R S -> (a ∈ S ↔ b ∈ S).

Definition qcls (A R a : ZFSet) : ZFSet := { b ϵ A ∣ qeqv A R a b }.

Definition quotSet (A R : ZFSet) : ZFSet := repl A (qcls A R).

Lemma qeqv_refl A R a : qeqv A R a a.
Proof. intros S _ _. split; exact (fun h => h). Qed.

Lemma qeqv_sym A R a b : qeqv A R a b -> qeqv A R b a.
Proof. intros h S hS hs. destruct (h S hS hs) as [h1 h2]. split; [exact h2|exact h1]. Qed.

Lemma qeqv_trans A R a b c : qeqv A R a b -> qeqv A R b c -> qeqv A R a c.
Proof. intros h1 h2 S hS hs. exact (bi_trans (h1 S hS hs) (h2 S hS hs)). Qed.

Lemma qeqv_rel A R a b : a ∈ A -> b ∈ A -> qrel R a b -> qeqv A R a b.
Proof. intros ha hb h S _ hs. exact (hs a b ha hb h). Qed.

Lemma qcls_self A R a : a ∈ A -> a ∈ qcls A R a.
Proof. intros ha. apply ZFincomp. split; [exact ha|exact (qeqv_refl A R a)]. Qed.

Lemma qcls_sub A R a : qcls A R a ⊂ A.
Proof. intros b hb. apply ZFincomp in hb. exact (fstS hb). Qed.

Lemma qcls_eq A R a b : qeqv A R a b -> qcls A R a ≡ qcls A R b.
Proof.
  intros h. apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; split; try exact (fstS hx).
  - exact (qeqv_trans _ _ _ _ _ (qeqv_sym _ _ _ _ h) (sndS hx)).
  - exact (qeqv_trans _ _ _ _ _ h (sndS hx)).
Qed.

(** Two classes that share an element are equivalent. *)
Lemma qcls_inv A R a b : b ∈ qcls A R a -> b ∈ A ∧ qeqv A R a b.
Proof. intros h. apply ZFincomp in h. exact h. Qed.

Lemma qcls_in A R a : a ∈ A -> qcls A R a ∈ quotSet A R.
Proof. intros ha. exact (repl_in _ _ _ ha). Qed.

Lemma quotSet_inv A R q : q ∈ quotSet A R -> ∃ a ∈ A, q ≡ qcls A R a.
Proof. intros h. apply in_repl in h. exact h. Qed.

Lemma quotSet_in_univ n A R : A ∈ 𝕍 n -> quotSet A R ∈ 𝕍 n.
Proof.
  intros hA. apply repl_in_univ; [exact hA|]. intros a _.
  refine (ZFuniv_trans _ _ _ _ (ZFuniv_power _ _ hA)).
  apply ZFinpower. exact (qcls_sub A R a).
Qed.

(** A function respecting the relation is constant on classes. *)
Lemma qcls_const A R (F : ZFSet -> ZFSet) a b :
  (∀ x ∈ A, (∀ y ∈ A, qrel R x y -> F x ≡ F y)) -> a ∈ A -> qeqv A R a b -> F b ≡ F a.
Proof.
  intros hF ha h.
  set (S := { x ϵ A ∣ F x ≡ F a }).
  assert (hS : S ∈ 𝒫 A) by (apply ZFinpower; intros x hx; apply ZFincomp in hx; exact (fstS hx)).
  assert (hs : qsat A R S).
  { intros x y hx hy hxy. have e := hF x hx y hy hxy.
    split; intros h'; apply ZFincomp in h'; apply ZFincomp.
    - split; [exact hy|exact (trans (sym e) (sndS h'))].
    - split; [exact hx|exact (trans e (sndS h'))]. }
  have hb := fstS (h S hS hs) (ltac:(apply ZFincomp; split; [exact ha|reflexivity])).
  apply ZFincomp in hb. exact (sndS hb).
Qed.

(** The union of the image of a class under a function constant on it is
    the value at any element. *)
Lemma qlift_cls A R (F : ZFSet -> ZFSet) a :
  (∀ x ∈ A, (∀ y ∈ A, qrel R x y -> F x ≡ F y)) -> a ∈ A -> ⋃ (repl (qcls A R a) F) ≡ F a.
Proof.
  intros hF ha. refine (trans (fequal ⋃ (_ : _ ≡ setSingl (F a))) (union_singl _)).
  apply ZFext; intros y hy.
  - apply in_repl in hy. destruct hy as [b [hb e]]. apply inSetSingl.
    exact (trans e (qcls_const A R F a b hF ha (sndS (qcls_inv _ _ _ _ hb)))).
  - apply inSetSingl in hy. apply in_repl. exists a. split; [exact (qcls_self _ _ _ ha)|exact hy].
Qed.

(** An application with an element has a pair at its argument. *)
Lemma app_elem F a z : z ∈ app F a -> exS ZFSet (fun p => p ∈ F).
Proof.
  intros hz. apply ZFinunion in hz. destruct hz as [b [hb _]].
  apply ZFincomp in hb. exact (exS_intro _ _ _ (sndS hb)).
Qed.

(** An abstraction applied with an element is applied in its domain. *)
Lemma app_lam_dom A f a z : z ∈ app (lam A f) a -> a ∈ A.
Proof.
  intros hz. apply ZFinunion in hz. destruct hz as [b [hb _]].
  apply ZFincomp in hb. have hp := fstS (in_lam _ _ _) (sndS hb). destruct hp as [x [hx e]].
  destruct (pair_inj _ _ _ _ e) as [e1 _]. exact (transpS (fun y => y ∈ A) (sym e1) hx).
Qed.

(** The value of [Quot.mk], an abstraction over [α], [r] and [a] around
    the class of [a]: applied in the domains of its first two
    abstractions, it gives the class; applied with an element, it is. *)
Definition quot_mk_lam D1 (D2 : ZFSet -> ZFSet) : ZFSet :=
  lam D1 (fun α => lam (D2 α) (fun r => lam α (fun a => qcls α r a))).

Lemma quot_mk_app3 D1 D2 α r a : α ∈ D1 -> r ∈ D2 α -> a ∈ α ->
  app (app (app (quot_mk_lam D1 D2) α) r) a ≡ qcls α r a.
Proof.
  intros hα hr ha. unfold quot_mk_lam.
  refine (trans (fequal (fun X => app (app X r) a) (app_lam _ _ _ hα)) _).
  refine (trans (fequal (fun X => app X a) (app_lam _ _ _ hr)) _).
  exact (app_lam _ _ _ ha).
Qed.

Lemma quot_mk_doms D1 D2 α r a z : z ∈ app (app (app (quot_mk_lam D1 D2) α) r) a -> α ∈ D1 ∧ r ∈ D2 α.
Proof.
  intros hz. destruct (app_elem _ _ _ hz) as [p1 hp1]. destruct (app_elem _ _ _ hp1) as [p2 hp2].
  unfold quot_mk_lam in hp2, hp1. have hα := app_lam_dom _ _ _ _ hp2.
  have e1 := app_lam _ (fun α => lam (D2 α) (fun r => lam α (fun a => qcls α r a))) _ hα.
  exact (mkAndS hα (app_lam_dom _ _ _ _ (transpS (fun X => p1 ∈ app X r) e1 hp1))).
Qed.

(** [Quot.sound]: [Quot.mk] gives related elements the same value. *)
Lemma quot_mk_eq D1 D2 α r a b : a ∈ α -> b ∈ α -> qrel r a b ->
  app (app (app (quot_mk_lam D1 D2) α) r) a ≡ app (app (app (quot_mk_lam D1 D2) α) r) b.
Proof.
  intros ha hb hab. have ec := qcls_eq α r a b (qeqv_rel _ _ _ _ ha hb hab).
  apply ZFext; intros z hz; destruct (quot_mk_doms _ _ _ _ _ _ hz) as [hα hr].
  all: have ea := quot_mk_app3 _ _ _ _ _ hα hr ha; have eb := quot_mk_app3 _ _ _ _ _ hα hr hb.
  - exact (transpS (fun X => z ∈ X) (trans ea (trans ec (sym eb))) hz).
  - exact (transpS (fun X => z ∈ X) (trans eb (trans (sym ec) (sym ea))) hz).
Qed.

End ModelSets.
