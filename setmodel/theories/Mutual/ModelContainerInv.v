(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelBlockLfp.

(** * The container invariant of an already-modelled block (run 247, T1)

    A block nested inside another one through a container [ind] (e.g. a
    rose tree through [list]) needs the container's interpretation, on
    small parameters, to be the least tuple of an accessible joint
    operator ([container_inv], [ModelAccPos]).  For a container that is
    itself a modelled single-body block with one parameter and no indices,
    [container_inv_of_block] gives it from an operator [Θ] that agrees with
    the block's own operator [blockΨ] at the code [c0] ([hag_in],
    [hag_out]) and is empty at a second code [c1].

    The joint operator is obtained from a one-variable accessible operator
    on the joined tuple [jn X Y] ([jΘ_maps], [jΘ_acc]), so it can be built
    with the closure lemmas of [ModelAccess] ([acc_tagsum], [acc_sigma],
    [acc_hole], [acc_const]), see [tests/Mutual/ModelBlockNTests.v] for
    [list]. *)
Module ModelContainerInv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlockLfp.ModelBlockLfp Z C.
Import L.
Set Default Goal Selector "!".

(** ** Joined tuples: a pair of tuples as one tuple *)
Section Join.
Context (n : nat).

Definition jn (X Y : ZFSet -> ZFSet) (i : ZFSet) : ZFSet := AC.pick (pfst i) (X (psnd i)) (Y (psnd i)).
Definition cX (c : ZFSet) : ZFSet := ⟨ ∅ ; c ⟩.
Definition cY (c : ZFSet) : ZFSet := ⟨ oneS ; c ⟩.

Lemma jn_X X Y c : jn X Y (cX c) ≡ X c.
Proof.
  unfold jn, cX. refine (trans (AC.pick_l _ _ _ (pfst_pair _ _)) _). exact (fequal X (psnd_pair _ _)).
Qed.

Lemma jn_Y X Y c : jn X Y (cY c) ≡ Y c.
Proof.
  unfold jn, cY. refine (trans (AC.pick_r _ _ _ (pfst_pair _ _)) _). exact (fequal Y (psnd_pair _ _)).
Qed.

Lemma in_pick c t e y : y ∈ AC.pick c t e -> (c ≡ ∅ ∧ y ∈ t) ∨ (c ≡ oneS ∧ y ∈ e).
Proof.
  unfold AC.pick. intros h. apply ZFinunion in h. destruct h as [z [hz hy]].
  apply inSetUnion in hz. destruct hz as [hz|hz]; apply ZFincomp in hz; destruct hz as [hz hc];
    apply inSetSingl in hz.
  - left. split; [exact hc|exact (transpS (fun s => y ∈ s) hz hy)].
  - right. split; [exact hc|exact (transpS (fun s => y ∈ s) hz hy)].
Qed.

Lemma jn_small X Y : AC.TSp n X -> AC.TSp n Y -> AC.TSp n (jn X Y).
Proof.
  intros hX hY i. refine (sub_in_univ n _ (X (psnd i) ∪ Y (psnd i)) _ (setUnion_typing n (hX _) (hY _))).
  intros y hy. apply inSetUnion. destruct (in_pick _ _ _ _ hy) as [[_ h]|[_ h]]; [left|right]; exact h.
Qed.

Lemma InT_jn X Y o : AC.InT (jn X Y) o ->
  (pfst (pfst o) ≡ ∅ ∧ psnd o ∈ X (psnd (pfst o))) ∨ (pfst (pfst o) ≡ oneS ∧ psnd o ∈ Y (psnd (pfst o))).
Proof.
  intros [i [y [e h]]].
  have e1 : pfst o ≡ i := AC.pfst_eq _ _ _ e.
  have e2 : psnd o ≡ y := AC.psnd_eq _ _ _ e.
  refine (transpS (fun i => (pfst i ≡ ∅ ∧ psnd o ∈ X (psnd i)) ∨ (pfst i ≡ oneS ∧ psnd o ∈ Y (psnd i))) (sym e1) _).
  refine (transpS (fun y => (pfst i ≡ ∅ ∧ y ∈ X (psnd i)) ∨ (pfst i ≡ oneS ∧ y ∈ Y (psnd i))) (sym e2) _).
  exact (in_pick _ _ _ _ h).
Qed.

Lemma InT_jn_back X Y X' Y' o : AC.InT (jn X Y) o ->
  (pfst (pfst o) ≡ ∅ -> psnd o ∈ X' (psnd (pfst o))) ->
  (pfst (pfst o) ≡ oneS -> psnd o ∈ Y' (psnd (pfst o))) -> AC.InT (jn X' Y') o.
Proof.
  intros h hx hy. refine (AC.InT_of _ _ _ h _). unfold jn.
  destruct (InT_jn X Y o h) as [[hc _]|[hc _]].
  - exact (transpS (fun s => psnd o ∈ s) (sym (AC.pick_l _ _ _ hc)) (hx hc)).
  - exact (transpS (fun s => psnd o ∈ s) (sym (AC.pick_r _ _ _ hc)) (hy hc)).
Qed.

Lemma InT_pair_inv X p q : AC.InT X ⟨ p ; q ⟩ -> q ∈ X p.
Proof. intros h. exact (fstS (AC.InT_pair X p q) h). Qed.

(** A one-variable accessible operator read on the joined tuple is jointly
    accessible. *)
Section JAcc.
Context (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (A : ZFSet) (B : ZFSet -> ZFSet -> ZFSet)
  (g : ZFSet -> ZFSet -> ZFSet -> ZFSet) (hmaps : AC.Maps n Φ) (hacc : AC.AccC n Φ A B g).

Definition jΘ (X Y : ZFSet -> ZFSet) : ZFSet -> ZFSet := Φ (jn X Y).
Definition jB (side j x : ZFSet) : ZFSet := { b ϵ B j x ∣ pfst (pfst (g j x b)) ≡ side }.
Definition jg (j x b : ZFSet) : ZFSet := ⟨ psnd (pfst (g j x b)) ; psnd (g j x b) ⟩.

Lemma jΘ_maps : AC.JMaps n jΘ.
Proof. intros X Y hX hY. exact (hmaps _ (jn_small X Y hX hY)). Qed.

Lemma jΘ_acc : AC.JAcc n jΘ A A (jB ∅) (jB oneS) jg jg.
Proof.
  intros X Y hX hY j x hx. destruct (hacc j (jn X Y) (jn_small X Y hX hY) x hx) as [hB [hg hc]].
  assert (hsub : forall s, jB s j x ⊂ B j x).
  { intros s b hb. apply ZFincomp in hb. exact (fstS hb). }
  split; [exact (fun b hb => hB b (hsub _ b hb))|].
  split; [exact (fun b hb => hB b (hsub _ b hb))|].
  split; [|split].
  - intros a ha. apply ZFincomp in ha. destruct ha as [ha hs]. apply AC.InT_pair.
    destruct (InT_jn X Y _ (hg a ha)) as [[_ h]|[hs' _]]; [exact h|].
    destruct (AC.empty_not_one (trans (sym hs) hs')).
  - intros a ha. apply ZFincomp in ha. destruct ha as [ha hs]. apply AC.InT_pair.
    destruct (InT_jn X Y _ (hg a ha)) as [[hs' _]|[_ h]]; [|exact h].
    destruct (AC.empty_not_one (trans (sym hs') hs)).
  - intros X' Y' hX' hY' hiX hiY. apply (hc (jn X' Y') (jn_small _ _ hX' hY')).
    intros b hb. apply (InT_jn_back X Y X' Y' _ (hg b hb)).
    + intros hs. apply InT_pair_inv. apply hiX. apply ZFincomp. split; [exact hb|exact hs].
    + intros hs. apply InT_pair_inv. apply hiY. apply ZFincomp. split; [exact hb|exact hs].
Qed.
End JAcc.

(** A guard that does not read the tuple keeps accessibility. *)
Lemma acc_guard (F : (ZFSet -> ZFSet) -> ZFSet) (Q : SProp) A B g :
  AC.AccR n F A B g -> AC.AccR n (fun X => { x ϵ F X ∣ Q }) A B g.
Proof.
  intros h X hX x hx. apply ZFincomp in hx. destruct hx as [hx hq].
  destruct (h X hX x hx) as [hB [hg hc]]. split; [exact hB|split; [exact hg|]].
  intros X' hX' hit. apply ZFincomp. split; [exact (hc X' hX' hit)|exact hq].
Qed.

Lemma acc_widen F A A' B g : A ⊂ A' -> AC.AccR n F A B g -> AC.AccR n F A' B g.
Proof.
  intros hA h X hX x hx. destruct (h X hX x hx) as [hB hr].
  split; [exact (fun b hb => hA b (hB b hb))|exact hr].
Qed.
End Join.

Lemma mu_ext n Φ Φ' : (forall X i, Φ X i ≡ Φ' X i) -> forall j, AC.mu n Φ j ≡ AC.mu n Φ' j.
Proof.
  intros e.
  assert (hlp : forall Φ1 Φ2, (forall X i, Φ1 X i ≡ Φ2 X i) -> forall j x, AC.Lp n Φ1 j x -> AC.Lp n Φ2 j x).
  { intros Φ1 Φ2 e12 j x hx P hP. apply hx. intros X hX hz j' y hy.
    apply (hP X hX hz j' y). exact (transpS (fun Z => y ∈ Z) (e12 X j') hy). }
  intros j. apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; split; try exact (fstS hx).
  - exact (hlp Φ Φ' e j x (sndS hx)).
  - exact (hlp Φ' Φ (fun X i => sym (e X i)) j x (sndS hx)).
Qed.

(** ** The container invariant of a single-body, one-parameter block

    The level [nw] and the operator [Θ] are fixed (they do not read the
    valuation): this covers universe-monomorphic containers such as the real
    [list].  The block reads its own recursive occurrences at the abstract
    instance [wa w]. *)
Section ContInv.
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV gb kn mdecl R) w (gV gb kn mdecl R') w (ptel mdecl))
  (hmono : ctor_mono gb kn mdecl)
  (hΨ : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
          vfam_le (blockΨ gb kn mdecl R) (blockΨ gb kn mdecl S)).
Context (nw : nat) (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : ZFSet) (hAX : AX ∈ 𝕍 nw) (hAY : AY ∈ 𝕍 nw)
  (BX BY : ZFSet -> ZFSet -> ZFSet) (gX gY : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hmaps : AC.JMaps nw Θ) (hacc : AC.JAcc nw Θ AX AY BX BY gX gY) (c0 c1 : ZFSet).
Let wa (w : valuation) : valuation := subst_instance_valuation (abstract_ind_instance mdecl) w.
(** The level is within the block's bound; the block's operator is
    non-empty only at the first body and at one small parameter; it agrees
    with [Θ] at [c0], the recursive occurrences being read at [wa w];
    [Θ] is empty at [c1]. *)
Context (hbnd : forall w, 𝕍 nw ⊂ bbnd mdecl w 0)
  (hshape : forall R w j args x, blockΨ gb kn mdecl R w j args x ->
     match j, args with 0, [P] => P ∈ 𝕍 nw | _, _ => FalseS end)
  (hag_in : forall R w P x Y, P ∈ 𝕍 nw -> AC.TSp nw Y ->
     Y c0 ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) 0 [P] -> x ∈ Θ (fun _ => P) Y c0 ->
     blockΨ gb kn mdecl R w 0 [P] x)
  (hag_out : forall R w P x, fib (bbnd mdecl (wa w)) (R (wa w)) 0 [P] ∈ 𝕍 nw ->
     blockΨ gb kn mdecl R w 0 [P] x ->
     x ∈ Θ (fun _ => P) (fun i => { z ϵ fib (bbnd mdecl (wa w)) (R (wa w)) 0 [P] ∣ i ≡ c0 }) c0)
  (hoff : forall X Y x, x ∈ Θ X Y c1 -> FalseS).

Definition Nw (P : ZFSet) : ZFSet -> ZFSet := AC.Nest nw Θ (fun _ => P).

Definition NF : vfam := fun w j args x =>
  match j, args with 0, [P] => P ∈ 𝕍 nw ∧ x ∈ Nw P c0 | _, _ => FalseS end.

Lemma Nw_small P : P ∈ 𝕍 nw -> AC.TSp nw (Nw P).
Proof. intros hP. exact (AC.Nest_maps _ _ _ _ hAY _ _ _ _ hmaps hacc (fun _ => P) (fun _ => hP)). Qed.

Lemma Nw_closed P : P ∈ 𝕍 nw -> AC.tle (Θ (fun _ => P) (Nw P)) (Nw P).
Proof. intros hP. exact (AC.mu_closed _ _ (AC.inner_maps _ _ hmaps _ (fun _ => hP)) (Nw_small P hP)). Qed.

Lemma NF_inv : vfam_inv NF.
Proof. intros w w' h j args x hx. exact hx. Qed.

Lemma NF_closed : vfam_le (blockΨ gb kn mdecl NF) NF.
Proof.
  intros w j args x h. have hs := hshape _ _ _ _ _ h.
  destruct j as [|j]; [|destruct hs].
  destruct args as [|P [|Q args]]; try destruct hs.
  cbn. split; [exact hs|].
  set (F := fib (bbnd mdecl (wa w)) (NF (wa w)) 0 [P]).
  assert (hF : F ⊂ Nw P c0).
  { intros z hz. apply ZFincomp in hz. exact (sndS (sndS hz)). }
  have hFs : F ∈ 𝕍 nw := sub_in_univ _ _ _ hF (Nw_small P hs c0).
  have hx := hag_out NF w P x hFs h.
  apply (Nw_closed P hs).
  set (Yf := fun i => { z ϵ F ∣ i ≡ c0 }).
  have hYs : AC.TSp nw Yf := fun i => sub_in_univ _ _ _ (fun z hz => fstS (fstS (ZFincomp _ _ _) hz)) hFs.
  assert (hYN : AC.tle Yf (Nw P)).
  { intros i z hz. apply ZFincomp in hz. destruct hz as [hz e].
    exact (transpS (fun i => z ∈ Nw P i) (sym e) (hF z hz)). }
  destruct (hacc (fun _ => P) Yf (fun _ => hs) hYs c0 x hx) as [_ [_ [hgx [hgy hc]]]].
  exact (hc _ _ (fun _ => hs) (Nw_small P hs) hgx
           (fun b hb => AC.InT_mono _ _ _ hYN (hgy b hb))).
Qed.

Lemma lfp_sub_NF : vfam_le (block_lfp gb kn mdecl) NF.
Proof. exact (block_lfp_least_mono gb kn mdecl hmono hΨ NF NF_inv NF_closed). Qed.

Lemma Nest_sub_lfp P : P ∈ 𝕍 nw -> forall w, Nw P c0 ⊂ fib (bbnd mdecl w) (block_lfp gb kn mdecl w) 0 [P].
Proof.
  intros hP w x hx. have hm := AC.inner_maps _ _ hmaps _ (fun _ => hP).
  apply (fstS (AC.in_mu _ _ _ _ hm)) in hx.
  refine (AC.Lp_ind _ _ (fun i z => i ≡ c0 -> forall w, z ∈ fib (bbnd mdecl w) (block_lfp gb kn mdecl w) 0 [P]) _
            c0 x hx (eqS_refl _) w).
  clear w x hx. intros Y hY hIH j y hy e w.
  have hy0 : y ∈ Θ (fun _ => P) Y c0 := transpS (fun j => y ∈ Θ (fun _ => P) Y j) e hy.
  have hsub : Y c0 ⊂ fib (bbnd mdecl (wa w)) (block_lfp gb kn mdecl (wa w)) 0 [P] :=
    fun z hz => sndS (hIH c0 z hz) (eqS_refl _) (wa w).
  have hb := hag_in (block_lfp gb kn mdecl) w P y Y hP hY hsub hy0.
  apply ZFincomp. split.
  - apply hbnd. exact (ZFuniv_trans _ _ _ hy0 (hmaps _ _ (fun _ => hP) hY c0)).
  - exact (block_lfp_closed gb kn mdecl hnpars hpar hmono w 0 [P] y hb).
Qed.

Lemma Nest_off P x : P ∈ 𝕍 nw -> x ∈ Nw P c1 -> FalseS.
Proof.
  intros hP hx. have hm := AC.inner_maps _ _ hmaps _ (fun _ => hP).
  apply (fstS (AC.in_mu _ _ _ _ hm)) in hx.
  refine (AC.Lp_ind _ _ (fun i z => i ≡ c1 -> FalseS) _ c1 x hx (eqS_refl _)).
  intros Y hY _ j y hy e. exact (hoff _ Y y (transpS (fun j => y ∈ Θ (fun _ => P) Y j) e hy)).
Qed.

Definition ccode (idx : list ZFSet) : ZFSet := match idx with [] => c0 | _ => c1 end.

(** The fibre of the block's fixed point is the least tuple of [Θ]. *)
Theorem fib_lfp_Nest w P idx : P ∈ 𝕍 nw ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) 0 (P :: idx) ≡ Nw P (ccode idx).
Proof.
  intros hP. apply ZFext.
  - intros x hx. apply ZFincomp in hx. have h := lfp_sub_NF w 0 (P :: idx) x (sndS hx).
    destruct idx as [|Q idx]; [exact (sndS h)|destruct h].
  - intros x hx. destruct idx as [|Q idx].
    + exact (Nest_sub_lfp P hP w x hx).
    + destruct (Nest_off P x hP hx).
Qed.

(** [container_inv] for a genv interpreting [ind] as the block's first
    body. *)
Theorem container_inv_of_block (g : genv) ind u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) 0 args) :
  container_inv nw g ind u v.
Proof.
  refine (mk_container_inv nw g ind u v Θ AX AY hAX hAY BX BY gX gY hmaps hacc ccode _).
  intros P idx hP. exact (trans (heq (P :: idx)) (fib_lfp_Nest _ P idx hP)).
Qed.
End ContInv.

End ModelContainerInv.
