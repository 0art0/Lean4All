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

Lemma mu_ext n Φ Φ' : (forall X, AC.TSp n X -> forall i, Φ X i ≡ Φ' X i) ->
  forall j, AC.mu n Φ j ≡ AC.mu n Φ' j.
Proof.
  intros e.
  assert (hlp : forall Φ1 Φ2, (forall X, AC.TSp n X -> forall i, Φ1 X i ≡ Φ2 X i) ->
                 forall j x, AC.Lp n Φ1 j x -> AC.Lp n Φ2 j x).
  { intros Φ1 Φ2 e12 j x hx P hP. apply hx. intros X hX hz j' y hy.
    apply (hP X hX hz j' y). exact (transpS (fun Z => y ∈ Z) (e12 X hX j') hy). }
  intros j. apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; split; try exact (fstS hx).
  - exact (hlp Φ Φ' e j x (sndS hx)).
  - exact (hlp Φ' Φ (fun X hX i => sym (e X hX i)) j x (sndS hx)).
Qed.

(** ** The container invariant of a block whose first parameter is the
    nested one (run 248, generalising run 247)

    The level [nw w] and the joint operator [Θ w] may read the valuation
    (universe-polymorphic containers); they are invariant under [vagree]
    and under the abstract instance [wa].  The codes of the joint operator
    are [AC.fcode j idx] for the body [j] and the arguments [idx] after the
    first parameter (the other parameters, then the indices): any number of
    parameters, bodies and indices.  The block's operator agrees with [Θ]
    at every code ([hag_in], [hag_out]), its recursive occurrences being
    read at [wa w] with the same first parameter. *)
Section ContInv.
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV gb kn mdecl R) w (gV gb kn mdecl R') w (ptel mdecl))
  (hmono : ctor_mono gb kn mdecl)
  (hΨ : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
          vfam_le (blockΨ gb kn mdecl R) (blockΨ gb kn mdecl S)).
Context (nw : valuation -> nat) (Θ : valuation -> (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : ZFSet) (hAX : forall w, AX ∈ 𝕍 (nw w)) (hAY : forall w, AY ∈ 𝕍 (nw w))
  (BX BY : valuation -> ZFSet -> ZFSet -> ZFSet) (gX gY : valuation -> ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hmaps : forall w, AC.JMaps (nw w) (Θ w))
  (hacc : forall w, AC.JAcc (nw w) (Θ w) AX AY (BX w) (BY w) (gX w) (gY w)).
Let wa (w : valuation) : valuation := subst_instance_valuation (abstract_ind_instance mdecl) w.
Context (hinv_n : forall w w', vagree w w' -> nw w = nw w')
  (hinv_Θ : forall w w', vagree w w' -> forall X Y c, AC.TSp (nw w) X -> AC.TSp (nw w) Y ->
     Θ w X Y c ≡ Θ w' X Y c)
  (hwa_n : forall w, nw (wa w) = nw w)
  (hwa_Θ : forall w X Y c, AC.TSp (nw w) X -> AC.TSp (nw w) Y -> Θ (wa w) X Y c ≡ Θ w X Y c)
  (hbnd : forall w j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> 𝕍 (nw w) ⊂ bbnd mdecl w j)
  (hshape : forall R w j args x, blockΨ gb kn mdecl R w j args x ->
     match args with P :: _ => P ∈ 𝕍 (nw w) | [] => FalseS end)
  (hag_in : forall R w j P idx x Y, P ∈ 𝕍 (nw w) -> AC.TSp (nw w) Y ->
     (forall j' idx', Y (AC.fcode j' idx') ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx')) ->
     x ∈ Θ w (fun _ => P) Y (AC.fcode j idx) -> blockΨ gb kn mdecl R w j (P :: idx) x)
  (hag_out : forall R w j P idx x Y, P ∈ 𝕍 (nw w) -> AC.TSp (nw w) Y ->
     (forall j' idx', fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx') ⊂ Y (AC.fcode j' idx')) ->
     blockΨ gb kn mdecl R w j (P :: idx) x -> x ∈ Θ w (fun _ => P) Y (AC.fcode j idx)).

Definition Nw (w : valuation) (P : ZFSet) : ZFSet -> ZFSet := AC.Nest (nw w) (Θ w) (fun _ => P).

Definition NF : vfam := fun w j args x =>
  match args with P :: idx => P ∈ 𝕍 (nw w) ∧ x ∈ Nw w P (AC.fcode j idx) | [] => FalseS end.

Lemma Nw_small w P : P ∈ 𝕍 (nw w) -> AC.TSp (nw w) (Nw w P).
Proof. intros hP. exact (AC.Nest_maps _ _ _ _ (hAY w) _ _ _ _ (hmaps w) (hacc w) (fun _ => P) (fun _ => hP)). Qed.

Lemma Nw_closed w P : P ∈ 𝕍 (nw w) -> AC.tle (Θ w (fun _ => P) (Nw w P)) (Nw w P).
Proof.
  intros hP. exact (AC.mu_closed _ _ (AC.inner_maps _ _ (hmaps w) _ (fun _ => hP)) (Nw_small w P hP)).
Qed.

Lemma Nw_vagree w w' P c : vagree w w' -> P ∈ 𝕍 (nw w) -> Nw w P c ≡ Nw w' P c.
Proof.
  intros h hP. unfold Nw, AC.Nest. rw -(hinv_n w w' h). apply mu_ext.
  intros Y hY i. exact (hinv_Θ w w' h _ Y i (fun _ => hP) hY).
Qed.

Lemma Nw_wa w P c : P ∈ 𝕍 (nw w) -> Nw (wa w) P c ≡ Nw w P c.
Proof.
  intros hP. unfold Nw, AC.Nest. rw (hwa_n w). apply mu_ext.
  intros Y hY i. exact (hwa_Θ w _ Y i (fun _ => hP) hY).
Qed.

Lemma NF_inv : vfam_inv NF.
Proof.
  intros w w' h j [|P idx] x hx; [destruct hx|]. destruct hx as [hP hx].
  split; [rw -(hinv_n w w' h); exact hP|].
  exact (transpS (fun s => x ∈ s) (Nw_vagree w w' P _ h hP) hx).
Qed.

Lemma NF_closed : vfam_le (blockΨ gb kn mdecl NF) NF.
Proof.
  intros w j args x h. have hs := hshape _ _ _ _ _ h.
  destruct args as [|P idx]; [destruct hs|].
  split; [exact hs|]. apply (Nw_closed w P hs).
  apply (hag_out NF w j P idx x (Nw w P) hs (Nw_small w P hs)); [|exact h].
  intros j' idx' z hz. apply ZFincomp in hz.
  exact (transpS (fun s => z ∈ s) (Nw_wa w P _ hs) (sndS (sndS hz))).
Qed.

Lemma lfp_sub_NF : vfam_le (block_lfp gb kn mdecl) NF.
Proof. exact (block_lfp_least_mono gb kn mdecl hmono hΨ NF NF_inv NF_closed). Qed.

Lemma Nest_sub_lfp w P : P ∈ 𝕍 (nw w) -> forall j idx,
  Nw w P (AC.fcode j idx) ⊂ fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (P :: idx).
Proof.
  intros hP j idx x hx. have hm := AC.inner_maps _ _ (hmaps w) _ (fun _ => hP).
  apply (fstS (AC.in_mu _ _ _ _ hm)) in hx.
  refine (AC.Lp_ind _ _ (fun i z => forall j idx, i ≡ AC.fcode j idx -> forall w', nw w' = nw w ->
              (forall X Y c, AC.TSp (nw w) X -> AC.TSp (nw w) Y -> Θ w' X Y c ≡ Θ w X Y c) ->
              z ∈ fib (bbnd mdecl w') (block_lfp gb kn mdecl w') j (P :: idx)) _
            _ x hx j idx (eqS_refl _) w eq_refl (fun _ _ _ _ _ => eqS_refl _)).
  clear j idx x hx. intros Y hY hIH c y hy j idx e w' hn hΘ.
  have hy0 : y ∈ Θ w (fun _ => P) Y (AC.fcode j idx) := transpS (fun c => y ∈ Θ w (fun _ => P) Y c) e hy.
  have hyw : y ∈ 𝕍 (nw w) := ZFuniv_trans _ _ _ hy0 (hmaps w _ _ (fun _ => hP) hY _).
  assert (hP' : P ∈ 𝕍 (nw w')) by (rw hn; exact hP).
  assert (hY' : AC.TSp (nw w') Y).
  { intros i. rw hn. exact (hY i). }
  assert (hsub : forall j' idx', Y (AC.fcode j' idx') ⊂
             fib (bbnd mdecl (wa w')) (block_lfp gb kn mdecl (wa w')) j' (P :: idx')).
  { intros j' idx' z hz. refine (sndS (hIH _ z hz) j' idx' (eqS_refl _) (wa w') _ _).
    - rw (hwa_n w'). exact hn.
    - intros X Y' c' hX hY''. refine (trans (hwa_Θ w' X Y' c' _ _) (hΘ X Y' c' hX hY'')).
      + intros i. rw hn. exact (hX i).
      + intros i. rw hn. exact (hY'' i). }
  have hb := hag_in (block_lfp gb kn mdecl) w' j P idx y Y hP' hY' hsub
               (transpS (fun s => y ∈ s) (sym (hΘ _ Y _ (fun _ => hP) hY)) hy0).
  apply ZFincomp. split.
  - have hb' := hb. unfold blockΨ in hb'. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj;
      [|destruct hb'].
    apply (hbnd w' j idecl hj). rw hn. exact hyw.
  - exact (block_lfp_closed gb kn mdecl hnpars hpar hmono w' j (P :: idx) y hb).
Qed.

(** The fibre of the block's fixed point is the least tuple of [Θ]. *)
Theorem fib_lfp_Nest w P j idx : P ∈ 𝕍 (nw w) ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (P :: idx) ≡ Nw w P (AC.fcode j idx).
Proof.
  intros hP. apply ZFext.
  - intros x hx. apply ZFincomp in hx. exact (sndS (lfp_sub_NF w j (P :: idx) x (sndS hx))).
  - exact (Nest_sub_lfp w P hP j idx).
Qed.

(** [container_inv] for a genv interpreting [ind] as the block's body
    [j0]. *)
Theorem container_inv_of_block (g : genv) ind j0 u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  container_inv (nw (subst_instance_valuation u v)) g ind u v.
Proof.
  set (w := subst_instance_valuation u v).
  refine (mk_container_inv (nw w) g ind u v (Θ w) AX AY (hAX w) (hAY w) (BX w) (BY w) (gX w) (gY w)
            (hmaps w) (hacc w) (fun idx => AC.fcode j0 idx) _).
  intros P idx hP. exact (trans (heq (P :: idx)) (fib_lfp_Nest w P j0 idx hP)).
Qed.
End ContInv.

End ModelContainerInv.
