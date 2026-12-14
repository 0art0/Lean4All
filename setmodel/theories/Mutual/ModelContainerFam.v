(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedGen.

(** * Containers with a family parameter (run 251, T1/T2)

    [ModelContainerGen] reads a container whose nested parameter is a type
    [A] occurring as a field [a : A].  Here the nested parameter is a
    family [P : D1 -> .. -> Dm -> Type] occurring as fields [P t1 .. tm]
    ([All], [All2], [All2i], [All_local_env], [ctx_inst]).  The parameter
    may sit after other parameters [Q1] (on which its domains may depend,
    uniform) and before others [Q2] (free of it, possibly non-uniform).

    - [ContInvF]: the fibre of the block's fixed point at [insF Pv idx] is the
      least tuple of a joint operator [Θ] whose outer variable is
      [Fof Pv : c ↦ Pv applied to the arguments coded by c]
      ([fib_lfp_NestF]); with the family [lamN Ds (F ∘ pk)] at position
      [p1] this gives a [ccomp] for [mkfamN] ([ccomp_famN]).
    - [GenF]: [Θ] built from the constructor telescopes for every block of
      the class [bodyF_ok], with its agreement and accessibility
      ([container_ccomp_gen]). *)
Module ModelContainerFam (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedGen.ModelNestedGen Z C.
Import L.
Set Default Goal Selector "!".

(** ** Families of several arguments *)

Fixpoint lamN (Ds : list ZFSet) (f : list ZFSet -> ZFSet) : ZFSet :=
  match Ds with [] => f [] | D :: Ds => lam D (fun a => lamN Ds (fun l => f (a :: l))) end.

Fixpoint appN (F : ZFSet) (l : list ZFSet) : ZFSet :=
  match l with [] => F | a :: l => appN (app F a) l end.

Fixpoint inDs (Ds l : list ZFSet) : SProp :=
  match Ds, l with
  | [], [] => TrueS
  | D :: Ds, a :: l => a ∈ D ∧ inDs Ds l
  | _, _ => FalseS
  end.

Definition leS (a b : nat) : SProp := if a <=? b then TrueS else FalseS.

Lemma leS_le a b : leS a b -> a <= b.
Proof. unfold leS. destruct (Nat.leb_spec a b) as [h|_]; [intros _; exact h|intros []]. Qed.

Lemma le_leS a b : a <= b -> leS a b.
Proof. unfold leS. intros h. apply Nat.leb_le in h. rewrite h. exact ttS. Qed.

Lemma appN_lamN Ds f l : inDs Ds l -> appN (lamN Ds f) l ≡ f l.
Proof.
  induction Ds as [|D Ds IH] in f, l |- *; destruct l as [|a l]; cbn; intros h; [reflexivity|destruct h|destruct h|].
  destruct h as [ha hl]. refine (trans (fequal (fun F => appN F l) (app_lam D _ a ha)) _).
  exact (IH (fun l => f (a :: l)) l hl).
Qed.

Lemma in_app_inv F a z : z ∈ app F a -> exS ZFSet (fun y => ⟨ a ; y ⟩ ∈ F).
Proof.
  intros h. unfold app in h. apply ZFinunion in h. destruct h as [y [hy _]].
  apply ZFincomp in hy. exists y. exact (sndS hy).
Qed.

Lemma appN_inhab F l z : z ∈ appN F l -> exS ZFSet (fun y => y ∈ F).
Proof.
  induction l as [|a l IH] in F, z |- *; cbn; intros h; [exists z; exact h|].
  destruct (IH _ _ h) as [y hy]. destruct (in_app_inv F a y hy) as [p hp]. exists ⟨ a ; p ⟩. exact hp.
Qed.

Lemma in_appN_lamN Ds f l z : #|l| = #|Ds| -> z ∈ appN (lamN Ds f) l -> inDs Ds l ∧ z ∈ f l.
Proof.
  induction Ds as [|D Ds IH] in f, l, z |- *; destruct l as [|a l]; cbn; intros hl h; try discriminate.
  - split; [exact ttS|exact h].
  - destruct (appN_inhab _ l z h) as [y hy]. have ha := app_lam_dom D _ a y hy.
    apply (transpS (fun F => z ∈ appN F l) (app_lam D _ a ha)) in h.
    injection hl as hl. destruct (IH _ l z hl h) as [h1 h2]. split; [split; [exact ha|exact h1]|exact h2].
Qed.

(** The outer variable of the joint operator: [c] codes the arguments
    [unpk c] of the family. *)
Section Fof.
Context (pk : list ZFSet -> ZFSet) (unpk : ZFSet -> list ZFSet).

Definition Fof (Pv : ZFSet) (c : ZFSet) : ZFSet := appN Pv (unpk c).

Lemma Fof_lamN Ds F c : #|unpk c| = #|Ds| ->
  Fof (lamN Ds (fun l => F (pk l))) c ≡ { z ϵ F (pk (unpk c)) ∣ inDs Ds (unpk c) }.
Proof.
  intros hl. unfold Fof. apply ZFext; intros z hz.
  - destruct (in_appN_lamN Ds _ _ z hl hz) as [h1 h2]. apply ZFincomp. split; [exact h2|exact h1].
  - apply ZFincomp in hz. destruct hz as [h1 h2].
    exact (transpS (fun s => z ∈ s) (sym (appN_lamN Ds (fun l => F (pk l)) _ h2)) h1).
Qed.
End Fof.

(** [mkfamN p Ds pk F idx]: argument [p] is the family [lamN (Ds idx) (F ∘ pk)].
    [mkfam p q] is [mkfamN p (fun idx => [nth q idx ∅]) (hd ∅)]. *)
Definition mkfamN (p : nat) (Ds : list ZFSet -> list ZFSet) (pk : list ZFSet -> ZFSet)
    (F : ZFSet -> ZFSet) (idx : list ZFSet) : list ZFSet :=
  firstn p idx ++ lamN (Ds idx) (fun l => F (pk l)) :: skipn p idx.

Lemma mkfam_N p q F idx : mkfam p q F idx = mkfamN p (fun idx => [nth q idx ∅]) (hd ∅) F idx.
Proof. reflexivity. Qed.

(** ** Inserting the family among the arguments *)
Section Ins.
Context (p1 : nat).

Definition insF (Pv : ZFSet) (idx : list ZFSet) : list ZFSet := firstn p1 idx ++ Pv :: skipn p1 idx.
Definition rmF (args : list ZFSet) : list ZFSet := firstn p1 args ++ skipn (S p1) args.

Lemma skipn_S_middle {A : Type} (L1 L2 : list A) a : skipn (S #|L1|) (L1 ++ a :: L2) = L2.
Proof. induction L1 as [|b L1 IH]; [reflexivity|exact IH]. Qed.

Lemma len_firstn_le (idx : list ZFSet) : p1 <= #|idx| -> #|firstn p1 idx| = p1.
Proof. intros h. rewrite length_firstn. lia. Qed.

Lemma nth_ins Pv idx : p1 <= #|idx| -> nth p1 (insF Pv idx) ∅ = Pv.
Proof. intros h. unfold insF. rewrite <- (len_firstn_le idx h) at 1. apply nth_middle. Qed.

Lemma rm_ins Pv idx : p1 <= #|idx| -> rmF (insF Pv idx) = idx.
Proof.
  intros h. unfold rmF, insF. have hl := len_firstn_le idx h.
  destruct (firstn_skipn_app (firstn p1 idx) (Pv :: skipn p1 idx) p1 (eq_sym hl)) as [e1 _].
  rewrite e1. rewrite <- hl at 2. rewrite skipn_S_middle. apply firstn_skipn.
Qed.

Lemma length_ins Pv idx : #|insF Pv idx| = S #|idx|.
Proof. unfold insF. rewrite length_app /= length_firstn length_skipn. lia. Qed.

Lemma split_nth {A : Type} (n : nat) (args : list A) d : S n <= #|args| ->
  firstn n args ++ nth n args d :: skipn (S n) args = args.
Proof.
  induction n as [|n IH] in args |- *; destruct args as [|a args]; cbn; intros h; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Lemma ins_rm args : S p1 <= #|args| -> insF (nth p1 args ∅) (rmF args) = args.
Proof.
  intros h. unfold insF, rmF.
  have hl : #|firstn p1 args| = p1 by (rewrite length_firstn; lia).
  destruct (firstn_skipn_app (firstn p1 args) (skipn (S p1) args) p1 (eq_sym hl)) as [e1 e2].
  rewrite e1 e2. apply split_nth. exact h.
Qed.

Lemma prefix_le (idx idx' : list ZFSet) : firstn p1 idx' ≡ firstn p1 idx -> p1 <= #|idx| -> p1 <= #|idx'|.
Proof.
  intros e h. have e' := list_eqS_len _ _ e. rewrite (len_firstn_le idx h) length_firstn in e'. lia.
Qed.
End Ins.

Lemma firstn_insF p1 Pv (idx : list ZFSet) : p1 <= #|idx| -> firstn p1 (insF p1 Pv idx) = firstn p1 idx.
Proof. intros h. exact (proj1 (firstn_skipn_app _ _ p1 (eq_sym (len_firstn_le p1 idx h)))). Qed.

(** A [ccomp] whose proofs hold under a proposition [Q] (run 260). The
    data stay total, so that the fields' access data can read them at every
    valuation; [ccomp_at] gives back a [ccomp] with the same data. *)
Record ccompG (Q : Prop) (n : nat) (C : list ZFSet -> ZFSet)
    (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet) : Type := mk_ccompG {
  cg_A : ZFSet;
  cg_B : list ZFSet -> ZFSet -> ZFSet;
  cg_g : list ZFSet -> ZFSet -> ZFSet -> ZFSet;
  cg_hA : Q -> cg_A ∈ 𝕍 n;
  cg_acc : Q -> forall idx, AC.AccR n (fun F => C (mk F idx)) cg_A (cg_B idx) (cg_g idx);
  cg_small : Q -> forall F idx, AC.TSp n F -> C (mk F idx) ∈ 𝕍 n }.
Arguments cg_A {Q n C mk}. Arguments cg_B {Q n C mk}. Arguments cg_g {Q n C mk}.
Arguments cg_hA {Q n C mk}. Arguments cg_acc {Q n C mk}. Arguments cg_small {Q n C mk}.

Definition ccomp_at {Q n C mk} (c : ccompG Q n C mk) (q : Q) : ccomp n C mk :=
  {| cc_A := cg_A c; cc_hA := cg_hA c q; cc_B := cg_B c; cc_g := cg_g c;
     cc_acc := cg_acc c q; cc_small := cg_small c q |}.

Definition ccompG_of {Q n C mk} (c : ccomp n C mk) : ccompG Q n C mk :=
  {| cg_A := cc_A c; cg_B := cc_B c; cg_g := cc_g c;
     cg_hA := fun _ => cc_hA c; cg_acc := fun _ => cc_acc c; cg_small := fun _ => cc_small c |}.

Definition ccompG_weak {Q Q' n C mk} (h : Q' -> Q) (c : ccompG Q n C mk) : ccompG Q' n C mk :=
  {| cg_A := cg_A c; cg_B := cg_B c; cg_g := cg_g c;
     cg_hA := fun q => cg_hA c (h q); cg_acc := fun q => cg_acc c (h q); cg_small := fun q => cg_small c (h q) |}.


(** ** The container invariant of a block with a family parameter

    The family parameter is argument [p1] of the block; [Pok w q Pv] is the
    typing of the family given the parameters [q] before it.  The codes of
    the joint operator are [AC.fcode j idx] with [idx] the arguments
    without the family; the outer variable is [Fof Pv].  The recursive
    occurrences keep the first [p1] arguments and the family. *)
Section ContInvF.
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV gb kn mdecl R) w (gV gb kn mdecl R') w (ptel mdecl))
  (hmono : ctor_mono gb kn mdecl)
  (hΨ : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
          vfam_le (blockΨ gb kn mdecl R) (blockΨ gb kn mdecl S)).
Context (p1 : nat) (pk : list ZFSet -> ZFSet) (unpk : ZFSet -> list ZFSet)
  (Pok : valuation -> list ZFSet -> ZFSet -> SProp).
(** Run 263: the smallness data hold on a guard set [H] (closed under
    agreement and instances), e.g. the valuations satisfying the global
    constraints, under which an environment oracle is sound. *)
Context (H : valuation -> Prop) (hH : gclosed H).
Context (nw : valuation -> nat) (Θ : valuation -> (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : valuation -> ZFSet) (hAX : forall w, H w -> AX w ∈ 𝕍 (nw w)) (hAY : forall w, H w -> AY w ∈ 𝕍 (nw w))
  (BX BY : valuation -> ZFSet -> ZFSet -> ZFSet) (gX gY : valuation -> ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hmaps : forall w, H w -> AC.JMaps (nw w) (Θ w))
  (hacc : forall w, H w -> AC.JAcc (nw w) (Θ w) (AX w) (AY w) (BX w) (BY w) (gX w) (gY w)).
Let wa (w : valuation) : valuation := subst_instance_valuation (abstract_ind_instance mdecl) w.
Let Fo := Fof unpk.
Context (hPokF : forall w q Pv, H w -> Pok w q Pv -> AC.TSp (nw w) (Fo Pv))
  (hPok_inv : forall w w' q Pv, vagree w w' -> Pok w q Pv -> Pok w' q Pv)
  (hPok_wa : forall w q Pv, Pok w q Pv -> Pok (wa w) q Pv)
  (hinv_n : forall w w', vagree w w' -> nw w = nw w')
  (hinv_Θ : forall w w', vagree w w' -> forall X Y c, AC.TSp (nw w) X -> AC.TSp (nw w) Y ->
     Θ w X Y c ≡ Θ w' X Y c)
  (hwa_n : forall w, nw (wa w) = nw w)
  (hwa_Θ : forall w X Y c, AC.TSp (nw w) X -> AC.TSp (nw w) Y -> Θ (wa w) X Y c ≡ Θ w X Y c)
  (hbnd : forall w j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> 𝕍 (nw w) ⊂ bbnd mdecl w j)
  (hshape : forall R w j args x, blockΨ gb kn mdecl R w j args x ->
     leS (S p1) #|args| ∧ Pok w (firstn p1 args) (nth p1 args ∅))
  (hag_in : forall R w j Pv idx x Y, leS p1 #|idx| -> Pok w (firstn p1 idx) Pv -> AC.TSp (nw w) Y ->
     (forall j' idx', firstn p1 idx' ≡ firstn p1 idx -> leS p1 #|idx'| ->
        Y (AC.fcode j' idx') ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx')) ->
     x ∈ Θ w (Fo Pv) Y (AC.fcode j idx) -> blockΨ gb kn mdecl R w j (insF p1 Pv idx) x)
  (hag_out : forall R w j Pv idx x Y, leS p1 #|idx| -> Pok w (firstn p1 idx) Pv -> AC.TSp (nw w) Y ->
     (forall j' idx', firstn p1 idx' ≡ firstn p1 idx -> leS p1 #|idx'| ->
        fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx') ⊂ Y (AC.fcode j' idx')) ->
     blockΨ gb kn mdecl R w j (insF p1 Pv idx) x -> x ∈ Θ w (Fo Pv) Y (AC.fcode j idx)).

Definition NwF (w : valuation) (Pv : ZFSet) : ZFSet -> ZFSet := AC.Nest (nw w) (Θ w) (Fo Pv).

Definition NFF : vfam := fun w j args x =>
  leS (S p1) #|args| ∧ Pok w (firstn p1 args) (nth p1 args ∅) ∧
  x ∈ NwF w (nth p1 args ∅) (AC.fcode j (rmF p1 args)).

Lemma NwF_small w q Pv : H w -> Pok w q Pv -> AC.TSp (nw w) (NwF w Pv).
Proof. intros hw hP. exact (AC.Nest_maps _ _ _ _ (hAY w hw) _ _ _ _ (hmaps w hw) (hacc w hw) _ (hPokF w q Pv hw hP)). Qed.

Lemma NwF_closed w q Pv : H w -> Pok w q Pv -> AC.tle (Θ w (Fo Pv) (NwF w Pv)) (NwF w Pv).
Proof.
  intros hw hP. exact (AC.mu_closed _ _ (AC.inner_maps _ _ (hmaps w hw) _ (hPokF w q Pv hw hP)) (NwF_small w q Pv hw hP)).
Qed.

Lemma NwF_vagree w w' q Pv c : vagree w w' -> H w -> Pok w q Pv -> NwF w Pv c ≡ NwF w' Pv c.
Proof.
  intros h hw hP. unfold NwF, AC.Nest. rw -(hinv_n w w' h). apply mu_ext.
  intros Y hY i. exact (hinv_Θ w w' h _ Y i (hPokF w q Pv hw hP) hY).
Qed.

Lemma NwF_wa w q Pv c : H w -> Pok w q Pv -> NwF (wa w) Pv c ≡ NwF w Pv c.
Proof.
  intros hw hP. unfold NwF, AC.Nest. rw (hwa_n w). apply mu_ext.
  intros Y hY i. exact (hwa_Θ w _ Y i (hPokF w q Pv hw hP) hY).
Qed.

(** [NFF] on the guard set. *)
Definition NFH : vfam := fun w j args x => H w -> NFF w j args x.

Lemma NFH_inv : vfam_inv NFH.
Proof.
  intros w w' h j args x hx hw'. have hw := proj1 hH w' w (vagree_sym' _ _ h) hw'.
  destruct (hx hw) as [hl [hP hx']]. split; [exact hl|split; [exact (hPok_inv w w' _ _ h hP)|]].
  exact (transpS (fun s => x ∈ s) (NwF_vagree w w' _ _ _ h hw hP) hx').
Qed.

Lemma NFH_closed : vfam_le (blockΨ gb kn mdecl NFH) NFH.
Proof.
  intros w j args x h hw. destruct (hshape _ _ _ _ _ h) as [hl hP].
  have hl' := leS_le _ _ hl.
  have hargs := ins_rm p1 args hl'.
  have hlen : p1 <= #|rmF p1 args| by (rewrite <- hargs in hl'; rewrite length_ins in hl'; lia).
  have hpre : firstn p1 (rmF p1 args) = firstn p1 args by (rewrite <- hargs at 2; rewrite firstn_insF; [exact hlen|reflexivity]).
  split; [exact hl|split; [exact hP|]]. apply (NwF_closed w _ _ hw hP).
  rewrite <- hpre in hP.
  apply (hag_out NFH w j (nth p1 args ∅) (rmF p1 args) x (NwF w (nth p1 args ∅)) (le_leS _ _ hlen) hP
           (NwF_small w _ _ hw hP)); [|rewrite hargs; exact h].
  intros j' idx' hq hl2 z hz. apply ZFincomp in hz. destruct hz as [_ hz].
  destruct (hz (proj2 hH _ w hw)) as [_ [hP' hz']].
  have hl2' := leS_le _ _ hl2.
  rewrite (rm_ins p1 _ _ hl2') (nth_ins p1 _ _ hl2') in hz'.
  exact (transpS (fun s => z ∈ s) (NwF_wa w _ _ _ hw hP) hz').
Qed.

Lemma lfp_sub_NFF w j args x : H w -> block_lfp gb kn mdecl w j args x -> NFF w j args x.
Proof. intros hw h. exact (block_lfp_least_mono gb kn mdecl hmono hΨ NFH NFH_inv NFH_closed w j args x h hw). Qed.

Lemma Nest_sub_lfpF w q Pv : H w -> Pok w q Pv -> forall j idx, firstn p1 idx ≡ q -> leS p1 #|idx| ->
  NwF w Pv (AC.fcode j idx) ⊂ fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx).
Proof.
  intros hw hP j idx hq hl x hx. have hF := hPokF w q Pv hw hP.
  have hm := AC.inner_maps _ _ (hmaps w hw) _ hF.
  apply (fstS (AC.in_mu _ _ _ _ hm)) in hx.
  refine (AC.Lp_ind _ _ (fun i z => forall j idx, i ≡ AC.fcode j idx -> firstn p1 idx ≡ q -> leS p1 #|idx| ->
              forall w', nw w' = nw w -> Pok w' q Pv ->
              (forall X Y c, AC.TSp (nw w) X -> AC.TSp (nw w) Y -> Θ w' X Y c ≡ Θ w X Y c) ->
              z ∈ fib (bbnd mdecl w') (block_lfp gb kn mdecl w') j (insF p1 Pv idx)) _
            _ x hx j idx (eqS_refl _) hq hl w eq_refl hP (fun _ _ _ _ _ => eqS_refl _)).
  clear j idx x hx hq hl. intros Y hY hIH c y hy j idx e hq hl w' hn hP' hΘ.
  have hy0 : y ∈ Θ w (Fo Pv) Y (AC.fcode j idx) := transpS (fun c => y ∈ Θ w (Fo Pv) Y c) e hy.
  have hyw : y ∈ 𝕍 (nw w) := ZFuniv_trans _ _ _ hy0 (hmaps w hw _ _ hF hY _).
  assert (hY' : AC.TSp (nw w') Y).
  { intros i. rw hn. exact (hY i). }
  assert (hsub : forall j' idx', firstn p1 idx' ≡ firstn p1 idx -> leS p1 #|idx'| -> Y (AC.fcode j' idx') ⊂
             fib (bbnd mdecl (wa w')) (block_lfp gb kn mdecl (wa w')) j' (insF p1 Pv idx')).
  { intros j' idx' hq' hl' z hz. refine (sndS (hIH _ z hz) j' idx' (eqS_refl _) (trans hq' hq) hl' (wa w') _
       (hPok_wa _ _ _ hP') _).
    - rw (hwa_n w'). exact hn.
    - intros X Y' c' hX hY''. refine (trans (hwa_Θ w' X Y' c' _ _) (hΘ X Y' c' hX hY'')).
      + intros i. rw hn. exact (hX i).
      + intros i. rw hn. exact (hY'' i). }
  have hP2 : Pok w' (firstn p1 idx) Pv := transpS (fun q => Pok w' q Pv) (sym hq) hP'.
  have hb := hag_in (block_lfp gb kn mdecl) w' j Pv idx y Y hl hP2 hY' hsub
               (transpS (fun s => y ∈ s) (sym (hΘ _ Y _ hF hY)) hy0).
  apply ZFincomp. split.
  - have hb' := hb. unfold blockΨ in hb'. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj;
      [|destruct hb'].
    apply (hbnd w' j idecl hj). rw hn. exact hyw.
  - exact (block_lfp_closed gb kn mdecl hnpars hpar hmono w' j (insF p1 Pv idx) y hb).
Qed.

(** The fibre at [insF p1 Pv idx] is the least tuple of [Θ] when the
    family is well typed, and empty otherwise. *)
Theorem fib_lfp_NestF w Pv j idx : H w ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ≡
  { x ϵ NwF w Pv (AC.fcode j idx) ∣ leS p1 #|idx| ∧ Pok w (firstn p1 idx) Pv }.
Proof.
  intros hw. apply ZFext.
  - intros x hx. apply ZFincomp in hx. destruct (lfp_sub_NFF w j _ x hw (sndS hx)) as [hl [hP hx']].
    rewrite length_ins in hl. have hl' : p1 <= #|idx| by (have := leS_le _ _ hl; lia).
    rewrite (rm_ins p1 _ _ hl') (nth_ins p1 _ _ hl') in hx'. rewrite (firstn_insF p1 _ _ hl') (nth_ins p1 _ _ hl') in hP.
    apply ZFincomp. split; [exact hx'|split; [exact (le_leS _ _ hl')|exact hP]].
  - intros x hx. apply ZFincomp in hx. destruct hx as [hx [hl hP]].
    exact (Nest_sub_lfpF w _ Pv hw hP j idx (eqS_refl _) hl x hx).
Qed.

(** *** The [ccomp] of the family parameter *)
Context (m : nat) (hunpk : forall c, #|unpk c| = m)
  (Ds : valuation -> list ZFSet -> list ZFSet) (hDs : forall w idx, #|Ds w idx| = m)
  (Gidx : valuation -> list ZFSet -> SProp) (GG : valuation -> Prop) (hGH : forall w, GG w -> H w)
  (hG1 : forall w F idx, GG w -> AC.TSp (nw w) F -> Gidx w idx ->
     leS p1 #|idx| ∧ Pok w (firstn p1 idx) (lamN (Ds w idx) (fun l => F (pk l))))
  (hG2 : forall w F idx, AC.TSp (nw w) F -> leS p1 #|idx| ->
     Pok w (firstn p1 idx) (lamN (Ds w idx) (fun l => F (pk l))) -> Gidx w idx).

Definition ΨF (w : valuation) (idx : list ZFSet) (F : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  { z ϵ F (pk (unpk c)) ∣ inDs (Ds w idx) (unpk c) }.

Lemma Fo_lamN w idx F c : Fo (lamN (Ds w idx) (fun l => F (pk l))) c ≡ ΨF w idx F c.
Proof. apply (Fof_lamN pk unpk). rewrite hunpk hDs. reflexivity. Qed.

Definition Ψ0 (w : valuation) (idx : list ZFSet) (F : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  Fo (lamN (Ds w idx) (fun l => F (pk l))) c.

Lemma Ψ0_maps w idx : AC.Maps (nw w) (Ψ0 w idx).
Proof.
  intros X hX c. refine (transpS (fun s => s ∈ 𝕍 (nw w)) (sym (Fo_lamN w idx X c)) _).
  apply comp_small. exact (hX _).
Qed.

Lemma Ψ0_acc w idx : AC.AccC (nw w) (Ψ0 w idx) oneS (fun _ _ => oneS) (fun c x _ => ⟨ pk (unpk c) ; x ⟩).
Proof.
  intros c. refine (AccR_ext_T (nw w) _ _ _ _ _ (fun X _ => sym (Fo_lamN w idx X c)) _).
  exact (acc_guard (nw w) _ _ _ _ _ (AC.acc_hole (nw w) (pk (unpk c)))).
Qed.

Lemma fib_lfp_ccF w j idx F : GG w -> AC.TSp (nw w) F ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (mkfamN p1 (Ds w) pk F idx) ≡
  { x ϵ AC.Nest (nw w) (Θ w) (Ψ0 w idx F) (AC.fcode j idx) ∣ Gidx w idx }.
Proof.
  intros hw hF. refine (trans (fib_lfp_NestF w _ j idx (hGH w hw)) _). apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp.
  - destruct hx as [hx [hl hP]]. split; [exact hx|exact (hG2 w F idx hF hl hP)].
  - destruct hx as [hx hg]. destruct (hG1 w F idx hw hF hg) as [hl hP]. split; [exact hx|split; [exact hl|exact hP]].
Qed.

(** The access data of a fibre: total in [w], so that a [ccompG] can carry
    them while its proofs need [H w] (run 263). *)
Definition famN_B w j idx : ZFSet -> ZFSet :=
  fun x => AC.dpairs (AC.Bmu (nw w) (Θ w) (BX w) (BY w) (gX w) (gY w) (AC.fcode j idx) x) (fun _ => oneS).
Definition famN_g w j idx : ZFSet -> ZFSet -> ZFSet :=
  fun x p => ⟨ pk (unpk (pfst (AC.gmu (nw w) (Θ w) (BX w) (BY w) (gX w) (gY w) (AC.fcode j idx) x (pfst p))))
             ; psnd (AC.gmu (nw w) (Θ w) (BX w) (BY w) (gX w) (gY w) (AC.fcode j idx) x (pfst p)) ⟩.

Lemma famN_acc w (hw : H w) j idx :
  AC.AccR (nw w) (fun F => { x ϵ AC.Nest (nw w) (Θ w) (Ψ0 w idx F) (AC.fcode j idx) ∣ Gidx w idx })
    (AC.Paths (nw w) (AX w) (AY w) ⨯ oneS) (famN_B w j idx) (famN_g w j idx).
Proof.
  pose proof (AC.lfpP_acc (nw w) (Θ w) (AX w) (AY w) (hAX w hw) (hAY w hw) (BX w) (BY w) (gX w) (gY w)
     (hmaps w hw) (hacc w hw)) as hC.
  exact (acc_guard (nw w) _ _ _ _ _
            (AC.acc_comp (nw w) _ (Ψ0 w idx) _ _ _ _ _ _ (AC.fcode j idx) hC (Ψ0_maps w idx) (Ψ0_acc w idx))).
Qed.

(** [ccompG] for a genv interpreting [ind] as the block's body [j0]: the
    data are total, the proofs hold under [GG]. *)
Definition ccompG_famN (g : genv) ind j0 u v
  (heq : GG (subst_instance_valuation u v) -> forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  let w := subst_instance_valuation u v in
  ccompG (GG w) (nw w) (g.(g_ind) ind u v) (mkfamN p1 (Ds w) pk).
Proof.
  intros w.
  have e : forall idx F, GG w -> AC.TSp (nw w) F -> g.(g_ind) ind u v (mkfamN p1 (Ds w) pk F idx) ≡
      { x ϵ AC.Nest (nw w) (Θ w) (Ψ0 w idx F) (AC.fcode j0 idx) ∣ Gidx w idx }
    := fun idx F hw hF => trans (heq hw _) (fib_lfp_ccF w j0 idx F hw hF).
  refine (mk_ccompG _ (nw w) _ _ (AC.Paths (nw w) (AX w) (AY w) ⨯ oneS) (fun idx => famN_B w j0 idx)
            (fun idx => famN_g w j0 idx) _ (fun hw idx => AccR_ext_T (nw w) _ _ _ _ _
               (fun F hF => sym (e idx F hw hF)) (famN_acc w (hGH w hw) j0 idx)) _).
  - intros hw. apply setProd_typing; [|apply oneS_in_univ]. exact (AC.Paths_small _ _ _ (hAX w (hGH w hw)) (hAY w (hGH w hw))).
  - intros hw F idx hF. refine (transpS (fun s => s ∈ 𝕍 (nw w)) (sym (e idx F hw hF)) _). apply comp_small.
    exact (AC.Nest_maps _ _ _ _ (hAY w (hGH w hw)) _ _ _ _ (hmaps w (hGH w hw)) (hacc w (hGH w hw)) _ (Ψ0_maps w idx F hF) _).
Defined.

(** [ccomp] for a genv interpreting [ind] as the block's body [j0]. *)
Definition ccomp_famN (g : genv) ind j0 u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args)
  (hw : GG (subst_instance_valuation u v)) :
  let w := subst_instance_valuation u v in
  ccomp (nw w) (g.(g_ind) ind u v) (mkfamN p1 (Ds w) pk) :=
  ccomp_at (ccompG_famN g ind j0 u v (fun _ => heq)) hw.
End ContInvF.

(** ** The joint operator of a family container, from the telescopes

    Parameters [Q1 ++ dP :: Q2] ([#|Q1| = p1], [#|Q2| = nq]), [dP] the
    family [P : D1 -> .. -> Dm -> Type].  A constructor field (at de Bruijn
    level [k] for [P]) is
    - a family field [P a1 .. am] ([fview]), read on the outer variable at
      the code [pc [a1; ..; am]];
    - a recursive occurrence [tInd (kn, j') ai (Q1vars ++ P :: l2)]
      ([rviewF]), read on the inner variable at [AC.fcode j' (Q1 ++ l2)];
    - or free of [P] and of the block. *)
(** Run 267: the types of the abstract field-kind data, named so that the
    section variables below have constant-headed types ([lia]/[zify] scan
    every arrow-typed hypothesis of the proof context). *)
Definition kbT := nat -> term -> bool.
Definition kFT := valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet.
Definition kAT := valuation -> nat -> term -> ZFSet.
Definition kBT := valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet.
Definition kgT := valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet.

Section GenF.
Ltac andb3 h a b c := let H := fresh "H" in apply andb_prop in h; destruct h as [H c]; apply andb_prop in H; destruct H as [a b].
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body) (p1 nq m : nat)
  (pc : list ZFSet -> ZFSet).
(** Run 266: a fourth field kind, abstract here: a field [t] at level [k]
    accepted by [cfb] (a registered container applied to the family), read
    in the family tuple by [CF], with the access data [CA]/[CB]/[Cg]. *)
Context (cfb : kbT) (CF : kFT) (CA : kAT) (CB : kBT) (Cg : kgT).
Let ai := abstract_ind_instance mdecl.
Let wa (w : valuation) : valuation := subst_instance_valuation ai w.
Let ft := free_t kn mdecl.

(** The variables of [Q1] seen from level [k] of [P]. *)
Definition qv (k n : nat) : list term := map (fun j => tRel (k + (n - j))) (seq 0 n).

Fixpoint fview (k : nat) (t : term) : option (list term) :=
  match t with
  | tRel i => if i =? k then Some [] else None
  | tApp _ _ sB _ _ u a =>
    if Sort.is_propositional sB then None else
    match fview k u with Some l => if ft k a then Some (l ++ [a]) else None | None => None end
  | _ => None
  end.

Definition is_relk (k : nat) (t : option term) : bool :=
  match t with Some (tRel i) => i =? k | _ => false end.

Definition rviewF (k : nat) (t : term) : option (nat * list term) :=
  match t with
  | tInd ind u l =>
    if (inductive_mind ind == kn) && (u == ai) && is_relk k (nth_error l p1) &&
       forallb2 eqb (firstn p1 l) (qv k p1) && (#|firstn p1 l| =? p1) &&
       forallb (ft k) (firstn p1 l ++ skipn (S p1) l)
    then Some (inductive_ind ind, firstn p1 l ++ skipn (S p1) l) else None
  | _ => None
  end.

Definition kind_okF (k : nat) (t : term) : bool :=
  match fview k t with
  | Some l => #|l| =? m
  | None => match rviewF k t with Some _ => true | None => ft k t || cfb k t end
  end.

Fixpoint ctel_okF (k : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T => match d.(decl_body) with None => true | Some _ => false end && kind_okF k d.(decl_type) && ctel_okF (S k) T
  end.

Definition LbF (idecl : one_inductive_body) : nat := p1 + nq + context_assumptions idecl.(ind_indices).

Definition ctor_okF (idecl : one_inductive_body) (cdecl : constructor_body) : bool :=
  ctel_okF nq (ctel cdecl) && forallb (ft (nq + #|ctel cdecl|)) cdecl.(cstr_indices) &&
  (#|cdecl.(cstr_indices)| =? context_assumptions idecl.(ind_indices)).

Definition body_okF (idecl : one_inductive_body) : bool :=
  negb (Sort.is_propositional idecl.(ind_sort)) &&
  match idecl.(ind_projs) with [] => true | _ => false end &&
  forallb (ctor_okF idecl) idecl.(ind_ctors).

Definition γF (q1 q2 : list ZFSet) : nat -> ZFSet := pushl q2 (scons ∅ (pushl q1 junk)).

(** The parts of a code [s] of a body. *)
Definition q1of (idecl : one_inductive_body) (s : ZFSet) : list ZFSet := firstn p1 (dec (LbF idecl) s).
Definition q2of (idecl : one_inductive_body) (s : ZFSet) : list ZFSet := firstn nq (skipn p1 (dec (LbF idecl) s)).
Definition ivof (idecl : one_inductive_body) (s : ZFSet) : list ZFSet := skipn nq (skipn p1 (dec (LbF idecl) s)).

Context (Q1 Q2 : list context_decl).
Definition GqF (w : valuation) (q1 q2 : list ZFSet) : SProp :=
  tsat gb w Q1 junk q1 ∧ tsat gb w Q2 (scons ∅ (pushl q1 junk)) q2.

Definition FTF (w : valuation) (Z : ZFSet -> ZFSet) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet :=
  match fview k t with
  | Some l => Z (cX (pc (map (interp gb w γ) l)))
  | None =>
    match rviewF k t with
    | Some (j', l) => { a ϵ bbnd mdecl (wa w) j' ∣ a ∈ Z (cY (AC.fcode j' (map (interp gb w γ) l))) }
    | None => if cfb k t then CF w Z γ k t else interp gb w γ t
    end
  end.

Definition FBF (w : valuation) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet -> ZFSet :=
  match fview k t with
  | Some _ => fun _ => oneS
  | None => match rviewF k t with Some _ => fun _ => oneS | None => if cfb k t then CB w γ k t else fun _ => ∅ end
  end.

(** The access bound of one field. *)
Definition FAF (w : valuation) (k : nat) (t : term) : ZFSet :=
  match fview k t with
  | Some _ => oneS
  | None => match rviewF k t with Some _ => oneS | None => if cfb k t then CA w k t else ∅ end
  end.

Definition FgF (w : valuation) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet -> ZFSet -> ZFSet :=
  match fview k t with
  | Some l => fun x _ => ⟨ cX (pc (map (interp gb w γ) l)) ; x ⟩
  | None =>
    match rviewF k t with
    | Some (j', l) => fun x _ => ⟨ cY (AC.fcode j' (map (interp gb w γ) l)) ; x ⟩
    | None => if cfb k t then Cg w γ k t else fun _ _ => ∅
    end
  end.

Fixpoint TSF (w : valuation) (Z : ZFSet -> ZFSet) (γ : nat -> ZFSet) (k : nat) (T : list context_decl)
    (cidx : list term) (iv : list ZFSet) : ZFSet :=
  match T with
  | [] => { e ϵ setSingl ∅ ∣ map (interp gb w γ) cidx ≡ iv }
  | d :: T => AC.dpairs (FTF w Z γ k d.(decl_type)) (fun a => TSF w Z (scons a γ) (S k) T cidx iv)
  end.

Fixpoint TBF (w : valuation) (γ : nat -> ZFSet) (k : nat) (T : list context_decl) (x : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.tinj (FBF w γ k d.(decl_type) (pfst x)) (TBF w (scons (pfst x) γ) (S k) T (psnd x))
  end.

Fixpoint TgF (w : valuation) (γ : nat -> ZFSet) (k : nat) (T : list context_decl) (x p : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.pick (pfst p) (FgF w γ k d.(decl_type) (pfst x) (psnd p))
                (TgF w (scons (pfst x) γ) (S k) T (psnd x) (psnd p))
  end.

Definition CFF (w : valuation) (idecl : one_inductive_body) (s : ZFSet) (cdecl : constructor_body)
    (Z : ZFSet -> ZFSet) : ZFSet :=
  { e ϵ TSF w Z (γF (q1of idecl s) (q2of idecl s)) nq (ctel cdecl) cdecl.(cstr_indices) (ivof idecl s)
    ∣ s ≡ enc (dec (LbF idecl) s) ∧ GqF w (q1of idecl s) (q2of idecl s) }.

Definition CBF (w : valuation) (idecl : one_inductive_body) (s : ZFSet) (Z : ZFSet -> ZFSet) : ZFSet :=
  AC.tagsum idecl.(ind_ctors) (fun _ cdecl => CFF w idecl s cdecl) Z.

Definition ΦF (w : valuation) (Z : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  union_list (mapi (fun j idecl => { x ϵ CBF w idecl (psnd c) Z ∣ pfst c ≡ tag j }) mdecl.(ind_bodies)).

Definition ΘF (w : valuation) := jΘ (ΦF w).

Definition BΦF (w : valuation) (c x : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun _ idecl => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
    TBF w (γF (q1of idecl (psnd c)) (q2of idecl (psnd c))) nq (ctel cdecl) (psnd x)) (pfst x)) (pfst c).

Definition gΦF (w : valuation) (c x b : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun _ idecl => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
    TgF w (γF (q1of idecl (psnd c)) (q2of idecl (psnd c))) nq (ctel cdecl) (psnd x) b) (pfst x)) (pfst c).

(** *** Accessibility *)

(** Run 266: the container fields' access, at a level [n]. *)
Definition caccF (n : nat) (w : valuation) : SProp :=
  forall γ k t, cfb k t = true -> AC.AccR n (fun Z => CF w Z γ k t) (CA w k t) (CB w γ k t) (Cg w γ k t).

Lemma FTF_acc n w (hc : caccF n w) γ k t : AC.AccR n (fun Z => FTF w Z γ k t) (FAF w k t) (FBF w γ k t) (FgF w γ k t).
Proof.
  unfold FTF, FBF, FgF, FAF. destruct (fview k t) as [l|]; [exact (AC.acc_hole n _)|].
  destruct (rviewF k t) as [[j' l]|]; [exact (acc_sub_hole n _ _)|].
  destruct (cfb k t) eqn:hb; [exact (hc γ k t hb)|].
  exact (acc_widen n _ _ _ _ _ (empty_subS _) (AC.acc_const n _)).
Qed.

Lemma TSF_acc n w (hc : caccF n w) (A : ZFSet) γ k T cidx iv :
  (forall i d, nth_error T i = Some d -> FAF w (k + i) d.(decl_type) ⊂ A) ->
  AC.AccR n (fun Z => TSF w Z γ k T cidx iv) (AbigA A #|T|) (TBF w γ k T) (TgF w γ k T).
Proof.
  induction T as [|d T IH] in γ, k |- *; cbn; intros hA.
  - exact (acc_guard n (fun _ => setSingl ∅) _ ∅ _ _ (AC.acc_const n _)).
  - have h0 := hA 0 d eq_refl. rewrite Nat.add_0_r in h0.
    refine (AC.acc_sigma n _ A _ _ _ (AbigA A #|T|) _ _ (acc_widen n _ _ _ _ _ h0 (FTF_acc n w hc γ k _))
      (fun a => IH (scons a γ) (S k) _)).
    intros i d' hi. rewrite Nat.add_succ_l -Nat.add_succ_r. exact (hA (S i) d' hi).
Qed.

(** The access bound of all the fields of the block. *)
Definition AU (w : valuation) : ZFSet :=
  union_list (mapi (fun j idecl => union_list (mapi (fun k cdecl =>
    union_list (mapi (fun i d => FAF w (nq + i) d.(decl_type)) (ctel cdecl))) idecl.(ind_ctors))) mdecl.(ind_bodies)).

Lemma AU_sub w j idecl k cdecl i d : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  FAF w (nq + i) d.(decl_type) ⊂ AU w.
Proof.
  intros hj hk hi x hx. unfold AU, mapi.
  apply (in_union_list_mapi_rec _ _ j idecl x 0 hj). cbn.
  apply (in_union_list_mapi_rec _ _ k cdecl x 0 hk). cbn.
  exact (in_union_list_mapi_rec _ _ i d x 0 hi hx).
Qed.

Lemma ΦF_acc n w (hc : caccF n w) : AC.AccC n (ΦF w) (AbigA (AU w) (Dm mdecl)) (BΦF w) (gΦF w).
Proof.
  intros c.
  refine (acc_bodies n mdecl.(ind_bodies) c (fun _ idecl Z => CBF w idecl (psnd c) Z) (AbigA (AU w) (Dm mdecl))
    (fun _ idecl x => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
       TBF w (γF (q1of idecl (psnd c)) (q2of idecl (psnd c))) nq (ctel cdecl) (psnd x)) (pfst x))
    (fun _ idecl x b => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
       TgF w (γF (q1of idecl (psnd c)) (q2of idecl (psnd c))) nq (ctel cdecl) (psnd x) b) (pfst x)) _).
  intros j idecl hj.
  refine (AC.acc_tagsum n idecl.(ind_ctors) (fun _ cdecl => CFF w idecl (psnd c) cdecl) (AbigA (AU w) (Dm mdecl))
    (fun _ cdecl => TBF w (γF (q1of idecl (psnd c)) (q2of idecl (psnd c))) nq (ctel cdecl))
    (fun _ cdecl => TgF w (γF (q1of idecl (psnd c)) (q2of idecl (psnd c))) nq (ctel cdecl)) _).
  intros k cdecl hk.
  apply acc_guard. refine (acc_widen n _ _ _ _ _ (AbigA_le _ _ _ (Dm_ge mdecl j idecl k cdecl hj hk)) _).
  apply (TSF_acc n w hc (AU w)). intros i d hi. exact (AU_sub w j idecl k cdecl i d hj hk hi).
Qed.


(** *** Syntactic facts *)

Lemma appN_snoc F l a : appN F (l ++ [a]) = app (appN F l) a.
Proof. induction l as [|b l IH] in F |- *; [reflexivity|exact (IH _)]. Qed.

Lemma forallb_app_true {A} (f : A -> bool) l l' : forallb f l = true /\ forallb f l' = true -> forallb f (l ++ l') = true.
Proof. intros [h1 h2]. rewrite forallb_app h1 h2. reflexivity. Qed.

Lemma fview_free k t l : fview k t = Some l -> forallb (ft k) l.
Proof.
  induction t in l |- *; cbn; try discriminate.
  - destruct (Nat.eqb_spec n k) as [->|]; [|discriminate]. intros [= <-]. reflexivity.
  - destruct (Sort.is_propositional _) eqn:hs; [discriminate|].
    destruct (fview k t3) as [l0|]; cbn; [|discriminate]. destruct (ft k t4) eqn:ha; cbn; [|discriminate].
    intros [= <-]. apply forallb_app_true. split; [exact (IHt3 l0 eq_refl)|]. cbn. rewrite ha. reflexivity.
Qed.

Lemma fview_interp k t l g w γ : fview k t = Some l -> interp g w γ t ≡ appN (γ k) (map (interp g w γ) l).
Proof.
  induction t in l |- *; cbn; try discriminate.
  - destruct (Nat.eqb_spec n k) as [->|]; [|discriminate]. intros [= <-]. reflexivity.
  - destruct (Sort.is_propositional _) eqn:hs; [discriminate|].
    destruct (fview k t3) as [l0|]; cbn; [|discriminate]. destruct (ft k t4) eqn:ha; cbn; [|discriminate].
    intros [= <-]. rewrite map_app appN_snoc. exact (fequal (fun F => app F _) (IHt3 l0 eq_refl)).
Qed.

Lemma forallb2_eqb_eq (l l' : list term) : forallb2 eqb l l' -> l = l'.
Proof.
  induction l as [|a l IH] in l' |- *; destruct l' as [|a' l']; cbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h. destruct h as [h1 h2]. destruct (eqb_spec a a'); [|discriminate].
  subst. now rewrite (IH l' h2).
Qed.

Lemma firstn_skipn_appT {A : Type} (L1 L2 : list A) p : p = #|L1| -> firstn p (L1 ++ L2) = L1 /\ skipn p (L1 ++ L2) = L2.
Proof.
  intros ->. induction L1 as [|a L1 IH]; cbn; [split; reflexivity|]. destruct IH as [h1 h2]. now rewrite h1 h2.
Qed.

Lemma nth_error_split_eq {A : Type} (l : list A) n x : nth_error l n = Some x ->
  l = firstn n l ++ x :: skipn (S n) l.
Proof.
  induction n as [|n IH] in l |- *; destruct l as [|a l]; cbn; try discriminate.
  - intros [= ->]. reflexivity.
  - intros h. f_equal. exact (IH l h).
Qed.

Lemma rviewF_inv k t j' lc : rviewF k t = Some (j', lc) ->
  exists ind l, t = tInd ind ai l /\ inductive_mind ind = kn /\ inductive_ind ind = j' /\
    l = firstn p1 lc ++ tRel k :: skipn p1 lc /\ firstn p1 lc = qv k p1 /\ forallb (ft k) lc.
Proof.
  unfold rviewF. destruct t; try discriminate.
  lazymatch goal with |- context [tInd ?i ?u ?a] => rename i into ind; rename u into u0; rename a into l end.
  destruct (inductive_mind ind == kn) eqn:h1, (u0 == ai) eqn:h2, (is_relk k (nth_error l p1)) eqn:h3,
    (forallb2 eqb (firstn p1 l) (qv k p1)) eqn:h4, (#|firstn p1 l| =? p1) eqn:h5,
    (forallb (ft k) (firstn p1 l ++ skipn (S p1) l)) eqn:h6; cbn; intros e; try discriminate.
  injection e as <- <-. exists ind, l.
  revert h1 h2. destruct (eqb_spec (inductive_mind ind) kn) as [e1|]; [|discriminate].
  destruct (eqb_spec u0 ai) as [e2|]; [|discriminate]. intros _ _. subst u0.
  apply Nat.eqb_eq in h5. have e4 := forallb2_eqb_eq _ _ h4.
  destruct (nth_error l p1) as [[]|] eqn:hn; cbn in h3; try discriminate. apply Nat.eqb_eq in h3. subst.
  destruct (firstn_skipn_appT (firstn p1 l) (skipn (S p1) l) p1 (eq_sym h5)) as [ef es].
  rewrite ef es. repeat split; try assumption. exact (nth_error_split_eq l p1 _ hn).
Qed.

Lemma rviewF_free k t j' lc : rviewF k t = Some (j', lc) -> forallb (ft k) lc.
Proof. intros h. destruct (rviewF_inv k t j' lc h) as [? [? [_ [_ [_ [_ [_ h6]]]]]]]. exact h6. Qed.

Lemma rviewF_len k t j' lc : rviewF k t = Some (j', lc) -> p1 <= #|lc|.
Proof.
  intros h. destruct (rviewF_inv k t j' lc h) as [? [? [_ [_ [_ [_ [e _]]]]]]].
  have := f_equal (@length _) e. rewrite length_firstn /qv length_map length_seq. lia.
Qed.

Lemma map_qv g w γ k n : map (interp g w γ) (qv k n) = map (fun j => γ (k + (n - j))) (seq 0 n).
Proof. unfold qv. rewrite map_map. reflexivity. Qed.

Lemma qv_scons g w γ a k n : map (interp g w (scons a γ)) (qv (S k) n) = map (interp g w γ) (qv k n).
Proof. rewrite !map_qv. reflexivity. Qed.

Lemma map_ins {A B : Type} (f : A -> B) p a (l : list A) :
  map f (firstn p l ++ a :: skipn p l) = firstn p (map f l) ++ f a :: skipn p (map f l).
Proof. rewrite map_app /= firstn_map skipn_map. reflexivity. Qed.


Lemma pushl_shift (l : list ZFSet) γ i : pushl l γ (#|l| + i) = γ i.
Proof. induction l as [|a l IH] in γ, i |- *; [reflexivity|]. cbn [pushl length]. rewrite Nat.add_succ_l -Nat.add_succ_r. exact (IH _ _). Qed.

Lemma pushl_lt (l : list ZFSet) γ i : i < #|l| -> pushl l γ i = nth (#|l| - S i) l ∅.
Proof.
  induction l as [|a l IH] in γ, i |- *; cbn [length]; [lia|]. intros h. cbn [pushl].
  destruct (Nat.eq_dec i #|l|) as [->|hn].
  - have e := pushl_shift l (scons a γ) 0. rewrite Nat.add_0_r in e. rewrite e Nat.sub_diag. reflexivity.
  - rewrite (IH _ i ltac:(lia)). replace (S #|l| - S i) with (S (#|l| - S i)) by lia. reflexivity.
Qed.

Lemma map_nth_seq0 (l : list ZFSet) : map (fun j => nth j l ∅) (seq 0 #|l|) = l.
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn [length seq map]. f_equal.
  rewrite <- seq_shift, map_map. exact IH.
Qed.

Lemma γF_qv g w q1 q2 : #|q1| = p1 -> #|q2| = nq -> map (interp g w (γF q1 q2)) (qv nq p1) = q1.
Proof.
  intros h1 h2. rewrite map_qv. unfold γF. transitivity (map (fun j => nth j q1 ∅) (seq 0 #|q1|)); [|apply map_nth_seq0].
  rewrite h1. apply map_ext_in. intros j hj. apply in_seq in hj.
  replace (nq + (p1 - j)) with (#|q2| + S (p1 - S j)) by lia. rewrite pushl_shift. cbn [scons].
  rewrite pushl_lt; [lia|]. f_equal. lia.
Qed.

Lemma ftel_ca k T : free_tel kn mdecl k T -> context_assumptions T = #|T|.
Proof.
  induction T as [|d T IH] in k |- *; cbn; [reflexivity|].
  intros hT0. andb3 hT0 hb h__ hT. destruct (decl_body d); [discriminate|]. cbn. now rewrite (IH _ hT).
Qed.

Lemma tenv_prefix g v k T γ bs rest : free_tel kn mdecl k T -> #|bs| = #|T| -> tenv g v T γ (bs ++ rest) = tenv g v T γ bs.
Proof.
  induction T as [|d T IH] in k, γ, bs |- *; cbn; intros hT hl; [reflexivity|].
  andb3 hT hb h__ hT. destruct (decl_body d); [discriminate|].
  destruct bs as [|b bs]; [discriminate|]. cbn. exact (IH _ _ _ hT (eq_add_S _ _ hl)).
Qed.

Lemma tsat_prefix g v k T γ bs rest : free_tel kn mdecl k T -> #|bs| = #|T| -> tsat g v T γ (bs ++ rest) = tsat g v T γ bs.
Proof.
  induction T as [|d T IH] in k, γ, bs |- *; cbn; intros hT hl; [reflexivity|].
  andb3 hT hb h__ hT. destruct (decl_body d); [discriminate|].
  destruct bs as [|b bs]; [discriminate|]. cbn. rewrite (IH _ _ _ hT (eq_add_S _ _ hl)). reflexivity.
Qed.

Lemma ins_split Pv (idx : list ZFSet) : p1 <= #|idx| ->
  firstn (p1 + S nq) (insF p1 Pv idx) = firstn p1 idx ++ Pv :: firstn nq (skipn p1 idx) /\
  skipn (p1 + S nq) (insF p1 Pv idx) = skipn nq (skipn p1 idx).
Proof.
  unfold insF. induction p1 as [|p IH] in idx |- *; intros h; [split; reflexivity|].
  destruct idx as [|a idx]; cbn in h; [lia|]. cbn. destruct (IH idx ltac:(lia)) as [e1 e2].
  rewrite e1 e2. split; reflexivity.
Qed.


(** *** The block's facts *)

Context (upc : ZFSet -> list ZFSet) (hpc : forall vs, #|vs| = m -> upc (pc vs) ≡ vs)
  (dP : context_decl) (hnp : mdecl.(ind_npars) = p1 + S nq) (hpt : ptel mdecl = Q1 ++ dP :: Q2)
  (hdP : dP.(decl_body) = None) (hPkn : no_ind_occ kn dP.(decl_type))
  (hQ1 : free_tel kn mdecl 0 Q1) (hQ1l : #|Q1| = p1) (hQ2 : free_tel kn mdecl 0 Q2) (hQ2l : #|Q2| = nq)
  (hbodies : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> body_okF idecl).

Lemma ctor_okPF j idecl k cdecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  Sort.is_propositional idecl.(ind_sort) = false /\ idecl.(ind_projs) = [] /\
  ctel_okF nq (ctel cdecl) /\ forallb (ft (nq + #|ctel cdecl|)) cdecl.(cstr_indices) /\
  #|cdecl.(cstr_indices)| = context_assumptions idecl.(ind_indices).
Proof.
  intros hj hk. have hb := hbodies j idecl hj. unfold body_okF in hb.
  andb3 hb hp hpr hcs.
  have hc := proj1 (forallb_forall _ _) hcs cdecl (nth_error_In _ _ hk).
  unfold ctor_okF in hc. andb3 hc h1 h2 h3. apply Nat.eqb_eq in h3.
  destruct (Sort.is_propositional (ind_sort idecl)); [discriminate|].
  destruct (ind_projs idecl); [|discriminate]. now repeat split.
Qed.

Lemma ctelF_ca k T : ctel_okF k T -> context_assumptions T = #|T|.
Proof.
  induction T as [|d T IH] in k |- *; cbn; [reflexivity|].
  intros hT0. andb3 hT0 hb h__ hT. destruct (decl_body d); [discriminate|]. cbn. now rewrite (IH _ hT).
Qed.

Lemma ca_ctelF cdecl : ctel_okF nq (ctel cdecl) -> context_assumptions cdecl.(cstr_args) = #|ctel cdecl|.
Proof. intros h. rewrite <- (ctelF_ca nq _ h). unfold ctel. now rewrite context_assumptions_rev. Qed.

Lemma skipn_mid (q1 : list ZFSet) Pv q2 : #|q1| = p1 -> skipn p1 (q1 ++ Pv :: q2) = Pv :: q2.
Proof. intros h. exact (proj2 (firstn_skipn_appT q1 (Pv :: q2) p1 (eq_sym h))). Qed.

Lemma penvF_eq g w q1 Pv q2 : #|q1| = p1 -> #|q2| = nq ->
  forall i, penv g w mdecl (q1 ++ Pv :: q2) i ≡ upd (γF q1 q2) nq Pv i.
Proof.
  intros h1 h2 i. unfold penv. rewrite hpt.
  refine (trans (tenv_app g w Q1 (dP :: Q2) junk _ i) _).
  rewrite (ftel_ca 0 Q1 hQ1) hQ1l (skipn_mid q1 Pv q2 h1). cbn [tenv]. rewrite hdP. cbn [hd tl].
  rewrite (tenv_prefix g w 0 Q1 junk q1 (Pv :: q2) hQ1 (eq_trans h1 (eq_sym hQ1l))).
  refine (trans (tenv_free kn mdecl g w 0 Q2 _ q2 hQ2 (eq_trans h2 (eq_sym hQ2l)) i) _).
  refine (trans (pushl_ext q2 _ (upd (scons ∅ (pushl q1 junk)) 0 Pv) _ i) _).
  { intros [|j]; [exact (sym (upd_eq _ _ _))|].
    refine (trans _ (sym (upd_neq _ 0 Pv (S j) eq_refl))). cbn [scons].
    exact (tenv_free kn mdecl g w 0 Q1 junk q1 hQ1 (eq_trans h1 (eq_sym hQ1l)) j). }
  refine (trans (pushl_upd q2 _ 0 Pv i) _). rewrite Nat.add_0_r h2. reflexivity.
Qed.

(** Run 266: the container fields agree with the interpretation of the
    block at a family [R] when the family part of the tuple is [Pv]. *)
Context (hCag : forall R w Pv Z, (forall c, Z (cX c) ≡ Fof upc Pv c) -> forall k t γ γ', cfb k t = true ->
  (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ Pv -> CF w Z γ k t ≡ interp (gV gb kn mdecl R) w γ' t).

Section AgreeF.
Context (R : vfam) (w : valuation) (Pv : ZFSet) (q1 : list ZFSet) (Z : ZFSet -> ZFSet)
  (hX : forall c, Z (cX c) ≡ Fof upc Pv c).

Lemma FTF_in (hin : forall j' idx', firstn p1 idx' ≡ q1 -> leS p1 #|idx'| ->
    Z (cY (AC.fcode j' idx')) ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx'))
  k t γ γ' x : kind_okF k t -> (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ Pv ->
  map (interp gb w γ) (qv k p1) ≡ q1 ->
  x ∈ FTF w Z γ k t -> x ∈ interp (gV gb kn mdecl R) w γ' t.
Proof.
  intros hk hd hP hq hx. unfold FTF, kind_okF in *. destruct (fview k t) as [l|] eqn:hf.
  - apply Nat.eqb_eq in hk. have hl := fview_free k t l hf.
    refine (transpS (fun s => x ∈ s) (sym (fview_interp k t l _ w γ' hf)) _).
    have e1 := map_IR kn mdecl _ _ _ _ k l γ γ' (IR_gV gb kn mdecl R w) hl hd.
    refine (transpS (fun s => x ∈ s) (fequal2 appN (sym hP) e1) _).
    refine (transpS (fun s => x ∈ s) (fequal (appN Pv) (hpc _ (eq_trans (length_map _ _) hk))) _).
    exact (transpS (fun s => x ∈ s) (hX _) hx).
  - destruct (rviewF k t) as [[j' lc]|] eqn:hr.
    + have hlen := rviewF_len k t j' lc hr.
      destruct (rviewF_inv k t j' lc hr) as [ind [l [-> [hm [hj [el [eq hl]]]]]]].
      apply ZFincomp in hx. destruct hx as [hb hz].
      assert (hq' : firstn p1 (map (interp gb w γ) lc) ≡ q1).
      { rewrite firstn_map eq. exact hq. }
      have hlen' : p1 <= #|map (interp gb w γ) lc| by (rewrite length_map; exact hlen).
      have h := hin j' (map (interp gb w γ) lc) hq' (le_leS _ _ hlen') x hz.
      cbn [interp]. rewrite (gV_ind_kn gb kn mdecl R ind ai w _ hm) hj el map_ins.
      refine (transpS (fun a => x ∈ fib (bbnd mdecl (wa w)) (R (wa w)) j' a) _ h).
      have e1 := map_IR kn mdecl _ _ _ _ k lc γ γ' (IR_gV gb kn mdecl R w) hl hd.
      exact (fequal2 (fun L a => firstn p1 L ++ a :: skipn p1 L) e1 (sym hP)).
    + destruct (cfb k t) eqn:hb; [exact (transpS (fun s => x ∈ s) (hCag R w Pv Z hX k t γ γ' hb hd hP) hx)|].
      rewrite Bool.orb_false_r in hk.
      exact (transpS (fun s => x ∈ s) (IR_gV gb kn mdecl R w k t γ γ' hk hd) hx).
Qed.

Lemma FTF_out (hout : forall j' idx', firstn p1 idx' ≡ q1 -> leS p1 #|idx'| ->
    fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx') ⊂ Z (cY (AC.fcode j' idx')))
  k t γ γ' x : kind_okF k t -> (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ Pv ->
  map (interp gb w γ) (qv k p1) ≡ q1 ->
  x ∈ interp (gV gb kn mdecl R) w γ' t -> x ∈ FTF w Z γ k t.
Proof.
  intros hk hd hP hq hx. unfold FTF, kind_okF in *. destruct (fview k t) as [l|] eqn:hf.
  - apply Nat.eqb_eq in hk. have hl := fview_free k t l hf.
    apply (transpS (fun s => x ∈ s) (fview_interp k t l _ w γ' hf)) in hx.
    have e1 := map_IR kn mdecl _ _ _ _ k l γ γ' (IR_gV gb kn mdecl R w) hl hd.
    apply (transpS (fun s => x ∈ s) (fequal2 appN hP (sym e1))) in hx.
    apply (transpS (fun s => x ∈ s) (fequal (appN Pv) (sym (hpc _ (eq_trans (length_map _ _) hk))))) in hx.
    exact (transpS (fun s => x ∈ s) (sym (hX _)) hx).
  - destruct (rviewF k t) as [[j' lc]|] eqn:hr.
    + have hlen := rviewF_len k t j' lc hr.
      destruct (rviewF_inv k t j' lc hr) as [ind [l [-> [hm [hj [el [eq hl]]]]]]].
      assert (hq' : firstn p1 (map (interp gb w γ) lc) ≡ q1).
      { rewrite firstn_map eq. exact hq. }
      have hlen' : p1 <= #|map (interp gb w γ) lc| by (rewrite length_map; exact hlen).
      cbn [interp] in hx. rewrite (gV_ind_kn gb kn mdecl R ind ai w _ hm) hj el map_ins in hx.
      have e1 := map_IR kn mdecl _ _ _ _ k lc γ γ' (IR_gV gb kn mdecl R w) hl hd.
      assert (hx' : x ∈ fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv (map (interp gb w γ) lc))).
      { refine (transpS (fun a => x ∈ fib (bbnd mdecl (wa w)) (R (wa w)) j' a) _ hx).
        exact (fequal2 (fun L a => firstn p1 L ++ a :: skipn p1 L) (sym e1) hP). }
      apply ZFincomp. split; [have hx2 := hx'; apply ZFincomp in hx2; exact (fstS hx2)|].
      exact (hout j' _ hq' (le_leS _ _ hlen') x hx').
    + destruct (cfb k t) eqn:hb; [exact (transpS (fun s => x ∈ s) (sym (hCag R w Pv Z hX k t γ γ' hb hd hP)) hx)|].
      rewrite Bool.orb_false_r in hk.
      exact (transpS (fun s => x ∈ s) (IR_Vg gb kn mdecl R w k t γ' γ hk (fun i hi => sym (hd i hi))) hx).
Qed.

Lemma TSF_in (hin : forall j' idx', firstn p1 idx' ≡ q1 -> leS p1 #|idx'| ->
    Z (cY (AC.fcode j' idx')) ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx'))
  T k γ γ' cidx iv z : ctel_okF k T -> forallb (ft (k + #|T|)) cidx ->
  (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ Pv -> map (interp gb w γ) (qv k p1) ≡ q1 ->
  z ∈ TSF w Z γ k T cidx iv ->
  exS (list ZFSet) (fun bs => z ≡ enc bs ∧ #|bs| ≡ #|T| ∧ tsat (gV gb kn mdecl R) w T γ' bs ∧
    map (interp (gV gb kn mdecl R) w (tenv (gV gb kn mdecl R) w T γ' bs)) cidx ≡ iv).
Proof.
  induction T as [|d T IH] in k, γ, γ', z |- *; cbn; intros hT hc hd hP hq hz.
  - apply ZFincomp in hz. destruct hz as [hz e]. apply inSetSingl in hz.
    exists []. split; [exact hz|split; [reflexivity|split; [exact ttS|]]].
    rewrite Nat.add_0_r in hc. exact (trans (sym (map_IR kn mdecl _ _ _ _ k cidx γ γ' (IR_gV gb kn mdecl R w) hc hd)) e).
  - andb3 hT hb hk hT. destruct (decl_body d) eqn:hdb; [discriminate|].
    destruct (AC.dpairs_eta _ _ _ hz) as [h1 [h2 ez]].
    rewrite Nat.add_succ_r -Nat.add_succ_l in hc.
    assert (hq' : map (interp gb w (scons (pfst z) γ)) (qv (S k) p1) ≡ q1) by (rewrite qv_scons; exact hq).
    destruct (IH (S k) _ _ _ hT hc (scons_slot _ _ _ _ hd) hP hq' h2) as [bs [e1 [e2 [e3 e4]]]].
    exists (pfst z :: bs). split; [|split; [|split]].
    + exact (trans ez (fequal (fun b => ⟨ pfst z ; b ⟩) e1)).
    + exact (fequal S e2).
    + try rewrite hdb. split; [exact (FTF_in hin k _ γ γ' _ hk hd hP hq h1)|exact e3].
    + cbn. try rewrite hdb. exact e4.
Qed.

Lemma TSF_out (hout : forall j' idx', firstn p1 idx' ≡ q1 -> leS p1 #|idx'| ->
    fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx') ⊂ Z (cY (AC.fcode j' idx')))
  T k γ γ' cidx iv bs : ctel_okF k T -> forallb (ft (k + #|T|)) cidx ->
  (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ Pv -> map (interp gb w γ) (qv k p1) ≡ q1 ->
  #|bs| ≡ #|T| -> tsat (gV gb kn mdecl R) w T γ' bs ->
  map (interp (gV gb kn mdecl R) w (tenv (gV gb kn mdecl R) w T γ' bs)) cidx ≡ iv ->
  enc bs ∈ TSF w Z γ k T cidx iv.
Proof.
  induction T as [|d T IH] in k, γ, γ', bs |- *; cbn; intros hT hc hd hP hq hl hs he.
  - destruct bs as [|b bs]; [|discriminate (nat_eqS_eq _ _ hl)]. cbn. apply ZFincomp.
    split; [apply inSetSingl; reflexivity|].
    rewrite Nat.add_0_r in hc. exact (trans (map_IR kn mdecl _ _ _ _ k cidx γ γ' (IR_gV gb kn mdecl R w) hc hd) he).
  - andb3 hT hb hk hT. destruct (decl_body d) eqn:hdb; [discriminate|].
    destruct bs as [|b bs]; [discriminate (nat_eqS_eq _ _ hl)|]. cbn in hs, he |- *. try rewrite hdb in hs he.
    destruct hs as [h1 h2]. rewrite Nat.add_succ_r -Nat.add_succ_l in hc.
    apply AC.dpairs_intro; [exact (FTF_out hout k _ γ γ' _ hk hd hP hq h1)|].
    assert (hq' : map (interp gb w (scons b γ)) (qv (S k) p1) ≡ q1) by (rewrite qv_scons; exact hq).
    refine (IH (S k) _ _ bs hT hc (scons_slot _ _ _ _ hd) hP hq' _ h2 he).
    have e := nat_eqS_eq _ _ hl. injection e as e. now rewrite e.
Qed.

End AgreeF.


(** The side condition on the family argument, given the first [p1]
    parameters. *)
(** The prefix [q1] read as [p1] values, as [tsat] reads it: its first
    [p1] entries, padded with [∅]. *)
Definition padF (q : list ZFSet) : list ZFSet := firstn p1 q ++ repeat ∅ (p1 - #|q|).

Lemma padF_id q : #|q| = p1 -> padF q = q.
Proof. intros h. unfold padF. rewrite firstn_all2; [lia|]. rewrite h Nat.sub_diag app_nil_r. reflexivity. Qed.

Definition PokF (w : valuation) (q1 : list ZFSet) (Pv : ZFSet) : SProp :=
  tsat gb w Q1 junk q1 ∧ Pv ∈ interp gb w (pushl (padF q1) junk) dP.(decl_type).

Lemma len_q1 (idx : list ZFSet) : p1 <= #|idx| -> #|firstn p1 idx| = #|Q1|.
Proof. intros h. rewrite length_firstn hQ1l. lia. Qed.

Lemma len_rmF (args : list ZFSet) : S p1 <= #|args| -> p1 <= #|rmF p1 args|.
Proof. intros h. unfold rmF. rewrite length_app length_firstn length_skipn. lia. Qed.

Lemma ΘF_in R w j Pv idx x Y : leS p1 #|idx| -> PokF w (firstn p1 idx) Pv ->
  (forall j' idx', firstn p1 idx' ≡ firstn p1 idx -> leS p1 #|idx'| ->
     Y (AC.fcode j' idx') ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx')) ->
  x ∈ ΘF w (Fof upc Pv) Y (AC.fcode j idx) -> blockΨ gb kn mdecl R w j (insF p1 Pv idx) x.
Proof.
  intros hle hPok hin hx. have hle0 := leS_le _ _ hle. unfold ΘF, jΘ, ΦF in hx.
  destruct (AC.in_union_list_mapi_inv _ _ 0 x hx) as [j1 hj1]. unfold AC.at_nth in hj1.
  destruct (nth_error (ind_bodies mdecl) j1) as [idecl|] eqn:hb; [|destruct hj1].
  apply ZFincomp in hj1. destruct hj1 as [hc htag].
  unfold AC.fcode in htag, hc.
  assert (ej : j = j1) by exact (nat_eqS_eq _ _ (tag_inj _ _ (trans (sym (pfst_pair _ _)) htag))). subst j1.
  apply (transpS (fun s => x ∈ CBF w idecl s _) (psnd_pair _ _)) in hc.
  unfold CBF in hc. destruct (AC.in_tagsum _ _ _ _ hc) as [k hk]. unfold AC.at_nth in hk.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hck; [|destruct hk].
  destruct hk as [hpf [hps hxe]].
  unfold CFF, q1of, q2of, ivof in hps. apply ZFincomp in hps. destruct hps as [hts [hidx hGq]].
  assert (eid : dec (LbF idecl) (enc idx) ≡ idx) by exact (sym (AC.enc_inj_any _ _ hidx)).
  have hlen : #|idx| = LbF idecl.
  { rewrite <- (list_eqS_len _ _ eid). apply length_dec. }
  apply (transpS (fun l => psnd x ∈ TSF w (jn (Fof upc Pv) Y) (γF (firstn p1 l) (firstn nq (skipn p1 l))) nq
    (ctel cdecl) cdecl.(cstr_indices) (skipn nq (skipn p1 l))) eid) in hts.
  apply (transpS (fun l => GqF w (firstn p1 l) (firstn nq (skipn p1 l))) eid) in hGq.
  destruct (ctor_okPF j idecl k cdecl hb hck) as [hnprop [hproj [hct [hci hcl]]]].
  have h1 : #|firstn p1 idx| = p1 by (rewrite length_firstn; lia).
  have h2 : #|firstn nq (skipn p1 idx)| = nq by (rewrite length_firstn length_skipn; unfold LbF in hlen; lia).
  assert (hinZ : forall j' idx', firstn p1 idx' ≡ firstn p1 idx -> leS p1 #|idx'| ->
     jn (Fof upc Pv) Y (cY (AC.fcode j' idx')) ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx')).
  { intros j' idx' e l z hz. apply (hin j' idx' e l). exact (transpS (fun A => z ∈ A) (jn_Y _ _ _) hz). }
  assert (hq : map (interp gb w (γF (firstn p1 idx) (firstn nq (skipn p1 idx)))) (qv nq p1) ≡ firstn p1 idx).
  { rewrite (γF_qv gb w _ _ h1 h2). reflexivity. }
  destruct (TSF_in R w Pv (firstn p1 idx) (jn (Fof upc Pv) Y) (fun c => jn_X _ _ c) hinZ (ctel cdecl) nq
    (γF (firstn p1 idx) (firstn nq (skipn p1 idx))) (upd (γF (firstn p1 idx) (firstn nq (skipn p1 idx))) nq Pv)
    cdecl.(cstr_indices) (skipn nq (skipn p1 idx)) (psnd x) hct hci
    (fun i hi => sym (upd_neq _ _ _ _ hi)) (upd_eq _ _ _) hq hts) as [bs [ex [ebl [hsat hind]]]].
  have hl1 : #|firstn p1 idx| = #|Q1| by (rewrite h1; exact (eq_sym hQ1l)).
  destruct (ins_split Pv idx hle0) as [ef es].
  unfold blockΨ. rewrite hb hnp. split; [|split; [|split]].
  - rewrite length_ins. assert (e : (p1 + S nq <=? S #|idx|) = true) by (apply Nat.leb_le; unfold LbF in hlen; lia).
    rewrite e. exact ttS.
  - rewrite ef hpt. apply (sndS (tsat_app (gV gb kn mdecl R) w Q1 (dP :: Q2) junk _)). split.
    + rewrite (tsat_prefix _ _ 0 Q1 junk (firstn p1 idx) _ hQ1 hl1).
      exact (tsat_IR kn mdecl gb w (gV gb kn mdecl R) w 0 Q1 junk junk _ (IR_gV gb kn mdecl R w) hQ1
        (fun _ _ => eqS_refl _) (fstS hGq)).
    + rewrite (ftel_ca 0 Q1 hQ1) hQ1l (skipn_mid _ Pv _ h1) (tenv_prefix _ _ 0 Q1 junk (firstn p1 idx) _ hQ1 hl1).
      cbn [tsat]. rewrite hdP. cbn [hd tl]. split.
      * refine (transpS (fun A => Pv ∈ A) (interp_ext _ _ _ _ _ (fun n => sym (tenv_free kn mdecl _ w 0 Q1 junk _ hQ1 hl1 n))) _).
        refine (transpS (fun A => Pv ∈ A) (interp_genv_noocc gb (gV gb kn mdecl R) w _ _ kn (fun _ _ _ => eqS_refl _) (gb_gV_agree gb kn mdecl R) hPkn) _).
        have hP2 : Pv ∈ interp gb w (pushl (padF (firstn p1 idx)) junk) dP.(decl_type) := sndS hPok.
        rewrite (padF_id _ (eq_trans hl1 hQ1l)) in hP2. exact hP2.
      * refine (tsat_IR kn mdecl gb w (gV gb kn mdecl R) w 0 Q2 _ _ _ (IR_gV gb kn mdecl R w) hQ2 _ (sndS hGq)).
        intros [|i] hi; [discriminate|]. cbn [scons]. exact (sym (tenv_free kn mdecl _ w 0 Q1 junk _ hQ1 hl1 i)).
  - apply (in_ind_sem_v (gV gb kn mdecl R) mdecl idecl w (insF p1 Pv idx) x). rewrite hnp ef es.
    apply (exS_intro _ _ k). apply (exS_intro _ _ bs). split.
    + unfold ctor_val. rewrite hnprop. exact (trans hxe (fequal (fun e => ⟨ tag k ; e ⟩) ex)).
    + unfold ctor_fits. rewrite hck. split; [|split].
      * rewrite (ca_ctelF cdecl hct). exact ebl.
      * exact (tsat_ext (gV gb kn mdecl R) w _ _ _ bs (fun i => sym (penvF_eq _ w _ Pv _ h1 h2 i)) hsat).
      * unfold cindices. refine (trans (map_interp_ext _ _ _ _ _ _) hind).
        apply tenv_ext. exact (penvF_eq _ w _ Pv _ h1 h2).
  - unfold projs_ok. rewrite hnprop hproj. intros [|i] pdecl h; discriminate.
Qed.


Lemma ΘF_out R w j Pv idx x Y : leS p1 #|idx| -> PokF w (firstn p1 idx) Pv ->
  (forall j' idx', firstn p1 idx' ≡ firstn p1 idx -> leS p1 #|idx'| ->
     fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx') ⊂ Y (AC.fcode j' idx')) ->
  blockΨ gb kn mdecl R w j (insF p1 Pv idx) x -> x ∈ ΘF w (Fof upc Pv) Y (AC.fcode j idx).
Proof.
  intros hle hPok hout h. have hle0 := leS_le _ _ hle. unfold blockΨ in h.
  destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hb; [|destruct h].
  destruct h as [hle' [hpar [hsem _]]].
  destruct (in_ind_sem_v (gV gb kn mdecl R) mdecl idecl w (insF p1 Pv idx) x) as [hi _]. apply hi in hsem. clear hi.
  destruct (ins_split Pv idx hle0) as [ef es].
  rewrite hnp ef es in hsem. rewrite hnp ef in hpar.
  destruct hsem as [k [bs [hxv hfit]]]. unfold ctor_fits in hfit.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hck; [|destruct hfit].
  destruct hfit as [hbl [hsat hci]].
  destruct (ctor_okPF j idecl k cdecl hb hck) as [hnprop [hproj [hct [hcf hcl]]]].
  have hle1 : p1 + S nq <= S #|idx|.
  { have := leS_le _ _ (hle' : leS _ _). rewrite hnp length_ins. lia. }
  have h1 : #|firstn p1 idx| = p1 by (rewrite length_firstn; lia).
  have h2 : #|firstn nq (skipn p1 idx)| = nq by (rewrite length_firstn length_skipn; lia).
  have hl1 : #|firstn p1 idx| = #|Q1| by (rewrite h1; exact (eq_sym hQ1l)).
  have hlen : #|idx| = LbF idecl.
  { have e := list_eqS_len _ _ hci. unfold cindices in e. rewrite length_map !length_skipn in e.
    unfold LbF. lia. }
  assert (eid : dec (LbF idecl) (enc idx) ≡ idx) by (rewrite <- hlen; apply dec_enc).
  rewrite hpt in hpar. apply (fstS (tsat_app _ _ Q1 (dP :: Q2) junk _)) in hpar. destruct hpar as [_ hrest].
  rewrite (ftel_ca 0 Q1 hQ1) hQ1l (skipn_mid _ Pv _ h1) (tenv_prefix _ _ 0 Q1 junk (firstn p1 idx) _ hQ1 hl1) in hrest.
  cbn [tsat] in hrest. rewrite hdP in hrest. cbn [hd tl] in hrest. destruct hrest as [_ hq2].
  assert (hq2' : tsat gb w Q2 (scons ∅ (pushl (firstn p1 idx) junk)) (firstn nq (skipn p1 idx))).
  { refine (tsat_IR kn mdecl (gV gb kn mdecl R) w gb w 0 Q2 _ _ _ (IR_Vg gb kn mdecl R w) hQ2 _ hq2).
    intros [|i] hi; [discriminate|]. cbn [scons]. exact (tenv_free kn mdecl _ w 0 Q1 junk _ hQ1 hl1 i). }
  unfold ΘF, jΘ, ΦF. apply (in_union_list_mapi_rec _ _ j idecl x 0 hb).
  apply ZFincomp. unfold AC.fcode. split; [|exact (pfst_pair _ _)].
  apply (transpS (fun s => x ∈ CBF w idecl s (jn (Fof upc Pv) Y)) (sym (psnd_pair _ _))).
  apply (transpS (fun y => y ∈ CBF w idecl (enc idx) (jn (Fof upc Pv) Y)) (sym hxv)).
  unfold ctor_val. rewrite hnprop. unfold CBF.
  apply (AC.tagsum_intro _ _ _ k cdecl _ hck). unfold CFF, q1of, q2of, ivof.
  apply (transpS (fun l => enc bs ∈ { e ϵ TSF w (jn (Fof upc Pv) Y) (γF (firstn p1 l) (firstn nq (skipn p1 l))) nq
    (ctel cdecl) cdecl.(cstr_indices) (skipn nq (skipn p1 l)) ∣ enc idx ≡ enc l ∧ GqF w (firstn p1 l) (firstn nq (skipn p1 l)) }) (sym eid)).
  apply ZFincomp. split; [|split; [reflexivity|split; [exact (fstS hPok)|exact hq2']]].
  assert (houtZ : forall j' idx', firstn p1 idx' ≡ firstn p1 idx -> leS p1 #|idx'| ->
     fib (bbnd mdecl (wa w)) (R (wa w)) j' (insF p1 Pv idx') ⊂ jn (Fof upc Pv) Y (cY (AC.fcode j' idx'))).
  { intros j' idx' e l z hz. exact (transpS (fun A => z ∈ A) (sym (jn_Y _ _ _)) (hout j' idx' e l z hz)). }
  assert (hq : map (interp gb w (γF (firstn p1 idx) (firstn nq (skipn p1 idx)))) (qv nq p1) ≡ firstn p1 idx).
  { rewrite (γF_qv gb w _ _ h1 h2). reflexivity. }
  refine (TSF_out R w Pv (firstn p1 idx) (jn (Fof upc Pv) Y) (fun c => jn_X _ _ c) houtZ (ctel cdecl) nq
    (γF (firstn p1 idx) (firstn nq (skipn p1 idx))) (upd (γF (firstn p1 idx) (firstn nq (skipn p1 idx))) nq Pv)
    cdecl.(cstr_indices) (skipn nq (skipn p1 idx)) bs hct hcf
    (fun i hi => sym (upd_neq _ _ _ _ hi)) (upd_eq _ _ _) hq _ _ _).
  - rewrite <- (ca_ctelF cdecl hct). exact hbl.
  - exact (tsat_ext (gV gb kn mdecl R) w _ _ _ bs (penvF_eq _ w _ Pv _ h1 h2) hsat).
  - unfold cindices in hci. refine (trans (map_interp_ext _ _ _ _ _ _) hci).
    apply tenv_ext. intros i. exact (sym (penvF_eq _ w _ Pv _ h1 h2 i)).
Qed.

Lemma ΘF_shape R w j args x : blockΨ gb kn mdecl R w j args x ->
  leS (S p1) #|args| ∧ PokF w (firstn p1 args) (nth p1 args ∅).
Proof.
  intros h. unfold blockΨ in h.
  destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|destruct h].
  destruct h as [hle [hpar _]]. have hl0 := leS_le _ _ (hle : leS _ _). rewrite hnp in hl0.
  have hl : S p1 <= #|args| by lia.
  split; [exact (le_leS _ _ hl)|].
  have hidx := len_rmF args hl.
  have e := ins_rm p1 args hl.
  have hl1 : #|firstn p1 (rmF p1 args)| = #|Q1| by (rewrite length_firstn hQ1l; lia).
  have h1 : #|firstn p1 (rmF p1 args)| = p1 by (rewrite length_firstn; lia).
  have ef1 : firstn p1 (rmF p1 args) = firstn p1 args.
  { rewrite <- e at 2. exact (eq_sym (firstn_insF p1 _ _ hidx)). }
  rewrite <- e in hpar. rewrite hnp (proj1 (ins_split _ _ hidx)) hpt in hpar.
  apply (fstS (tsat_app _ _ Q1 (dP :: Q2) junk _)) in hpar. destruct hpar as [hq1 hrest].
  rewrite (tsat_prefix _ _ 0 Q1 junk _ _ hQ1 hl1) in hq1.
  rewrite (ftel_ca 0 Q1 hQ1) hQ1l (skipn_mid _ _ _ h1) (tenv_prefix _ _ 0 Q1 junk _ _ hQ1 hl1) in hrest.
  cbn [tsat] in hrest. rewrite hdP in hrest. cbn [hd tl] in hrest. destruct hrest as [hP _].
  rewrite <- ef1. split.
  - exact (tsat_IR kn mdecl (gV gb kn mdecl R) w gb w 0 Q1 junk junk _ (IR_Vg gb kn mdecl R w) hQ1
      (fun _ _ => eqS_refl _) hq1).
  - rewrite (padF_id _ (eq_trans hl1 hQ1l)).
    refine (transpS (fun A => _ ∈ A) (interp_genv_noocc (gV gb kn mdecl R) gb w _ _ kn (fun _ _ _ => eqS_refl _) (gV_gb_agree gb kn mdecl R) hPkn) _).
    exact (transpS (fun A => _ ∈ A) (interp_ext _ _ _ _ _ (tenv_free kn mdecl _ w 0 Q1 junk _ hQ1 hl1)) hP).
Qed.


(** *** Valuation invariance *)

Section ValuationF.
Context (w w' : valuation) (hIR : IR kn mdecl gb w gb w') (hbb : forall j, bbnd mdecl (wa w) j = bbnd mdecl (wa w') j)
  (hCIR : forall Z γ k t, cfb k t = true -> CF w Z γ k t ≡ CF w' Z γ k t).

Lemma FTF_IR Z γ k t : kind_okF k t -> FTF w Z γ k t ≡ FTF w' Z γ k t.
Proof.
  intros hk. unfold FTF, kind_okF in *. destruct (fview k t) as [l|] eqn:hf.
  - exact (fequal (fun l' => Z (cX (pc l'))) (map_IR _ _ _ _ _ _ k l γ γ hIR (fview_free _ _ _ hf) (fun _ _ => eqS_refl _))).
  - destruct (rviewF k t) as [[j' l]|] eqn:hr.
    + rewrite hbb. apply comp_ext; [reflexivity| |]; intros a ha.
      * exact (transpS (fun l' => a ∈ Z (cY (AC.fcode j' l'))) (map_IR _ _ _ _ _ _ k l γ γ hIR (rviewF_free _ _ _ _ hr) (fun _ _ => eqS_refl _)) ha).
      * exact (transpS (fun l' => a ∈ Z (cY (AC.fcode j' l'))) (sym (map_IR _ _ _ _ _ _ k l γ γ hIR (rviewF_free _ _ _ _ hr) (fun _ _ => eqS_refl _))) ha).
    + destruct (cfb k t) eqn:hb; [exact (hCIR Z γ k t hb)|].
      rewrite Bool.orb_false_r in hk.
      exact (hIR k t γ γ hk (fun _ _ => eqS_refl _)).
Qed.

Lemma TSF_IR Z γ k T cidx iv : ctel_okF k T -> forallb (ft (k + #|T|)) cidx ->
  TSF w Z γ k T cidx iv ≡ TSF w' Z γ k T cidx iv.
Proof.
  induction T as [|d T IH] in k, γ |- *; cbn; intros hT hc.
  - rewrite Nat.add_0_r in hc. have e := map_IR _ _ _ _ _ _ k cidx γ γ hIR hc (fun _ _ => eqS_refl _).
    apply comp_ext; [reflexivity| |]; intros x hx.
    + exact (trans (sym e) hx).
    + exact (trans e hx).
  - andb3 hT hb hk hT. apply dpairs_ext; [exact (FTF_IR Z γ k _ hk)|].
    intros a. apply IH; [exact hT|]. now rewrite Nat.add_succ_r -Nat.add_succ_l in hc.
Qed.

Lemma GqF_IR q1 q2 : GqF w q1 q2 -> GqF w' q1 q2.
Proof.
  intros [h1 h2]. split.
  - exact (tsat_IR kn mdecl gb w gb w' 0 Q1 _ _ q1 hIR hQ1 (fun _ _ => eqS_refl _) h1).
  - exact (tsat_IR kn mdecl gb w gb w' 0 Q2 _ _ q2 hIR hQ2 (fun _ _ => eqS_refl _) h2).
Qed.
End ValuationF.

Lemma ΦF_IR w w' : IR kn mdecl gb w gb w' -> (forall j, bbnd mdecl (wa w) j = bbnd mdecl (wa w') j) ->
  (forall Z γ k t, cfb k t = true -> CF w Z γ k t ≡ CF w' Z γ k t) ->
  forall Z c, ΦF w Z c ≡ ΦF w' Z c.
Proof.
  intros h hb hC Z c. have h' := IR_sym _ _ _ _ _ _ h.
  have hb' : forall j, bbnd mdecl (wa w') j = bbnd mdecl (wa w) j by (intros j; exact (eq_sym (hb j))).
  unfold ΦF. apply union_list_mapi_ext_nth. intros j idecl hj. cbn.
  apply comp_ext; [|intros x hx; exact hx|intros x hx; exact hx].
  unfold CBF, AC.tagsum. apply union_list_mapi_ext_nth. intros k cdecl hk. cbn.
  destruct (ctor_okPF j idecl k cdecl hj hk) as [_ [_ [hct [hci _]]]].
  apply (fequal (fun A => repl A _)). unfold CFF.
  apply comp_ext; [exact (TSF_IR w w' h hb hC _ _ _ _ _ _ hct hci)| |]; intros x [e1 e2]; split; try exact e1.
  - exact (GqF_IR w w' h _ _ e2).
  - exact (GqF_IR w' w h' _ _ e2).
Qed.

Context (hg : genv_ok gb) (hPu : (dP.(decl_type))@[ai] == dP.(decl_type) = true).
(** Run 266: the container fields are invariant under agreement and at the abstract instance. *)
Context (hCv : forall w w', vagree w w' -> forall Z γ k t, cfb k t = true -> CF w Z γ k t ≡ CF w' Z γ k t)
  (hCwa : forall w Z γ k t, cfb k t = true -> CF (wa w) Z γ k t ≡ CF w Z γ k t).

Lemma ΘF_vagree w w' : vagree w w' -> forall X Y c, ΘF w X Y c ≡ ΘF w' X Y c.
Proof.
  intros hv X Y c. apply ΦF_IR; [exact (IR_vagree gb kn mdecl hg w w' hv)| |exact (hCv w w' hv)].
  intros j. apply bbnd_vagree. exact (vagree_subst _ _ _ hv).
Qed.

Lemma ΘF_wa w : forall X Y c, ΘF (wa w) X Y c ≡ ΘF w X Y c.
Proof.
  intros X Y c. apply ΦF_IR; [exact (IR_wa gb kn mdecl hg w)| |exact (hCwa w)].
  intros j. apply bbnd_vagree. exact (wa_wa mdecl w).
Qed.

Lemma PokF_inv w w' q Pv : vagree w w' -> PokF w q Pv -> PokF w' q Pv.
Proof.
  intros hv [h1 h2]. split.
  - exact (tsat_IR kn mdecl gb w gb w' 0 Q1 _ _ q (IR_vagree gb kn mdecl hg w w' hv) hQ1 (fun _ _ => eqS_refl _) h1).
  - exact (transpS (fun A => Pv ∈ A) (interp_agree gb w w' _ _ hg hv) h2).
Qed.

Lemma PokF_wa w q Pv : PokF w q Pv -> PokF (wa w) q Pv.
Proof.
  intros [h1 h2]. split.
  - exact (tsat_IR kn mdecl gb w gb (wa w) 0 Q1 _ _ q (IR_sym _ _ _ _ _ _ (IR_wa gb kn mdecl hg w)) hQ1 (fun _ _ => eqS_refl _) h1).
  - refine (transpS (fun A => Pv ∈ A) (interp_subst_instance gb w ai _ _ hg) _).
    destruct (eqb_spec (dP.(decl_type)@[ai]) dP.(decl_type)) as [e|]; [|discriminate].
    rewrite e. exact h2.
Qed.


(** *** Smallness *)

Context (H : valuation -> Prop) (hH : gclosed H) (nw : valuation -> nat)
  (hlvl : forall w j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = nw w)
  (hfs : forall w j idecl k cdecl i d γ, H w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     fview (nq + i) d.(decl_type) = None -> rviewF (nq + i) d.(decl_type) = None ->
     cfb (nq + i) d.(decl_type) = false ->
     (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ d.(decl_type) ∈ 𝕍 (nw w))
  (hCs : forall w Z γ k t, H w -> AC.TSp (nw w) Z -> (forall i, γ i ∈ 𝕍 (nw w)) -> cfb k t = true ->
     CF w Z γ k t ∈ 𝕍 (nw w))
  (hqs : forall w q1 q2, H w -> #|q1| = p1 -> #|q2| = nq -> GqF w q1 q2 -> forall i, γF q1 q2 i ∈ 𝕍 (nw w)).

Lemma TSF_small w Z γ k T cidx iv : H w -> AC.TSp (nw w) Z -> (forall i, γ i ∈ 𝕍 (nw w)) ->
  (forall i d γ, nth_error T i = Some d -> fview (k + i) d.(decl_type) = None ->
     rviewF (k + i) d.(decl_type) = None -> cfb (k + i) d.(decl_type) = false -> (forall m, γ m ∈ 𝕍 (nw w)) ->
     interp gb w γ d.(decl_type) ∈ 𝕍 (nw w)) ->
  TSF w Z γ k T cidx iv ∈ 𝕍 (nw w).
Proof.
  intros hw hZ. induction T as [|d T IH] in k, γ |- *; cbn; intros hγ hf.
  - apply comp_small. apply setSingl_sorting. apply empty_in_univ.
  - assert (hF : FTF w Z γ k (decl_type d) ∈ 𝕍 (nw w)).
    { unfold FTF. destruct (fview k (decl_type d)) as [l|] eqn:hv; [apply hZ|].
      destruct (rviewF k (decl_type d)) as [[j' l]|] eqn:hr.
      - refine (sub_in_univ _ _ _ _ (hZ _)). intros a ha. apply ZFincomp in ha. now destruct ha.
      - destruct (cfb k (decl_type d)) eqn:hb; [exact (hCs w Z γ k _ hw hZ hγ hb)|].
        apply (hf 0 d γ eq_refl); [now rewrite Nat.add_0_r|now rewrite Nat.add_0_r|now rewrite Nat.add_0_r|exact hγ]. }
    apply dpairs_in_univ; [exact hF|].
    intros a ha. apply IH.
    + intros [|i]; [exact (ZFuniv_trans _ _ _ ha hF)|exact (hγ i)].
    + intros i d' γ' hi hp hr hc hγ'. apply (hf (S i) d' γ' hi); [rewrite Nat.add_succ_r; exact hp|rewrite Nat.add_succ_r; exact hr|rewrite Nat.add_succ_r; exact hc|exact hγ'].
Qed.

Lemma ΦF_maps w : H w -> AC.Maps (nw w) (ΦF w).
Proof.
  intros hw Z hZ c. unfold ΦF. apply union_list_in_univ. apply all_in_mapi. intros j idecl hj. cbn.
  apply comp_small. unfold CBF, AC.tagsum. apply union_list_in_univ. apply all_in_mapi. intros k cdecl hk. cbn.
  assert (hCF : CFF w idecl (psnd c) cdecl Z ∈ 𝕍 (nw w)).
  { unfold CFF. apply comp_guard_small. intros [_ hG].
    apply TSF_small; [exact hw|exact hZ| |].
    - refine (hqs w _ _ hw _ _ hG).
      + unfold q1of. rewrite length_firstn length_dec. unfold LbF. lia.
      + unfold q2of. rewrite length_firstn length_skipn length_dec. unfold LbF. lia.
    - intros i d γ hi hp hr hc hγ. exact (hfs w j idecl k cdecl i d γ hw hj hk hi hp hr hc hγ). }
  apply repl_in_univ; [exact hCF|]. intros e he.
  exact (setMkPair_sorting (tag_in_univ _ _) (ZFuniv_trans _ _ _ he hCF)).
Qed.

Lemma ΘF_bnd w j idecl : nth_error mdecl.(ind_bodies) j = Some idecl -> 𝕍 (nw w) ⊂ bbnd mdecl w j.
Proof.
  intros hj x hx. unfold bbnd. rewrite hj. have hb := hbodies j idecl hj. unfold body_okF in hb.
  andb3 hb hp _h1 _h2. destruct (Sort.is_propositional (ind_sort idecl)); [discriminate|].
  rewrite (hlvl w j idecl hj). exact hx.
Qed.

(** *** The family container of a generic block *)

Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV gb kn mdecl R) w (gV gb kn mdecl R') w (ptel mdecl))
  (hmono : ctor_mono gb kn mdecl)
  (hΨ : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
          vfam_le (blockΨ gb kn mdecl R) (blockΨ gb kn mdecl S))
  (hinv_n : forall w w', vagree w w' -> nw w = nw w') (hwa_n : forall w, nw (wa w) = nw w)
  (hunpc : forall c, #|upc c| = m)
  (hPokF : forall w q Pv, H w -> PokF w q Pv -> AC.TSp (nw w) (Fof upc Pv))
  (hCA : forall w k t, H w -> cfb k t = true -> CA w k t ∈ 𝕍 (nw w))
  (hCacc : forall w, H w -> caccF (nw w) w).

Lemma FAF_small w k t : H w -> FAF w k t ∈ 𝕍 (nw w).
Proof.
  intros hw. unfold FAF. destruct (fview k t); [apply oneS_in_univ|].
  destruct (rviewF k t) as [[]|]; [apply oneS_in_univ|].
  destruct (cfb k t) eqn:hb; [exact (hCA w k t hw hb)|apply empty_in_univ].
Qed.

Lemma AU_small w : H w -> AU w ∈ 𝕍 (nw w).
Proof.
  intros hw. unfold AU. apply union_list_in_univ. apply all_in_mapi. intros j idecl _.
  apply union_list_in_univ. apply all_in_mapi. intros k cdecl _.
  apply union_list_in_univ. apply all_in_mapi. intros i d _. exact (FAF_small w _ _ hw).
Qed.

(** The bound of the block's paths. *)
Definition AUD w := AbigA (AU w) (Dm mdecl).

Lemma AUD_small w : H w -> AUD w ∈ 𝕍 (nw w).
Proof. intros hw. exact (AbigA_small _ _ _ (AU_small w hw)). Qed.

Lemma fib_lfp_famF w Pv j idx : H w ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ≡
  { x ϵ NwF upc nw ΘF w Pv (AC.fcode j idx) ∣ leS p1 #|idx| ∧ PokF w (firstn p1 idx) Pv }.
Proof.
  exact (fib_lfp_NestF gb kn mdecl hnpars hpar hmono hΨ p1 pc upc PokF H hH nw ΘF AUD AUD
    AUD_small
    (fun w => jB (BΦF w) (gΦF w) ∅)
    (fun w => jB (BΦF w) (gΦF w) oneS)
    (fun w => jg (gΦF w)) (fun w => jg (gΦF w))
    (fun w hw => jΘ_maps _ _ (ΦF_maps w hw)) (fun w hw => jΘ_acc _ _ _ _ _ (ΦF_acc _ w (hCacc w hw)))
    hPokF PokF_inv PokF_wa hinv_n (fun w w' hv X Y c _ _ => ΘF_vagree w w' hv X Y c)
    hwa_n (fun w X Y c _ _ => ΘF_wa w X Y c) ΘF_bnd ΘF_shape
    (fun R w j Pv idx x Y hl hP _ hin hx => ΘF_in R w j Pv idx x Y hl hP hin hx)
    (fun R w j Pv idx x Y hl hP _ hout hx => ΘF_out R w j Pv idx x Y hl hP hout hx) w Pv j idx).
Qed.

Lemma fib_lfp_small_famF w Pv j idx : H w ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ∈ 𝕍 (nw w).
Proof.
  intros hw. refine (transpS (fun A => A ∈ 𝕍 (nw w)) (sym (fib_lfp_famF w Pv j idx hw)) _).
  apply comp_guard_small. intros [_ hP].
  exact (NwF_small upc PokF H nw ΘF AUD AUD AUD_small _ _ _ _
    (fun w hw => jΘ_maps _ _ (ΦF_maps w hw)) (fun w hw => jΘ_acc _ _ _ _ _ (ΦF_acc _ w (hCacc w hw)))
    hPokF w _ Pv hw hP _).
Qed.

Context (Ds : valuation -> list ZFSet -> list ZFSet) (hDs : forall w idx, #|Ds w idx| = m)
  (Gidx : valuation -> list ZFSet -> SProp) (GG : valuation -> Prop) (hGH : forall w, GG w -> H w)
  (hG1 : forall w F idx, GG w -> AC.TSp (nw w) F -> Gidx w idx ->
     leS p1 #|idx| ∧ PokF w (firstn p1 idx) (lamN (Ds w idx) (fun l => F (pc l))))
  (hG2 : forall w F idx, AC.TSp (nw w) F -> leS p1 #|idx| ->
     PokF w (firstn p1 idx) (lamN (Ds w idx) (fun l => F (pc l))) -> Gidx w idx).

(** The family [ccompG] of a generic block: the block's inductive, with its family parameter at position
    [p1] instantiated by an [m]-ary abstraction over the domains [Ds], is a container in the family
    variable, under [GG]. *)
Definition ccompG_fam_gen (g : genv) ind j0 u v
  (heq : GG (subst_instance_valuation u v) -> forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  let w := subst_instance_valuation u v in
  ccompG (GG w) (nw w) (g.(g_ind) ind u v) (mkfamN p1 (Ds w) pc) :=
  ccompG_famN gb kn mdecl hnpars hpar hmono hΨ p1 pc upc PokF H hH nw ΘF AUD AUD
    AUD_small AUD_small
    (fun w => jB (BΦF w) (gΦF w) ∅)
    (fun w => jB (BΦF w) (gΦF w) oneS)
    (fun w => jg (gΦF w)) (fun w => jg (gΦF w))
    (fun w hw => jΘ_maps _ _ (ΦF_maps w hw)) (fun w hw => jΘ_acc _ _ _ _ _ (ΦF_acc _ w (hCacc w hw)))
    hPokF PokF_inv PokF_wa hinv_n (fun w w' hv X Y c _ _ => ΘF_vagree w w' hv X Y c)
    hwa_n (fun w X Y c _ _ => ΘF_wa w X Y c) ΘF_bnd ΘF_shape
    (fun R w j Pv idx x Y hl hP _ hin hx => ΘF_in R w j Pv idx x Y hl hP hin hx)
    (fun R w j Pv idx x Y hl hP _ hout hx => ΘF_out R w j Pv idx x Y hl hP hout hx)
    m hunpc Ds hDs Gidx GG hGH hG1 hG2 g ind j0 u v heq.

Definition ccomp_fam_gen (g : genv) ind j0 u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args)
  (hw : GG (subst_instance_valuation u v)) :
  let w := subst_instance_valuation u v in
  ccomp (nw w) (g.(g_ind) ind u v) (mkfamN p1 (Ds w) pc) :=
  ccomp_at (ccompG_fam_gen g ind j0 u v (fun _ => heq)) hw.

End GenF.

(** ** Container-field kinds (run 266)

    The interface a kind of field must meet for [GenF]: its boolean [kb], its
    value [kF] at a family part [Z], and its access data [kA]/[kB]/[kg]. *)
Record fkind_ok (gb : genv) (kn : kername) (mdecl : mutual_inductive_body) (upc : ZFSet -> list ZFSet)
  (H : valuation -> Prop) (nw : valuation -> nat) (kb : nat -> term -> bool)
  (kF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet)
  (kA : valuation -> nat -> term -> ZFSet) (kB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet)
  (kg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet) : SProp := {
  ko_acc : forall w, H w -> forall γ k t, kb k t = true ->
    AC.AccR (nw w) (fun Z => kF w Z γ k t) (kA w k t) (kB w γ k t) (kg w γ k t);
  ko_small : forall w Z γ k t, H w -> AC.TSp (nw w) Z -> kb k t = true -> kF w Z γ k t ∈ 𝕍 (nw w);
  ko_A : forall w k t, H w -> kb k t = true -> kA w k t ∈ 𝕍 (nw w);
  ko_ag : forall R w Pv Z, (forall c, Z (cX c) ≡ Fof upc Pv c) -> forall k t γ γ', kb k t = true ->
    (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ Pv -> kF w Z γ k t ≡ interp (gV gb kn mdecl R) w γ' t;
  ko_v : forall w w', vagree w w' -> forall Z γ k t, kb k t = true -> kF w Z γ k t ≡ kF w' Z γ k t;
  ko_wa : forall w Z γ k t, kb k t = true ->
    kF (subst_instance_valuation (abstract_ind_instance mdecl) w) Z γ k t ≡ kF w Z γ k t }.
Arguments ko_acc {gb kn mdecl upc H nw kb kF kA kB kg}. Arguments ko_small {gb kn mdecl upc H nw kb kF kA kB kg}.
Arguments ko_A {gb kn mdecl upc H nw kb kF kA kB kg}. Arguments ko_ag {gb kn mdecl upc H nw kb kF kA kB kg}.
Arguments ko_v {gb kn mdecl upc H nw kb kF kA kB kg}. Arguments ko_wa {gb kn mdecl upc H nw kb kF kA kB kg}.

(** No container field. *)
Lemma fkind_none gb kn mdecl upc H nw kF kA kB kg :
  fkind_ok gb kn mdecl upc H nw (fun _ _ => false) kF kA kB kg.
Proof. split; intros; discriminate. Qed.
(** ** Use side: a block occurring under a two-binder lambda in the family
    argument of a container (the [All_local_env]/[All2] shape).  The
    container's [ccomp] is at [mkfamN p [D1; D2] enc]. *)
Section QAcc2.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation).
Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2).
Context (Ds : list ZFSet -> list ZFSet) (E1 E2 : ZFSet) (hDs : Ds idx = [E1; E2]).

Definition Ψ2 (b : term) (X : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  Qop g0 kn mdecl w X (scons (nth 1 (dec 2 c) ∅) (scons (nth 0 (dec 2 c) ∅) γ)) b.

Lemma qacc_fam2 (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamN #|l1| Ds enc))
    na1 sA1 sB1 D1 Bt1 na2 sA2 sB2 D2 Bt2 b A2 B2 g2 :
  Sort.is_propositional sB1 = false -> Sort.is_propositional sB2 = false ->
  no_ind_occ kn D1 = true -> no_ind_occ kn D2 = true ->
  interp g0 w γ D1 ≡ E1 -> (forall a, interp g0 w (scons a γ) D2 ≡ E2) ->
  (forall c, AC.AccR n (fun X => Ψ2 b X c) A2 (B2 c) (g2 c)) ->
  (forall d1 d2 X, AC.TSp n X -> Qop g0 kn mdecl w X (scons d2 (scons d1 γ)) b ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ
      (tInd ic uc (l1 ++ tLambda na1 sA1 sB1 D1 Bt1 (tLambda na2 sA2 sB2 D2 Bt2 b) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hs1 hs2 hD1 hD2 eD1 eD2 ha hm.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc idx (Ψ2 b) A2 B2 g2
    (fun X hX c => hm _ _ X hX) ha)).
  intros X _. apply sym.
  refine (trans (Qop_cont g0 kn mdecl w ic uc hic l1 l2 hl1 hl2 γ X _ (fun _ => ∅)
    (fun _ _ => map (interp g0 w γ) l1 ++ Qop g0 kn mdecl w X γ (tLambda na1 sA1 sB1 D1 Bt1 (tLambda na2 sA2 sB2 D2 Bt2 b))
       :: map (interp g0 w γ) l2)
    eq_refl) _).
  apply fequal. unfold mkfamN.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rewrite length_map|].
  change (map (interp g0 w γ) (l1 ++ l2)) with idx.
  assert (e : idx = map (interp g0 w γ) l1 ++ map (interp g0 w γ) l2) by (unfold idx; apply map_app).
  rewrite e h1 h2. rewrite <- e. rewrite hDs.
  refine (fequal (fun z => _ ++ z :: _) _). unfold Qop. cbn [interp lamN]. rewrite hs1 hs2.
  apply lam_ext; [exact (trans (Qop_free g0 kn mdecl w X γ D1 hD1) eD1)|].
  intros a _. apply lam_ext; [exact (trans (Qop_free g0 kn mdecl w X (scons a γ) D2 hD2) (eD2 a))|].
  intros d _. unfold Ψ2.
  exact (fequal (fun l => Qop g0 kn mdecl w X (scons (nth 1 l ∅) (scons (nth 0 l ∅) γ)) b) (sym (dec_enc [a; d]))).
Qed.
End QAcc2.

(** ** Run 252, B1: a block under [N] lambdas in a family argument *)
Definition lbind : Type := aname * sort * sort * term * term.

Fixpoint lams (bs : list lbind) (b : term) : term :=
  match bs with
  | [] => b
  | (na, sA, sB, D, Bt) :: bs => tLambda na sA sB D Bt (lams bs b)
  end.

Fixpoint pushs (l : list ZFSet) (γ : nat -> ZFSet) : nat -> ZFSet :=
  match l with [] => γ | a :: l => pushs l (scons a γ) end.

Lemma lamN_ext Ds f f' : (forall l, #|l| = #|Ds| -> f l ≡ f' l) -> lamN Ds f ≡ lamN Ds f'.
Proof.
  induction Ds as [|D Ds IH] in f, f' |- *; cbn; intros h; [exact (h [] eq_refl)|].
  apply lam_ext; [reflexivity|]. intros a _. apply IH. intros l hl. apply h. cbn. now rewrite hl.
Qed.

Section QAccN.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation).

Definition lbind_ok (bd : lbind) : Prop :=
  let '(_, _, sB, D, _) := bd in Sort.is_propositional sB = false /\ no_ind_occ kn D = true.

Fixpoint doms_eq (γ : nat -> ZFSet) (bs : list lbind) (Es : list ZFSet) : SProp :=
  match bs, Es with
  | [], [] => TrueS
  | (_, _, _, D, _) :: bs, E :: Es => interp g0 w γ D ≡ E ∧ (forall a, doms_eq (scons a γ) bs Es)
  | _, _ => FalseS
  end.

Lemma doms_eq_len γ bs Es : doms_eq γ bs Es -> #|bs| = #|Es|.
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH] in γ, Es |- *; destruct Es as [|E Es]; cbn;
    intros h; [reflexivity|destruct h|destruct h|].
  f_equal. exact (IH _ _ (match h with mkAndS _ h' => h' ∅ end)).
Qed.

Lemma Qop_lams X γ bs Es b : Forall lbind_ok bs -> doms_eq γ bs Es ->
  Qop g0 kn mdecl w X γ (lams bs b) ≡ lamN Es (fun l => Qop g0 kn mdecl w X (pushs l γ) b).
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH] in γ, Es |- *; destruct Es as [|E Es]; cbn;
    intros hok h; [reflexivity|destruct h|destruct h|].
  destruct h as [eD h]. destruct (Forall_inv hok) as [hs hD].
  unfold Qop. cbn [interp]. rewrite hs.
  apply lam_ext; [exact (trans (Qop_free g0 kn mdecl w X γ D hD) eD)|].
  intros a _. exact (IH (scons a γ) Es (Forall_inv_tail hok) (h a)).
Qed.

Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2).
Context (Ds : list ZFSet -> list ZFSet) (Es : list ZFSet) (hDs : Ds idx = Es)
  (pk : list ZFSet -> ZFSet) (unpk : ZFSet -> list ZFSet) (hpk : forall l, #|l| = #|Es| -> unpk (pk l) ≡ l).

Definition ΨN (b : term) (X : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  Qop g0 kn mdecl w X (pushs (unpk c) γ) b.

Lemma qacc_famN (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamN #|l1| Ds pk)) bs b A2 B2 g2 :
  Forall lbind_ok bs -> doms_eq γ bs Es ->
  (forall c, AC.AccR n (fun X => ΨN b X c) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> ΨN b X c ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hok eD ha hm.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc idx (ΨN b) A2 B2 g2
    (fun X hX c => hm c X hX) ha)).
  intros X _. apply sym.
  refine (trans (Qop_cont g0 kn mdecl w ic uc hic l1 l2 hl1 hl2 γ X _ (fun _ => ∅)
    (fun _ _ => map (interp g0 w γ) l1 ++ Qop g0 kn mdecl w X γ (lams bs b) :: map (interp g0 w γ) l2)
    eq_refl) _).
  apply fequal. unfold mkfamN.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rewrite length_map|].
  change (map (interp g0 w γ) (l1 ++ l2)) with idx.
  assert (e : idx = map (interp g0 w γ) l1 ++ map (interp g0 w γ) l2) by (unfold idx; apply map_app).
  rewrite e h1 h2. rewrite <- e. rewrite hDs.
  refine (fequal (fun z => _ ++ z :: _) _).
  refine (trans (Qop_lams X γ bs Es b hok eD) _).
  apply lamN_ext. intros l hl. unfold ΨN.
  exact (fequal (fun l => Qop g0 kn mdecl w X (pushs l γ) b) (sym (hpk l hl))).
Qed.

Lemma Qop_lams_fam X bs b : Forall lbind_ok bs -> doms_eq γ bs Es ->
  Qop g0 kn mdecl w X γ (lams bs b) ≡ lamN Es (fun l => ΨN b X (pk l)).
Proof.
  intros hok eD. refine (trans (Qop_lams X γ bs Es b hok eD) _).
  apply lamN_ext. intros l hl. unfold ΨN.
  exact (fequal (fun l => Qop g0 kn mdecl w X (pushs l γ) b) (sym (hpk l hl))).
Qed.

(** ** Run 252, B2: the family as a constant applied to it

    The family argument is [c f] for a constant [c] whose value is a
    function [lam Dc Hc] (the shape of [lift_typing typing Σ], with the
    block's family [f] eta-expanded: the annotated syntax applies [tInd] to
    all its arguments); the container's [ccomp] is at [mkfamC p Hc Ds pk]. *)
Definition mkfamC (p : nat) (Hc : ZFSet -> ZFSet) (Ds : list ZFSet -> list ZFSet) (pk : list ZFSet -> ZFSet)
    (F : ZFSet -> ZFSet) (idx : list ZFSet) : list ZFSet :=
  firstn p idx ++ Hc (lamN (Ds idx) (fun l => F (pk l))) :: skipn p idx.

Lemma mkfamN_C p Ds' pk' F idx' : mkfamN p Ds' pk' F idx' = mkfamC p (fun x => x) Ds' pk' F idx'.
Proof. reflexivity. Qed.

Lemma qacc_famC (Dc : ZFSet) (Hc : ZFSet -> ZFSet) (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamC #|l1| Hc Ds pk))
    c u na sA sB A B bs b A2 B2 g2 :
  Sort.is_propositional sB = false -> g0.(g_const) c u w ≡ lam Dc Hc ->
  (forall X, AC.TSp n X -> lamN Es (fun l => ΨN b X (pk l)) ∈ Dc) ->
  Forall lbind_ok bs -> doms_eq γ bs Es ->
  (forall c, AC.AccR n (fun X => ΨN b X c) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> ΨN b X c ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ tApp na sA sB A B (tConst c u) (lams bs b) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hs eC hDc hok eD ha hm.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc idx (ΨN b) A2 B2 g2
    (fun X hX c => hm c X hX) ha)).
  intros X hX. apply sym.
  refine (trans (Qop_cont g0 kn mdecl w ic uc hic l1 l2 hl1 hl2 γ X _ (fun _ => ∅)
    (fun _ _ => map (interp g0 w γ) l1 ++ Qop g0 kn mdecl w X γ (tApp na sA sB A B (tConst c u) (lams bs b))
       :: map (interp g0 w γ) l2)
    eq_refl) _).
  apply fequal. unfold mkfamC.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rewrite length_map|].
  change (map (interp g0 w γ) (l1 ++ l2)) with idx.
  assert (e : idx = map (interp g0 w γ) l1 ++ map (interp g0 w γ) l2) by (unfold idx; apply map_app).
  rewrite e h1 h2. rewrite <- e. rewrite hDs.
  refine (fequal (fun z => _ ++ z :: _) _).
  have eL := Qop_lams_fam X bs b hok eD.
  change (Qop g0 kn mdecl w X γ (tApp na sA sB A B (tConst c u) (lams bs b))) with
    (if Sort.is_propositional sB then ∅ else app (g0.(g_const) c u w) (Qop g0 kn mdecl w X γ (lams bs b))).
  rewrite hs.
  refine (trans (fequal (fun F => app F _) eC) _).
  refine (trans (app_lam Dc Hc _ (transpS (fun s => s ∈ Dc) (sym eL) (hDc X hX))) _).
  exact (fequal Hc eL).
Qed.

(** ** Run 252, B3: a [tCase] on a block-free scrutinee

    The scrutinee [c] and the parameters of the case do not mention the
    block, so the branch it selects does not depend on the block's
    interpretation: the case is accessible as that branch is. *)

Lemma nth_mapi_some {A} (f : nat -> A -> ZFSet) l k x : nth_error l k = Some x -> nth k (mapi f l) ∅ = f k x.
Proof. intros h. apply nth_error_nth. rewrite nth_error_mapi h. reflexivity. Qed.

Lemma qacc_case ci (p : predicate term) c brs k br e A2 B2 g2 :
  Sort.is_propositional p.(psort) = false -> no_ind_occ kn c = true ->
  forallb (no_ind_occ kn) p.(pparams) = true ->
  nth_error brs k = Some br -> interp g0 w γ c ≡ ⟨ tag k ; e ⟩ ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X
      (ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w
         (map (interp g0 w γ) p.(pparams)) (interp g0 w γ c)) γ) br.(bbody)) A2 B2 g2 ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tCase ci p c brs)) A2 B2 g2.
Proof.
  intros hs hc hps hk ecv ha. refine (AccR_ext_T n _ _ _ _ _ _ ha). intros X _. apply sym.
  unfold Qop. cbn [interp]. rewrite hs.
  pose (Gf := fun cv ps => case_sel cv (mapi (fun k br =>
           interp (gV g0 kn mdecl (RX X)) w
             (ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w ps cv) γ) br.(bbody)) brs)).
  change (Gf (interp (gV g0 kn mdecl (RX X)) w γ c) (map (interp (gV g0 kn mdecl (RX X)) w γ) p.(pparams)) ≡
          interp (gV g0 kn mdecl (RX X)) w
            (ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w
               (map (interp g0 w γ) p.(pparams)) (interp g0 w γ c)) γ) br.(bbody)).
  refine (trans (fequal2 Gf (Qop_free g0 kn mdecl w X γ c hc) (map_free g0 kn mdecl w (RX X) γ _ hps)) _).
  unfold Gf. refine (trans (fequal (fun cv => case_sel cv _) ecv) _).
  refine (trans (case_sel_ctor k e _ _) _).
  - rewrite mapi_length. apply nth_error_Some. now rewrite hk.
  - rewrite (nth_mapi_some _ _ _ _ hk). reflexivity.
Qed.
End QAccN.

End ModelContainerFam.
