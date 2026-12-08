(* Distributed under the terms of the MIT license. *)
(** * Let-in constructor fields: the semantics of the zeta pass (run 20, Z3)

    A constructor telescope and its smashed form ([smash_context]) consume
    the same values for their assumptions and are satisfied by the same
    lists of values; a term read after the telescope denotes what its
    [mvp_zeta_term] image denotes after the smashed telescope.  So the
    carrier, the constructor values and the indices of a block and of its
    zeta image ([mvp_zeta_block]) agree. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedEnvCons ModelNestedNewInd ModelNestedTauCert.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass NestedMvpZeta ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedNormBlock.

Module ModelNestedZetaBlock (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedNormBlock.ModelNestedNormBlock Z C.
Import L.
Set Default Goal Selector "!".

Section ZetaSem.
Context (g : genv) (v : valuation).

Lemma zs_subst1_env b δ : forall i, subst_env g v [b] 0 δ i ≡ scons (interp g v δ b) δ i.
Proof. intros i. exact (trans (subst_env_single g v b 0 δ i) (ins_0 _ _ i)). Qed.

Lemma zs_tenv_subst b A δ bs : forall i,
  tenv g v (List.rev A) (scons (interp g v δ b) δ) bs i ≡
  subst_env g v [b] #|A| (tenv g v (List.rev (subst_context [b] 0 A)) δ bs) i.
Proof.
  intros i. destruct (Nat.ltb_spec i #|A|) as [hi|hi].
  - unfold subst_env at 1. rw (proj2 (Nat.ltb_lt _ _) hi).
    refine (trans _ (sym (tenv_subst_context g v [b] 0 A δ bs i hi))).
    apply tenv_ext. intros j. exact (sym (zs_subst1_env b δ j)).
  - replace i with (#|List.rev A| + (i - #|A|)) by (rw List.length_rev; lia).
    refine (trans (tenv_shift _ _ _ _ _ _) _).
    unfold subst_env. rw List.length_rev.
    rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : #|A| <= #|A| + (i - #|A|))).
    replace (#|A| + (i - #|A|) - #|A|) with (i - #|A|) by lia.
    destruct (i - #|A|) as [|n] eqn:hn; cbn [length].
    + cbn. apply interp_ext. intros m.
      have e := tenv_shift g v (List.rev (subst_context [b] 0 A)) δ bs m.
      rw List.length_rev subst_context_length in e. exact (sym e).
    + destruct (Nat.ltb_spec (S n) 1); [lia|].
      replace (#|A| + S n - 1) with (#|List.rev (subst_context [b] 0 A)| + n)
        by (rw List.length_rev subst_context_length; lia).
      exact (sym (tenv_shift g v (List.rev (subst_context [b] 0 A)) δ bs n)).
Qed.

Lemma zs_rev_let (acc Γ : context) d :
  List.rev (acc ++ d :: Γ) = List.rev Γ ++ (d :: List.rev acc).
Proof. rw rev_app_distr /=. now rw -app_assoc. Qed.

(** The zeta pass on a telescope, with its accumulator. *)
Lemma zs_smash Γ : forall acc γ bs,
  (tsat g v (List.rev (acc ++ Γ)) γ bs ↔ tsat g v (List.rev (smash_context acc Γ)) γ bs) ∧
  (forall t, interp g v (tenv g v (List.rev (acc ++ Γ)) γ bs) t ≡
             interp g v (tenv g v (List.rev (smash_context acc Γ)) γ bs) (mvp_zeta_term acc Γ t)).
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros acc γ bs.
  - cbn. rw app_nil_r. split; [split; intros h; exact h|intros t; reflexivity].
  - cbn [smash_context mvp_zeta_term decl_body].
    destruct (IH (subst_context [b] 0 acc) γ bs) as [IH1 IH2].
    rw rev_app_distr in IH1 IH2. rw zs_rev_let.
    set (δ := tenv g v (List.rev Γ) γ bs). set (bs' := skipn (context_assumptions (List.rev Γ)) bs).
    split; [split|].
    + intros h. apply (fstS IH1). apply (sndS (tsat_app _ _ _ _ _ _)).
      destruct (fstS (tsat_app _ _ _ _ _ _) h) as [h1 h2]. split; [exact h1|].
      apply (sndS (tsat_subst_context g v [b] 0 acc δ bs')).
      cbn [tsat decl_body] in h2.
      refine (tsat_ext g v (List.rev acc) _ _ _ _ h2). intros j. exact (sym (zs_subst1_env b δ j)).
    + intros h. apply (sndS IH1) in h.
      destruct (fstS (tsat_app _ _ _ _ _ _) h) as [h1 h2]. apply (sndS (tsat_app _ _ _ _ _ _)).
      split; [exact h1|]. cbn [tsat decl_body].
      apply (fstS (tsat_subst_context g v [b] 0 acc δ bs')) in h2.
      refine (tsat_ext g v (List.rev acc) _ _ _ _ h2). exact (zs_subst1_env b δ).
    + intros t. refine (trans _ (IH2 _)).
      refine (trans (interp_ext _ _ _ _ _ (tenv_app _ _ _ _ _ _)) _).
      refine (trans _ (interp_ext _ _ _ _ _ (fun i => sym (tenv_app _ _ _ _ _ _ i)))).
      cbn [tenv decl_body]. fold δ bs'.
      refine (trans (interp_ext _ _ _ _ _ (zs_tenv_subst b acc δ bs')) _).
      exact (sym (interp_subst g v _ _ _ _)).
  - cbn [smash_context mvp_zeta_term decl_body].
    have e : List.rev (acc ++ {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Γ) =
             List.rev ((acc ++ [{| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}]) ++ Γ)
      by now rw -app_assoc.
    rw e. exact (IH _ γ bs).
Qed.

Lemma zs_tsat Γ γ bs :
  tsat g v (List.rev Γ) γ bs ↔ tsat g v (List.rev (smash_context [] Γ)) γ bs.
Proof. exact (fstS (zs_smash Γ [] γ bs)). Qed.

Lemma zs_interp Γ γ bs t :
  interp g v (tenv g v (List.rev Γ) γ bs) t ≡
  interp g v (tenv g v (List.rev (smash_context [] Γ)) γ bs) (mvp_zeta_term [] Γ t).
Proof. exact (sndS (zs_smash Γ [] γ bs) t). Qed.

(** ** Smallness *)

Lemma zs_tsmall_ext k T γ γ' : (forall i, γ i ≡ γ' i) -> tsmall g v k T γ -> tsmall g v k T γ'.
Proof.
  induction T as [|d T IH] in γ, γ' |- *; cbn; [intros _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros e. apply IH. apply scons_ext; [exact (interp_ext _ _ _ _ _ e)|exact e].
  - intros e [h1 h2]. pose proof (interp_ext g v (decl_type d) _ _ e) as et. split.
    + exact (transpS (fun X => X ∈ 𝕍 k) et h1).
    + intros a ha. apply (IH (scons a γ)); [exact (scons_ext _ _ _ _ (eqS_refl _) e)|].
      exact (h2 a (transpS (fun X => a ∈ X) (sym et) ha)).
Qed.

Lemma zs_map_tel_rec_small k F T E E' n Ea Eb :
  sem_shift g v F E E' ->
  (forall i, i < n -> Ea i ≡ Eb i) ->
  (forall i, Ea (n + i) ≡ E i) -> (forall i, Eb (n + i) ≡ E' i) ->
  (tsmall g v k (mapi_rec (fun j d => map_decl (F j) d) T n) Ea ↔ tsmall g v k T Eb).
Proof.
  intros hF. induction T as [|d T IH] in n, Ea, Eb |- *; intros hlo hEa hEb; cbn.
  - split; intros h; exact h.
  - destruct d as [na [b|] ty s]; cbn.
    + pose proof (hF n b Ea Eb hlo hEa hEb) as hb.
      assert (hlo' : forall i, i < S n -> scons (interp g v Ea (F n b)) Ea i ≡ scons (interp g v Eb b) Eb i)
        by (intros [|i] hi; [exact hb|apply hlo; lia]).
      exact (IH (S n) _ _ hlo' (fun i => hEa i) (fun i => hEb i)).
    + pose proof (hF n ty Ea Eb hlo hEa hEb) as hty.
      assert (hcons : forall x, (forall i, i < S n -> scons x Ea i ≡ scons x Eb i))
        by (intros x [|i] hi; [reflexivity|apply hlo; lia]).
      split.
      * intros [h1 h2]. split; [exact (transpS (fun X => X ∈ 𝕍 k) hty h1)|].
        intros a ha. apply (fstS (IH (S n) (scons a Ea) (scons a Eb) (hcons a) (fun i => hEa i) (fun i => hEb i))).
        exact (h2 a (transpS (fun X => a ∈ X) (sym hty) ha)).
      * intros [h1 h2]. split; [exact (transpS (fun X => X ∈ 𝕍 k) (sym hty) h1)|].
        intros a ha. apply (sndS (IH (S n) (scons a Ea) (scons a Eb) (hcons a) (fun i => hEa i) (fun i => hEb i))).
        exact (h2 a (transpS (fun X => a ∈ X) hty ha)).
Qed.

Lemma zs_tsmall_subst_context k s n Δ E :
  tsmall g v k (List.rev (subst_context s n Δ)) E ↔ tsmall g v k (List.rev Δ) (subst_env g v s n E).
Proof.
  unfold subst_context. rw rev_fold_context_k.
  exact (zs_map_tel_rec_small k _ _ E _ 0 E _ (sem_shift_subst g v s n E)
           (fun i hi => match Nat.nlt_0_r i hi with end) (fun i => eqS_refl _) (fun i => eqS_refl _)).
Qed.

Lemma zs_tsmall_app k T1 T2 γ :
  tsmall g v k (T1 ++ T2) γ ↔
  (tsmall g v k T1 γ ∧ forall bs, tsat g v T1 γ bs -> tsmall g v k T2 (tenv g v T1 γ bs)).
Proof.
  induction T1 as [|d T1 IH] in γ |- *; cbn.
  - split; [intros h; split; [exact ttS|intros _ _; exact h]|intros [_ h]; exact (h [] ttS)].
  - destruct (decl_body d) as [b|]; [apply IH|]. split.
    + intros [h1 h2]. split; [split; [exact h1|]|].
      * intros a ha. exact (fstS (fstS (IH _) (h2 a ha))).
      * intros bs [hb hs]. exact (sndS (fstS (IH _) (h2 _ hb)) _ hs).
    + intros [[h1 h2] h3]. split; [exact h1|]. intros a ha. apply (sndS (IH _)). split; [exact (h2 a ha)|].
      intros bs hs. exact (h3 (a :: bs) (mkAndS ha hs)).
Qed.

Lemma zs_smash_small k Γ : forall acc γ,
  tsmall g v k (List.rev (acc ++ Γ)) γ ↔ tsmall g v k (List.rev (smash_context acc Γ)) γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros acc γ.
  - cbn. rw app_nil_r. split; intros h; exact h.
  - cbn [smash_context]. have IH1 := IH (subst_context [b] 0 acc) γ.
    rw rev_app_distr in IH1. rw zs_rev_let. split.
    + intros h. apply (fstS IH1). apply (sndS (zs_tsmall_app _ _ _ _)).
      destruct (fstS (zs_tsmall_app _ _ _ _) h) as [h1 h2]. split; [exact h1|].
      intros bs hs. apply (sndS (zs_tsmall_subst_context k [b] 0 acc _)).
      have h3 := h2 bs hs. cbn [tsmall decl_body] in h3.
      refine (zs_tsmall_ext k (List.rev acc) _ _ _ h3). intros j. exact (sym (zs_subst1_env b _ j)).
    + intros h. apply (sndS IH1) in h.
      destruct (fstS (zs_tsmall_app _ _ _ _) h) as [h1 h2]. apply (sndS (zs_tsmall_app _ _ _ _)).
      split; [exact h1|]. intros bs hs. cbn [tsmall decl_body].
      have h3 := fstS (zs_tsmall_subst_context k [b] 0 acc _) (h2 bs hs).
      refine (zs_tsmall_ext k (List.rev acc) _ _ _ h3). exact (zs_subst1_env b _).
  - cbn [smash_context].
    have e : List.rev (acc ++ {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Γ) =
             List.rev ((acc ++ [{| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}]) ++ Γ)
      by now rw -app_assoc.
    rw e. exact (IH _ γ).
Qed.

Lemma zs_tsmall k Γ γ : tsmall g v k (List.rev Γ) γ ↔ tsmall g v k (List.rev (smash_context [] Γ)) γ.
Proof. exact (zs_smash_small k Γ [] γ). Qed.

Lemma zs_tset Γ γ : tset g v (List.rev Γ) γ ≡ tset g v (List.rev (smash_context [] Γ)) γ.
Proof.
  have ea : context_assumptions (List.rev Γ) = context_assumptions (List.rev (smash_context [] Γ)).
  { rw !context_assumptions_rev mvp_zeta_smash_assumptions. reflexivity. }
  apply ZFext; intros x hx; apply in_tset in hx; apply in_tset;
    destruct hx as [bs [h1 [h2 h3]]]; exists bs; split; try exact h1; split.
  - rw -ea. exact h2.
  - exact (fstS (zs_tsat Γ γ bs) h3).
  - rw ea. exact h2.
  - exact (sndS (zs_tsat Γ γ bs) h3).
Qed.

(** ** The zeta map at a depth, semantically *)

Lemma zs_env_agree (j : nat) (E Ea Eb : nat -> ZFSet) :
  (forall i, i < j -> Ea i ≡ Eb i) -> (forall i, Ea (j + i) ≡ E i) -> (forall i, Eb (j + i) ≡ E i) ->
  forall m, Ea m ≡ Eb m.
Proof.
  intros hlo ha hb m. destruct (Nat.ltb_spec m j) as [hm|hm]; [exact (hlo m hm)|].
  replace m with (j + (m - j)) by lia. exact (trans (ha _) (sym (hb _))).
Qed.

Lemma zs_zt_shift Γ : forall γ bs,
  sem_shift g v (fun j => mvp_zt j Γ) (tenv g v (List.rev (smash_context [] Γ)) γ bs) (tenv g v (List.rev Γ) γ bs).
Proof.
  induction Γ as [|d Γ IH]; intros γ bs j t Ea Eb hlo ha hb.
  - cbn in *. apply interp_ext. exact (zs_env_agree j γ Ea Eb hlo ha hb).
  - destruct (decl_body d) as [b|] eqn:hdb.
    + rw (mvp_smash_nil_let _ _ _ hdb) in ha. cbn [mvp_zt]. rw hdb.
      set (Er := tenv g v (List.rev Γ) γ bs).
      set (Ec := fun m => if m <? j then Eb m else Er (m - j)).
      refine (trans (IH γ bs j _ Ea Ec _ ha _) _).
      * intros i hi. unfold Ec. rw (proj2 (Nat.ltb_lt _ _) hi). exact (hlo i hi).
      * intros i. unfold Ec. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : j <= j + i)).
        replace (j + i - j) with i by lia. reflexivity.
      * have e := sem_shift_subst g v [b] 0 Er j t Ec Eb.
        rw Nat.add_0_r in e. apply e.
        -- intros i hi. unfold Ec. now rw (proj2 (Nat.ltb_lt _ _) hi).
        -- intros i. unfold Ec. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : j <= j + i)).
           replace (j + i - j) with i by lia. reflexivity.
        -- intros i. refine (trans (hb i) _). refine (trans _ (sym (zs_subst1_env b Er i))).
           cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ i) _). cbn. rw hdb. reflexivity.
    + rw (mvp_smash_nil_ass _ _ hdb) in ha. cbn [mvp_zt]. rw hdb.
      set (Er := tenv g v (List.rev Γ) γ bs).
      apply (IH γ bs (S j) t Ea Eb).
      * intros i hi. destruct (Nat.ltb_spec i j) as [hij|hij]; [exact (hlo i hij)|].
        replace i with (j + 0) by lia. refine (trans (ha 0) _). refine (trans _ (sym (hb 0))).
        cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ 0) _). refine (trans _ (sym (tenv_app g v _ _ _ _ 0))).
        cbn. rw hdb. cbn.
        rw !context_assumptions_rev mvp_zeta_smash_assumptions. reflexivity.
      * intros i. replace (S j + i) with (j + S i) by lia. refine (trans (ha (S i)) _).
        cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ (S i)) _). cbn. rw hdb. reflexivity.
      * intros i. replace (S j + i) with (j + S i) by lia. refine (trans (hb (S i)) _).
        cbn [List.rev]. refine (trans (tenv_app g v _ _ _ _ (S i)) _). cbn. rw hdb. reflexivity.
Qed.

End ZetaSem.


(** ** Interpretations that differ only on the branches of the block *)

Lemma zs_nocase_box g g' v t kn :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ->
  (forall ind k u v args, g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ->
  (forall ind k u v pv cv, negb (kn == ind.(inductive_mind)) ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv) ->
  Box (forall γ, mvp_nocase kn t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hc hi hk hb.
  induction t using term_forall_list_ind; constructor; intros γ ht; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ ltac:(assumption)) (IHt4 γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _)).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _)).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h γ ltac:(assumption)).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. exact (h _ ltac:(assumption)).
  - destruct IHt as [IHt]. exact (IHt γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ ht).
  - apply interp_native_ext. intros k args. apply hk.
  - (* string literal *) destruct IHt as [IHt]. first [exact (IHt γ) | exact (IHt γ ltac:(assumption)) | exact (IHt γ ht) | (rtoProp; exact (IHt γ ltac:(assumption))) | (cbn in *; rtoProp; exact (IHt γ ltac:(assumption))) | eapply IHt; eassumption].
Qed.


(** ** Recursive arguments under a map of terms at a depth *)

Section ZetaRec.
Context (g1 g2 : genv) (w : valuation) (F : nat -> term -> term) (Pt : term -> bool).
Context (E1 E2 : nat -> ZFSet).
Context (Fprod : forall j na sA sB A B, F j (tProd na sA sB A B) = tProd na sA sB (F j A) (F (S j) B)).
Context (Fup : forall j s s' A, F j (tUp s s' A) = tUp s s' (F j A)).
Context (Find : forall j ind u args, F j (tInd ind u args) = tInd ind u (map (F j) args)).
Context (FupA : forall j T s' f, F j (tUpA T s' f) = tUpA (F j T) s' (F j f)).
Context (Pprod : forall na sA sB A B, Pt (tProd na sA sB A B) -> Pt A /\ Pt B).
Context (Pup : forall s s' A, Pt (tUp s s' A) -> Pt A).
Context (Pind : forall ind u args, Pt (tInd ind u args) -> forallb Pt args).
Context (PupA : forall T s' f, Pt (tUpA T s' f) -> Pt f).
Context (hsem : forall j t Ea Eb, (forall i, i < j -> Ea i ≡ Eb i) ->
  (forall i, Ea (j + i) ≡ E1 i) -> (forall i, Eb (j + i) ≡ E2 i) -> Pt t ->
  interp g1 w Ea (F j t) ≡ interp g2 w Eb t).

Definition zs_at (j : nat) (Ea Eb : nat -> ZFSet) : SProp :=
  (forall i, i < j -> Ea i ≡ Eb i) ∧ (forall i, Ea (j + i) ≡ E1 i) ∧ (forall i, Eb (j + i) ≡ E2 i).

Lemma zs_at_scons j Ea Eb a : zs_at j Ea Eb -> zs_at (S j) (scons a Ea) (scons a Eb).
Proof.
  intros [h1 [h2 h3]]. split; [|split].
  - intros [|i] hi; cbn; [reflexivity|]. apply h1. lia.
  - intros i. exact (h2 i).
  - intros i. exact (h3 i).
Qed.

Lemma zs_dsetp_up m s s' A γ g0 : dsetp g0 w m (tUp s s' A) γ ≡ dsetp g0 w m A γ.
Proof. destruct m; reflexivity. Qed.

Lemma zs_uncn_up m s s' A f e : uncn m (tUp s s' A) f e ≡ uncn m A f e.
Proof. destruct m; reflexivity. Qed.

Lemma zs_rec_transport T : forall s Δ ind u args s',
  PCUICInductiveRenaming.decompose_prods T s = (Δ, tInd ind u args, s') -> Pt T ->
  forall j Ea Eb, zs_at j Ea Eb ->
  dsetp g1 w #|Δ| (F j T) Ea ≡ dsetp g2 w #|Δ| T Eb ∧
  (forall f e, uncn #|Δ| (F j T) f e ≡ uncn #|Δ| T f e) ∧
  (forall e, map (interp g1 w (tenvn #|Δ| Ea e)) (map (F (j + #|Δ|)) args) ≡
             map (interp g2 w (tenvn #|Δ| Eb e)) args).
Proof.
  induction T; intros s0 Δ ind' u' args' s'' h hP j Ea Eb hat; cbn in h; try discriminate.
  - (* tUp *)
    rw Fup. destruct (IHT _ _ _ _ _ _ h (Pup _ _ _ hP) j Ea Eb hat) as [h1 [h2 h3]].
    split; [|split; [|exact h3]].
    + exact (trans (zs_dsetp_up _ _ _ _ _ _) (trans h1 (sym (zs_dsetp_up _ _ _ _ _ _)))).
    + intros f e. exact (trans (zs_uncn_up _ _ _ _ _ _) (trans (h2 f e) (sym (zs_uncn_up _ _ _ _ _ _)))).
  - (* tProd *)
    match type of h with context [PCUICInductiveRenaming.decompose_prods ?B ?sB] =>
      destruct (PCUICInductiveRenaming.decompose_prods B sB) as [[Δ2 T2'] s2'] eqn:e2 end.
    injection h as <- -> <-. rw Fprod. destruct (Pprod _ _ _ _ _ hP) as [hA hB].
    rw length_app Nat.add_1_r.
    split; [|split].
    + cbn. apply fequal. apply repl_ext; [exact (hsem j _ Ea Eb (fstS hat) (fstS (sndS hat)) (sndS (sndS hat)) hA)|].
      intros a _. apply repl_ext; [|intros x _; reflexivity].
      exact (fstS (IHT2 _ _ _ _ _ _ e2 hB (S j) _ _ (zs_at_scons j Ea Eb a hat))).
    + intros f e. cbn. exact (fstS (sndS (IHT2 _ _ _ _ _ _ e2 hB (S j) _ _ (zs_at_scons j Ea Eb (pfst e) hat))) _ _).
    + intros e. cbn [tenvn]. replace (j + S #|Δ2|) with (S j + #|Δ2|) by lia.
      exact (sndS (sndS (IHT2 _ _ _ _ _ _ e2 hB (S j) _ _ (zs_at_scons j Ea Eb (pfst e) hat))) _).
  - (* tInd *)
    injection h as <- -> -> -> <-. rw Find. cbn [length dsetp uncn tenvn]. rw Nat.add_0_r.
    split; [reflexivity|split; [intros; reflexivity|]]. intros e.
    have hP' := Pind _ _ _ hP. clear -hP' hat hsem.
    induction args' as [|t l IH]; cbn; [reflexivity|]. cbn in hP'. apply andb_prop in hP'. destruct hP' as [ht hl].
    exact (fequal2 (fun x y => x :: y) (hsem j t Ea Eb (fstS hat) (fstS (sndS hat)) (sndS (sndS hat)) ht) (IH hl)).
  - (* tUpA: [decompose_prods] reads through it; [dsetp] and [uncn] stop on
       both sides alike *)
    rw FupA. destruct (IHT2 _ _ _ _ _ _ h (PupA _ _ _ hP) j Ea Eb hat) as [h1 [h2 h3]].
    split; [|split; [|exact h3]].
    + destruct #|Δ|; reflexivity.
    + intros f e. destruct #|Δ|; reflexivity.
Qed.

End ZetaRec.


(** ** The model of a block with let-in fields

    It is the model of the zeta'd block, with the branches of the source
    block. *)
Definition zeta_genv (g : genv) (kn : kername) (md : mutual_inductive_body) : genv :=
  mk_genv g.(g_const) g.(g_ind) g.(g_ctor) (branch_of g kn md).

Lemma zeta_genv_ok g kn md : genv_ok g -> genv_ok (zeta_genv g kn md).
Proof.
  intros hg. pose proof hg as hg'. destruct hg' as [hc [hi [hk hb]]].
  split; [exact hc|split; [exact hi|split; [exact hk|]]].
  intros ind k u1 u2 v1 v2 pv cv [hm hp]. cbn. unfold branch_of.
  destruct (inductive_mind ind == kn); [|now apply hb; split].
  destruct nth_error; [|reflexivity].
  apply branch_sem_agree, ind_agree_vagree; [exact hg|]. split; [exact hm|exact hp].
Qed.

Lemma zeta_interp g kn md v γ t : mvp_nocase kn t -> interp (zeta_genv g kn md) v γ t ≡ interp g v γ t.
Proof.
  intros ht. refine (match zs_nocase_box (zeta_genv g kn md) g v t kn _ _ _ _ with box h => h γ ht end).
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros ind k u v' pv cv hn. cbn. unfold branch_of.
    destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [|reflexivity].
    rw e eqb_refl in hn. discriminate.
Qed.

Lemma zeta_tagree g kn md v T : forallb (mvp_nocase_decl kn) T -> tagree (zeta_genv g kn md) v g v T.
Proof.
  induction T as [|d T IH]; cbn; [intros _; exact ttS|].
  intros h. apply andb_prop in h. destruct h as [hd hT]. unfold mvp_nocase_decl in hd.
  apply andb_prop in hd. destruct hd as [hb hty].
  split; [intros γ; exact (zeta_interp g kn md v γ _ hty)|].
  destruct (decl_body d) as [b|]; cbn in hb.
  - split; [intros γ; exact (zeta_interp g kn md v γ _ hb)|exact (IH hT)].
  - exact (IH hT).
Qed.

Lemma zeta_ind_agree g kn md v i b : mvp_nocase_block kn md -> nth_error md.(ind_bodies) i = Some b ->
  ind_agree (zeta_genv g kn md) v g v md b.
Proof.
  unfold mvp_nocase_block, mvp_nocase_ctx. intros h hb. apply andb_prop in h. destruct h as [hp hbs].
  have hbb := proj1 (forallb_forall _ _) hbs b (nth_error_In _ _ hb).
  apply andb_prop in hbb. destruct hbb as [_ hcs].
  split; [apply zeta_tagree; rw /ptel forallb_rev; exact hp|].
  intros k c hc. have hcc := proj1 (forallb_forall _ _) hcs c (nth_error_In _ _ hc).
  apply andb_prop in hcc. destruct hcc as [ha hi].
  split; [apply zeta_tagree; rw /ctel forallb_rev; exact ha|].
  intros γ. clear -hi. induction (cstr_indices c) as [|t l IH]; cbn; [reflexivity|].
  cbn in hi. apply andb_prop in hi. destruct hi as [ht hl].
  exact (fequal2 (fun x y => x :: y) (zeta_interp g kn md v γ t ht) (IH hl)).
Qed.


(** ** The constructions of a block and of its zeta'd block *)

Section ZBlock.
Context (kn : kername) (md md' : mutual_inductive_body) (hz : mvp_zeta_block kn md = Some md').

Lemma zt_ptel : ptel md' = ptel md.
Proof. destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [e _]]]]. rw /ptel e. reflexivity. Qed.

Lemma zt_npars : md'.(ind_npars) = md.(ind_npars).
Proof. exact (proj1 (proj2 (mvp_zeta_block_inv _ _ _ hz))). Qed.

Lemma zt_univs : md'.(ind_universes) = md.(ind_universes).
Proof. destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [e _]]]]]. exact e. Qed.

Lemma zt_params : md'.(ind_params) = md.(ind_params).
Proof. destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [e _]]]]. exact e. Qed.

Lemma zt_penv g w pv : penv g w md' pv = penv g w md pv.
Proof. rw /penv zt_ptel. reflexivity. Qed.

Lemma zt_pars_fit g w args : pars_fit g md w args -> pars_fit g md' w args.
Proof. rw /pars_fit zt_ptel zt_npars. exact (fun h => h). Qed.

Lemma zt_pars_fit' g w args : pars_fit g md' w args -> pars_fit g md w args.
Proof. rw /pars_fit zt_ptel zt_npars. exact (fun h => h). Qed.

Lemma zt_body_at i b : nth_error md.(ind_bodies) i = Some b ->
  exists b', nth_error md'.(ind_bodies) i = Some b' /\ mvp_zeta_body kn md i b = Some b'.
Proof.
  intros hb. destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [_ [_ [_ e7]]]]]]]].
  destruct (proj2 (mvp_omapi_nth _ _ _ _ e7) i b hb) as [b' [h1 h2]]. exists b'. split; assumption.
Qed.

Lemma zt_body_at' i b' : nth_error md'.(ind_bodies) i = Some b' ->
  sig (fun b => nth_error md.(ind_bodies) i = Some b /\ mvp_zeta_body kn md i b = Some b').
Proof.
  intros hb'. destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [_ [_ [_ e7]]]]]]]].
  exact (mvp_omapi_nth_rev _ _ _ _ e7 i b' hb').
Qed.

Section ZAt.
Context (g : genv) (w : valuation) (pv : list ZFSet) (i : nat) (b b' : one_inductive_body).
Context (hzb : mvp_zeta_body kn md i b = Some b').

Lemma zt_sort : b'.(ind_sort) = b.(ind_sort).
Proof. destruct (mvp_zeta_body_inv _ _ _ _ _ hzb) as [_ [_ ->]]. reflexivity. Qed.

Lemma zt_kelim : b'.(ind_kelim) = b.(ind_kelim).
Proof. destruct (mvp_zeta_body_inv _ _ _ _ _ hzb) as [_ [_ ->]]. reflexivity. Qed.

Lemma zt_rel : b'.(ind_relevance) = b.(ind_relevance).
Proof. destruct (mvp_zeta_body_inv _ _ _ _ _ hzb) as [_ [_ ->]]. reflexivity. Qed.

Lemma zt_indices : b'.(ind_indices) = b.(ind_indices).
Proof. destruct (mvp_zeta_body_inv _ _ _ _ _ hzb) as [_ [_ ->]]. reflexivity. Qed.

Lemma zt_projs : b.(ind_projs) = [].
Proof. destruct (mvp_zeta_body_inv _ _ _ _ _ hzb) as [_ [-> _]]. reflexivity. Qed.

Lemma zt_ctors : b'.(ind_ctors) = map (mvp_zeta_ctor kn md i b) b.(ind_ctors).
Proof. destruct (mvp_zeta_body_inv _ _ _ _ _ hzb) as [_ [_ ->]]. reflexivity. Qed.

Lemma zt_ctor_nth k : nth_error b'.(ind_ctors) k = option_map (mvp_zeta_ctor kn md i b) (nth_error b.(ind_ctors) k).
Proof. rw zt_ctors nth_error_map. reflexivity. Qed.

Lemma zt_cindices c bs :
  cindices g w md' (mvp_zeta_ctor kn md i b c) pv bs ≡ cindices g w md c pv bs.
Proof.
  rw /cindices zt_penv /ctel /=. induction (cstr_indices c) as [|t l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (sym (zs_interp g w _ _ _ t)) IH).
Qed.

Lemma zt_ass c : context_assumptions (mvp_zeta_ctor kn md i b c).(cstr_args) = context_assumptions c.(cstr_args).
Proof. cbn. rw mvp_zeta_smash_assumptions. reflexivity. Qed.

Lemma zt_fits_fwd iv k bs : ctor_fits g w md b pv iv k bs -> ctor_fits g w md' b' pv iv k bs.
Proof.
  unfold ctor_fits. rw zt_ctor_nth. destruct (nth_error (ind_ctors b) k) as [c|]; cbn; [|intros []].
  intros [h1 [h2 h3]]. split; [rw zt_ass; exact h1|split].
  - rw zt_penv /ctel /=. exact (fstS (zs_tsat g w _ _ _) h2).
  - exact (trans (zt_cindices c bs) h3).
Qed.

Lemma zt_fits_bwd iv k bs : ctor_fits g w md' b' pv iv k bs -> ctor_fits g w md b pv iv k bs.
Proof.
  unfold ctor_fits. rw zt_ctor_nth. destruct (nth_error (ind_ctors b) k) as [c|]; cbn; [|intros []].
  intros [h1 [h2 h3]]. split; [rw -(zt_ass c); exact h1|split].
  - rw zt_penv /ctel /= in h2. exact (sndS (zs_tsat g w _ _ _) h2).
  - exact (trans (sym (zt_cindices c bs)) h3).
Qed.

Lemma zt_carrier : ind_carrier g w md b pv ≡ ind_carrier g w md' b' pv.
Proof.
  unfold ind_carrier. rw zt_sort zt_ctors.
  destruct (Sort.is_propositional (ind_sort b)); [reflexivity|].
  apply fequal. rw mapi_map. unfold mapi. generalize 0.
  induction (ind_ctors b) as [|c l IH]; intros n; cbn; [reflexivity|].
  refine (fequal2 (fun x y => x :: y) _ (IH (S n))). refine (fequal (fun X => repl X _) _).
  rw zt_penv /ctel /=. exact (zs_tset g w _ _).
Qed.

Lemma zt_ctor_val k bs : ctor_val b' k bs = ctor_val b k bs.
Proof. rw /ctor_val zt_sort. reflexivity. Qed.

End ZAt.
End ZBlock.

Lemma zs_tenv_mid g v A d B γ bs n : decl_body d = None ->
  tenv g v (List.rev (B ++ d :: A)) γ bs (#|B| + n) ≡
  scons (hd ∅ (skipn (context_assumptions (List.rev A)) bs)) (tenv g v (List.rev A) γ bs) n.
Proof.
  intros hb. rw List.rev_app_distr /=.
  refine (trans (tenv_app g v (List.rev A ++ [d]) (List.rev B) γ bs _) _).
  replace (#|B| + n) with (#|List.rev B| + n) by (rw List.length_rev; reflexivity).
  refine (trans (tenv_shift g v (List.rev B) _ _ n) _).
  refine (trans (tenv_app g v (List.rev A) [d] γ bs n) _). cbn. rw hb. cbn. reflexivity.
Qed.

Lemma zs_skipn_mid {A} (l1 : list A) d l2 : skipn (S #|l1|) (l1 ++ d :: l2) = l2.
Proof. induction l1 as [|x l1 IH]; cbn; [reflexivity|exact IH]. Qed.



(** ** Transport of the model of the zeta'd block *)

Section ZTransport.
Context {cf : checker_flags}.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (kn : kername).
Context (md md' : mutual_inductive_body) (g0 g : genv).

Abbreviation Σr := (mk_global_env univs rest retro).
Abbreviation Σc := (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro).
Abbreviation Σn := (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro).

Context (fkn : fresh_global kn rest).
Context (modeled0 : realized_env_model Σr g0) (modeled : realized_env_model Σn g).
Context (agree : genv_agree (fun c => negb (kn == c)) g g0).
Context (hud : on_udecl univs md.(ind_universes)) (mono : md.(ind_universes) = Monomorphic_ctx).
Context (hz : mvp_zeta_block kn md = Some md') (hnc : mvp_nocase_block kn md).
Context (hnov : md.(ind_variance) = None).
Context (clo : forall i b, nth_error md.(ind_bodies) i = Some b -> ind_closed (declared_name Σc) md b).

Let hg : genv_ok g := rm_ok _ _ modeled.
Let gz := zeta_genv g kn md.

Lemma zb_decl ind mdecl idecl : declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  mdecl = md /\ nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl.
Proof.
  intros [hdm hn] hm. rw hm in hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]].
  - injection e as <-. split; [reflexivity|exact hn].
  - now elim hne.
Qed.

Lemma zb_decl' i b' : nth_error md'.(ind_bodies) i = Some b' ->
  declared_inductive Σn (mkInd kn i) md' b'.
Proof. intros hb. split; [|exact hb]. left. reflexivity. Qed.

Lemma zb_ptag w : tagree gz w g w (ptel md).
Proof.
  apply zeta_tagree. rw /ptel forallb_rev. unfold mvp_nocase_block, mvp_nocase_ctx in hnc.
  apply andb_prop in hnc. exact (proj1 hnc).
Qed.

Lemma zb_ia w i b : nth_error md.(ind_bodies) i = Some b -> ind_agree gz w g w md b.
Proof. exact (zeta_ind_agree g kn md w i b hnc). Qed.

Lemma zb_tsat w pv : tsat gz w (ptel md) junk pv -> tsat g w (ptel md') junk pv.
Proof.
  intros h. rw (zt_ptel _ _ _ hz). exact (tsat_agree _ _ _ _ _ _ _ _ (zb_ptag w) (fun _ => eqS_refl _) h).
Qed.

Lemma zb_tsat' w pv : tsat g w (ptel md') junk pv -> tsat gz w (ptel md) junk pv.
Proof.
  rw (zt_ptel _ _ _ hz). intros h.
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (zb_ptag w)) (fun _ => eqS_refl _) h).
Qed.

Lemma zb_pf w args : pars_fit gz md w args -> pars_fit g md' w args.
Proof.
  intros [h1 h2]. apply (zt_pars_fit _ _ _ hz). split; [exact h1|].
  exact (tsat_agree _ _ _ _ _ _ _ _ (zb_ptag w) (fun _ => eqS_refl _) h2).
Qed.

Lemma zb_pf' w args : pars_fit g md' w args -> pars_fit gz md w args.
Proof.
  intros h. destruct (zt_pars_fit' _ _ _ hz _ _ _ h) as [h1 h2]. split; [exact h1|].
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (zb_ptag w)) (fun _ => eqS_refl _) h2).
Qed.

Lemma zb_penv w pv n : penv gz w md pv n ≡ penv g w md' pv n.
Proof. rw (zt_penv _ _ _ hz). exact (penv_agree _ _ _ _ _ _ (zb_ptag w) n). Qed.

Lemma zb_ind_sem0 u v args i b b' : mvp_zeta_body kn md i b = Some b' ->
  ind_sem g md b u v args ≡ ind_sem g md' b' u v args.
Proof.
  intros hzb. unfold ind_sem. cbn zeta. rw (zt_npars _ _ _ hz).
  have hc := zt_carrier _ _ _ hz g (subst_instance_valuation u v) (firstn (ind_npars md) args) i b b' hzb.
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 [k [bs [h2 h3]]]]; split.
  - exact (transpS (fun X => x ∈ X) hc h1).
  - exists k, bs. split; [rw (zt_ctor_val _ _ _ _ _ hzb); exact h2|].
    exact (zt_fits_fwd _ _ _ hz _ _ _ i b b' hzb _ _ _ h3).
  - exact (transpS (fun X => x ∈ X) (sym hc) h1).
  - exists k, bs. split; [rw -(zt_ctor_val _ _ _ _ _ hzb); exact h2|].
    exact (zt_fits_bwd _ _ _ hz _ _ _ i b b' hzb _ _ _ h3).
Qed.

Lemma zb_ind_sem u v args i b b' : nth_error md.(ind_bodies) i = Some b -> mvp_zeta_body kn md i b = Some b' ->
  ind_sem gz md b u v args ≡ ind_sem g md' b' u v args.
Proof.
  intros hb hzb. exact (trans (ind_sem_agree _ _ _ _ _ _ _ _ args (zb_ia _ i b hb)) (zb_ind_sem0 u v args i b b' hzb)).
Qed.

Lemma zb_informative i b b' : mvp_zeta_body kn md i b = Some b' -> ind_informative b' <-> ind_informative b.
Proof.
  intros hzb. unfold ind_informative. rw (zt_kelim _ _ _ _ _ hzb) (zt_ctors _ _ _ _ _ hzb).
  split; (intros [hc|hk]; [left|right; exact hk]); intros e; apply hc.
  - rw e. reflexivity.
  - destruct (ind_ctors b); [reflexivity|discriminate].
Qed.

Ltac zb_open hd hm i b b' hb hb' hzb :=
  destruct (zb_decl _ _ _ hd hm) as [-> hb]; cbn in hm, hb; subst;
  destruct (zt_body_at _ _ _ hz _ _ hb) as [b' [hb' hzb]].

Lemma zb_hu φ u : consistent_instance_ext (Σc, φ) md.(ind_universes) u ->
  consistent_instance_ext (Σn, φ) md'.(ind_universes) u.
Proof. rw (zt_univs _ _ _ hz). exact (fun h => h). Qed.

Lemma zb_ni_ind : forall φ ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_informative idecl ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  pars_fit gz mdecl (subst_instance_valuation u v) args ->
  Box (gz.(g_ind) ind u v args ≡ ind_sem gz mdecl idecl u v args).
Proof.
  intros φ [m i] mdecl b u v args hd hm hinf hu hv hf.
  zb_open hd hm i b b' hb hb' hzb.
  destruct (rm_ind _ _ modeled φ (mkInd kn i) md' b' u v args (zb_decl' i b' hb')
              (proj2 (zb_informative _ _ _ hzb) hinf) (zb_hu φ u hu) hv (zb_pf _ _ hf)) as [h].
  constructor. exact (trans h (sym (zb_ind_sem u v args i b b' hb hzb))).
Qed.

Lemma zb_ni_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  ind_informative idecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  x ∈ gz.(g_ind) ind u v args ->
  Box (pars_fit gz mdecl (subst_instance_valuation u v) args ∧
       x ∈ ind_sem gz mdecl idecl u v args ∧ projs_ok idecl x).
Proof.
  intros φ [m i] mdecl b u v args x hd hm hinf hv hx.
  zb_open hd hm i b b' hb hb' hzb.
  destruct (rm_sub _ _ modeled φ (mkInd kn i) md' b' u v args x (zb_decl' i b' hb')
              (proj2 (zb_informative _ _ _ hzb) hinf) hv hx) as [h].
  constructor. destruct h as [hf [hx' _]]. split; [exact (zb_pf' _ _ hf)|split].
  - exact (transpS (fun X => x ∈ X) (sym (zb_ind_sem u v args i b b' hb hzb)) hx').
  - apply projs_ok_nil. exact (zt_projs _ _ _ _ _ hzb).
Qed.

Lemma zb_ni_empty : forall ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ~ ind_informative idecl ->
  pars_fit gz mdecl (subst_instance_valuation u v) args ->
  Box (gz.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros [m i] mdecl b u v args hd hm hinf hf.
  zb_open hd hm i b b' hb hb' hzb.
  have hinf' : ~ ind_informative b' by intros h; apply hinf; exact (proj1 (zb_informative _ _ _ hzb) h).
  pose proof (h := rm_empty _ _ modeled (mkInd kn i) md' b' u v args (zb_decl' i b' hb') hinf' (zb_pf _ _ hf)).
  rw (zt_sort _ _ _ _ _ hzb) in h. exact h.
Qed.

Lemma zb_ni_noctors : forall ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_ctors) = [] -> x ∈ gz.(g_ind) ind u v args -> Box FalseS.
Proof.
  intros [m i] mdecl b u v args x hd hm hc hx.
  zb_open hd hm i b b' hb hb' hzb.
  have hc' : b'.(ind_ctors) = [] by rw (zt_ctors _ _ _ _ _ hzb) hc.
  exact (rm_noctors _ _ modeled (mkInd kn i) md' b' u v args x (zb_decl' i b' hb') hc' hx).
Qed.

Lemma zb_ni_ctor : forall ind k mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gz.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
Proof.
  intros [m i] k mdecl b u v args hd hm.
  zb_open hd hm i b b' hb hb' hzb.
  pose proof (h := rm_ctor _ _ modeled (mkInd kn i) k md' b' u v args (zb_decl' i b' hb')).
  rw /ctor_sem (zt_ctor_val _ _ _ _ _ hzb) (zt_npars _ _ _ hz) in h. exact h.
Qed.

Lemma zb_ni_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gz.(g_branch) ind k u v pv cv ≡ branch_sem gz mdecl idecl k u v pv cv).
Proof.
  intros [m i] k mdecl b u v pv cv hd hm.
  destruct (zb_decl _ _ _ hd hm) as [-> hb]; cbn in hm, hb; subst.
  constructor. cbn. unfold branch_of. cbn. rw eqb_refl hb.
  exact (sym (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ (zb_ia _ i b hb))).
Qed.

Lemma zb_ni_closed : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_closed (declared_name Σc) mdecl idecl.
Proof.
  intros [m i] mdecl b hd hm. destruct (zb_decl _ _ _ hd hm) as [-> hb]. exact (clo _ _ hb).
Qed.

Lemma zb_ni_udecl : forall mdecl, declared_minductive Σc kn mdecl ->
  on_udecl Σc.(universes) mdecl.(ind_universes).
Proof.
  intros mdecl hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. exact hud.
Qed.

Lemma zb_ctor_at i b b' k c : mvp_zeta_body kn md i b = Some b' -> nth_error b.(ind_ctors) k = Some c ->
  nth_error b'.(ind_ctors) k = Some (mvp_zeta_ctor kn md i b c).
Proof. intros hzb hc. rw (zt_ctor_nth _ _ _ _ _ hzb) hc. reflexivity. Qed.

Lemma zb_ctag w i b k c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  tagree gz w g w (ctel c).
Proof. intros hb hc. exact (fstS (sndS (zb_ia w i b hb) k c hc)). Qed.

Lemma zb_csat w pv i b k c bs : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  tsat gz w (ctel c) (penv gz w md pv) bs -> tsat g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md' pv) bs.
Proof.
  intros hb hc h. have h1 := tsat_agree _ _ _ _ _ _ _ _ (zb_ctag w i b k c hb hc) (zb_penv w pv) h.
  rw /ctel /= (zt_penv _ _ _ hz). rw (zt_penv _ _ _ hz) /ctel in h1. exact (fstS (zs_tsat _ _ _ _ _) h1).
Qed.

Lemma zb_ni_small : forall ind mdecl idecl k cdecl v pv,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gz v (ptel mdecl) junk pv ->
  Box (tsmall gz v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv gz v mdecl pv)).
Proof.
  intros [m i] mdecl b k c v pv hd hm hc hv hprop hl hpv.
  zb_open hd hm i b b' hb hb' hzb.
  have hc' := zb_ctor_at _ _ _ _ _ hzb hc.
  have hv' : satisfies v (global_ext_constraints (Σn, md'.(ind_universes))) by rw (zt_univs _ _ _ hz).
  have hprop' : Sort.is_propositional b'.(ind_sort) = false by rw (zt_sort _ _ _ _ _ hzb).
  have hl' : #|pv| = context_assumptions md'.(ind_params) by rw (zt_params _ _ _ hz).
  destruct (rm_small _ _ modeled (mkInd kn i) md' b' k _ v pv (zb_decl' i b' hb') hc' hv' hprop' hl' (zb_tsat _ _ hpv)) as [h].
  constructor. rw (zt_sort _ _ _ _ _ hzb) (zt_penv _ _ _ hz) /ctel /= in h.
  have h1 := sndS (zs_tsmall _ _ _ _ _) h.
  refine (tsmall_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (zb_ctag v i b k c hb hc)) _ h1).
  intros n. rw -(zt_penv _ _ _ hz). exact (sym (zb_penv v pv n)).
Qed.

Lemma zb_ni_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0.
Proof.
  intros [m i] mdecl b s k c hd hm hp hs hk hc.
  zb_open hd hm i b b' hb hb' hzb.
  refine (rm_single_ctors _ _ modeled (mkInd kn i) md' b' s k _ (zb_decl' i b' hb') _ hs _ (zb_ctor_at _ _ _ _ _ hzb hc)).
  - rw (zt_sort _ _ _ _ _ hzb). exact hp.
  - rw (zt_kelim _ _ _ _ _ hzb). exact hk.
Qed.

Lemma zb_ni_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gz v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat gz v (ctel cdecl) (penv gz v mdecl pv) bs ->
  Box (all_in (fun x => x ≡ ∅) bs).
Proof.
  intros [m i] mdecl b s c v pv bs hd hm hp hs hk hc hv hl hpv hbs hsat.
  zb_open hd hm i b b' hb hb' hzb.
  refine (rm_single_args _ _ modeled (mkInd kn i) md' b' s _ v pv bs (zb_decl' i b' hb') _ hs _
            (zb_ctor_at _ _ _ _ _ hzb hc) _ _ (zb_tsat _ _ hpv) _ (zb_csat v pv i b 0 c bs hb hc hsat)).
  - rw (zt_sort _ _ _ _ _ hzb). exact hp.
  - rw (zt_kelim _ _ _ _ _ hzb). exact hk.
  - rw (zt_univs _ _ _ hz). exact hv.
  - rw (zt_params _ _ _ hz). exact hl.
  - rw zt_ass. exact hbs.
Qed.

Lemma zb_ni_irr : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort).
Proof.
  intros [m i] mdecl b hd hm hr.
  zb_open hd hm i b b' hb hb' hzb.
  rw -(zt_sort _ _ _ _ _ hzb). apply (rm_irr _ _ modeled (mkInd kn i) md' b' (zb_decl' i b' hb')).
  rw (zt_rel _ _ _ _ _ hzb). exact hr.
Qed.

Lemma zb_ni_idxcl : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  tclosed (declared_name Σc) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros [m i] mdecl b hd hm.
  zb_open hd hm i b b' hb hb' hzb.
  pose proof (h := rm_idxcl _ _ modeled (mkInd kn i) md' b' (zb_decl' i b' hb')).
  rw (zt_params _ _ _ hz) (zt_indices _ _ _ _ _ hzb) in h. exact h.
Qed.


Lemma zb_args_nc i b k c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  forallb (mvp_nocase_decl kn) c.(cstr_args) /\ forallb (mvp_nocase kn) c.(cstr_indices).
Proof.
  intros hb hc. unfold mvp_nocase_block, mvp_nocase_ctx in hnc. apply andb_prop in hnc. destruct hnc as [_ hbs].
  have hbb := proj1 (forallb_forall _ _) hbs b (nth_error_In _ _ hb).
  apply andb_prop in hbb. destruct hbb as [_ hcs].
  have hcc := proj1 (forallb_forall _ _) hcs c (nth_error_In _ _ hc).
  apply andb_prop in hcc. exact hcc.
Qed.

Lemma zb_idx_nc i b : nth_error md.(ind_bodies) i = Some b -> forallb (mvp_nocase_decl kn) b.(ind_indices).
Proof.
  intros hb. unfold mvp_nocase_block, mvp_nocase_ctx in hnc. apply andb_prop in hnc. destruct hnc as [_ hbs].
  have hbb := proj1 (forallb_forall _ _) hbs b (nth_error_In _ _ hb).
  apply andb_prop in hbb. exact (proj1 hbb).
Qed.

Lemma zb_cind w i b k c pv bs : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  cindices gz w md c pv bs ≡ cindices g w md c pv bs.
Proof.
  intros hb hc. unfold cindices.
  refine (trans (sndS (sndS (zb_ia w i b hb) k c hc) _) _). apply map_interp_env.
  exact (tenv_agree _ _ _ _ _ _ _ _ (zb_ctag w i b k c hb hc) (penv_agree _ _ _ _ _ _ (zb_ptag w))).
Qed.

Lemma zb_ni_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gz v (ptel mdecl) junk pv ->
  tsat gz v (ctel cdecl) (penv gz v mdecl pv) bs ->
  Box (tsat gz v (List.rev idecl.(ind_indices)) (penv gz v mdecl pv) (cindices gz v mdecl cdecl pv bs)).
Proof.
  intros [m i] mdecl b k c v pv bs hd hm hc hv hl hpv hsat.
  zb_open hd hm i b b' hb hb' hzb.
  have hc' := zb_ctor_at _ _ _ _ _ hzb hc.
  have hv' : satisfies v (global_ext_constraints (Σn, md'.(ind_universes))) by rw (zt_univs _ _ _ hz).
  have hl' : #|pv| = context_assumptions md'.(ind_params) by rw (zt_params _ _ _ hz).
  destruct (rm_cidx _ _ modeled (mkInd kn i) md' b' k _ v pv bs (zb_decl' i b' hb') hc' hv' hl'
              (zb_tsat _ _ hpv) (zb_csat v pv i b k c bs hb hc hsat)) as [h].
  constructor. rw (zt_indices _ _ _ _ _ hzb) in h.
  have h1 := transpS (fun X => tsat g v (List.rev (ind_indices b)) (penv g v md' pv) X)
                     (trans (zt_cindices _ _ _ hz g v pv i b c bs) (sym (zb_cind v i b k c pv bs hb hc))) h.
  assert (ht : tagree gz v g v (List.rev (ind_indices b))) by (apply zeta_tagree; rw forallb_rev; exact (zb_idx_nc i b hb)).
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht) (fun n => sym (zb_penv v pv n)) h1).
Qed.

Lemma zb_ni_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl.
Proof.
  intros [m i] mdecl b k c q dd Δd ind' u' args' s' hd hm hc hq hbd hdec hind.
  zb_open hd hm i b b' hb hb' hzb.
  have hc' := zb_ctor_at _ _ _ _ _ hzb hc.
  destruct (mvp_smash_nth _ q dd hq hbd) as [pre [es _]].
  destruct (mvp_decompose_zt (skipn (S q) (cstr_args c)) 0 _ _ _ _ _ _ _ hdec) as [Δ' [hdec' _]].
  have hq' : nth_error (cstr_args (mvp_zeta_ctor kn md i b c)) #|pre| =
             Some (map_decl (mvp_zt 0 (skipn (S q) (cstr_args c))) dd).
  { change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es (@nth_error_app2 _ pre _ #|pre| (le_n _)) Nat.sub_diag. reflexivity. }
  have hbd' : decl_body (map_decl (mvp_zt 0 (skipn (S q) (cstr_args c))) dd) = None by rw /map_decl /= hbd.
  pose proof (h := rm_recarg _ _ modeled (mkInd kn i) md' b' k _ #|pre| _ Δ' ind' _ _ s'
      (zb_decl' i b' hb') hc' hq' hbd' hdec' hind).
  rw /abstract_ind_instance (zt_univs _ _ _ hz) in h. exact h.
Qed.

Lemma zs_forallb_true (l : list term) : forallb (fun _ => true) l.
Proof. induction l; cbn; auto. Qed.

Lemma zb_rec_ih u v w P i b k c pv bs : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  rec_ih g kn u v w P (mvp_zeta_ctor kn md i b c) (tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md' pv) bs) ->
  rec_ih gz kn u v w P c (tenv gz w (ctel c) (penv gz w md pv) bs).
Proof.
  intros hb hc h q dd Δd ind' u' args' s' hq hbd hdec hind e he hx.
  destruct (List.nth_error_split _ _ hq) as [l1 [l2 [ea hl1]]]. subst q.
  have eo : skipn (S #|l1|) (cstr_args c) = l2 by rw ea zs_skipn_mid.
  destruct (mvp_smash_nth _ #|l1| dd hq hbd) as [pre [es _]]. rw eo in es.
  destruct (mvp_decompose_zt l2 0 _ _ _ _ _ _ _ hdec) as [Δ' [hdec' hlen]].
  have hq' : nth_error (cstr_args (mvp_zeta_ctor kn md i b c)) #|pre| = Some (map_decl (mvp_zt 0 l2) dd).
  { change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es (@nth_error_app2 _ pre _ #|pre| (le_n _)) Nat.sub_diag. reflexivity. }
  have hbd' : decl_body (map_decl (mvp_zt 0 l2) dd) = None by rw /map_decl /= hbd.
  (* the environments *)
  have hnc2 : forallb (mvp_nocase_decl kn) l2.
  { have h0 := proj1 (zb_args_nc i b k c hb hc). rw ea forallb_app /= in h0.
    apply andb_prop in h0. destruct h0 as [_ h0]. apply andb_prop in h0. exact (proj2 h0). }
  have hncT : mvp_nocase kn dd.(decl_type).
  { have h0 := proj1 (zb_args_nc i b k c hb hc). rw ea forallb_app /= in h0.
    apply andb_prop in h0. destruct h0 as [_ h0]. apply andb_prop in h0. destruct h0 as [h0 _].
    unfold mvp_nocase_decl in h0. apply andb_prop in h0. exact (proj2 h0). }
  assert (tag2 : tagree gz w g w (List.rev l2)) by (apply zeta_tagree; rw forallb_rev; exact hnc2).
  pose (A0 := tenv gz w (List.rev l2) (penv gz w md pv) bs).
  pose (B0 := tenv g w (List.rev l2) (penv g w md' pv) bs).
  pose (Bz := tenv g w (List.rev (smash_context [] l2)) (penv g w md' pv) bs).
  pose proof (fab := tenv_agree _ _ _ _ _ _ _ _ tag2 (zb_penv w pv) : forall n, A0 n ≡ B0 n).
  assert (fa : forall n, tenv gz w (ctel c) (penv gz w md pv) bs (S #|l1| + n) ≡ A0 n).
  { intros n. rw /ctel ea. replace (S #|l1| + n) with (#|l1| + S n) by lia.
    exact (zs_tenv_mid gz w l2 dd l1 _ bs (S n) hbd). }
  assert (fb : tenv gz w (ctel c) (penv gz w md pv) bs #|l1| ≡ hd ∅ (skipn (context_assumptions (List.rev l2)) bs)).
  { rw /ctel ea. have e0 := zs_tenv_mid gz w l2 dd l1 (penv gz w md pv) bs 0 hbd.
    rw Nat.add_0_r in e0. exact e0. }
  assert (fc : forall n, tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md' pv) bs (S #|pre| + n) ≡ Bz n).
  { intros n. rw /ctel. change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es. replace (S #|pre| + n) with (#|pre| + S n) by lia.
    exact (zs_tenv_mid g w (smash_context [] l2) _ pre _ bs (S n) hbd'). }
  assert (fd : tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md' pv) bs #|pre| ≡
            hd ∅ (skipn (context_assumptions (List.rev l2)) bs)).
  { rw /ctel. change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es. have e0 := zs_tenv_mid g w (smash_context [] l2) _ pre (penv g w md' pv) bs 0 hbd'.
    rw Nat.add_0_r in e0. refine (trans e0 _). cbn.
    rw !context_assumptions_rev mvp_zeta_smash_assumptions. reflexivity. }
  (* step 1: from gz to g *)
  destruct (zs_rec_transport gz g w (fun _ t => t) (mvp_nocase kn) A0 B0
    (fun _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
    (fun _ ind0 u0 a0 => eq_sym (f_equal (tInd ind0 u0) (map_id a0))) (fun _ _ _ _ => eq_refl)
    (fun _ _ _ _ _ h0 => andb_prop _ _ h0) (fun _ _ _ h0 => h0) (fun _ _ _ h0 => h0) (fun _ _ _ h0 => h0)
    (fun j t Ea Eb hlo ha hb0 ht =>
       trans (zeta_interp g kn md w Ea t ht)
             (interp_ext g w t Ea Eb (zs_env_agree j B0 Ea Eb hlo (fun n => trans (ha n) (fab n)) hb0)))
    _ _ _ _ _ _ _ hdec hncT 0 (fun n => tenv gz w (ctel c) (penv gz w md pv) bs (S #|l1| + n)) B0)
    as [d1 [_ m1]].
  { split; [intros n hn; exfalso; lia|split; [exact fa|intros n; reflexivity]]. }
  (* step 2: from the zeta'd telescope *)
  destruct (zs_rec_transport g g w (fun j t => mvp_zt j l2 t) (fun _ => true) Bz B0
    (fun j na sA sB A B => mvp_zt_prod l2 j na sA sB A B) (fun j s0 s1 A => mvp_zt_up l2 j s0 s1 A)
    (fun j ind0 u0 a0 => mvp_zt_ind l2 j ind0 u0 a0) (fun j T0 s0 f0 => mvp_zt_upA l2 j T0 s0 f0)
    (fun _ _ _ _ _ _ => conj eq_refl eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ a0 _ => zs_forallb_true a0)
    (fun _ _ _ _ => eq_refl)
    (fun j t Ea Eb h1 h2 h3 _ => zs_zt_shift g w l2 (penv g w md' pv) bs j t Ea Eb h1 h2 h3)
    _ _ _ _ _ _ _ hdec eq_refl 0 (fun n => tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md' pv) bs (S #|pre| + n)) B0)
    as [d2 [u2 m2]].
  { split; [intros n hn; exfalso; lia|split; [exact fc|intros n; reflexivity]]. }
  pose proof (h1 := h #|pre| _ Δ' ind' u' _ s' hq' hbd' hdec' hind). rw hlen in h1.
  have he2 := transpS (fun X => e ∈ X) (sym d2) (transpS (fun X => e ∈ X) d1 he).
  have m1' := m1 e. rw map_id in m1'.
  have eqM := trans (m2 e) (sym m1').
  have eqU := trans (u2 _ e) (fequal (fun f => uncn #|Δd| (decl_type dd) f e) (trans fd (sym fb))).
  have hx2 := transpS (fun Y => _ ∈ g_ind g ind' u v Y) (sym eqM)
                (transpS (fun X => X ∈ g_ind g ind' u v _) (sym eqU) hx).
  have r := h1 e he2 hx2.
  exact (transpS (fun Y => P _ Y _) eqM (transpS (fun X => P _ _ X) eqU r)).
Qed.

Lemma zb_ni_rec : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
  declared_minductive Σc kn mdecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| -> rec_step gz kn mdecl u v P ->
  forall j a x, x ∈ gz.(g_ind) (mkInd kn j) u v a -> Box (P j a x).
Proof.
  intros φ mdecl u v P hdm hv hu hstep j a x hx.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-.
  have hu' : #|u| = #|abstract_instance md'.(ind_universes)| by rw (zt_univs _ _ _ hz).
  refine (rm_rec _ _ modeled φ kn md' u v P _ hv hu' _ j a x hx); [left; reflexivity|].
  intros i b' k c' pv iv bs hb' hc' hl hpv hfit hih.
  destruct (zt_body_at' _ _ _ hz i b' hb') as [b [hb hzb]].
  rw (zt_ctor_nth _ _ _ _ _ hzb) in hc'.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hc; cbn in hc'; [|discriminate].
  injection hc' as <-.
  rw (zt_ctor_val _ _ _ _ _ hzb). apply (hstep i b k c pv iv bs hb hc).
  - rw -(zt_npars _ _ _ hz). exact hl.
  - exact (zb_tsat' _ _ hpv).
  - exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ (zb_ia _ i b hb))
             (zt_fits_bwd _ _ _ hz _ _ _ i b b' hzb _ _ _ hfit)).
  - exact (zb_rec_ih u v _ P i b k c pv bs hb hc hih).
Qed.

Lemma zb_genv_ok : genv_ok gz.
Proof. exact (zeta_genv_ok g kn md hg). Qed.

Lemma zb_agree : genv_agree (fun c => negb (kn == c)) gz g0.
Proof.
  destruct agree as [a1 [a2 [a3 a4]]]. split; [exact a1|split; [exact a2|split; [exact a3|]]].
  intros ind k u v pv cv hn. refine (trans _ (a4 ind k u v pv cv hn)). cbn. unfold branch_of.
  destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [|reflexivity].
  rw e eqb_refl in hn. discriminate.
Qed.

Definition zb_new_ind_model : new_ind_model Σc gz kn.
Proof.
  refine {| ni_ind := zb_ni_ind; ni_sub := zb_ni_sub; ni_empty := zb_ni_empty; ni_noctors := zb_ni_noctors;
            ni_ctor := zb_ni_ctor; ni_branch := zb_ni_branch; ni_closed := zb_ni_closed;
            ni_udecl := zb_ni_udecl; ni_small := zb_ni_small; ni_single_ctors := zb_ni_single_ctors;
            ni_single_args := zb_ni_single_args; ni_irr := zb_ni_irr; ni_rec := zb_ni_rec;
            ni_recarg := zb_ni_recarg; ni_idxcl := zb_ni_idxcl; ni_cidx := zb_ni_cidx |}.
  - intros [m i] mdecl b hd hm hp. destruct (zb_decl _ _ _ hd hm) as [-> hb]. elim hp.
    destruct (zt_body_at _ _ _ hz _ _ hb) as [b' [_ hzb]]. exact (zt_projs _ _ _ _ _ hzb).
  - intros [m i] mdecl b c v pv bs hd hm hp. destruct (zb_decl _ _ _ hd hm) as [-> hb]. elim hp.
    destruct (zt_body_at _ _ _ hz _ _ hb) as [b' [_ hzb]]. exact (zt_projs _ _ _ _ _ hzb).  - (* no variance on a nested block ([mvp_block_okb]) *)
    intros φ [m i] mdecl b vr u u' v args hd hm hvr. destruct (zb_decl _ _ _ hd hm) as [-> _].
    rw hnov in hvr. discriminate.
Defined.

(** The model of the zeta'd block, with the branches of the declared
    block, is a model of the declared block. *)
Theorem zb_env_model_cons : realized_env_model Σc (zeta_genv g kn md).
Proof. exact (env_model_cons_ind univs retro kn md rest g0 gz fkn modeled0 zb_genv_ok zb_agree zb_new_ind_model). Qed.

End ZTransport.

(** * Run 193 (moved from ModelNestedContainerModel.v, run 192): the zeta
    image of a declared let-in block is a [container_model]
    (ModelNestedIndexedRealization.v).  Kept in this module rather than in a
    wrapper functor: every extra [Include] layer costs ~32 KB in each .vo
    of the born include chain. *)

(** ** The zeta image of a let-in block *)

Lemma zt_smash_nth_rev Γ : forall q' dd', nth_error (smash_context [] Γ) q' = Some dd' ->
  exists q dd, nth_error Γ q = Some dd /\ dd.(decl_body) = None /\ q' = context_assumptions (firstn q Γ).
Proof.
  induction Γ as [|d Γ IH]; intros q' dd' h; [destruct q'; discriminate|].
  destruct (decl_body d) as [bd|] eqn:hd.
  - rw (mvp_smash_nil_let _ _ _ hd) in h. destruct (IH _ _ h) as [q [dd [h1 [h2 h3]]]].
    exists (S q), dd. split; [exact h1|split; [exact h2|]]. cbn. rw hd. exact h3.
  - rw (mvp_smash_nil_ass _ _ hd) in h. destruct q' as [|q'].
    + exists 0, d. split; [reflexivity|split; [exact hd|reflexivity]].
    + cbn in h. destruct (IH _ _ h) as [q [dd [h1 [h2 h3]]]].
      exists (S q), dd. split; [exact h1|split; [exact h2|]]. cbn. rw hd h3. reflexivity.
Qed.

Section ZCM.
Context (kn : kername) (md md' : mutual_inductive_body) (hz : mvp_zeta_block kn md = Some md').

(** The induction hypotheses of a constructor give those of its zeta image. *)
Lemma zt_rec_ih_rev g u v w P i b c pv bs : zt_recarg_ok kn c.(cstr_args) ->
  rec_ih g kn u v w P c (tenv g w (ctel c) (penv g w md pv) bs) ->
  rec_ih g kn u v w P (mvp_zeta_ctor kn md i b c) (tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md' pv) bs).
Proof.
  intros hzr h q' dd' Δd ind' u' args' s' hq' hbd' hdec hind e he hx.
  rw (zt_penv kn md md' hz g w pv) in he hx |- *.
  change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)) in hq'.
  destruct (zt_smash_nth_rev _ _ _ hq') as [q [dd [hq [hbd eq']]]].
  destruct (List.nth_error_split _ _ hq) as [l1 [l2 [ea hl1]]]. subst q.
  have eo : skipn (S #|l1|) (cstr_args c) = l2 by rw ea zs_skipn_mid.
  destruct (mvp_smash_nth _ #|l1| dd hq hbd) as [pre [es hpre]]. rw eo in es.
  have hq2 : nth_error (smash_context [] (cstr_args c)) #|pre| = Some (map_decl (mvp_zt 0 l2) dd).
  { rw es (@nth_error_app2 _ pre _ #|pre| (le_n _)) Nat.sub_diag. reflexivity. }
  subst q'. rw -hpre in hq' he hx |- *. rw hq2 in hq'. injection hq' as <-.
  cbn [decl_type map_decl] in hdec, he, hx |- *.
  destruct (hzr #|l1| dd hq hbd Δd ind' u' args' s' ltac:(rw eo; exact hdec) hind) as [Δ0 [args0 [s0 hdec0]]].
  destruct (mvp_decompose_zt l2 0 _ _ _ _ _ _ _ hdec0) as [Δ' [hdec' hlen]].
  rw hdec' in hdec. injection hdec as <- <- <-. rw hlen in he hx |- *.
  set (Eo := tenv g w (ctel c) (penv g w md pv) bs) in *.
  set (Ez := tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md pv) bs) in *.
  pose (B0 := tenv g w (List.rev l2) (penv g w md pv) bs).
  pose (Bz := tenv g w (List.rev (smash_context [] l2)) (penv g w md pv) bs).
  have hbdz : decl_body (map_decl (mvp_zt 0 l2) dd) = None by rw /map_decl /= hbd.
  assert (fa : forall n, Eo (S #|l1| + n) ≡ B0 n).
  { intros n. unfold Eo. rw /ctel ea. replace (S #|l1| + n) with (#|l1| + S n) by lia.
    exact (zs_tenv_mid g w l2 dd l1 _ bs (S n) hbd). }
  assert (fb : Eo #|l1| ≡ hd ∅ (skipn (context_assumptions (List.rev l2)) bs)).
  { unfold Eo. rw /ctel ea. have e0 := zs_tenv_mid g w l2 dd l1 (penv g w md pv) bs 0 hbd.
    rw Nat.add_0_r in e0. exact e0. }
  assert (fc : forall n, Ez (S #|pre| + n) ≡ Bz n).
  { intros n. unfold Ez. rw /ctel. change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es. replace (S #|pre| + n) with (#|pre| + S n) by lia.
    exact (zs_tenv_mid g w (smash_context [] l2) _ pre _ bs (S n) hbdz). }
  assert (fd : Ez #|pre| ≡ hd ∅ (skipn (context_assumptions (List.rev l2)) bs)).
  { unfold Ez. rw /ctel. change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es. have e0 := zs_tenv_mid g w (smash_context [] l2) _ pre (penv g w md pv) bs 0 hbdz.
    rw Nat.add_0_r in e0. refine (trans e0 _). cbn.
    rw !context_assumptions_rev mvp_zeta_smash_assumptions. reflexivity. }
  destruct (zs_rec_transport g g w (fun j t => mvp_zt j l2 t) (fun _ => true) Bz B0
    (fun j na sA sB A B => mvp_zt_prod l2 j na sA sB A B) (fun j s0 s1 A => mvp_zt_up l2 j s0 s1 A)
    (fun j ind0 u0 a0 => mvp_zt_ind l2 j ind0 u0 a0) (fun j T0 s1 f0 => mvp_zt_upA l2 j T0 s1 f0)
    (fun _ _ _ _ _ _ => conj eq_refl eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ a0 _ => zs_forallb_true a0)
    (fun _ _ _ _ => eq_refl)
    (fun j t Ea Eb h1 h2 h3 _ => zs_zt_shift g w l2 (penv g w md pv) bs j t Ea Eb h1 h2 h3)
    _ _ _ _ _ _ _ hdec0 eq_refl 0 (fun n => Ez (S #|pre| + n)) (fun n => Eo (S #|l1| + n)))
    as [d2 [u2 m2]].
  { split; [intros n hn; exfalso; lia|split; [exact fc|exact fa]]. }
  have he0 := transpS (fun X => e ∈ X) d2 he.
  have eqU := trans (u2 _ e) (fequal (fun f => uncn #|Δ0| (decl_type dd) f e) (trans fd (sym fb))).
  have eqM := m2 e.
  have hx0 := transpS (fun Y => _ ∈ g_ind g ind' u v Y) eqM (transpS (fun X => X ∈ g_ind g ind' u v _) eqU hx).
  have r := h #|l1| dd Δ0 ind' u' args0 s0 hq hbd hdec0 hind e he0 hx0.
  exact (transpS (fun Y => P _ Y _) (sym eqM) (transpS (fun X => P _ _ X) (sym eqU) r)).
Qed.

Lemma container_model_zeta {cf : checker_flags} Σ g (modeled : realized_env_model Σ g)
  (declared : declared_minductive Σ kn md) φ u (instance : consistent_instance_ext (Σ, φ) md.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ, φ))) (hzr : zt_block_recarg_ok kn md) :
  container_model g kn md' u v.
Proof.
  split.
  - exact (rm_ok _ _ modeled).
  - unfold iblock_inst_len. rw (zt_univs kn md md' hz). exact (consistent_instance_length instance).
  - intros b' body' args hb' inf' pf'.
    destruct (zt_body_at' kn md md' hz b' body' hb') as [body [hb hzb]].
    have inf := proj1 (zb_informative kn md b' body body' hzb) inf'.
    have pf := zt_pars_fit' kn md md' hz g _ args pf'.
    exact (trans (iblock_decl_ind Σ g modeled kn md declared φ u instance v valid b' body args hb inf pf)
                 (zb_ind_sem0 kn md md' g hz u v args b' body body' hzb)).
  - intros P step' j a x hx.
    refine (iblock_decl_rec Σ g modeled kn md declared φ u instance v valid P _ j a x hx).
    intros i b k c pv iv bs hb hc hl hpv hfit hih.
    destruct (zt_body_at kn md md' hz i b hb) as [b' [hb' hzb]].
    rw -(zt_ctor_val kn md i b b' hzb k bs).
    refine (step' i b' k (mvp_zeta_ctor kn md i b c) pv iv bs hb' _ _ _ _ _).
    + rw (zt_ctor_nth kn md i b b' hzb k) hc. reflexivity.
    + rw (zt_npars kn md md' hz). exact hl.
    + rw (zt_ptel kn md md' hz). exact hpv.
    + exact (zt_fits_fwd kn md md' hz g _ pv i b b' hzb iv k bs hfit).
    + exact (zt_rec_ih_rev g u v _ P i b c pv bs (hzr i b k c hb hc) hih).
Qed.
End ZCM.

(** ** Run 193: a container block that is declared, or the zeta image of a
    declared let-in block whose recursive arguments are let-free
    ([zt_block_recarg_ok]); the born pipeline's [hk_decl] hypothesis
    concludes this disjunction, and its model consumers only need the
    [container_model] it yields. *)
Definition container_decl_z {cf : checker_flags} (Σ : global_env) kn (cmd : mutual_inductive_body) : Prop :=
  declared_minductive Σ kn cmd \/
  exists cmd0, declared_minductive Σ kn cmd0 /\ zt_block_recarg_ok kn cmd0 /\ mvp_zeta_block kn cmd0 = Some cmd.

Lemma container_model_decl_z {cf : checker_flags} Σ g (modeled : realized_env_model Σ g) kn cmd
  (hd : container_decl_z Σ kn cmd) φ u (instance : consistent_instance_ext (Σ, φ) cmd.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ, φ))) : container_model g kn cmd u v.
Proof.
  destruct hd as [hd|[cmd0 [hd [hzr hz]]]].
  - exact (container_model_decl Σ g modeled kn cmd hd φ u instance v valid).
  - have [_ [_ [_ [_ [hu _]]]]] := mvp_zeta_block_inv kn cmd0 cmd hz.
    rw hu in instance.
    exact (container_model_zeta kn cmd0 cmd hz Σ g modeled hd φ u instance v valid hzr).
Qed.

End ModelNestedZetaBlock.
