(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelFixNested ModelAccess.

(** * Positive argument types are accessible readings of the block (run 242, T1)

    The interpretation of a constructor argument type [t], with the block's
    types read off a tuple [X] ([gfam] at [AC.famT X]), is an operator
    [opT v γ t] on tuples.  For a positive argument it is an accessible
    reading ([AC.AccR]) with explicit support data ([accd]):
    - [acc_of_mpos]: every structurally positive argument ([mpos_arg]);
    - [acc_of_nest_sem]: a nested occurrence whose interpretation is the
      least tuple [AC.Nest] of a jointly accessible container operator
      ([nest_sem]), via [AC.lfpP_acc];
    - [acc_of_cpa]: every argument accepted by the default criterion
      [comparison_positive_argument] (no temporary heads), from two
      explicit semantic premises: [red_sem] (the positivity reduction
      preserves the interpretation) and [nest_sem] at each [cpa_nested]
      occurrence.  Discharging these from the container's own model and the
      soundness of [comparison_abstract_nested_constructor] is not done here
      (design note [design/R242-nested-block.md]). *)
(** The body is a functor over [FixOkT] (see [ModelFixNested]); [ModelBlockN] includes
    it on top of [ModelGlobal]. [ModelAccPos] below is the standalone instance. *)
Module ModelAccPosF (Import Z : IZFU) (Import M : FixOkT Z).
Include ModelFixNestedF Z M.
Import L.
Set Default Goal Selector "!".

Section AccPos.
Context (n : nat) (g0 : genv) (kn : kername) (bnd : nat -> ZFSet).

(** The interpretation of [t] as an operator on tuples. *)
Definition opT (v : valuation) (γ : nat -> ZFSet) (t : term) : (ZFSet -> ZFSet) -> ZFSet :=
  fun X => interp (gfam g0 kn bnd (AC.famT X)) v γ t.

(** Accessibility with its support data. *)
Record accd (F : (ZFSet -> ZFSet) -> ZFSet) : Type := mk_accd {
  ad_A : ZFSet;
  ad_B : ZFSet -> ZFSet;
  ad_g : ZFSet -> ZFSet -> ZFSet;
  ad_acc : AC.AccR n F ad_A ad_B ad_g }.
Arguments ad_A {F}. Arguments ad_B {F}. Arguments ad_g {F}. Arguments ad_acc {F}.

(** [t] is an accessible reading in every valuation and environment. *)
Definition apos (t : term) : Type := forall v γ, accd (opT v γ t).

Lemma AccR_weakA F A A' B g : A ⊂ A' -> AC.AccR n F A B g -> AC.AccR n F A' B g.
Proof.
  intros hA h X hX x hx. destruct (h X hX x hx) as [h1 [h2 h3]].
  split; [|split; [exact h2|exact h3]].
  intros b hb. exact (hA b (h1 b hb)).
Qed.

Definition accd_ext F F' (e : forall X, F X ≡ F' X) (a : accd F) : accd F' :=
  mk_accd F' (ad_A a) (ad_B a) (ad_g a)
    (AC.AccR_ext n F F' _ _ _ _ _ e (fun _ => eqS_refl _) (fun _ _ => eqS_refl _) (ad_acc a)).

(** A block-free type is a constant reading. *)
Lemma opT_noocc v γ t X : no_ind_occ kn t -> opT v γ t (fun _ => ∅) ≡ opT v γ t X.
Proof. intros h. exact (interp_gfam_noocc g0 kn bnd _ _ v γ t h). Qed.

Definition acc_noocc v γ t (h : no_ind_occ kn t) : accd (opT v γ t) :=
  accd_ext _ _ (fun X => opT_noocc v γ t X h)
    (mk_accd _ ∅ (fun _ => ∅) (fun _ _ => ∅) (AC.acc_const n (opT v γ t (fun _ => ∅)))).

(** A fibre of the block: one hole. *)
Lemma acc_fib j a :
  AC.AccR n (fun X => fib bnd (AC.famT X) j a) oneS (fun _ => oneS)
    (fun x _ => ⟨ AC.fcode j a ; x ⟩).
Proof.
  intros X hX x hx. apply ZFincomp in hx. destruct hx as [hb hx].
  split; [|split].
  - intros b h. exact h.
  - intros b _. apply AC.InT_pair. exact hx.
  - intros X' _ hit. apply ZFincomp. split; [exact hb|].
    exact (fstS (AC.InT_pair X' _ _) (hit ∅ empty_in_oneS)).
Qed.

(** Propositional products over a hole-free domain. *)
Lemma acc_propPi D (F : ZFSet -> (ZFSet -> ZFSet) -> ZFSet) A (B : ZFSet -> ZFSet -> ZFSet)
    (g : ZFSet -> ZFSet -> ZFSet -> ZFSet) :
  (forall d, d ∈ D -> AC.AccR n (F d) A (B d) (g d)) ->
  AC.AccR n (fun X => propPi D (fun d => F d X)) (D ⨯ A)
    (fun _ => AC.dpairs D (fun d => B d ∅))
    (fun _ p => g (pfst p) ∅ (psnd p)).
Proof.
  intros h X hX x hx. apply ZFincomp in hx. destruct hx as [hx1 hall].
  split; [|split].
  - apply AC.dpairs_sub. intros d hd. exact (fstS (h d hd X hX ∅ (hall d hd))).
  - intros p hp. apply AC.in_dpairs in hp. destruct hp as [d [hd [b [hb e]]]].
    destruct (h d hd X hX ∅ (hall d hd)) as [_ [hg _]].
    refine (transpS (fun q => AC.InT X (g (pfst q) ∅ (psnd q))) (sym e) _).
    refine (transpS (fun q => AC.InT X (g q ∅ _)) (sym (AC.pfst_eq _ _ _ (eqS_refl _))) _).
    refine (transpS (fun q => AC.InT X (g d ∅ q)) (sym (AC.psnd_eq _ _ _ (eqS_refl _))) _).
    exact (hg b hb).
  - intros X' hX' hit. apply ZFincomp. split; [exact hx1|].
    intros d hd. destruct (h d hd X hX ∅ (hall d hd)) as [_ [_ hs]].
    apply (hs X' hX'). intros b hb.
    assert (hp : ⟨ d ; b ⟩ ∈ AC.dpairs D (fun d => B d ∅)).
    { apply (sndS (AC.in_dpairs _ _ _)). exists d. split; [exact hd|].
      exists b. split; [exact hb|reflexivity]. }
    pose proof (hit _ hp) as hi.
    refine (transpS (fun q => AC.InT X' (g q ∅ _)) (AC.pfst_eq _ _ _ (eqS_refl _)) _).
    refine (transpS (fun q => AC.InT X' (g _ ∅ q)) (AC.psnd_eq _ _ _ (eqS_refl _)) _).
    exact hi.
Qed.
(** Products over a block-free domain: the domain is a constant reading,
    the codomain an accessible reading at every point. *)
Section Prod.
Context (D : (ZFSet -> ZFSet) -> ZFSet) (D0 : ZFSet) (eD : forall X, D0 ≡ D X).
Context (G : ZFSet -> (ZFSet -> ZFSet) -> ZFSet) (h : forall d, accd (G d)).

Definition prodA : ZFSet := ⋃ (repl D0 (fun d => ad_A (h d))).

Lemma prodA_sub d : d ∈ D0 -> ad_A (h d) ⊂ prodA.
Proof.
  intros hd a ha. apply ZFinunion. exists (ad_A (h d)). split; [exact (repl_in _ _ _ hd)|exact ha].
Qed.

Lemma prod_acc_each d : d ∈ D0 -> AC.AccR n (G d) prodA (ad_B (h d)) (ad_g (h d)).
Proof. intros hd. exact (AccR_weakA _ _ _ _ _ (prodA_sub d hd) (ad_acc (h d))). Qed.

Definition acc_setPi m : accd (fun X => setPi m (D X) (fun d => G d X)) :=
  accd_ext (fun X => setPi m D0 (fun d => G d X)) _
    (fun X => fequal (fun Z => setPi m Z (fun d => G d X)) (eD X))
    (mk_accd _ _ _ _ (AC.acc_pi n m D0 G prodA (fun d => ad_B (h d)) (fun d => ad_g (h d))
       prod_acc_each)).

Definition acc_propPi_dom : accd (fun X => propPi (D X) (fun d => G d X)) :=
  accd_ext (fun X => propPi D0 (fun d => G d X)) _
    (fun X => fequal (fun Z => propPi Z (fun d => G d X)) (eD X))
    (mk_accd _ _ _ _ (acc_propPi D0 G prodA (fun d => ad_B (h d)) (fun d => ad_g (h d))
       prod_acc_each)).
End Prod.

Definition acc_prod_noocc v γ na sA sB A B (hA : no_ind_occ kn A) (hB : apos B) :
    accd (opT v γ (tProd na sA sB A B)).
Proof.
  unfold opT. cbn. destruct (Sort.is_propositional sB).
  - exact (acc_propPi_dom (fun X => opT v γ A X) (opT v γ A (fun _ => ∅))
             (fun X => opT_noocc v γ A X hA) (fun d => opT v (scons d γ) B)
             (fun d => hB v (scons d γ))).
  - exact (acc_setPi (fun X => opT v γ A X) (opT v γ A (fun _ => ∅))
             (fun X => opT_noocc v γ A X hA) (fun d => opT v (scons d γ) B)
             (fun d => hB v (scons d γ)) _).
Defined.

(** ** Structurally positive arguments *)
Theorem acc_of_mpos mdecl Γ t : mpos_arg kn mdecl Γ t -> apos t.
Proof.
  induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH|Γ su su' ty _ IH];
    intros v γ.
  - exact (acc_noocc v γ ty hty).
  - destruct hat as [hkn _].
    refine (accd_ext (fun X => fib bnd (AC.famT X) (inductive_ind ind)
                       (map (interp (gfam g0 kn bnd (AC.famT (fun _ => ∅))) v γ) l)) _ _
              (mk_accd _ _ _ _ (acc_fib _ _))).
    intros X. unfold opT. cbn. rw hkn eqb_refl.
    apply (fequal (fib bnd (AC.famT X) (inductive_ind ind))).
    apply map_interp_gfam_noocc. eapply All_impl; [exact hall|]. intros t ht. exact ht.
  - refine (accd_ext _ _ _ (IH v γ)). intros X. exact (interp_subst0 _ _ _ _ _).
  - exact (acc_prod_noocc v γ na sA sB ty ty' hty IH).
  - exact (IH v γ).
Qed.
(** ** Nested occurrences

    A nested occurrence [C params idx] whose interpretation, as an operator
    on the block's tuple [X], is the least tuple [AC.Nest Θ X] of a
    container operator [Θ X Y] jointly accessible in the outer holes [X]
    and the container's own holes [Y] (read at a fixed code [j]). *)
Record nest_sem (F : (ZFSet -> ZFSet) -> ZFSet) : Type := mk_nest_sem {
  ns_Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet;
  ns_AX : ZFSet; ns_AY : ZFSet;
  ns_hAX : ns_AX ∈ 𝕍 n; ns_hAY : ns_AY ∈ 𝕍 n;
  ns_BX : ZFSet -> ZFSet -> ZFSet; ns_BY : ZFSet -> ZFSet -> ZFSet;
  ns_gX : ZFSet -> ZFSet -> ZFSet -> ZFSet; ns_gY : ZFSet -> ZFSet -> ZFSet -> ZFSet;
  ns_maps : AC.JMaps n ns_Θ;
  ns_acc : AC.JAcc n ns_Θ ns_AX ns_AY ns_BX ns_BY ns_gX ns_gY;
  ns_j : ZFSet;
  ns_eq : forall X, AC.Nest n ns_Θ X ns_j ≡ F X }.

Definition acc_of_nest_sem F (s : nest_sem F) : accd F :=
  accd_ext _ F (ns_eq F s)
    (mk_accd _ _ _ _ (AC.lfpP_acc n (ns_Θ F s) (ns_AX F s) (ns_AY F s) (ns_hAX F s) (ns_hAY F s)
       (ns_BX F s) (ns_BY F s) (ns_gX F s) (ns_gY F s) (ns_maps F s) (ns_acc F s) (ns_j F s))).

(** ** The default criterion

    [comparison_positive_argument] reads through [positivity_reduction]
    ([cpa_reduction]); the interpretation follows it by [red_sem].  The
    nesting rule [cpa_nested] checks the instantiated container
    constructors; its semantic content is [nest_sem]. *)
Definition red_sem (Σ : global_env_ext) : SProp :=
  forall Γ t r, positivity_reduction Σ Γ t r -> forall v γ X, opT v γ r X ≡ opT v γ t X.

Theorem acc_of_cpa {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) mdecl
  (hred : red_sem Σ)
  (hnest : forall Γ ind u args, inductive_mind ind <> kn ->
     comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ (tInd ind u args) ->
     forall v γ, nest_sem (opT v γ (tInd ind u args))) :
  forall Γ t, comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ t -> apos t.
Proof.
  fix IH 3. intros Γ t positive. pose proof positive as keep. depelim positive; intros v γ.
  - apply acc_noocc. unfold no_block_occ in i. now rtoProp.
  - apply (acc_of_mpos mdecl Γ). eapply mpos_concl; [eassumption| |eassumption].
    eapply All_impl; [eassumption|]. intros x [hx]. unfold no_block_occ in hx. now rtoProp.
  - apply acc_prod_noocc; [unfold no_block_occ in i; now rtoProp|].
    exact (IH _ _ positive).
  - refine (accd_ext _ _ _ (IH _ _ positive v γ)). intros X. exact (interp_subst0 _ _ _ _ _).
  - change (positivity_reduction Σ Γ t reduct) in p.
    exact (accd_ext _ _ (hred _ _ _ p v γ) (IH _ _ positive v γ)).
  - destruct i.
  - apply acc_of_nest_sem. exact (hnest _ _ _ _ n0 keep v γ).
  - exact (IH _ _ positive v γ).
  - exact (IH _ _ positive v γ).
Qed.
(** ** The container invariant (one recursive parameter)

    An already-modelled container whose interpretation, at a small value
    [P] of its first parameter, is the least tuple [AC.Nest Θ] of a jointly
    accessible operator, read at a code of the remaining arguments.  A
    nested occurrence whose recursive parameter is itself an accessible
    reading is then accessible ([AC.acc_comp] with [AC.lfpP_acc]). *)
Record container_inv (ind : inductive) (u : Instance.t) (v : valuation) : Type := mk_container_inv {
  ci_Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet;
  ci_AX : ZFSet; ci_AY : ZFSet;
  ci_hAX : ci_AX ∈ 𝕍 n; ci_hAY : ci_AY ∈ 𝕍 n;
  ci_BX : ZFSet -> ZFSet -> ZFSet; ci_BY : ZFSet -> ZFSet -> ZFSet;
  ci_gX : ZFSet -> ZFSet -> ZFSet -> ZFSet; ci_gY : ZFSet -> ZFSet -> ZFSet -> ZFSet;
  ci_maps : AC.JMaps n ci_Θ;
  ci_acc : AC.JAcc n ci_Θ ci_AX ci_AY ci_BX ci_BY ci_gX ci_gY;
  ci_code : list ZFSet -> ZFSet;
  ci_eq : forall P idx, P ∈ 𝕍 n -> g0.(g_ind) ind u v (P :: idx) ≡ AC.Nest n ci_Θ (fun _ => P) (ci_code idx) }.

Lemma AccR_ext_T F F' A B g :
  (forall X, AC.TSp n X -> F X ≡ F' X) -> AC.AccR n F A B g -> AC.AccR n F' A B g.
Proof.
  intros e h X hX x hx. destruct (h X hX x (transpS (fun s => x ∈ s) (sym (e X hX)) hx)) as [h1 [h2 h3]].
  split; [exact h1|split; [exact h2|]].
  intros X' hX' hit. exact (transpS (fun s => x ∈ s) (e X' hX') (h3 X' hX' hit)).
Qed.

Definition accd_ext_T F F' (e : forall X, AC.TSp n X -> F X ≡ F' X) (a : accd F) : accd F' :=
  mk_accd F' (ad_A a) (ad_B a) (ad_g a) (AccR_ext_T F F' _ _ _ e (ad_acc a)).

Definition acc_nested1 ind u v γ p idx (ci : container_inv ind u v)
    (hkn : inductive_mind ind <> kn) (hp : accd (opT v γ p))
    (hsmall : forall X, AC.TSp n X -> opT v γ p X ∈ 𝕍 n)
    (hidx : All (fun t => is_true (no_ind_occ kn t)) idx) :
    accd (opT v γ (tInd ind u (p :: idx))).
Proof.
  pose (Ψ := fun X (_ : ZFSet) => opT v γ p X).
  assert (hmaps : AC.Maps n Ψ) by (intros X hX i; exact (hsmall X hX)).
  assert (hΨ : AC.AccC n Ψ (ad_A hp) (fun _ => ad_B hp) (fun _ => ad_g hp)) by (intros j; exact (ad_acc hp)).
  pose proof (AC.lfpP_acc n (ci_Θ _ _ _ ci) (ci_AX _ _ _ ci) (ci_AY _ _ _ ci) (ci_hAX _ _ _ ci) (ci_hAY _ _ _ ci)
     (ci_BX _ _ _ ci) (ci_BY _ _ _ ci) (ci_gX _ _ _ ci) (ci_gY _ _ _ ci) (ci_maps _ _ _ ci) (ci_acc _ _ _ ci)) as hC.
  pose (idx0 := map (interp (gfam g0 kn bnd (AC.famT (fun _ => ∅))) v γ) idx).
  refine (accd_ext_T _ _ _ (mk_accd _ _ _ _
            (AC.acc_comp n _ Ψ _ _ _ _ _ _ (ci_code _ _ _ ci idx0) hC hmaps hΨ))).
  intros X hX. unfold opT. cbn.
  destruct (eqb_spec (inductive_mind ind) kn) as [e|_]; [contradiction|].
  refine (sym (trans (fequal (fun l => g_ind g0 ind u v (_ :: l))
                        (sym (map_interp_gfam_noocc g0 kn bnd _ _ v γ idx _))) _)).
  - eapply All_impl; [exact hidx|]. intros t ht. exact ht.
  - exact (ci_eq _ _ _ ci _ _ (hsmall X hX)).
Defined.
End AccPos.
End ModelAccPosF.

Module ModelAccPos (Import Z : IZFU).
Include ModelFixOk.ModelFixOk Z.
Include ModelAccPosF Z.
End ModelAccPos.
