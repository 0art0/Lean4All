(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContainerFam.

(** * Run 253: use-side extensions of the family containers

    Additive, outside the [Include] chain of the theories: [ModelContainerFam]
    is included and extended with
    - A2: a [tCase] on a block-free but otherwise arbitrary scrutinee (the
      [option_default] match inside [lift_sorting]), accessible branch-wise;
    - A3: a constant applied to an argument that mentions the block, read
      through the constant's body ([qacc_delta]), and the value of a constant
      whose body is a [tLambda] in [genv_of] ([g_const_genv_of_lam]);
    - A1: two family parameters of one container sharing the one family
      variable through tagged codes ([mkfam2], [qacc_fam2N]). *)

Module ModelFamExt (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContainerFam.ModelContainerFam Z C.
Import L.
Set Default Goal Selector "!".

(** ** A2: the branch a match on a fixed value takes *)

Lemma ctor_guard_uniq j k cv : ctor_guard j cv -> ctor_guard k cv -> j ≡ k.
Proof.
  intros hj hk. destruct hk as [[e h]|h].
  - refine (ctor_guard_pair k j e _). exact (transpS (ctor_guard j) h hj).
  - destruct k as [|k]; [|destruct h]. exact (ctor_guard_empty j (transpS (ctor_guard j) h hj)).
Qed.

Lemma case_sel_guard k cv vals : ctor_guard k cv -> k < #|vals| -> case_sel cv vals ≡ nth k vals ∅.
Proof.
  intros hg hk. unfold case_sel, mapi. apply choose_eq.
  - apply (mapi_rec_guards (fun j => j ≡ k)).
    + intros j hj. exact (ctor_guard_uniq _ _ _ hj hg).
    + intros j hj _ _. rw Nat.sub_0_r. destruct hj. reflexivity.
  - apply (mapi_rec_some _ _ _ 0 k); [exact hg|lia|lia|now rw Nat.sub_0_r].
Qed.

Lemma case_sel_elim (Q : SProp) cv vals x : x ∈ case_sel cv vals ->
  (forall k, ctor_guard k cv -> k < #|vals| -> Q) -> Q.
Proof.
  unfold case_sel, mapi, choose. intros hx hQ.
  assert (gen : forall m, x ∈ ⋃ (select (mapi_rec (fun k y => (ctor_guard k cv, y)) vals m)) ->
    (forall k, ctor_guard k cv -> m <= k -> k < m + #|vals| -> Q) -> Q).
  { clear hx hQ. induction vals as [|y vals IH]; cbn; intros m hx hQ.
    - apply ZFinunion in hx. destruct hx as [s [hs _]]. destruct (ZFinempty s hs).
    - apply ZFinunion in hx. destruct hx as [s [hs hxs]]. apply inSetUnion in hs. destruct hs as [hs|hs].
      + unfold guard_set in hs. apply ZFincomp in hs. exact (hQ m (sndS hs) (le_n m) ltac:(lia)).
      + apply (IH (S m)); [apply ZFinunion; exists s; now split|].
        intros k hk h1 h2. exact (hQ k hk ltac:(lia) ltac:(lia)). }
  apply (gen 0 hx). intros k hk _ h2. exact (hQ k hk h2).
Qed.

Section QCaseVar.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation)
  (γ : nat -> ZFSet).

Definition br_env ci (p : predicate term) (c : term) k (br : branch term) : nat -> ZFSet :=
  ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w
     (map (interp g0 w γ) p.(pparams)) (interp g0 w γ c)) γ.

Lemma Qop_case_free X ci (p : predicate term) c brs :
  Sort.is_propositional p.(psort) = false -> no_ind_occ kn c = true ->
  forallb (no_ind_occ kn) p.(pparams) = true ->
  Qop g0 kn mdecl w X γ (tCase ci p c brs) ≡
  case_sel (interp g0 w γ c) (mapi (fun k br => Qop g0 kn mdecl w X (br_env ci p c k br) br.(bbody)) brs).
Proof.
  intros hs hc hps. unfold Qop. cbn [interp]. rw hs.
  pose (Gf := fun cv ps => case_sel cv (mapi (fun k br =>
           interp (gV g0 kn mdecl (RX X)) w
             (ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w ps cv) γ) br.(bbody)) brs)).
  change (Gf (interp (gV g0 kn mdecl (RX X)) w γ c) (map (interp (gV g0 kn mdecl (RX X)) w γ) p.(pparams)) ≡
          Gf (interp g0 w γ c) (map (interp g0 w γ) p.(pparams))).
  exact (fequal2 Gf (Qop_free g0 kn mdecl w X γ c hc) (map_free g0 kn mdecl w (RX X) γ _ hps)).
Qed.

(** A match on a block-free scrutinee whose value is not known: accessible
    as every branch that its value may select is.  The supports are those of
    the branch the (fixed) value selects. *)
Lemma qacc_case_var ci (p : predicate term) c brs A2 (B2 : nat -> ZFSet -> ZFSet)
    (g2 : nat -> ZFSet -> ZFSet -> ZFSet) :
  Sort.is_propositional p.(psort) = false -> no_ind_occ kn c = true ->
  forallb (no_ind_occ kn) p.(pparams) = true ->
  (forall k br, nth_error brs k = Some br -> ctor_guard k (interp g0 w γ c) ->
     AC.AccR n (fun X => Qop g0 kn mdecl w X (br_env ci p c k br) br.(bbody)) A2 (B2 k) (g2 k)) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tCase ci p c brs)) A2
    (fun x => case_sel (interp g0 w γ c) (mapi (fun k _ => B2 k x) brs))
    (fun x b => case_sel (interp g0 w γ c) (mapi (fun k _ => g2 k x b) brs)).
Proof.
  intros hs hc hps ha X hX x hx.
  set (cv := interp g0 w γ c) in *.
  have eC := fun X => Qop_case_free X ci p c brs hs hc hps.
  have hx' := transpS (fun s => x ∈ s) (eC X) hx.
  apply (case_sel_elim _ _ _ _ hx'). intros k hk hlt.
  rw mapi_length in hlt.
  assert (hl2 : forall (f : nat -> branch term -> ZFSet), k < #|mapi f brs|) by (intros f; rw mapi_length; exact hlt).
  destruct (nth_error brs k) as [br|] eqn:hbr; [|apply nth_error_None in hbr; lia].
  assert (eV : forall X, Qop g0 kn mdecl w X γ (tCase ci p c brs) ≡ Qop g0 kn mdecl w X (br_env ci p c k br) br.(bbody)).
  { intros X'. refine (trans (eC X') _). refine (trans (case_sel_guard k _ _ hk (hl2 _)) _).
    rw (nth_mapi_some _ _ _ _ hbr). reflexivity. }
  assert (eB : case_sel cv (mapi (fun k _ => B2 k x) brs) ≡ B2 k x).
  { refine (trans (case_sel_guard k _ _ hk (hl2 _)) _).
    rw (nth_mapi_some _ _ _ _ hbr). reflexivity. }
  assert (eG : forall b, case_sel cv (mapi (fun k _ => g2 k x b) brs) ≡ g2 k x b).
  { intros b. refine (trans (case_sel_guard k _ _ hk (hl2 _)) _).
    rw (nth_mapi_some _ _ _ _ hbr). reflexivity. }
  destruct (ha k br hbr hk X hX x (transpS (fun s => x ∈ s) (eV X) hx)) as [h1 [h2 h3]].
  split; [|split].
  - exact (transpS (fun s => s ⊂ A2) (sym eB) h1).
  - intros b hb. exact (transpS (AC.InT X) (sym (eG b)) (h2 b (transpS (fun s => b ∈ s) eB hb))).
  - intros X' hX' hit. refine (transpS (fun s => x ∈ s) (sym (eV X')) (h3 X' hX' _)).
    intros b hb. exact (transpS (AC.InT X') (eG b) (hit b (transpS (fun s => b ∈ s) (sym eB) hb))).
Qed.

(** ** A3: a constant applied to an argument that mentions the block

    Read through the constant's body [body] (a function of its argument,
    block-free): the application is accessible as the body with the argument
    substituted is. *)
Lemma qacc_delta c u na sA sB A B arg body Dc A2 B2 g2 :
  Sort.is_propositional sB = false -> no_ind_occ kn body = true ->
  (forall a, a ∈ Dc -> app (g0.(g_const) c u w) a ≡ interp g0 w (scons a γ) body) ->
  (forall X, AC.TSp n X -> Qop g0 kn mdecl w X γ arg ∈ Dc) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (body {0 := arg})) A2 B2 g2 ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tApp na sA sB A B (tConst c u) arg)) A2 B2 g2.
Proof.
  intros hs hb eC hD ha. refine (AccR_ext_T n _ _ _ _ _ _ ha). intros X hX. apply sym.
  change (Qop g0 kn mdecl w X γ (tApp na sA sB A B (tConst c u) arg)) with
    (if Sort.is_propositional sB then ∅ else app (g0.(g_const) c u w) (Qop g0 kn mdecl w X γ arg)).
  rw hs. refine (trans (eC _ (hD X hX)) _).
  refine (trans (sym (Qop_free g0 kn mdecl w X _ body hb)) _).
  unfold Qop. exact (sym (interp_subst0 _ _ _ _ _)).
Qed.

(** The value of a constant whose body is a [tLambda], applied. *)
Lemma g_const_genv_of_lam c cb rest u v na sA sB D Bt body a :
  cb.(cst_body) = Some (tLambda na sA sB D Bt body) -> Sort.is_propositional sB = false ->
  a ∈ interp (genv_of rest) (subst_instance_valuation u v) (fun _ => ∅) D ->
  app ((genv_of ((c, ConstantDecl cb) :: rest)).(g_const) c u v) a ≡
  interp (genv_of rest) (subst_instance_valuation u v) (scons a (fun _ => ∅)) body.
Proof.
  intros hb hs ha. cbn [genv_of g_const]. unfold const_of. rw eqb_refl.
  unfold const_val. rw hb. cbn [interp]. rw hs. exact (app_lam _ _ _ ha).
Qed.
(** The same, with the body read under the environment of the constant
    itself and any valuation of the variables above its argument: what
    [qacc_delta] asks of [g_const], up to the universe valuation
    ([subst_instance_valuation u v] here, [w] there). *)
Lemma g_const_genv_of_lam_fresh univs retro c cb rest u v na sA sB D Bt body a γ' :
  fresh_global c rest -> wfm (declared_name (mk_global_env univs rest retro)) 1 body ->
  cb.(cst_body) = Some (tLambda na sA sB D Bt body) -> Sort.is_propositional sB = false ->
  a ∈ interp (genv_of rest) (subst_instance_valuation u v) (fun _ => ∅) D ->
  app ((genv_of ((c, ConstantDecl cb) :: rest)).(g_const) c u v) a ≡
  interp (genv_of ((c, ConstantDecl cb) :: rest)) (subst_instance_valuation u v) (scons a γ') body.
Proof.
  intros hf hw hb hs ha. refine (trans (g_const_genv_of_lam c cb rest u v na sA sB D Bt body a hb hs ha) _).
  refine (trans (sym (interp_genv_fresh univs retro c (ConstantDecl cb) rest _ _ 1 body hf hw)) _).
  refine (interp_closed _ _ 1 body _ _ _ hw _). intros [|k] hk; [reflexivity|lia].
Qed.
End QCaseVar.

(** ** A1: two family parameters sharing the family variable

    A container whose family parameters sit at [p1] and (after it) [p2]
    receives the one family variable [F] at both, through codes tagged [∅]
    (first family) and [oneS] (second family). *)
Definition pk1 (pk : list ZFSet -> ZFSet) (l : list ZFSet) : ZFSet := ⟨ ∅ ; pk l ⟩.
Definition pk2 (pk : list ZFSet -> ZFSet) (l : list ZFSet) : ZFSet := ⟨ oneS ; pk l ⟩.

Definition mkfam2 (p1 p2 : nat) (Ds1 Ds2 : list ZFSet -> list ZFSet) (k1 k2 : list ZFSet -> ZFSet)
    (F : ZFSet -> ZFSet) (idx : list ZFSet) : list ZFSet :=
  let idx1 := firstn p1 idx ++ lamN (Ds1 idx) (fun l => F (k1 l)) :: skipn p1 idx in
  firstn p2 idx1 ++ lamN (Ds2 idx) (fun l => F (k2 l)) :: skipn p2 idx1.

(** The choice by tag of two accessible readings is accessible. *)
Lemma acc_pick n t (F1 F2 : (ZFSet -> ZFSet) -> ZFSet) A B1 B2 g1 g2 :
  AC.AccR n F1 A B1 g1 -> AC.AccR n F2 A B2 g2 ->
  AC.AccR n (fun X => AC.pick t (F1 X) (F2 X)) A (fun x => AC.pick t (B1 x) (B2 x))
    (fun x b => AC.pick t (g1 x b) (g2 x b)).
Proof.
  intros h1 h2 X hX x hx.
  assert (hcase : forall (Q : SProp), (t ≡ ∅ -> Q) -> (t ≡ oneS -> Q) -> Q).
  { intros Q q1 q2. unfold AC.pick in hx. apply ZFinunion in hx. destruct hx as [s [hs _]].
    apply inSetUnion in hs. destruct hs as [hs|hs]; apply ZFincomp in hs; [exact (q1 (sndS hs))|exact (q2 (sndS hs))]. }
  apply hcase; intros et.
  - have eF := fun X => AC.pick_l t (F1 X) (F2 X) et.
    have eB := AC.pick_l t (B1 x) (B2 x) et.
    have eG := fun b => AC.pick_l t (g1 x b) (g2 x b) et.
    destruct (h1 X hX x (transpS (fun s => x ∈ s) (eF X) hx)) as [i1 [i2 i3]].
    split; [exact (transpS (fun s => s ⊂ A) (sym eB) i1)|split].
    + intros b hb. exact (transpS (AC.InT X) (sym (eG b)) (i2 b (transpS (fun s => b ∈ s) eB hb))).
    + intros X' hX' hit. refine (transpS (fun s => x ∈ s) (sym (eF X')) (i3 X' hX' _)).
      intros b hb. exact (transpS (AC.InT X') (eG b) (hit b (transpS (fun s => b ∈ s) (sym eB) hb))).
  - have eF := fun X => AC.pick_r t (F1 X) (F2 X) et.
    have eB := AC.pick_r t (B1 x) (B2 x) et.
    have eG := fun b => AC.pick_r t (g1 x b) (g2 x b) et.
    destruct (h2 X hX x (transpS (fun s => x ∈ s) (eF X) hx)) as [i1 [i2 i3]].
    split; [exact (transpS (fun s => s ⊂ A) (sym eB) i1)|split].
    + intros b hb. exact (transpS (AC.InT X) (sym (eG b)) (i2 b (transpS (fun s => b ∈ s) eB hb))).
    + intros X' hX' hit. refine (transpS (fun s => x ∈ s) (sym (eF X')) (i3 X' hX' _)).
      intros b hb. exact (transpS (AC.InT X') (eG b) (hit b (transpS (fun s => b ∈ s) (sym eB) hb))).
Qed.

Lemma pick_small n t a b : a ∈ 𝕍 n -> b ∈ 𝕍 n -> AC.pick t a b ∈ 𝕍 n.
Proof.
  intros ha hb. apply (AC.pow_small n (a ∪ b)); [exact (setUnion_typing n ha hb)|].
  intros z hz. unfold AC.pick in hz. apply ZFinunion in hz. destruct hz as [s [hs hzs]].
  apply inSetUnion in hs. apply inSetUnion. destruct hs as [hs|hs]; apply ZFincomp in hs.
  - left. exact (transpS (fun s => z ∈ s) (fstS (inSetSingl _ _) (fstS hs)) hzs).
  - right. exact (transpS (fun s => z ∈ s) (fstS (inSetSingl _ _) (fstS hs)) hzs).
Qed.

Section QAcc2N.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation).

Lemma Qop_ind X γ ic uc args : (inductive_mind ic == kn) = false ->
  Qop g0 kn mdecl w X γ (tInd ic uc args) ≡ g0.(g_ind) ic uc w (map (Qop g0 kn mdecl w X γ) args).
Proof. intros hic. unfold Qop. cbn [interp gV g_ind]. rw hic. reflexivity. Qed.

Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 l3 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true)
  (hl2 : forallb (no_ind_occ kn) l2 = true) (hl3 : forallb (no_ind_occ kn) l3 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2 ++ l3).
Context (Ds1 Ds2 : list ZFSet -> list ZFSet) (Es1 Es2 : list ZFSet) (hDs1 : Ds1 idx = Es1) (hDs2 : Ds2 idx = Es2)
  (k1 k2 : list ZFSet -> ZFSet) (tg : ZFSet -> ZFSet) (unpk1 unpk2 : ZFSet -> list ZFSet)
  (htg1 : forall l, tg (k1 l) ≡ ∅) (htg2 : forall l, tg (k2 l) ≡ oneS)
  (hk1 : forall l, #|l| = #|Es1| -> unpk1 (k1 l) ≡ l) (hk2 : forall l, #|l| = #|Es2| -> unpk2 (k2 l) ≡ l).

(** The joint family: the code's tag says which of the two family
    arguments is being read. *)
Definition Ψ2N (b1 b2 : term) (X : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  AC.pick (tg c) (Qop g0 kn mdecl w X (pushs (unpk1 c) γ) b1) (Qop g0 kn mdecl w X (pushs (unpk2 c) γ) b2).

Lemma qacc_fam2N (cc : ccomp n (g0.(g_ind) ic uc w) (mkfam2 #|l1| (#|l1| + S #|l2|) Ds1 Ds2 k1 k2))
    bs1 b1 bs2 b2 A2 B1 G1 B2 G2 :
  Forall (lbind_ok kn) bs1 -> doms_eq g0 w γ bs1 Es1 -> Forall (lbind_ok kn) bs2 -> doms_eq g0 w γ bs2 Es2 ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (unpk1 c) γ) b1) A2 (B1 c) (G1 c)) ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (unpk2 c) γ) b2) A2 (B2 c) (G2 c)) ->
  (forall c X, AC.TSp n X -> Qop g0 kn mdecl w X (pushs (unpk1 c) γ) b1 ∈ 𝕍 n) ->
  (forall c X, AC.TSp n X -> Qop g0 kn mdecl w X (pushs (unpk2 c) γ) b2 ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs1 b1 :: l2 ++ lams bs2 b2 :: l3)))
    (cc_A cc ⨯ A2)
    (cc_compB cc idx (fun c x => AC.pick (tg c) (B1 c x) (B2 c x)) (fun c x b => AC.pick (tg c) (G1 c x b) (G2 c x b)))
    (cc_compG cc idx (fun c x => AC.pick (tg c) (B1 c x) (B2 c x)) (fun c x b => AC.pick (tg c) (G1 c x b) (G2 c x b))).
Proof.
  intros hok1 eD1 hok2 eD2 ha1 ha2 hm1 hm2.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc idx (Ψ2N b1 b2) A2 _ _
    (fun X hX c => pick_small n _ _ _ (hm1 c X hX) (hm2 c X hX))
    (fun c => acc_pick n (tg c) _ _ A2 _ _ _ _ (ha1 c) (ha2 c)))).
  intros X _. apply sym. refine (trans (Qop_ind X γ ic uc _ hic) _). apply fequal.
  set (M1 := map (interp g0 w γ) l1). set (M2 := map (interp g0 w γ) l2). set (M3 := map (interp g0 w γ) l3).
  set (L1 := lamN (Ds1 idx) (fun l => Ψ2N b1 b2 X (k1 l))).
  set (L2 := lamN (Ds2 idx) (fun l => Ψ2N b1 b2 X (k2 l))).
  assert (e : idx = M1 ++ M2 ++ M3) by (unfold idx, M1, M2, M3; now rw !map_app).
  assert (eR : mkfam2 #|l1| (#|l1| + S #|l2|) Ds1 Ds2 k1 k2 (Ψ2N b1 b2 X) idx = M1 ++ L1 :: M2 ++ L2 :: M3).
  { destruct (firstn_skipn_app M1 (M2 ++ M3) #|l1|) as [h1 h2]; [unfold M1; now rw length_map|].
    rw -e in h1 h2. unfold mkfam2. cbv zeta. fold L1 L2. rw h1 h2. change (M1 ++ L1 :: M2 ++ M3) with (M1 ++ (L1 :: M2) ++ M3). rw app_assoc.
    destruct (firstn_skipn_app (M1 ++ L1 :: M2) M3 (#|l1| + S #|l2|)) as [h3 h4];
      [unfold M1, M2; rw length_app; cbn; now rw !length_map|].
    rw h3 h4. now rw -app_assoc. }
  rw eR. rw map_app. cbn [map]. rw map_app. cbn [map].
  assert (eL1 : Qop g0 kn mdecl w X γ (lams bs1 b1) ≡ L1).
  { refine (trans (Qop_lams g0 kn mdecl w X γ bs1 Es1 b1 hok1 eD1) _). unfold L1. rw hDs1.
    apply lamN_ext. intros l hl. apply sym. unfold Ψ2N.
    refine (trans (AC.pick_l _ _ _ (htg1 l)) _).
    exact (fequal (fun l => Qop g0 kn mdecl w X (pushs l γ) b1) (hk1 l hl)). }
  assert (eL2 : Qop g0 kn mdecl w X γ (lams bs2 b2) ≡ L2).
  { refine (trans (Qop_lams g0 kn mdecl w X γ bs2 Es2 b2 hok2 eD2) _). unfold L2. rw hDs2.
    apply lamN_ext. intros l hl. apply sym. unfold Ψ2N.
    refine (trans (AC.pick_r _ _ _ (htg2 l)) _).
    exact (fequal (fun l => Qop g0 kn mdecl w X (pushs l γ) b2) (hk2 l hl)). }
  have f1 := map_free g0 kn mdecl w (RX X) γ l1 hl1.
  have f2 := map_free g0 kn mdecl w (RX X) γ l2 hl2.
  have f3 := map_free g0 kn mdecl w (RX X) γ l3 hl3.
  change (map (Qop g0 kn mdecl w X γ) l1) with (map (interp (gV g0 kn mdecl (RX X)) w γ) l1).
  change (map (Qop g0 kn mdecl w X γ) l2) with (map (interp (gV g0 kn mdecl (RX X)) w γ) l2).
  change (map (Qop g0 kn mdecl w X γ) l3) with (map (interp (gV g0 kn mdecl (RX X)) w γ) l3).
  refine (trans (fequal (fun z => z ++ _) f1) _).
  refine (trans (fequal (fun z => _ ++ z :: _) eL1) _).
  refine (trans (fequal (fun z => _ ++ _ :: z ++ _) f2) _).
  refine (trans (fequal (fun z => _ ++ _ :: _ ++ z :: _) eL2) _).
  exact (fequal (fun z => _ ++ _ :: _ ++ _ :: z) f3).
Qed.
End QAcc2N.

(** ** A3: the constant under the outer binders of the family

    The real [wf_local] family is [fun Γ => lift_typing0 (typing Σ Γ)]: the
    constant is applied under the first binders [bs1], to the (eta-expanded)
    block under the remaining binders [bs2].  The container's [ccomp] is at
    [mkfamC2 p Hc Ds1 Ds2 pk]: [Hc] acts pointwise in the outer arguments. *)
Lemma pushs_app l1 l2 γ : pushs l2 (pushs l1 γ) = pushs (l1 ++ l2) γ.
Proof. induction l1 as [|a l1 IH] in γ |- *; cbn; [reflexivity|]. apply IH. Qed.

Definition mkfamC2 (p : nat) (Hc : ZFSet -> ZFSet) (Ds1 Ds2 : list ZFSet -> list ZFSet) (pk : list ZFSet -> ZFSet)
    (F : ZFSet -> ZFSet) (idx : list ZFSet) : list ZFSet :=
  firstn p idx ++ lamN (Ds1 idx) (fun l1 => Hc (lamN (Ds2 idx) (fun l2 => F (pk (l1 ++ l2))))) :: skipn p idx.

Section QAccC2.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation)
  (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2).
Context (Ds1 Ds2 : list ZFSet -> list ZFSet) (Es1 Es2 : list ZFSet) (hDs1 : Ds1 idx = Es1) (hDs2 : Ds2 idx = Es2)
  (pk : list ZFSet -> ZFSet) (unpk : ZFSet -> list ZFSet)
  (hpk : forall l, #|l| = #|Es1| + #|Es2| -> unpk (pk l) ≡ l).

Lemma qacc_famC2 (Dc : ZFSet) (Hc : ZFSet -> ZFSet) (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamC2 #|l1| Hc Ds1 Ds2 pk))
    c u na sA sB A B bs1 bs2 b A2 B2 g2 :
  Sort.is_propositional sB = false -> g0.(g_const) c u w ≡ lam Dc Hc ->
  (forall X, AC.TSp n X -> forall m1, #|m1| = #|Es1| ->
     lamN Es2 (fun m2 => Qop g0 kn mdecl w X (pushs (unpk (pk (m1 ++ m2))) γ) b) ∈ Dc) ->
  Forall (lbind_ok kn) bs1 -> doms_eq g0 w γ bs1 Es1 ->
  Forall (lbind_ok kn) bs2 -> (forall m1, #|m1| = #|Es1| -> doms_eq g0 w (pushs m1 γ) bs2 Es2) ->
  (forall c, AC.AccR n (fun X => ΨN g0 kn mdecl w γ unpk b X c) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> ΨN g0 kn mdecl w γ unpk b X c ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ
      (tInd ic uc (l1 ++ lams bs1 (tApp na sA sB A B (tConst c u) (lams bs2 b)) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hs eC hDc hok1 eD1 hok2 eD2 ha hm.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc idx (ΨN g0 kn mdecl w γ unpk b) A2 B2 g2
    (fun X hX c => hm c X hX) ha)).
  intros X hX. apply sym.
  refine (trans (Qop_cont g0 kn mdecl w ic uc hic l1 l2 hl1 hl2 γ X _ (fun _ => ∅)
    (fun _ _ => map (interp g0 w γ) l1 ++
       Qop g0 kn mdecl w X γ (lams bs1 (tApp na sA sB A B (tConst c u) (lams bs2 b))) :: map (interp g0 w γ) l2)
    eq_refl) _).
  apply fequal. unfold mkfamC2.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rw length_map|].
  change (map (interp g0 w γ) (l1 ++ l2)) with idx.
  assert (e : idx = map (interp g0 w γ) l1 ++ map (interp g0 w γ) l2) by (unfold idx; apply map_app).
  rw e h1 h2. rw -e. rw hDs1 hDs2.
  refine (fequal (fun z => _ ++ z :: _) _).
  refine (trans (Qop_lams g0 kn mdecl w X γ bs1 Es1 _ hok1 eD1) _).
  apply lamN_ext. intros m1 hl1'.
  change (Qop g0 kn mdecl w X (pushs m1 γ) (tApp na sA sB A B (tConst c u) (lams bs2 b))) with
    (if Sort.is_propositional sB then ∅ else app (g0.(g_const) c u w) (Qop g0 kn mdecl w X (pushs m1 γ) (lams bs2 b))).
  rw hs.
  assert (eL : Qop g0 kn mdecl w X (pushs m1 γ) (lams bs2 b) ≡
            lamN Es2 (fun m2 => Qop g0 kn mdecl w X (pushs (unpk (pk (m1 ++ m2))) γ) b)).
  { refine (trans (Qop_lams g0 kn mdecl w X (pushs m1 γ) bs2 Es2 b hok2 (eD2 m1 hl1')) _).
    apply lamN_ext. intros m2 hl2'. rw pushs_app.
    refine (fequal (fun l => Qop g0 kn mdecl w X (pushs l γ) b) (sym (hpk _ _))).
    rw length_app hl1' hl2'. reflexivity. }
  refine (trans (fequal (fun F => app F _) eC) _).
  refine (trans (app_lam Dc Hc _ (transpS (fun s => s ∈ Dc) (sym eL) (hDc X hX m1 hl1'))) _).
  exact (fequal Hc eL).
Qed.
End QAccC2.
End ModelFamExt.
