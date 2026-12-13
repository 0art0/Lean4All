(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedMono.

(** * Generic nested blocks: parameters, indices, any container position,
      non-recursive and family containers (run 249)

    Run 248's [nested_ctor_mono] (ModelNestedMono) covers a nested block
    without parameters or indices, whose nested fields put a body of the
    block first in a container described by a [container_inv].  This file
    widens it:

    - [ccomp] (T1): the interface a container really has to provide, the
      accessibility and smallness of [F ↦ C (mk F idx)] in its parameter
      tuple [F]; [container_inv] is an instance ([ccomp_of_inv]), so are
      non-recursive containers ([prod]-like, see the tests) and family
      containers ([mk] puts [lam D F] in the argument list, T3);
    - [qnested_ctor_mono] (T2): [ctor_mono] for a block with block-free
      parameters and indices whose fields are read semantically: every
      field comes with accessibility data ([qB], [qG]) against one small
      bound [Ab]; the field classes (free, self at any arguments, container
      at any position, family container, composition, Π) are lemmas
      ([qacc_free], [qacc_self], [qacc_cont], [qacc_pos], [qacc_fam],
      [qacc_pi]).

    Not in the hot [Include] chain: only the tests include this module. *)
Module ModelNestedGen (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMono.ModelNestedMono Z C.
Import L.
Set Default Goal Selector "!".

(** ** Interpretation agreement at one valuation

    [interp_genv2_box] asks agreement of the environments at every
    valuation; [interp] never changes the valuation, so agreement at the
    one valuation [v] suffices. *)
Definition genv_agree2_at (v : valuation) (Pi : inductive -> Instance.t -> bool) (P : kername -> bool)
    (g g' : genv) : SProp :=
  (forall c u, P c -> g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u args, Pi ind u -> g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ∧
  (forall ind k u args, P ind.(inductive_mind) -> g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ∧
  (forall ind k u pv cv, P ind.(inductive_mind) ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv).

Lemma interp_genv2_at_box g g' v t Pi (P : kername -> bool) :
  genv_agree2_at v Pi P g g' ->
  Box (forall k γ, wfm2 Pi P k t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros k γ ht;
    destruct hg as [hc [hi [hk hb]]]; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply (IHt1 k)|intros a _; now apply (IHt2 (S k))].
    + apply setPi_ext; [now apply (IHt1 k)|intros a _; now apply (IHt2 (S k))].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply (IHt1 k)|intros a _; now apply (IHt3 (S k))].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 (S k) _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply (IHt1 k)|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 k γ ltac:(assumption)) (IHt4 k γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
    + now apply (IHt k).
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h (#|bcontext x| + k) _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt k γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h k γ ltac:(assumption)).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. exact (h (#|m| + k) _ ltac:(assumption)).
  - destruct IHt as [IHt]. exact (IHt k γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 k γ ltac:(assumption)).
  - apply interp_native_ext. intros ctor arguments. now apply hk.
  - destruct IHt as [IHt].
    first [exact (IHt k γ ht) | apply IHt; rtoProp; assumption | eapply IHt; eassumption].
Qed.

Lemma interp_genv2_at g g' v t Pi (P : kername -> bool) k γ :
  genv_agree2_at v Pi P g g' -> wfm2 Pi P k t -> interp g v γ t ≡ interp g' v γ t.
Proof. intros hg ht. destruct (interp_genv2_at_box g g' v t Pi P hg) as [h]. exact (h k γ ht). Qed.

(** ** Telescope helpers *)

Lemma qpushl_snoc l a γ : pushl (l ++ [a]) γ = scons a (pushl l γ).
Proof. induction l as [|b l IH] in γ |- *; cbn; [reflexivity|exact (IH _)]. Qed.

Definition qass_tel (T : context) : bool :=
  forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) T.

Lemma qtenv_ass g v T γ bs : qass_tel T -> #|bs| = #|T| -> tenv g v T γ bs = pushl bs γ.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; intros hT hl.
  - destruct bs; [reflexivity|discriminate].
  - destruct (decl_body d); [discriminate|]. destruct bs as [|b bs]; [discriminate|]. cbn.
    apply IH; [exact hT|cbn in hl; lia].
Qed.

Lemma qtenv_ass_genv g g' v v' T γ bs : qass_tel T -> tenv g v T γ bs = tenv g' v' T γ bs.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; intros hT; [reflexivity|].
  destruct (decl_body d); [discriminate|]. exact (IH _ _ hT).
Qed.

Lemma qca_ass T : qass_tel T -> context_assumptions T = #|T|.
Proof.
  induction T as [|d T IH]; cbn; [reflexivity|]. destruct (decl_body d); [discriminate|].
  intros h. now rewrite (IH h).
Qed.

Lemma qass_tel_rev T : qass_tel (List.rev T) = qass_tel T.
Proof. unfold qass_tel. now rewrite forallb_rev. Qed.
(** ** T1: what a container has to provide

    [nested_ctor_mono] only uses, of each container [C] (a [g_ind] read
    at fixed instance and valuation), that it is small on small
    parameters and accessible in its parameters.  [mk F idx] places the
    parameter tuple [F] in the argument list ([mk1]: first argument
    [F ∅]; [mkpos p]: argument [p]; [mkfam p q]: argument [p] is the
    family [lam (nth q idx) F]). *)
Record ccomp (n : nat) (C : list ZFSet -> ZFSet) (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet) : Type :=
  mk_ccomp {
  cc_A : ZFSet;
  cc_hA : cc_A ∈ 𝕍 n;
  cc_B : list ZFSet -> ZFSet -> ZFSet;
  cc_g : list ZFSet -> ZFSet -> ZFSet -> ZFSet;
  cc_acc : forall idx, AC.AccR n (fun F => C (mk F idx)) cc_A (cc_B idx) (cc_g idx);
  cc_small : forall F idx, AC.TSp n F -> C (mk F idx) ∈ 𝕍 n }.
Arguments cc_A {n C mk}. Arguments cc_hA {n C mk}. Arguments cc_B {n C mk}. Arguments cc_g {n C mk}.
Arguments cc_acc {n C mk}. Arguments cc_small {n C mk}.

Definition mk1 (F : ZFSet -> ZFSet) (idx : list ZFSet) : list ZFSet := F ∅ :: idx.
Definition mkpos (p : nat) (F : ZFSet -> ZFSet) (idx : list ZFSet) : list ZFSet :=
  firstn p idx ++ F ∅ :: skipn p idx.
Definition mkfam (p q : nat) (F : ZFSet -> ZFSet) (idx : list ZFSet) : list ZFSet :=
  firstn p idx ++ lam (nth q idx ∅) F :: skipn p idx.

Lemma mkpos_0 F idx : mkpos 0 F idx = mk1 F idx.
Proof. reflexivity. Qed.

(** Composition with an accessible tuple of arguments. *)
Section CComp.
Context {n : nat} {C : list ZFSet -> ZFSet} {mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet}
  (c : ccomp n C mk) (idx : list ZFSet).

Definition cc_compB (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x : ZFSet) : ZFSet :=
  AC.dpairs (cc_B c idx x) (fun a => B2 (pfst (cc_g c idx x a)) (psnd (cc_g c idx x a))).

Definition cc_compG (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x p : ZFSet) : ZFSet :=
  g2 (pfst (cc_g c idx x (pfst p))) (psnd (cc_g c idx x (pfst p))) (psnd p).

Lemma ccomp_comp Ψ A2 B2 g2 : AC.Maps n Ψ -> AC.AccC n Ψ A2 B2 g2 ->
  AC.AccR n (fun X => C (mk (Ψ X) idx)) (cc_A c ⨯ A2) (cc_compB B2 g2) (cc_compG B2 g2).
Proof.
  intros hm ha.
  exact (AC.acc_comp n (fun Y _ => C (mk Y idx)) Ψ (cc_A c) (fun _ => cc_B c idx) (fun _ => cc_g c idx)
    A2 B2 g2 ∅ (fun _ => cc_acc c idx) hm ha).
Qed.

Lemma ccomp_comp_small Ψ X : AC.Maps n Ψ -> AC.TSp n X -> C (mk (Ψ X) idx) ∈ 𝕍 n.
Proof. intros hm hX. exact (cc_small c _ idx (hm X hX)). Qed.
End CComp.

(** [container_inv] is an instance ([mk1]). *)
Section OfInv.
Context (n : nat) (g : genv) (ind : inductive) (u : Instance.t) (v : valuation)
  (c : container_inv n g ind u v).

Definition inv_accd (idx : list ZFSet) : accd n (fun F => g.(g_ind) ind u v (F ∅ :: idx)).
Proof.
  pose (Ψ := fun (F : ZFSet -> ZFSet) (_ : ZFSet) => F ∅).
  assert (hmaps : AC.Maps n Ψ) by (intros X hX i; exact (hX ∅)).
  assert (hΨ : AC.AccC n Ψ oneS (fun _ x => oneS) (fun _ x _ => ⟨∅; x⟩)).
  { intros i. exact (AC.acc_hole n ∅). }
  pose proof (AC.lfpP_acc n (ci_Θ _ _ _ _ _ c) (ci_AX _ _ _ _ _ c) (ci_AY _ _ _ _ _ c)
     (ci_hAX _ _ _ _ _ c) (ci_hAY _ _ _ _ _ c)
     (ci_BX _ _ _ _ _ c) (ci_BY _ _ _ _ _ c) (ci_gX _ _ _ _ _ c) (ci_gY _ _ _ _ _ c)
     (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)) as hC.
  refine (accd_ext_T _ _ _ _ (mk_accd _ _ _ _ _
            (AC.acc_comp n _ Ψ _ _ _ _ _ _ (ci_code _ _ _ _ _ c idx) hC hmaps hΨ))).
  intros X hX. exact (sym (ci_eq _ _ _ _ _ c _ idx (hX ∅))).
Defined.

Definition ccomp_of_inv : ccomp n (g.(g_ind) ind u v) mk1 :=
  mk_ccomp n (g.(g_ind) ind u v) mk1 (container_A _ _ _ _ _ c) (container_A_small _ _ _ _ _ c)
    (fun idx => ad_B _ _ (inv_accd idx)) (fun idx => ad_g _ _ (inv_accd idx))
    (fun idx => ad_acc _ _ (inv_accd idx))
    (fun F idx hF => container_small _ _ _ _ _ c (F ∅) idx (hF ∅)).
End OfInv.

(** ** T2/T3: the semantic nested operator

    The fields of the block are read through [gV] at the tuple [X] itself
    ([Qop]); the only syntactic demand on a field is [qfld]: every
    occurrence of the block is at the abstract instance, and the field is
    stable under it.  What a field contributes to accessibility is supplied
    per field ([hacc]); the combinators below build it from containers
    ([ccomp]), self occurrences with any arguments, families and closed
    Π-domains.  Parameters are read off the code ([qargs]) and guarded by
    [Gp]; indices are guarded at the end of the telescope. *)
(** run 260: positivity on the trivial guard is plain positivity. *)
Lemma ctor_mono_of_on_true g0 kn mdecl :
  ctor_mono_on g0 kn mdecl (fun _ => True) -> ctor_mono g0 kn mdecl.
Proof.
  intros [B _ hBi hBc hBm]. apply (ctor_mono_intro _ _ _ B hBi).
  - intros w j args x h. exact (hBc w j args x I h).
  - intros R R' w j idecl pv iv k bs hR hRB.
    exact (hBm R R' w j idecl pv iv k bs I (fun w0 j0 a0 x0 _ y => hR w0 j0 a0 x0 y) (fun w0 j0 a0 x0 _ y => hRB w0 j0 a0 x0 y)).
Qed.

Section QN.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
Let ai := abstract_ind_instance mdecl.
Let wa (w : valuation) := subst_instance_valuation ai w.
Let np := mdecl.(ind_npars).

Definition RX (X : ZFSet -> ZFSet) : vfam := fun _ j a x => x ∈ X (AC.fcode j a).

Lemma RX_inv X : vfam_inv (RX X).
Proof. intros w w' _ j a x hx. exact hx. Qed.

Definition Qop (w : valuation) (X : ZFSet -> ZFSet) (γ : nat -> ZFSet) (t : term) : ZFSet :=
  interp (gV g0 kn mdecl (RX X)) w γ t.

Definition Pi_ai (ind : inductive) (u : Instance.t) : bool :=
  negb (ind.(inductive_mind) == kn) || (u == ai).

Definition qstab (t : term) : bool := t@[ai] == t.
Definition qfld (K : nat) (t : term) : bool := wfm2 Pi_ai (fun _ => true) K t && qstab t.
Definition qfree (t : term) : bool := no_ind_occ kn t && qstab t.

Fixpoint qtel_ok (K : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match d.(decl_body) with
    | None => qfld K d.(decl_type) && qtel_ok (S K) T
    | Some _ => false
    end
  end.

Definition qbody_ok (idecl : one_inductive_body) : bool :=
  negb (Sort.is_propositional idecl.(ind_sort)) &&
  forallb (fun cdecl => qtel_ok np (ctel cdecl) && forallb qfree cdecl.(cstr_indices)) idecl.(ind_ctors).

Lemma qtel_ass K T : qtel_ok K T = true -> qass_tel T = true.
Proof.
  induction T as [|d T IH] in K |- *; cbn; [reflexivity|]. unfold qass_tel in *. cbn.
  destruct (decl_body d); [discriminate|]. intros h. apply andb_prop in h. exact (IH _ (proj2 h)).
Qed.

Context (Gp : valuation -> list ZFSet -> SProp).

Fixpoint QTS (w : valuation) (X : ZFSet -> ZFSet) (Q : (nat -> ZFSet) -> SProp) (γ : nat -> ZFSet)
    (T : list context_decl) : ZFSet :=
  match T with
  | [] => { e ϵ setSingl ∅ ∣ Q γ }
  | d :: T => AC.dpairs (Qop w X γ d.(decl_type)) (fun a => QTS w X Q (scons a γ) T)
  end.

Definition qargs (c : ZFSet) (cdecl : constructor_body) : list ZFSet :=
  dec (np + #|cdecl.(cstr_indices)|) (psnd c).

Definition qidx (w : valuation) (cdecl : constructor_body) (iv : list ZFSet) (γ : nat -> ZFSet) : SProp :=
  map (interp g0 w γ) cdecl.(cstr_indices) ≡ iv.

Definition QCT (w : valuation) (X : ZFSet -> ZFSet) (c : ZFSet) (cdecl : constructor_body) : ZFSet :=
  { e ϵ QTS w X (qidx w cdecl (skipn np (qargs c cdecl))) (pushl (firstn np (qargs c cdecl)) junk) (ctel cdecl)
    ∣ psnd c ≡ enc (qargs c cdecl) ∧ Gp w (firstn np (qargs c cdecl)) }.

Definition QΦ (w : valuation) (X : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  union_list (mapi (fun j idecl =>
    { x ϵ AC.tagsum idecl.(ind_ctors) (fun _ cdecl X => QCT w X c cdecl) X ∣ pfst c ≡ tag j })
    mdecl.(ind_bodies)).

(** *** Accessibility, from the fields'

    The field data may hold only at the valuations of a closed set [G]
    (run 260): the levels of a container use are related by the
    environment's constraints, which hold on [mono_sat φ]. *)

Context (G : valuation -> Prop) (hGc : gclosed G).

Context (nc : valuation -> nat) (Ab : valuation -> ZFSet) (hAb : forall w, G w -> Ab w ∈ 𝕍 (nc w))
  (qB : valuation -> nat -> nat -> nat -> (nat -> ZFSet) -> ZFSet -> ZFSet)
  (qG : valuation -> nat -> nat -> nat -> (nat -> ZFSet) -> ZFSet -> ZFSet -> ZFSet)
  (hacc : forall w j idecl k cdecl i d γ, G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     AC.AccR (nc w) (fun X => Qop w X γ d.(decl_type)) (Ab w) (qB w j k i γ) (qG w j k i γ)).

Fixpoint QTB (w : valuation) (j k i : nat) (γ : nat -> ZFSet) (T : list context_decl) (x : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.tinj (qB w j k i γ (pfst x)) (QTB w j k (S i) (scons (pfst x) γ) T (psnd x))
  end.

Fixpoint QTg (w : valuation) (j k i : nat) (γ : nat -> ZFSet) (T : list context_decl) (x p : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.pick (pfst p) (qG w j k i γ (pfst x) (psnd p)) (QTg w j k (S i) (scons (pfst x) γ) T (psnd x) (psnd p))
  end.

Lemma QTS_acc w (hw : G w) j idecl k cdecl Q (hj : nth_error mdecl.(ind_bodies) j = Some idecl)
  (hk : nth_error idecl.(ind_ctors) k = Some cdecl) T : forall i γ,
  (forall i' d, nth_error T i' = Some d -> nth_error (ctel cdecl) (i + i') = Some d) ->
  AC.AccR (nc w) (fun X => QTS w X Q γ T) (AbigA (Ab w) #|T|) (QTB w j k i γ T) (QTg w j k i γ T).
Proof.
  induction T as [|d T IH]; cbn; intros i γ hT.
  - exact (acc_guard _ (fun _ => setSingl ∅) _ _ _ _ (AC.acc_const _ _)).
  - refine (AC.acc_sigma _ _ (Ab w) _ _ _ (AbigA (Ab w) #|T|) _ _ _ (fun a => IH (S i) (scons a γ) _)).
    + apply (hacc w j idecl k cdecl i d γ hw hj hk). rewrite <- (Nat.add_0_r i). exact (hT 0 d eq_refl).
    + intros i' d' h. replace (S i + i') with (i + S i') by lia. exact (hT (S i') d' h).
Qed.

Definition QB (w : valuation) (c x : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun j idecl =>
    AC.selk idecl.(ind_ctors) (fun k cdecl =>
      QTB w j k 0 (pushl (firstn np (qargs c cdecl)) junk) (ctel cdecl) (psnd x)) (pfst x)) (pfst c).

Definition QG (w : valuation) (c x b : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun j idecl =>
    AC.selk idecl.(ind_ctors) (fun k cdecl =>
      QTg w j k 0 (pushl (firstn np (qargs c cdecl)) junk) (ctel cdecl) (psnd x) b) (pfst x)) (pfst c).

Lemma QΦ_acc w (hw : G w) : AC.AccC (nc w) (QΦ w) (AbigA (Ab w) (Dm mdecl)) (QB w) (QG w).
Proof.
  intros c.
  refine (acc_bodies _ mdecl.(ind_bodies) c
    (fun _ idecl X => AC.tagsum idecl.(ind_ctors) (fun _ cdecl X => QCT w X c cdecl) X) _
    (fun j idecl x => AC.selk idecl.(ind_ctors) (fun k cdecl =>
       QTB w j k 0 (pushl (firstn np (qargs c cdecl)) junk) (ctel cdecl) (psnd x)) (pfst x))
    (fun j idecl x b => AC.selk idecl.(ind_ctors) (fun k cdecl =>
       QTg w j k 0 (pushl (firstn np (qargs c cdecl)) junk) (ctel cdecl) (psnd x) b) (pfst x)) _).
  intros j idecl hj.
  refine (AC.acc_tagsum _ idecl.(ind_ctors) (fun _ cdecl X => QCT w X c cdecl) _
    (fun k cdecl => QTB w j k 0 (pushl (firstn np (qargs c cdecl)) junk) (ctel cdecl))
    (fun k cdecl => QTg w j k 0 (pushl (firstn np (qargs c cdecl)) junk) (ctel cdecl)) _).
  intros k cdecl hk.
  refine (acc_widen _ _ _ _ _ _ (AbigA_le _ _ _ (Dm_ge mdecl j idecl k cdecl hj hk)) _).
  unfold QCT. apply (acc_guard _ (fun X => QTS w X _ _ (ctel cdecl))).
  apply (QTS_acc w hw j idecl k cdecl _ hj hk (ctel cdecl) 0). intros i' d h. exact h.
Qed.

(** *** Smallness *)

Context (hfs : forall w j idecl k cdecl i d X pv bs, G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     Gp w pv -> #|bs| = i -> (forall b, In b bs -> b ∈ 𝕍 (nc w)) -> AC.TSp (nc w) X ->
     Qop w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 (nc w)).

Lemma QTS_small w X Q γ T : AC.TSp (nc w) X ->
  (forall i d bs, nth_error T i = Some d -> #|bs| = i -> (forall b, In b bs -> b ∈ 𝕍 (nc w)) ->
     Qop w X (pushl bs γ) d.(decl_type) ∈ 𝕍 (nc w)) ->
  QTS w X Q γ T ∈ 𝕍 (nc w).
Proof.
  intros hX. induction T as [|d T IH] in γ |- *; cbn; intros hf.
  - apply comp_small. apply setSingl_sorting. apply empty_in_univ.
  - assert (hF : Qop w X γ (decl_type d) ∈ 𝕍 (nc w)).
    { exact (hf 0 d [] eq_refl eq_refl (fun b hb => match hb with end)). }
    apply dpairs_in_univ; [exact hF|]. intros a ha. apply IH.
    intros i d' bs hi hl hb. refine (hf (S i) d' (a :: bs) hi _ _); [cbn; lia|].
    intros b [<-|hb']; [exact (ZFuniv_trans _ _ _ ha hF)|exact (hb b hb')].
Qed.

Lemma QΦ_maps w (hw : G w) : AC.Maps (nc w) (QΦ w).
Proof.
  intros X hX c. unfold QΦ. apply union_list_in_univ. apply all_in_mapi. intros j idecl hj. cbn.
  apply comp_small. unfold AC.tagsum. apply union_list_in_univ. apply all_in_mapi. intros k cdecl hk. cbn.
  assert (hT : QCT w X c cdecl ∈ 𝕍 (nc w)).
  { unfold QCT. apply comp_guard_small. intros [_ hG]. apply QTS_small; [exact hX|].
    intros i d bs hi hl hb. exact (hfs w j idecl k cdecl i d X _ bs hw hj hk hi hG hl hb hX). }
  apply repl_in_univ; [exact hT|]. intros e he.
  exact (setMkPair_sorting (tag_in_univ _ _) (ZFuniv_trans _ _ _ he hT)).
Qed.

Definition QNT (w : valuation) : ZFSet -> ZFSet := AC.mu (nc w) (QΦ w).

Lemma QT_small w (hw : G w) : AC.TSp (nc w) (QNT w).
Proof.
  exact (AC.mu_small_C _ _ _ _ _ (AbigA_small _ _ _ (hAb w hw)) (QΦ_maps w hw) (QΦ_acc w hw)).
Qed.

Lemma QT_closed w (hw : G w) : AC.tle (QΦ w (QNT w)) (QNT w).
Proof. exact (AC.mu_closed _ _ (QΦ_maps w hw) (QT_small w hw)). Qed.

(** *** Valuations *)

Context (hbodies : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> qbody_ok idecl = true).

Lemma ctor_okQ j idecl k cdecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  Sort.is_propositional idecl.(ind_sort) = false /\ qtel_ok np (ctel cdecl) = true /\
  forallb qfree cdecl.(cstr_indices) = true.
Proof.
  intros hj hk. have hb := hbodies j idecl hj. unfold qbody_ok in hb.
  apply andb_prop in hb. destruct hb as [hp hc].
  rewrite forallb_forall in hc. have hc' := hc cdecl (nth_error_In _ _ hk).
  apply andb_prop in hc'. destruct hc' as [ht hi].
  split; [now destruct (Sort.is_propositional (ind_sort idecl))|split; [exact ht|exact hi]].
Qed.

Section QExt.
Context (w w' : valuation)
  (hQ : forall X γ t, qstab t = true -> Qop w X γ t ≡ Qop w' X γ t)
  (hI : forall γ t, qfree t = true -> interp g0 w γ t ≡ interp g0 w' γ t)
  (hG : forall pv, Gp w pv -> Gp w' pv) (hG' : forall pv, Gp w' pv -> Gp w pv).

Lemma map_qfree_ext γ l : forallb qfree l = true -> map (interp g0 w γ) l ≡ map (interp g0 w' γ) l.
Proof.
  induction l as [|x l IH]; cbn; intros hl; [reflexivity|]. apply andb_prop in hl.
  exact (fequal2 (fun a b => a :: b) (hI γ x (proj1 hl)) (IH (proj2 hl))).
Qed.

Lemma QTS_ext X Q Q' K γ T : (forall γ, Q γ -> Q' γ) -> (forall γ, Q' γ -> Q γ) -> qtel_ok K T = true ->
  QTS w X Q γ T ≡ QTS w' X Q' γ T.
Proof.
  intros h1 h2. induction T as [|d T IH] in K, γ |- *; cbn; intros hT.
  - apply comp_ext; [reflexivity|intros _; apply h1|intros _; apply h2].
  - destruct (decl_body d); [discriminate|]. apply andb_prop in hT. destruct hT as [hf hT].
    apply dpairs_ext; [|intros a; exact (IH _ _ hT)].
    apply hQ. apply andb_prop in hf. exact (proj2 hf).
Qed.

Lemma QΦ_ext X c : QΦ w X c ≡ QΦ w' X c.
Proof.
  unfold QΦ, mapi. apply union_list_mapi_ext_nth. intros j idecl hj. cbn.
  refine (fequal (fun A => { x ϵ A ∣ _ }) _). unfold AC.tagsum, mapi. apply union_list_mapi_ext_nth.
  intros k cdecl hk. cbn. refine (fequal (fun A => repl A _) _).
  destruct (ctor_okQ j idecl k cdecl hj hk) as [_ [hT hi]].
  unfold QCT. apply comp_ext.
  - refine (QTS_ext X _ _ np _ _ _ _ hT).
    + intros γ e. unfold qidx in *. exact (trans (sym (map_qfree_ext γ _ hi)) e).
    + intros γ e. unfold qidx in *. exact (trans (map_qfree_ext γ _ hi) e).
  - intros x [e g]. exact (mkAndS e (hG _ g)).
  - intros x [e g]. exact (mkAndS e (hG' _ g)).
Qed.
End QExt.

Context (hg0 : genv_ok g0) (hinv_n : forall w w', vagree w w' -> nc w = nc w')
  (hwa_n : forall w, nc (wa w) = nc w)
  (hGp_v : forall w w' pv, vagree w w' -> Gp w pv -> Gp w' pv)
  (hGp_wa : forall w pv, Gp (wa w) pv ↔ Gp w pv).

Lemma QT_eq w w' : nc w = nc w' -> (forall X c, QΦ w X c ≡ QΦ w' X c) -> forall c, QNT w c ≡ QNT w' c.
Proof. intros en e c. unfold QNT. rw -en. apply mu_ext. intros X _ i. exact (e X i). Qed.

Lemma Qop_vagree w w' X γ t : vagree w w' -> Qop w X γ t ≡ Qop w' X γ t.
Proof. intros h. exact (interp_agree _ w w' t γ (gV_ok g0 kn mdecl hg0 (RX X) (RX_inv X)) h). Qed.

Lemma stab_interp g w γ t : genv_ok g -> qstab t = true -> interp g (wa w) γ t ≡ interp g w γ t.
Proof.
  intros hg hs. refine (trans (sym (interp_subst_instance g w ai t γ hg)) _).
  unfold qstab in hs. destruct (eqb_spec (t@[ai]) t) as [e|]; [|discriminate]. rewrite e. reflexivity.
Qed.

Lemma QT_vagree w w' c : vagree w w' -> QNT w c ≡ QNT w' c.
Proof.
  intros h. apply (QT_eq w w' (hinv_n w w' h)). intros X c'. apply QΦ_ext.
  - intros X' γ t _. exact (Qop_vagree w w' X' γ t h).
  - intros γ t _. exact (interp_agree g0 w w' t γ hg0 h).
  - intros pv. exact (hGp_v w w' pv h).
  - intros pv. exact (hGp_v w' w pv (vagree_sym' _ _ h)).
Qed.

Lemma QT_wa w c : QNT (wa w) c ≡ QNT w c.
Proof.
  apply (QT_eq (wa w) w (hwa_n w)). intros X c'. apply QΦ_ext.
  - intros X' γ t hs. exact (stab_interp _ w γ t (gV_ok g0 kn mdecl hg0 (RX X') (RX_inv X')) hs).
  - intros γ t hf. apply andb_prop in hf. exact (stab_interp g0 w γ t hg0 (proj2 hf)).
  - intros pv. exact (fstS (hGp_wa w pv)).
  - intros pv. exact (sndS (hGp_wa w pv)).
Qed.

(** ** The bound *)

Definition QB_fam : vfam := fun w j args x => x ∈ QNT w (AC.fcode j args).

Lemma QB_inv : vfam_inv QB_fam.
Proof. intros w w' h j args x hx. exact (transpS (fun Z => x ∈ Z) (QT_vagree w w' _ h) hx). Qed.

Lemma QB_small w (hw : G w) j args : fib (bbnd mdecl (wa w)) (QB_fam (wa w)) j args ∈ 𝕍 (nc w).
Proof.
  refine (sub_in_univ (nc w) _ (QNT w (AC.fcode j args)) _ (QT_small w hw _)).
  intros z hz. apply ZFincomp in hz. exact (transpS (fun Z => z ∈ Z) (QT_wa w _) (sndS hz)).
Qed.

(** *** Fields against the block's reading *)

Lemma gV_agree_at R X w :
  (forall j args x, R (wa w) j args x -> x ∈ X (AC.fcode j args)) ->
  (forall j args x, x ∈ X (AC.fcode j args) -> R (wa w) j args x) ->
  genv_agree2_at w Pi_ai (fun _ => true) (gV g0 kn mdecl R) (gV g0 kn mdecl (RX X)).
Proof.
  intros h1 h2. split; [intros; reflexivity|split; [|split; intros; reflexivity]].
  intros ind u args hp. cbn [gV g_ind]. unfold Pi_ai in hp.
  destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [|reflexivity]. cbn in hp.
  destruct (eqb_spec u ai) as [->|]; [|discriminate]. unfold fib, RX. apply comp_ext; [reflexivity| |].
  - intros x hr. exact (h1 _ _ _ hr).
  - intros x hr. exact (h2 _ _ _ hr).
Qed.

Lemma field_eq R X w γ K t :
  (forall j args x, R (wa w) j args x -> x ∈ X (AC.fcode j args)) ->
  (forall j args x, x ∈ X (AC.fcode j args) -> R (wa w) j args x) ->
  qfld K t = true -> interp (gV g0 kn mdecl R) w γ t ≡ Qop w X γ t.
Proof.
  intros h1 h2 hf. apply andb_prop in hf.
  exact (interp_genv2_at _ _ w t Pi_ai (fun _ => true) K γ (gV_agree_at R X w h1 h2) (proj1 hf)).
Qed.

(** The part of the least tuple read by [R]. *)
Definition XR (w : valuation) (R : vfam) (c : ZFSet) : ZFSet :=
  { x ϵ QNT w c ∣ forall j args, c ≡ AC.fcode j args -> R (wa w) j args x }.

Lemma XR_h1 R w : (forall j args x, R (wa w) j args x -> QB_fam (wa w) j args x) -> forall j args x, R (wa w) j args x -> x ∈ XR w R (AC.fcode j args).
Proof.
  intros hRB j args x hr. apply ZFincomp. split.
  - exact (transpS (fun Z => x ∈ Z) (QT_wa w _) (hRB j args x hr)).
  - intros j' args' e. destruct (AC.fcode_inj _ _ _ _ e) as [e1 e2].
    exact (transp2S (fun a b => R (wa w) a b x) e1 e2 hr).
Qed.

Lemma XR_h2 R w : forall j args x, x ∈ XR w R (AC.fcode j args) -> R (wa w) j args x.
Proof. intros j args x hx. apply ZFincomp in hx. exact (sndS hx j args (eqS_refl _)). Qed.

Lemma XR_small w (hw : G w) R : AC.TSp (nc w) (XR w R).
Proof. intros c. apply comp_small. exact (QT_small w hw c). Qed.

Lemma XR_tle w R R' : (forall j args x, R (wa w) j args x -> R' (wa w) j args x) -> AC.tle (XR w R) (XR w R').
Proof.
  intros h c x hx. apply ZFincomp in hx. apply ZFincomp. split; [exact (fstS hx)|].
  intros j args e. exact (h j args x (sndS hx j args e)).
Qed.

Lemma QB_h1 w : forall j args x, QB_fam (wa w) j args x -> x ∈ QNT w (AC.fcode j args).
Proof. intros j args x hx. exact (transpS (fun Z => x ∈ Z) (QT_wa w _) hx). Qed.

Lemma QB_h2 w : forall j args x, x ∈ QNT w (AC.fcode j args) -> QB_fam (wa w) j args x.
Proof. intros j args x hx. exact (transpS (fun Z => x ∈ Z) (sym (QT_wa w _)) hx). Qed.

Lemma interp_monoQ R R' w j idecl k cdecl i d γ K : G w ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d -> qfld K d.(decl_type) = true ->
  vfam_le_on G R R' -> vfam_le_on G R' QB_fam ->
  interp (gV g0 kn mdecl R) w γ d.(decl_type) ⊂ interp (gV g0 kn mdecl R') w γ d.(decl_type).
Proof.
  intros hw hj hk hi hf hRR hRB.
  have hwa : G (wa w) := proj2 hGc ai w hw.
  have hRR' := fun j0 a x h => hRR (wa w) j0 a x hwa h.
  have hRB1 := fun j0 a x h => hRB (wa w) j0 a x hwa h.
  have hRB' := fun j0 a x h => hRB1 j0 a x (hRR' j0 a x h).
  refine (transpS (fun A => A ⊂ _) (sym (field_eq R (XR w R) w γ K _ (XR_h1 R w hRB') (XR_h2 R w) hf)) _).
  refine (transpS (fun A => _ ⊂ A) (sym (field_eq R' (XR w R') w γ K _ (XR_h1 R' w hRB1) (XR_h2 R' w) hf)) _).
  exact (AC.AccR_mono (nc w) _ _ _ _ (hacc w j idecl k cdecl i d γ hw hj hk hi) _ _
    (XR_small w hw R) (XR_small w hw R') (XR_tle w R R' hRR')).
Qed.

Lemma tsat_monoQ R R' w j idecl k cdecl (hj : nth_error mdecl.(ind_bodies) j = Some idecl)
  (hk : nth_error idecl.(ind_ctors) k = Some cdecl) (hw : G w) T : forall i K γ bs,
  (forall i' d, nth_error T i' = Some d -> nth_error (ctel cdecl) (i + i') = Some d) ->
  qtel_ok K T = true -> vfam_le_on G R R' -> vfam_le_on G R' QB_fam ->
  tsat (gV g0 kn mdecl R) w T γ bs -> tsat (gV g0 kn mdecl R') w T γ bs.
Proof.
  induction T as [|d T IH]; cbn; intros i K γ bs hT hok hR hRB hs; [exact ttS|].
  destruct (decl_body d); [discriminate|]. apply andb_prop in hok. destruct hok as [hf hok].
  destruct hs as [hb hs]. split.
  - refine (interp_monoQ R R' w j idecl k cdecl i d γ K hw hj hk _ hf hR hRB _ hb).
    rewrite <- (Nat.add_0_r i). exact (hT 0 d eq_refl).
  - refine (IH (S i) (S K) _ _ _ hok hR hRB hs). intros i' d' h.
    replace (S i + i') with (i + S i') by lia. exact (hT (S i') d' h).
Qed.

Lemma QTS_out R X w Q
  (h1 : forall j args x, R (wa w) j args x -> x ∈ X (AC.fcode j args))
  (h2 : forall j args x, x ∈ X (AC.fcode j args) -> R (wa w) j args x) T : forall K γ bs,
  qtel_ok K T = true -> #|bs| = #|T| ->
  tsat (gV g0 kn mdecl R) w T γ bs -> Q (pushl bs γ) -> enc bs ∈ QTS w X Q γ T.
Proof.
  induction T as [|d T IH]; cbn; intros K γ bs hT hl hs hq.
  - destruct bs; [|discriminate]. apply ZFincomp. split; [apply inSetSingl; reflexivity|exact hq].
  - destruct (decl_body d); [discriminate|]. apply andb_prop in hT. destruct hT as [hf hT].
    destruct bs as [|b bs]; [discriminate|]. cbn in hs, hl, hq |- *. destruct hs as [hb hs].
    apply AC.dpairs_intro.
    + exact (transpS (fun A => b ∈ A) (field_eq R X w γ K _ h1 h2 hf) hb).
    + refine (IH (S K) _ _ hT _ hs hq). lia.
Qed.

Lemma map_gV_qfree R w γ l : forallb qfree l = true ->
  map (interp (gV g0 kn mdecl R) w γ) l ≡ map (interp g0 w γ) l.
Proof.
  induction l as [|x l IH]; cbn; intros hl; [reflexivity|]. apply andb_prop in hl. destruct hl as [hx hl].
  apply andb_prop in hx. refine (fequal2 (fun a b => a :: b) _ (IH hl)).
  exact (interp_genv_noocc (gV g0 kn mdecl R) g0 w x γ kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl R) (proj1 hx)).
Qed.

(** ** [ctor_mono] *)

Context (hpar : qass_tel mdecl.(ind_params) = true) (hnpars : #|mdecl.(ind_params)| = np)
  (hGp_in : forall R w pv, #|pv| = np -> tsat (gV g0 kn mdecl R) w (ptel mdecl) junk pv -> Gp w pv).

Lemma ptel_ass : qass_tel (ptel mdecl) = true.
Proof. unfold ptel. rewrite qass_tel_rev. exact hpar. Qed.

Lemma ptel_len : #|ptel mdecl| = np.
Proof. unfold ptel. rewrite List.length_rev. exact hnpars. Qed.

Lemma cind_eqQ R w cdecl pv bs : #|pv| = #|ptel mdecl| ->
  qass_tel (ctel cdecl) = true -> #|bs| = #|ctel cdecl| -> forallb qfree cdecl.(cstr_indices) = true ->
  cindices (gV g0 kn mdecl R) w mdecl cdecl pv bs ≡ map (interp g0 w (pushl bs (pushl pv junk))) cdecl.(cstr_indices).
Proof.
  intros hpl hc hcl hi. unfold cindices, penv.
  rewrite (qtenv_ass _ _ (ptel mdecl) junk pv ptel_ass hpl) (qtenv_ass _ _ (ctel cdecl) _ bs hc hcl).
  exact (map_gV_qfree R w _ _ hi).
Qed.

Lemma ca_ctelQ cdecl (bs : list ZFSet) : qtel_ok np (ctel cdecl) = true ->
  #|bs| ≡ context_assumptions cdecl.(cstr_args) -> #|bs| = #|ctel cdecl|.
Proof.
  intros hT hl. apply nat_eqS_eq in hl. rewrite hl -context_assumptions_rev.
  exact (qca_ass _ (qtel_ass _ _ hT)).
Qed.

Lemma QB_closed : vfam_le_on G (blockΨ g0 kn mdecl QB_fam) QB_fam.
Proof.
  intros w j args x hw h. unfold blockΨ in h.
  destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct h].
  destruct h as [hle [hpt [hsem _]]].
  destruct (ind_npars mdecl <=? #|args|) eqn:hle'; [apply Nat.leb_le in hle'|destruct hle].
  destruct (in_ind_sem_v (gV g0 kn mdecl QB_fam) mdecl idecl w args x) as [hi _].
  apply hi in hsem. clear hi.
  destruct hsem as [k [bs [hxv hfit]]]. unfold ctor_fits in hfit.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hlen [hts hidx]].
  destruct (ctor_okQ j idecl k cdecl hj hk) as [hnp' [hT hci]].
  have hpl : #|firstn (ind_npars mdecl) args| = #|ptel mdecl|.
  { rewrite ptel_len. rewrite List.length_firstn. unfold np. lia. }
  have hca := ca_ctelQ cdecl bs hT hlen.
  have hidx' := trans (sym (cind_eqQ QB_fam w cdecl _ bs hpl (qtel_ass _ _ hT) hca hci)) hidx.
  have hliv := list_eqS_len _ _ hidx'. rewrite length_map List.length_skipn in hliv.
  assert (hqa : qargs (AC.fcode j args) cdecl ≡ args).
  { unfold qargs, AC.fcode. refine (trans (fequal (dec _) (psnd_pair _ _)) _).
    replace (np + #|cstr_indices cdecl|) with #|args| by (unfold np; lia). exact (dec_enc args). }
  unfold QB_fam. apply (QT_closed w hw (AC.fcode j args)).
  refine (transpS (fun y => y ∈ _) (sym hxv) _). unfold ctor_val. rewrite hnp'.
  unfold QΦ. apply (in_union_list_mapi_rec _ _ j idecl _ 0 hj). cbn.
  apply ZFincomp. split; [|unfold AC.fcode; exact (pfst_pair _ _)].
  apply (AC.tagsum_intro _ _ _ k cdecl _ hk).
  unfold QCT.
  refine (transpS (fun qa => enc bs ∈ { e ϵ QTS w (QNT w) (qidx w cdecl (skipn np qa)) (pushl (firstn np qa) junk)
     (ctel cdecl) ∣ psnd (AC.fcode j args) ≡ enc qa ∧ Gp w (firstn np qa) }) (sym hqa) _).
  apply ZFincomp. split.
  - refine (QTS_out QB_fam (QNT w) w _ (QB_h1 w) (QB_h2 w) (ctel cdecl) np _ bs hT hca _ _).
    + unfold penv in hts. rewrite (qtenv_ass _ _ (ptel mdecl) junk _ ptel_ass hpl) in hts. exact hts.
    + exact hidx'.
  - split; [unfold AC.fcode; exact (psnd_pair _ _)|refine (hGp_in QB_fam w _ _ hpt); rewrite List.length_firstn; unfold np; lia].
Qed.

Lemma QB_below : ctor_mono_below_on g0 kn mdecl G QB_fam.
Proof.
  intros R R' w j idecl pv iv k bs hw hR hRB hj hpv _ hfit. unfold ctor_fits in hfit |- *.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hl [hs hi]]. destruct (ctor_okQ j idecl k cdecl hj hk) as [_ [hT hci]].
  have hpl : #|pv| = #|ptel mdecl| by (rewrite ptel_len; exact hpv).
  have hca := ca_ctelQ cdecl bs hT hl.
  split; [exact hl|split].
  - unfold penv in hs |- *. rewrite (qtenv_ass _ _ (ptel mdecl) junk pv ptel_ass hpl) in hs.
    rewrite (qtenv_ass _ _ (ptel mdecl) junk pv ptel_ass hpl).
    exact (tsat_monoQ R R' w j idecl k cdecl hj hk hw (ctel cdecl) 0 np _ bs (fun i' d h => h) hT hR hRB hs).
  - refine (trans _ hi).
    exact (trans (cind_eqQ R' w cdecl pv bs hpl (qtel_ass _ _ hT) hca hci)
                 (sym (cind_eqQ R w cdecl pv bs hpl (qtel_ass _ _ hT) hca hci))).
Qed.

(** The positivity field of a nested block with parameters and indices,
    on [G] (run 260). *)
Theorem qnested_ctor_mono : ctor_mono_on g0 kn mdecl G.
Proof. exact (ctor_mono_on_intro g0 kn mdecl G QB_fam hGc QB_inv QB_closed QB_below). Qed.

(** The least tuple is below the bound, hence small, at every argument list,
    at the valuations of [G]. *)
Lemma qnested_lfp_small w (hw : G w) j args :
  fib (bbnd mdecl (wa w)) (block_lfp g0 kn mdecl (wa w)) j args ∈ 𝕍 (nc w).
Proof.
  refine (sub_in_univ (nc w) _ _ _ (QB_small w hw j args)).
  intros x hx. apply ZFincomp in hx. apply ZFincomp. split; [exact (fstS hx)|].
  exact (sndS (sndS hx) G hGc (proj2 hGc ai w hw) QB_fam QB_inv QB_closed QB_below).
Qed.

End QN.

(** ** Field combinators

    Accessibility of a field reading [X ↦ Qop w X γ t], by the shape of
    [t]: free of the block; the block itself at the abstract instance with
    free arguments (any parameters and indices); a container [ccomp] with
    the field at argument [#|l1|] and the other arguments free (T2); a
    family container, the field being a [tLambda] whose domain is the
    container's argument [q] (T3); a non-propositional Π with a free
    domain.  Compositions ([list (list T)], [All (fun x => list T) l]) are
    obtained by feeding a combinator's result to another. *)
Section QAcc.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (n : nat) (w : valuation).
Let ai := abstract_ind_instance mdecl.
Let wa (w : valuation) := subst_instance_valuation ai w.

Lemma map_free R γ l : forallb (no_ind_occ kn) l = true ->
  map (interp (gV g0 kn mdecl R) w γ) l ≡ map (interp g0 w γ) l.
Proof.
  induction l as [|x l IH]; cbn; intros hl; [reflexivity|]. apply andb_prop in hl.
  refine (fequal2 (fun a b => a :: b) _ (IH (proj2 hl))).
  exact (interp_genv_noocc (gV g0 kn mdecl R) g0 w x γ kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl R) (proj1 hl)).
Qed.

Lemma Qop_free X γ t : no_ind_occ kn t = true -> Qop g0 kn mdecl w X γ t ≡ interp g0 w γ t.
Proof.
  intros h. exact (interp_genv_noocc (gV g0 kn mdecl (RX X)) g0 w t γ kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl _) h).
Qed.

Lemma qacc_free γ t : no_ind_occ kn t = true ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ t) ∅ (fun _ => ∅) (fun _ _ => ∅).
Proof.
  intros h. refine (AccR_ext_T n _ _ _ _ _ _ (AC.acc_const n (interp g0 w γ t))).
  intros X _. exact (sym (Qop_free X γ t h)).
Qed.

Lemma Qop_self X γ j args : forallb (no_ind_occ kn) args = true ->
  Qop g0 kn mdecl w X γ (tInd {| inductive_mind := kn; inductive_ind := j |} ai args) ≡
  { x ϵ bbnd mdecl (wa w) j ∣ x ∈ X (AC.fcode j (map (interp g0 w γ) args)) }.
Proof.
  intros ha. unfold Qop. cbn [interp gV g_ind inductive_mind inductive_ind]. rewrite eqb_refl.
  exact (fequal (fun a => { x ϵ bbnd mdecl (wa w) j ∣ x ∈ X (AC.fcode j a) }) (map_free _ γ args ha)).
Qed.

Lemma qacc_self γ j args : forallb (no_ind_occ kn) args = true ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd {| inductive_mind := kn; inductive_ind := j |} ai args))
    oneS (fun _ => oneS) (fun x _ => ⟨ AC.fcode j (map (interp g0 w γ) args) ; x ⟩).
Proof.
  intros ha. refine (AccR_ext_T n _ _ _ _ _ _ (acc_sub_hole n (bbnd mdecl (wa w) j) _)).
  intros X _. exact (sym (Qop_self X γ j args ha)).
Qed.

Lemma qself_small X γ j args : AC.TSp n X -> forallb (no_ind_occ kn) args = true ->
  Qop g0 kn mdecl w X γ (tInd {| inductive_mind := kn; inductive_ind := j |} ai args) ∈ 𝕍 n.
Proof.
  intros hX ha. refine (transpS (fun s => s ∈ 𝕍 n) (sym (Qop_self X γ j args ha)) _).
  refine (sub_in_univ n _ _ _ (hX (AC.fcode j (map (interp g0 w γ) args)))).
  intros x hx. apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma firstn_skipn_app (L1 L2 : list ZFSet) p : p = #|L1| -> firstn p (L1 ++ L2) = L1 /\ skipn p (L1 ++ L2) = L2.
Proof.
  intros ->. induction L1 as [|a L1 IH]; cbn; [split; reflexivity|]. destruct IH as [h1 h2]. now rewrite h1 h2.
Qed.

Section Cont.
Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet).
Let idx := map (interp g0 w γ) (l1 ++ l2).

Lemma Qop_cont X a (F : ZFSet -> ZFSet) (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet) :
  mk F idx = map (interp g0 w γ) l1 ++ Qop g0 kn mdecl w X γ a :: map (interp g0 w γ) l2 ->
  Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ a :: l2)) ≡ g0.(g_ind) ic uc w (mk F idx).
Proof.
  intros e. rewrite e. unfold Qop. cbn [interp gV g_ind]. rewrite hic.
  apply fequal. rewrite map_app. cbn [map].
  exact (fequal2 (fun a b => a ++ b) (map_free _ γ l1 hl1) (fequal (fun b => _ :: b) (map_free _ γ l2 hl2))).
Qed.

Lemma qacc_cont (cc : ccomp n (g0.(g_ind) ic uc w) (mkpos #|l1|)) a A2 B2 g2 :
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ a) A2 B2 g2 -> (forall X, AC.TSp n X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ a :: l2))) (cc_A cc ⨯ A2)
    (cc_compB cc idx (fun _ => B2) (fun _ => g2)) (cc_compG cc idx (fun _ => B2) (fun _ => g2)).
Proof.
  intros ha hm.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc idx (fun X _ => Qop g0 kn mdecl w X γ a) A2 (fun _ => B2) (fun _ => g2)
    (fun X hX _ => hm X hX) (fun _ => ha))).
  intros X _. refine (sym (Qop_cont X a _ _ _)). unfold mkpos, idx. rewrite map_app.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rewrite length_map|]. now rewrite h1 h2.
Qed.

Lemma qcont_small (cc : ccomp n (g0.(g_ind) ic uc w) (mkpos #|l1|)) X a :
  AC.TSp n X -> (forall X, AC.TSp n X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 n) ->
  Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ a :: l2)) ∈ 𝕍 n.
Proof.
  intros hX hm. refine (transpS (fun s => s ∈ 𝕍 n) (sym (Qop_cont X a (fun _ => Qop g0 kn mdecl w X γ a) (mkpos #|l1|) _)) _).
  - unfold mkpos, idx. rewrite map_app.
    destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
      [now rewrite length_map|]. now rewrite h1 h2.
  - exact (cc_small cc _ idx (fun _ => hm X hX)).
Qed.

(** T3: the field is a family [fun x : D => b] given to a container whose
    argument [q] is [D]. *)
Context (q : nat).

Lemma qacc_fam (cc : ccomp n (g0.(g_ind) ic uc w) (mkfam #|l1| q)) na sA sB D Bt b A2 B2 g2 :
  Sort.is_propositional sB = false -> no_ind_occ kn D = true -> interp g0 w γ D ≡ nth q idx ∅ ->
  (forall d, AC.AccR n (fun X => Qop g0 kn mdecl w X (scons d γ) b) A2 (B2 d) (g2 d)) ->
  (forall d X, AC.TSp n X -> Qop g0 kn mdecl w X (scons d γ) b ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ tLambda na sA sB D Bt b :: l2))) (cc_A cc ⨯ A2)
    (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
Proof.
  intros hs hD eD ha hm.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc idx (fun X d => Qop g0 kn mdecl w X (scons d γ) b) A2 B2 g2
    (fun X hX d => hm d X hX) ha)).
  intros X _. apply sym.
  refine (trans (Qop_cont X _ (fun _ => ∅)
    (fun _ _ => map (interp g0 w γ) l1 ++ Qop g0 kn mdecl w X γ (tLambda na sA sB D Bt b) :: map (interp g0 w γ) l2)
    eq_refl) _).
  apply fequal. unfold mkfam.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rewrite length_map|].
  change idx with (map (interp g0 w γ) (l1 ++ l2)). rewrite map_app h1 h2.
  refine (fequal (fun z => _ ++ z :: _) _). unfold Qop. cbn [interp]. rewrite hs.
  refine (fequal (fun A => lam A _) _). rewrite <- map_app. exact (trans (Qop_free X γ D hD) eD).
Qed.
End Cont.

(** Π with a free domain (the domain read at the current environment). *)
Lemma qacc_pi γ na sA sB D b A2 B2 g2 :
  Sort.is_propositional sB = false -> no_ind_occ kn D = true ->
  (forall d, d ∈ interp g0 w γ D -> AC.AccR n (fun X => Qop g0 kn mdecl w X (scons d γ) b) A2 (B2 d) (g2 d)) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tProd na sA sB D b)) (interp g0 w γ D ⨯ A2)
    (fun f => AC.dpairs (interp g0 w γ D) (fun d => B2 d (setAppArr (interp g0 w γ D) (𝕍 (lvl w (Sort.sort_of_product sA sB))) f d)))
    (fun f p => g2 (pfst p) (setAppArr (interp g0 w γ D) (𝕍 (lvl w (Sort.sort_of_product sA sB))) f (pfst p)) (psnd p)).
Proof.
  intros hs hD ha.
  refine (AccR_ext_T n _ _ _ _ _ _ (AC.acc_pi n _ _ (fun d X => Qop g0 kn mdecl w X (scons d γ) b) _ _ _ ha)).
  intros X _. unfold Qop. cbn [interp]. rewrite hs.
  refine (fequal (fun A => setPi _ A _) _). exact (sym (Qop_free X γ D hD)).
Qed.

End QAcc.

End ModelNestedGen.
