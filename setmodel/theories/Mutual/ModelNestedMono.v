(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContainerGen.

(** * [ctor_mono] of a nested block, from its constructor telescopes
      (run 248, T2)

    A block whose constructor fields are free of the block ([is_free]),
    a body of the block at the abstract instance ([self_view]), or a
    container of the list [cs] applied to such a body and to further
    block-free arguments ([nest_view]) gets the [ctor_mono] field
    ([GM.bo_pos]) from the containers' invariants ([container_inv]): the
    bound is the accessible least tuple [NT] of the block's tuple
    operator [NΦ] (the generic form of the run-246 rose bound [rs_T]).
    Any number of bodies, constructors and fields; no parameters and no
    indices (the codes are [AC.fcode j []]). *)
Module ModelNestedMono (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContainerGen.ModelContainerGen Z C.
Import L.
Set Default Goal Selector "!".

(** ** Facts about one container *)

Fixpoint AbigA (A : ZFSet) (N : nat) : ZFSet :=
  match N with 0 => ∅ | S N => AC.tsumS A (AbigA A N) end.

Lemma AbigA_S A N : AbigA A N ⊂ AbigA A (S N).
Proof.
  induction N as [|N IH]; [intros z hz; destruct (ZFinempty z hz)|].
  exact (tsumS_mono _ _ _ IH).
Qed.

Lemma AbigA_le A N M : N <= M -> AbigA A N ⊂ AbigA A M.
Proof.
  induction 1 as [|M _ IH]; [exact (fun z hz => hz)|].
  exact (fun z hz => AbigA_S A M z (IH z hz)).
Qed.

Lemma AbigA_small n A N : A ∈ 𝕍 n -> AbigA A N ∈ 𝕍 n.
Proof. intros hA. induction N as [|N IH]; [apply empty_in_univ|exact (AC.tsumS_small n _ _ hA IH)]. Qed.

Section Container.
Context (n : nat) (g : genv) (ind : inductive) (u : Instance.t) (v : valuation)
  (c : container_inv n g ind u v).

Lemma container_small P idx : P ∈ 𝕍 n -> g.(g_ind) ind u v (P :: idx) ∈ 𝕍 n.
Proof.
  intros hP. refine (transpS (fun Z => Z ∈ 𝕍 n) (sym (ci_eq _ _ _ _ _ c P idx hP)) _).
  exact (AC.Nest_maps _ _ _ _ (ci_hAY _ _ _ _ _ c) _ _ _ _ (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)
           (fun _ => P) (fun _ => hP) _).
Qed.

(** The container is monotone on small parameters (from its accessibility). *)
Lemma container_mono P P' idx : P ∈ 𝕍 n -> P' ∈ 𝕍 n -> P ⊂ P' ->
  g.(g_ind) ind u v (P :: idx) ⊂ g.(g_ind) ind u v (P' :: idx).
Proof.
  intros hP hP' hs z hz.
  have e := ci_eq _ _ _ _ _ c P idx hP. have e' := ci_eq _ _ _ _ _ c P' idx hP'.
  have hm := AC.AccC_mono _ _ _ _ _ (AC.lfpP_acc _ _ _ _ (ci_hAX _ _ _ _ _ c) (ci_hAY _ _ _ _ _ c)
               _ _ _ _ (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)).
  refine (transpS (fun X => z ∈ X) (sym e') _).
  refine (hm (fun _ => P) (fun _ => P') (fun _ => hP) (fun _ => hP') (fun _ => hs) _ z _).
  exact (transpS (fun X => z ∈ X) e hz).
Qed.

Lemma fib_famT_small bnd X j a : AC.TSp n X -> fib bnd (AC.famT X) j a ∈ 𝕍 n.
Proof.
  intros hX. refine (sub_in_univ n _ (X (AC.fcode j a)) _ (hX _)).
  intros z hz. apply ZFincomp in hz. exact (sndS hz).
Qed.

(** The container applied to a fibre of the tuple is accessible. *)
Definition container_accd bnd j idx : accd n (fun X => g.(g_ind) ind u v (fib bnd (AC.famT X) j [] :: idx)).
Proof.
  pose (Ψ := fun X (_ : ZFSet) => fib bnd (AC.famT X) j []).
  assert (hmaps : AC.Maps n Ψ) by (intros X hX i; exact (fib_famT_small bnd X j [] hX)).
  assert (hΨ : AC.AccC n Ψ oneS (fun _ x => oneS) (fun _ x _ => ⟨AC.fcode j []; x⟩)).
  { intros i. exact (acc_fib n bnd j []). }
  pose proof (AC.lfpP_acc n (ci_Θ _ _ _ _ _ c) (ci_AX _ _ _ _ _ c) (ci_AY _ _ _ _ _ c)
     (ci_hAX _ _ _ _ _ c) (ci_hAY _ _ _ _ _ c)
     (ci_BX _ _ _ _ _ c) (ci_BY _ _ _ _ _ c) (ci_gX _ _ _ _ _ c) (ci_gY _ _ _ _ _ c)
     (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)) as hC.
  refine (accd_ext_T _ _ _ _ (mk_accd _ _ _ _ _
            (AC.acc_comp n _ Ψ _ _ _ _ _ _ (ci_code _ _ _ _ _ c idx) hC hmaps hΨ))).
  intros X hX. exact (sym (ci_eq _ _ _ _ _ c _ idx (fib_famT_small bnd X j [] hX))).
Defined.

Definition container_A : ZFSet := AC.Paths n (ci_AX _ _ _ _ _ c) (ci_AY _ _ _ _ _ c) ⨯ oneS.

Lemma container_accd_A bnd j idx : ad_A _ _ (container_accd bnd j idx) = container_A.
Proof. reflexivity. Qed.

Lemma container_A_small : container_A ∈ 𝕍 n.
Proof.
  unfold container_A. apply setProd_typing; [|apply oneS_in_univ].
  apply AC.Paths_small; [exact (ci_hAX _ _ _ _ _ c)|exact (ci_hAY _ _ _ _ _ c)].
Qed.
End Container.

(** ** The class and the tuple operator *)

Fixpoint cfind (ic : inductive) (uc : Instance.t) (l : list (inductive × Instance.t)) : option nat :=
  match l with
  | [] => None
  | (i, u) :: l => if (i == ic) && (u == uc) then Some 0 else option_map S (cfind ic uc l)
  end.

Lemma cfind_nth ic uc l k d : cfind ic uc l = Some k -> nth k l d = (ic, uc) /\ k < #|l|.
Proof.
  induction l as [|[i u] l IH] in k |- *; cbn; [discriminate|].
  destruct ((i == ic) && (u == uc)) eqn:e.
  - intros [= <-]. apply andb_prop in e. destruct e as [e1 e2].
    destruct (eqb_spec i ic) as [->|]; [|discriminate].
    destruct (eqb_spec u uc) as [->|]; [|discriminate]. split; [reflexivity|lia].
  - destruct (cfind ic uc l) as [k'|]; cbn; [|discriminate]. intros [= <-].
    destruct (IH k' eq_refl) as [h1 h2]. split; [exact h1|lia].
Qed.

Ltac nandb3 h a b c := let H := fresh "H" in apply andb_prop in h; destruct h as [H c];
  apply andb_prop in H; destruct H as [a b].

Section NM.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
Let ai := abstract_ind_instance mdecl.
Let wa (w : valuation) := subst_instance_valuation ai w.
Context (cs : list (inductive × Instance.t)).
(** Default for [nth]: instances take a member of [cs], so [ci] below is total. *)
Context (dflt : inductive × Instance.t).
Let ick k := fst (nth k cs dflt).
Let uck k := snd (nth k cs dflt).

Definition stab (t : term) : bool := t@[ai] == t.

Definition self_view (t : term) : option nat :=
  match t with
  | tInd ind u [] => if (inductive_mind ind == kn) && (u == ai) then Some (inductive_ind ind) else None
  | _ => None
  end.

Definition nest_view (t : term) : option ((nat × nat) × list term) :=
  match t with
  | tInd ic uc (a :: l) =>
    match self_view a, cfind ic uc cs with
    | Some j', Some k =>
      if negb (inductive_mind ic == kn) && (uc@[ai] == uc) && forallb (fun x => no_ind_occ kn x && stab x) l
      then Some (k, j', l) else None
    | _, _ => None
    end
  | _ => None
  end.

Definition is_free (t : term) : bool := no_ind_occ kn t && stab t.

Definition fld_ok (t : term) : bool :=
  match self_view t with
  | Some _ => true
  | None => match nest_view t with Some _ => true | None => is_free t end
  end.

Fixpoint tel_ok (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T => match d.(decl_body) with None => fld_ok d.(decl_type) && tel_ok T | Some _ => false end
  end.

Definition nil_term (l : list term) : bool := match l with [] => true | _ => false end.

Definition nbody_ok (idecl : one_inductive_body) : bool :=
  negb (Sort.is_propositional idecl.(ind_sort)) &&
  forallb (fun cdecl => tel_ok (ctel cdecl) && nil_term cdecl.(cstr_indices)) idecl.(ind_ctors).

Lemma self_view_inv t j' : self_view t = Some j' ->
  exists ind, t = tInd ind ai [] /\ inductive_mind ind = kn /\ inductive_ind ind = j'.
Proof.
  destruct t; cbn; try discriminate. destruct args; [|discriminate].
  destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [|discriminate].
  destruct (eqb_spec ui ai) as [->|]; [|discriminate]. intros [= <-]. now exists ind.
Qed.

Lemma nest_view_inv t k j' l : nest_view t = Some (k, j', l) ->
  exists ic uc a, t = tInd ic uc (a :: l) /\ self_view a = Some j' /\ cfind ic uc cs = Some k /\
    inductive_mind ic <> kn /\ uc@[ai] = uc /\ forallb (fun x => no_ind_occ kn x && stab x) l.
Proof.
  destruct t; cbn; try discriminate. destruct args as [|a l']; [discriminate|].
  destruct (self_view a) as [j''|] eqn:hs; [|discriminate].
  destruct (cfind ind ui cs) as [k'|] eqn:hc; [|discriminate].
  destruct (eqb_spec (inductive_mind ind) kn) as [|hne]; [discriminate|].
  destruct (eqb_spec (ui@[ai]) ui) as [eu|]; [|discriminate].
  destruct (forallb (fun x => no_ind_occ kn x && stab x) l') eqn:hl; [|discriminate].
  intros [= <- <- <-]. exists ind, ui, a. now repeat split.
Qed.

(** *** The operator *)

Definition fibX (w : valuation) (X : ZFSet -> ZFSet) (j : nat) : ZFSet :=
  fib (bbnd mdecl (wa w)) (AC.famT X) j [].

Definition nFT (w : valuation) (X : ZFSet -> ZFSet) (γ : nat -> ZFSet) (t : term) : ZFSet :=
  match self_view t with
  | Some j' => fibX w X j'
  | None =>
    match nest_view t with
    | Some (k, j', l) => g0.(g_ind) (ick k) (uck k) w (fibX w X j' :: map (interp g0 w γ) l)
    | None => interp g0 w γ t
    end
  end.

Fixpoint nTS (w : valuation) (X : ZFSet -> ZFSet) (γ : nat -> ZFSet) (T : list context_decl) : ZFSet :=
  match T with
  | [] => setSingl ∅
  | d :: T => AC.dpairs (nFT w X γ d.(decl_type)) (fun a => nTS w X (scons a γ) T)
  end.

Definition NΦ (w : valuation) (X : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  union_list (mapi (fun j idecl =>
    { x ϵ AC.tagsum idecl.(ind_ctors) (fun _ cdecl X => nTS w X junk (ctel cdecl)) X ∣ pfst c ≡ tag j })
    mdecl.(ind_bodies)).

(** *** Accessibility *)

Context (nc : valuation -> nat)
  (ci : forall w k, container_inv (nc w) g0 (ick k) (uck k) w).

Fixpoint Abl (w : valuation) (m : nat) : ZFSet :=
  match m with 0 => oneS | S m => Abl w m ∪ container_A _ _ _ _ _ (ci w m) end.

Definition Ab (w : valuation) : ZFSet := Abl w #|cs|.

Lemma Abl_oneS w m : oneS ⊂ Abl w m.
Proof.
  induction m as [|m IH]; cbn; [exact (fun z hz => hz)|].
  intros z hz. apply inSetUnion. left. exact (IH z hz).
Qed.

Lemma Abl_A w m k : k < m -> container_A _ _ _ _ _ (ci w k) ⊂ Abl w m.
Proof.
  induction m as [|m IH]; cbn; intros hk; [lia|]. intros z hz. apply inSetUnion.
  destruct (Nat.eq_dec k m) as [->|hne]; [right; exact hz|left; apply IH; [lia|exact hz]].
Qed.

Lemma Abl_small w m : Abl w m ∈ 𝕍 (nc w).
Proof.
  induction m as [|m IH]; cbn; [apply oneS_in_univ|].
  apply setUnion_typing; [exact IH|apply container_A_small].
Qed.

Definition cacc (w : valuation) (k j' : nat) (idx : list ZFSet) :=
  container_accd _ _ _ _ _ (ci w k) (bbnd mdecl (wa w)) j' idx.

Definition nFB (w : valuation) (γ : nat -> ZFSet) (t : term) : ZFSet -> ZFSet :=
  match self_view t with
  | Some _ => fun _ => oneS
  | None =>
    match nest_view t with
    | Some (k, j', l) => ad_B _ _ (cacc w k j' (map (interp g0 w γ) l))
    | None => fun _ => ∅
    end
  end.

Definition nFg (w : valuation) (γ : nat -> ZFSet) (t : term) : ZFSet -> ZFSet -> ZFSet :=
  match self_view t with
  | Some j' => fun x _ => ⟨ AC.fcode j' [] ; x ⟩
  | None =>
    match nest_view t with
    | Some (k, j', l) => ad_g _ _ (cacc w k j' (map (interp g0 w γ) l))
    | None => fun _ _ => ∅
    end
  end.

Lemma nFT_acc w γ t : AC.AccR (nc w) (fun X => nFT w X γ t) (Ab w) (nFB w γ t) (nFg w γ t).
Proof.
  unfold nFT, nFB, nFg. destruct (self_view t) as [j'|].
  - exact (acc_widen _ _ _ _ _ _ (Abl_oneS w _) (acc_sub_hole _ _ _)).
  - destruct (nest_view t) as [[[k j'] l]|] eqn:hn.
    + have hk : k < #|cs|.
      { destruct (nest_view_inv _ _ _ _ hn) as [ic [uc [a [_ [_ [hc _]]]]]].
        exact (proj2 (cfind_nth _ _ _ _ dflt hc)). }
      refine (acc_widen _ _ _ _ _ _ (Abl_A w _ k hk) _).
      exact (ad_acc _ _ (cacc w k j' (map (interp g0 w γ) l))).
    + exact (acc_widen _ _ _ _ _ _ (empty_subS _) (AC.acc_const _ _)).
Qed.

Fixpoint nTB (w : valuation) (γ : nat -> ZFSet) (T : list context_decl) (x : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.tinj (nFB w γ d.(decl_type) (pfst x)) (nTB w (scons (pfst x) γ) T (psnd x))
  end.

Fixpoint nTg (w : valuation) (γ : nat -> ZFSet) (T : list context_decl) (x p : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.pick (pfst p) (nFg w γ d.(decl_type) (pfst x) (psnd p)) (nTg w (scons (pfst x) γ) T (psnd x) (psnd p))
  end.

Lemma nTS_acc w γ T : AC.AccR (nc w) (fun X => nTS w X γ T) (AbigA (Ab w) #|T|) (nTB w γ T) (nTg w γ T).
Proof.
  induction T as [|d T IH] in γ |- *; cbn.
  - exact (AC.acc_const _ _).
  - exact (AC.acc_sigma _ _ (Ab w) _ _ _ (AbigA (Ab w) #|T|) _ _ (nFT_acc w γ _) (fun a => IH (scons a γ))).
Qed.

Definition NB (w : valuation) (c x : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun _ idecl =>
    AC.selk idecl.(ind_ctors) (fun _ cdecl => nTB w junk (ctel cdecl) (psnd x)) (pfst x)) (pfst c).

Definition Ng (w : valuation) (c x b : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun _ idecl =>
    AC.selk idecl.(ind_ctors) (fun _ cdecl => nTg w junk (ctel cdecl) (psnd x) b) (pfst x)) (pfst c).

Lemma NΦ_acc w : AC.AccC (nc w) (NΦ w) (AbigA (Ab w) (Dm mdecl)) (NB w) (Ng w).
Proof.
  intros c.
  refine (acc_bodies _ mdecl.(ind_bodies) c
    (fun _ idecl X => AC.tagsum idecl.(ind_ctors) (fun _ cdecl X => nTS w X junk (ctel cdecl)) X) _
    (fun _ idecl x => AC.selk idecl.(ind_ctors) (fun _ cdecl => nTB w junk (ctel cdecl) (psnd x)) (pfst x))
    (fun _ idecl x b => AC.selk idecl.(ind_ctors) (fun _ cdecl => nTg w junk (ctel cdecl) (psnd x) b) (pfst x)) _).
  intros j idecl hj.
  refine (AC.acc_tagsum _ idecl.(ind_ctors) (fun _ cdecl X => nTS w X junk (ctel cdecl)) _
    (fun _ cdecl => nTB w junk (ctel cdecl)) (fun _ cdecl => nTg w junk (ctel cdecl)) _).
  intros k cdecl hk.
  refine (acc_widen _ _ _ _ _ _ (AbigA_le _ _ _ (Dm_ge mdecl j idecl k cdecl hj hk)) _).
  apply nTS_acc.
Qed.

(** *** Smallness *)

Context (hfs : forall w j idecl k cdecl i d γ, nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     self_view d.(decl_type) = None -> nest_view d.(decl_type) = None ->
     (forall m, γ m ∈ 𝕍 (nc w)) -> interp g0 w γ d.(decl_type) ∈ 𝕍 (nc w)).

Lemma nFT_small w X γ t : AC.TSp (nc w) X ->
  (self_view t = None -> nest_view t = None -> interp g0 w γ t ∈ 𝕍 (nc w)) ->
  nFT w X γ t ∈ 𝕍 (nc w).
Proof.
  intros hX hf. unfold nFT. destruct (self_view t) as [j'|]; [exact (fib_famT_small _ _ _ _ _ hX)|].
  destruct (nest_view t) as [[[k j'] l]|]; [|exact (hf eq_refl eq_refl)].
  apply (container_small _ _ _ _ _ (ci w k)). exact (fib_famT_small _ _ _ _ _ hX).
Qed.

Lemma nTS_small w X γ T : AC.TSp (nc w) X -> (forall m, γ m ∈ 𝕍 (nc w)) ->
  (forall i d γ, nth_error T i = Some d -> self_view d.(decl_type) = None -> nest_view d.(decl_type) = None ->
     (forall m, γ m ∈ 𝕍 (nc w)) -> interp g0 w γ d.(decl_type) ∈ 𝕍 (nc w)) ->
  nTS w X γ T ∈ 𝕍 (nc w).
Proof.
  intros hX. induction T as [|d T IH] in γ |- *; cbn; intros hγ hf.
  - apply setSingl_sorting. apply empty_in_univ.
  - assert (hF : nFT w X γ (decl_type d) ∈ 𝕍 (nc w)).
    { apply (nFT_small w X γ _ hX). intros h1 h2. exact (hf 0 d γ eq_refl h1 h2 hγ). }
    apply dpairs_in_univ; [exact hF|]. intros a ha. apply IH.
    + intros [|m]; [exact (ZFuniv_trans _ _ _ ha hF)|exact (hγ m)].
    + intros i d' γ' hi. exact (hf (S i) d' γ' hi).
Qed.

Lemma NΦ_maps w : AC.Maps (nc w) (NΦ w).
Proof.
  intros X hX c. unfold NΦ. apply union_list_in_univ. apply all_in_mapi. intros j idecl hj. cbn.
  apply comp_small. unfold AC.tagsum. apply union_list_in_univ. apply all_in_mapi. intros k cdecl hk. cbn.
  assert (hT : nTS w X junk (ctel cdecl) ∈ 𝕍 (nc w)).
  { apply nTS_small; [exact hX|intros m; apply empty_in_univ|].
    intros i d γ hi. exact (hfs w j idecl k cdecl i d γ hj hk hi). }
  apply repl_in_univ; [exact hT|]. intros e he.
  exact (setMkPair_sorting (tag_in_univ _ _) (ZFuniv_trans _ _ _ he hT)).
Qed.

(** The accessible least tuple. *)
Definition NT (w : valuation) : ZFSet -> ZFSet := AC.mu (nc w) (NΦ w).

Lemma NT_small w : AC.TSp (nc w) (NT w).
Proof.
  exact (AC.mu_small_C _ _ _ _ _ (AbigA_small _ _ _ (Abl_small w _)) (NΦ_maps w) (NΦ_acc w)).
Qed.

Lemma NT_closed w : AC.tle (NΦ w (NT w)) (NT w).
Proof. exact (AC.mu_closed _ _ (NΦ_maps w) (NT_small w)). Qed.

(** *** Valuations *)

Section Ext.
Context (w w' : valuation)
  (hb : forall j, bbnd mdecl (wa w) j = bbnd mdecl (wa w') j)
  (hI : forall γ t, stab t = true -> interp g0 w γ t ≡ interp g0 w' γ t)
  (hc : forall ic uc args, uc@[ai] = uc -> g0.(g_ind) ic uc w args ≡ g0.(g_ind) ic uc w' args).

Lemma fibX_ext X j : fibX w X j ≡ fibX w' X j.
Proof. unfold fibX, fib. rw (hb j). reflexivity. Qed.

Lemma nFT_ext X γ t : fld_ok t = true -> nFT w X γ t ≡ nFT w' X γ t.
Proof.
  unfold fld_ok, nFT. destruct (self_view t) as [j'|]; [intros _; exact (fibX_ext X j')|].
  destruct (nest_view t) as [[[k j'] l]|] eqn:hn.
  - intros _. destruct (nest_view_inv _ _ _ _ hn) as [ic [uc [a [_ [_ [hcf [_ [eu hl]]]]]]]].
    destruct (cfind_nth _ _ _ _ dflt hcf) as [e _].
    unfold ick, uck. rewrite e. cbn [fst snd].
    refine (trans (hc ic uc _ eu) _).
    refine (fequal (fun z => g0.(g_ind) ic uc w' z) _).
    refine (fequal2 (fun a b => a :: b) (fibX_ext X j') _).
    clear hn. induction l as [|x l IH]; [reflexivity|]. cbn in hl |- *.
    nandb3 hl _h hs hl. refine (fequal2 (fun a b => a :: b) (hI γ x hs) (IH hl)).
  - intros hf. apply andb_prop in hf. exact (hI γ t (proj2 hf)).
Qed.

Lemma nTS_ext X γ T : tel_ok T = true -> nTS w X γ T ≡ nTS w' X γ T.
Proof.
  induction T as [|d T IH] in γ |- *; cbn; intros hT; [reflexivity|].
  destruct (decl_body d); [discriminate|]. apply andb_prop in hT. destruct hT as [hf hT].
  apply dpairs_ext; [exact (nFT_ext X γ _ hf)|]. intros a. exact (IH (scons a γ) hT).
Qed.
End Ext.

Context (hbodies : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> nbody_ok idecl = true).

Lemma ctor_okN j idecl k cdecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  Sort.is_propositional idecl.(ind_sort) = false /\ tel_ok (ctel cdecl) = true /\ cdecl.(cstr_indices) = [].
Proof.
  intros hj hk. have hb := hbodies j idecl hj. unfold nbody_ok in hb.
  apply andb_prop in hb. destruct hb as [hp hc].
  rewrite forallb_forall in hc. have hc' := hc cdecl (nth_error_In _ _ hk).
  apply andb_prop in hc'. destruct hc' as [ht hi].
  split; [now destruct (Sort.is_propositional (ind_sort idecl))|split; [exact ht|]].
  now destruct (cstr_indices cdecl).
Qed.

Lemma NΦ_ext w w' X c :
  (forall j, bbnd mdecl (wa w) j = bbnd mdecl (wa w') j) ->
  (forall γ t, stab t = true -> interp g0 w γ t ≡ interp g0 w' γ t) ->
  (forall ic uc args, uc@[ai] = uc -> g0.(g_ind) ic uc w args ≡ g0.(g_ind) ic uc w' args) ->
  NΦ w X c ≡ NΦ w' X c.
Proof.
  intros hb hI hc. unfold NΦ, mapi. apply union_list_mapi_ext_nth. intros j idecl hj. cbn.
  refine (fequal (fun A => { x ϵ A ∣ _ }) _). unfold AC.tagsum, mapi. apply union_list_mapi_ext_nth.
  intros k cdecl hk. cbn. refine (fequal (fun A => repl A _) _).
  apply (nTS_ext w w' hb hI hc). exact (proj1 (proj2 (ctor_okN j idecl k cdecl hj hk))).
Qed.

Context (hg0 : genv_ok g0) (hinv_n : forall w w', vagree w w' -> nc w = nc w')
  (hwa_n : forall w, nc (wa w) = nc w).

Lemma NT_eq w w' : nc w = nc w' -> (forall X c, NΦ w X c ≡ NΦ w' X c) -> forall c, NT w c ≡ NT w' c.
Proof. intros en e c. unfold NT. rw -en. apply mu_ext. intros X _ i. exact (e X i). Qed.

Lemma NT_vagree w w' c : vagree w w' -> NT w c ≡ NT w' c.
Proof.
  intros h. apply (NT_eq w w' (hinv_n w w' h)). intros X c'. apply NΦ_ext.
  - intros j. apply bbnd_vagree. exact (vagree_subst ai w w' h).
  - intros γ t _. exact (interp_agree g0 w w' t γ hg0 h).
  - intros ic uc args _. exact (fstS (sndS hg0) ic uc uc w w' args (inst_agree_vagree w w' uc h)).
Qed.

Lemma NT_wa w c : NT (wa w) c ≡ NT w c.
Proof.
  apply (NT_eq (wa w) w (hwa_n w)). intros X c'. apply NΦ_ext.
  - intros j. apply bbnd_vagree. exact (wa_wa mdecl w).
  - intros γ t hs. refine (trans (sym (interp_subst_instance g0 w ai t γ hg0)) _).
    unfold stab in hs. destruct (eqb_spec (t@[ai]) t) as [e|]; [|discriminate]. rewrite e. reflexivity.
  - intros ic uc args eu. have h := inst_agree_subst_instance ai uc w. rewrite eu in h.
    exact (sym (fstS (sndS hg0) ic uc uc w (wa w) args h)).
Qed.

(** ** The bound *)

Definition NB_fam : vfam := fun w j args x => x ∈ NT w (AC.fcode j args).

Lemma NB_inv : vfam_inv NB_fam.
Proof. intros w w' h j args x hx. exact (transpS (fun Z => x ∈ Z) (NT_vagree w w' _ h) hx). Qed.

Lemma NB_small w j args : fib (bbnd mdecl (wa w)) (NB_fam (wa w)) j args ∈ 𝕍 (nc w).
Proof.
  refine (sub_in_univ (nc w) _ (NT w (AC.fcode j args)) _ (NT_small w _)).
  intros z hz. apply ZFincomp in hz. exact (transpS (fun Z => z ∈ Z) (NT_wa w _) (sndS hz)).
Qed.

(** *** Fields against the block's reading *)

Lemma map_interp_gV_noocc R w γ l : forallb (fun x => no_ind_occ kn x && stab x) l ->
  map (interp (gV g0 kn mdecl R) w γ) l ≡ map (interp g0 w γ) l.
Proof.
  induction l as [|x l IH]; cbn; intros hl; [reflexivity|]. nandb3 hl hn _hs hl.
  refine (fequal2 (fun a b => a :: b) _ (IH hl)).
  exact (interp_genv_noocc (gV g0 kn mdecl R) g0 w x γ kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl R) hn).
Qed.

Lemma interp_self R w γ t j' : self_view t = Some j' ->
  interp (gV g0 kn mdecl R) w γ t ≡ fib (bbnd mdecl (wa w)) (R (wa w)) j' [].
Proof.
  intros hs. destruct (self_view_inv t j' hs) as [ind [-> [hm hi]]]. cbn [interp map gV g_ind].
  rewrite hm eqb_refl hi. reflexivity.
Qed.

Lemma interp_nest R w γ t k j' l : nest_view t = Some (k, j', l) ->
  interp (gV g0 kn mdecl R) w γ t ≡
  g0.(g_ind) (ick k) (uck k) w (fib (bbnd mdecl (wa w)) (R (wa w)) j' [] :: map (interp g0 w γ) l).
Proof.
  intros hn. destruct (nest_view_inv _ _ _ _ hn) as [ic [uc [a [-> [hs [hcf [hne [_ hl]]]]]]]].
  destruct (cfind_nth _ _ _ _ dflt hcf) as [e _]. unfold ick, uck. rewrite e. cbn [fst snd].
  cbn [interp map gV g_ind]. destruct (eqb_spec (inductive_mind ic) kn) as [e'|]; [now destruct (hne e')|].
  refine (fequal (fun z => g0.(g_ind) ic uc w z) _).
  exact (fequal2 (fun a b => a :: b) (interp_self R w γ a j' hs) (map_interp_gV_noocc R w γ l hl)).
Qed.

Lemma interp_free R w γ t : is_free t = true -> interp (gV g0 kn mdecl R) w γ t ≡ interp g0 w γ t.
Proof.
  intros hf. apply andb_prop in hf.
  exact (interp_genv_noocc (gV g0 kn mdecl R) g0 w t γ kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl R) (proj1 hf)).
Qed.

(** The reading of a field equals the operator's when the fibres agree. *)
Lemma nFT_gV R X w γ t : fld_ok t = true ->
  (forall j', fib (bbnd mdecl (wa w)) (R (wa w)) j' [] ≡ fibX w X j') ->
  interp (gV g0 kn mdecl R) w γ t ≡ nFT w X γ t.
Proof.
  intros hf hR. unfold fld_ok in hf. unfold nFT.
  destruct (self_view t) as [j'|] eqn:hs; [exact (trans (interp_self R w γ t j' hs) (hR j'))|].
  destruct (nest_view t) as [[[k j'] l]|] eqn:hn.
  - refine (trans (interp_nest R w γ t k j' l hn) _).
    exact (fequal (fun z => g0.(g_ind) (ick k) (uck k) w (z :: _)) (hR j')).
  - exact (interp_free R w γ t hf).
Qed.

Lemma nTS_out R X w (hR : forall j', fib (bbnd mdecl (wa w)) (R (wa w)) j' [] ≡ fibX w X j') T γ bs :
  tel_ok T = true -> #|bs| = #|T| -> tsat (gV g0 kn mdecl R) w T γ bs -> enc bs ∈ nTS w X γ T.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; intros hT hl hs.
  - destruct bs; [|discriminate]. apply inSetSingl. reflexivity.
  - destruct (decl_body d); [discriminate|]. apply andb_prop in hT. destruct hT as [hf hT].
    destruct bs as [|b bs]; [discriminate|]. cbn in hs, hl |- *. destruct hs as [hb hs].
    apply AC.dpairs_intro.
    + exact (transpS (fun A => b ∈ A) (nFT_gV R X w γ _ hf hR) hb).
    + apply IH; [exact hT|lia|exact hs].
Qed.

(** *** Monotonicity of the fields below the bound *)

Lemma interp_mono R R' w γ t : fld_ok t = true -> vfam_le R R' -> vfam_le R' NB_fam ->
  interp (gV g0 kn mdecl R) w γ t ⊂ interp (gV g0 kn mdecl R') w γ t.
Proof.
  intros hf hR hRB. unfold fld_ok in hf.
  destruct (self_view t) as [j'|] eqn:hs.
  - refine (transpS (fun A => A ⊂ _) (sym (interp_self R w γ t j' hs)) _).
    refine (transpS (fun A => _ ⊂ A) (sym (interp_self R' w γ t j' hs)) _).
    exact (fib_mono _ _ _ _ _ (hR (wa w))).
  - destruct (nest_view t) as [[[k j'] l]|] eqn:hn.
    + refine (transpS (fun A => A ⊂ _) (sym (interp_nest R w γ t k j' l hn)) _).
      refine (transpS (fun A => _ ⊂ A) (sym (interp_nest R' w γ t k j' l hn)) _).
      assert (h' : fib (bbnd mdecl (wa w)) (R' (wa w)) j' [] ∈ 𝕍 (nc w)).
      { exact (sub_in_univ (nc w) _ _ (fib_mono _ _ _ _ _ (hRB (wa w))) (NB_small w j' [])). }
      assert (h : fib (bbnd mdecl (wa w)) (R (wa w)) j' [] ∈ 𝕍 (nc w)).
      { exact (sub_in_univ (nc w) _ _ (fib_mono _ _ _ _ _ (hR (wa w))) h'). }
      exact (container_mono _ _ _ _ _ (ci w k) _ _ _ h h' (fib_mono _ _ _ _ _ (hR (wa w)))).
    + refine (transpS (fun A => A ⊂ _) (sym (interp_free R w γ t hf)) _).
      refine (transpS (fun A => _ ⊂ A) (sym (interp_free R' w γ t hf)) _).
      exact (fun z hz => hz).
Qed.

Lemma tsat_mono R R' w T γ bs : tel_ok T = true -> vfam_le R R' -> vfam_le R' NB_fam ->
  tsat (gV g0 kn mdecl R) w T γ bs -> tsat (gV g0 kn mdecl R') w T γ bs.
Proof.
  intros hT hR hRB. induction T as [|d T IH] in γ, bs, hT |- *; cbn in hT |- *; intros hs; [exact ttS|].
  destruct (decl_body d); [discriminate|]. apply andb_prop in hT. destruct hT as [hf hT].
  destruct hs as [hb hs]. split; [exact (interp_mono R R' w γ _ hf hR hRB _ hb)|exact (IH _ _ hT hs)].
Qed.

(** ** [ctor_mono] *)

Context (hnp : mdecl.(ind_npars) = 0) (hparams : mdecl.(ind_params) = []).

Lemma ca_tel T : tel_ok T = true -> context_assumptions T = #|T|.
Proof.
  induction T as [|d T IH]; cbn; [reflexivity|]. destruct (decl_body d); [discriminate|].
  intros h. apply andb_prop in h. now rewrite (IH (proj2 h)).
Qed.

Lemma NB_closed : vfam_le (blockΨ g0 kn mdecl NB_fam) NB_fam.
Proof.
  intros w j args x h. unfold blockΨ in h.
  destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct h].
  destruct h as [_ [_ [hsem _]]].
  destruct (in_ind_sem_v (gV g0 kn mdecl NB_fam) mdecl idecl w args x) as [hi _].
  apply hi in hsem. clear hi. rewrite hnp in hsem. cbn [firstn skipn] in hsem.
  destruct hsem as [k [bs [hxv hfit]]]. unfold ctor_fits in hfit.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hlen [hts hidx]].
  destruct (ctor_okN j idecl k cdecl hj hk) as [hnp' [hT hci]].
  unfold cindices in hidx. rewrite hci in hidx. cbn [map] in hidx.
  unfold penv, ptel in hts. rewrite hparams in hts. cbn [List.rev tenv] in hts.
  unfold NB_fam. refine (transpS (fun a => x ∈ NT w (AC.fcode j a)) hidx _).
  apply (NT_closed w (AC.fcode j [])).
  refine (transpS (fun y => y ∈ _) (sym hxv) _). unfold ctor_val. rewrite hnp'.
  unfold NΦ. apply (in_union_list_mapi_rec _ _ j idecl _ 0 hj). cbn.
  apply ZFincomp. split; [|unfold AC.fcode; exact (pfst_pair _ _)].
  apply (AC.tagsum_intro _ _ _ k cdecl _ hk).
  refine (nTS_out NB_fam (NT w) w _ (ctel cdecl) junk bs hT _ hts).
  - intros j'. unfold fibX, fib, AC.famT, NB_fam. apply comp_ext; [reflexivity| |].
    + intros z hz. exact (transpS (fun Z => _ ∈ Z) (NT_wa w _) hz).
    + intros z hz. exact (transpS (fun Z => _ ∈ Z) (sym (NT_wa w _)) hz).
  - apply nat_eqS_eq in hlen. rewrite hlen.
    have e := ca_tel _ hT. unfold ctel in e |- *. rewrite context_assumptions_rev in e.
    rewrite e. now rewrite ?length_rev ?List.length_rev ?rev_length ?List.rev_length.
Qed.

Lemma NB_below : ctor_mono_below g0 kn mdecl NB_fam.
Proof.
  intros R R' w j idecl pv iv k bs hR hRB hj hpv _ hfit. unfold ctor_fits in hfit |- *.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hl [hs hi]]. destruct (ctor_okN j idecl k cdecl hj hk) as [_ [hT hci]].
  split; [exact hl|split].
  - unfold penv, ptel in hs |- *. rewrite hparams in hs |- *. cbn [List.rev tenv] in hs |- *.
    exact (tsat_mono R R' w _ junk bs hT hR hRB hs).
  - unfold cindices in hi |- *. rewrite hci in hi |- *. exact hi.
Qed.

(** The [ctor_mono] field of the nested block. *)
Theorem nested_ctor_mono : ctor_mono g0 kn mdecl.
Proof. exact (ctor_mono_intro g0 kn mdecl NB_fam NB_inv NB_closed NB_below). Qed.

(** The least tuple is below the bound, hence small. *)
Lemma nested_lfp_small w j args : fib (bbnd mdecl (wa w)) (block_lfp g0 kn mdecl (wa w)) j args ∈ 𝕍 (nc w).
Proof.
  refine (sub_in_univ (nc w) _ _ _ (NB_small w j args)).
  intros x hx. apply ZFincomp in hx. apply ZFincomp. split; [exact (fstS hx)|].
  exact (sndS (sndS hx) (fun _ => True) gclosed_true I NB_fam NB_inv
    (fun w0 j0 a0 x0 _ y => NB_closed w0 j0 a0 x0 y) (ctor_mono_below_on_true _ _ _ _ NB_below)).
Qed.

(** Run 248, T3 (partial): the [bo_small] field of a nested block over
    [g], from the containers' smallness and the bound ([nested_lfp_small]).
    Only the field readings are used: a self field reads the least tuple, a
    nested field a container applied to it, a free field reads as over [g0]. *)
Section BoSmall.
Context (g : genv) (hg0b : g0 = block_base g kn mdecl) (hnoocc : block_noocc kn mdecl = false)
  (hlvl : forall v j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> lvl v idecl.(ind_sort) = nc v).

Lemma step_base_agree : genv_agree (fun c => negb (kn == c)) (block_step g kn mdecl) (block_base g kn mdecl).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
  intros h. unfold ind_of. now rw (fr _ h).
Qed.

Lemma step_interp_free v γ t : is_free t = true -> interp (block_step g kn mdecl) v γ t ≡ interp g0 v γ t.
Proof.
  intros hf. apply andb_prop in hf. rewrite hg0b.
  exact (interp_genv_noocc (block_step g kn mdecl) (block_base g kn mdecl) v t γ kn (fun _ _ _ => eqS_refl _) step_base_agree (proj1 hf)).
Qed.

Lemma step_interp_self v γ t j' : self_view t = Some j' ->
  interp (block_step g kn mdecl) v γ t ≡ fib (bbnd mdecl (wa v)) (block_lfp g0 kn mdecl (wa v)) j' [].
Proof.
  intros hs. destruct (self_view_inv t j' hs) as [ind [-> [hm hi]]]. rewrite hg0b.
  cbn [interp map block_step g_ind]. unfold ind_of. rewrite hm eqb_refl hnoocc hi. reflexivity.
Qed.

Lemma step_interp_nest v γ t k j' l : nest_view t = Some (k, j', l) ->
  interp (block_step g kn mdecl) v γ t ≡
  g0.(g_ind) (ick k) (uck k) v (fib (bbnd mdecl (wa v)) (block_lfp g0 kn mdecl (wa v)) j' [] ::
                                map (interp (block_step g kn mdecl) v γ) l).
Proof.
  intros hn. destruct (nest_view_inv _ _ _ _ hn) as [ic [uc [a [-> [hs [hcf [hne [_ hl]]]]]]]].
  destruct (cfind_nth _ _ _ _ dflt hcf) as [e _]. unfold ick, uck. rewrite e. cbn [fst snd].
  have hgi : forall ind u v args, g0.(g_ind) ind u v args = g.(g_ind) ind u v args by (intros; now rewrite hg0b).
  rewrite hgi. cbn [interp map block_step g_ind]. unfold ind_of.
  destruct (eqb_spec (inductive_mind ic) kn) as [e'|]; [now destruct (hne e')|].
  refine (fequal (fun z => g.(g_ind) ic uc v z) _).
  exact (fequal2 (fun a b => a :: b) (step_interp_self v γ a j' hs) (eqS_refl _)).
Qed.

Lemma step_tsmall v T γ : tel_ok T = true -> (forall m, γ m ∈ 𝕍 (nc v)) ->
  (forall i d γ, nth_error T i = Some d -> self_view d.(decl_type) = None -> nest_view d.(decl_type) = None ->
     (forall m, γ m ∈ 𝕍 (nc v)) -> interp g0 v γ d.(decl_type) ∈ 𝕍 (nc v)) ->
  tsmall (block_step g kn mdecl) v (nc v) T γ.
Proof.
  induction T as [|d T IH] in γ |- *; cbn; intros hT hγ hf; [exact ttS|].
  destruct (decl_body d) as [b|]; [discriminate|]. apply andb_prop in hT. destruct hT as [hd hT].
  assert (hF : interp (block_step g kn mdecl) v γ (decl_type d) ∈ 𝕍 (nc v)).
  { unfold fld_ok in hd. destruct (self_view (decl_type d)) as [j'|] eqn:hs.
    - refine (transpS (fun Z => Z ∈ _) (sym (step_interp_self v γ _ j' hs)) _). exact (nested_lfp_small v j' []).
    - destruct (nest_view (decl_type d)) as [[[k j'] l]|] eqn:hn.
      + refine (transpS (fun Z => Z ∈ _) (sym (step_interp_nest v γ _ k j' l hn)) _).
        apply (container_small _ _ _ _ _ (ci v k)). exact (nested_lfp_small v j' []).
      + refine (transpS (fun Z => Z ∈ _) (sym (step_interp_free v γ _ hd)) _).
        exact (hf 0 d γ eq_refl hs hn hγ). }
  split; [exact hF|]. intros a ha. apply IH; [exact hT| |].
  - intros [|m]; [exact (ZFuniv_trans _ _ _ ha hF)|exact (hγ m)].
  - intros i d' γ' hi. exact (hf (S i) d' γ' hi).
Qed.

(** The [bo_small] field of the nested block. *)
Theorem nested_bo_small i idecl k cdecl v pv : nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    Box (tsmall (block_step g kn mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step g kn mdecl) v mdecl pv)).
Proof.
  intros hi hk. constructor. rewrite (hlvl v i idecl hi).
  destruct (ctor_okN i idecl k cdecl hi hk) as [_ [hT _]].
  unfold penv, ptel. rewrite hparams. cbn [List.rev tenv].
  apply step_tsmall; [exact hT|intros m; apply empty_in_univ|].
  intros i' d γ hi'. exact (hfs v i idecl k cdecl i' d γ hi hk hi').
Qed.
End BoSmall.

End NM.

End ModelNestedMono.
