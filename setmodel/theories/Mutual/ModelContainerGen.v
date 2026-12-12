(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContainerInv.

(** * The container invariant of a plain block, from its constructor
      telescopes (run 248, T1)

    [ModelContainerInv.container_inv_of_block] needs a joint operator [Θ]
    agreeing with the block's operator.  Here [Θ] is built once and for all
    from the declaration, for every block of the class [cont_ok]: the
    nested parameter is the first one; every constructor field is the
    parameter itself ([is_par]), a recursive occurrence of a body of the
    block applied to it at the abstract instance ([is_rec]), or free of
    both ([is_free]); indices and the other parameters' types are free of
    both.  Any number of parameters, bodies, constructors and indices. *)
Module ModelContainerGen (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContainerInv.ModelContainerInv Z C.
Import L.
Set Default Goal Selector "!".

(** ** Generic set-level helpers *)

Definition upd (γ : nat -> ZFSet) (k : nat) (a : ZFSet) : nat -> ZFSet :=
  fun i => if i =? k then a else γ i.

Fixpoint pushl (l : list ZFSet) (γ : nat -> ZFSet) : nat -> ZFSet :=
  match l with [] => γ | a :: l => pushl l (scons a γ) end.

Lemma scons_upd a γ k P i : scons a (upd γ k P) i ≡ upd (scons a γ) (S k) P i.
Proof. destruct i; reflexivity. Qed.

Lemma pushl_ext l γ γ' : (forall i, γ i ≡ γ' i) -> forall i, pushl l γ i ≡ pushl l γ' i.
Proof.
  induction l as [|a l IH] in γ, γ' |- *; intros e i; [exact (e i)|].
  apply IH. intros [|j]; [reflexivity|exact (e j)].
Qed.

Lemma pushl_upd l γ k P i : pushl l (upd γ k P) i ≡ upd (pushl l γ) (#|l| + k) P i.
Proof.
  induction l as [|a l IH] in γ, k, i |- *; [reflexivity|].
  cbn [pushl length]. refine (trans (pushl_ext l _ _ (scons_upd a γ k P) i) _).
  refine (trans (IH _ _ i) _). now rw Nat.add_succ_r.
Qed.

Lemma upd_eq γ k P : upd γ k P k ≡ P.
Proof. unfold upd. now rw Nat.eqb_refl. Qed.

Lemma upd_neq γ k P i : (i =? k) = false -> upd γ k P i ≡ γ i.
Proof. intros h. unfold upd. now rw h. Qed.

Lemma length_dec n x : #|dec n x| = n.
Proof. induction n as [|n IH] in x |- *; cbn; [reflexivity|now rw IH]. Qed.

Lemma dpairs_ext A A' F F' : A ≡ A' -> (forall a, F a ≡ F' a) -> AC.dpairs A F ≡ AC.dpairs A' F'.
Proof.
  intros eA eF. apply ZFext; intros p hp; apply AC.in_dpairs in hp; destruct hp as [a [ha [b [hb e]]]];
    apply AC.in_dpairs; exists a.
  - split; [exact (transpS (fun s => a ∈ s) eA ha)|]. exists b. split; [|exact e].
    exact (transpS (fun s => b ∈ s) (eF a) hb).
  - split; [exact (transpS (fun s => a ∈ s) (sym eA) ha)|]. exists b. split; [|exact e].
    exact (transpS (fun s => b ∈ s) (sym (eF a)) hb).
Qed.

Lemma dpairs_in_univ n A F : A ∈ 𝕍 n -> (forall a, a ∈ A -> F a ∈ 𝕍 n) -> AC.dpairs A F ∈ 𝕍 n.
Proof.
  intros hA hF. unfold AC.dpairs. apply union_in_univ.
  - apply repl_in_univ; [exact hA|]. intros a ha. apply repl_in_univ; [exact (hF a ha)|].
    intros b hb. exact (setMkPair_sorting (ZFuniv_trans _ _ _ ha hA) (ZFuniv_trans _ _ _ hb (hF a ha))).
  - intros s hs. apply in_repl in hs. destruct hs as [a [ha e]].
    refine (transpS (fun s => s ∈ 𝕍 n) (sym e) _). apply repl_in_univ; [exact (hF a ha)|].
    intros b hb. exact (setMkPair_sorting (ZFuniv_trans _ _ _ ha hA) (ZFuniv_trans _ _ _ hb (hF a ha))).
Qed.

Fixpoint Abig (N : nat) : ZFSet := match N with 0 => ∅ | S N => AC.tsumS oneS (Abig N) end.

Lemma tsumS_mono A1 A2 A2' : A2 ⊂ A2' -> AC.tsumS A1 A2 ⊂ AC.tsumS A1 A2'.
Proof.
  intros h p hp. apply inSetUnion in hp. apply inSetUnion. destruct hp as [hp|hp]; [left; exact hp|right].
  apply AC.in_prod in hp. destruct hp as [a [ha [b [hb e]]]].
  exact (transpS (fun p => p ∈ _) (sym e) (setMkPair_typing ha (h b hb))).
Qed.

Lemma Abig_S N : Abig N ⊂ Abig (S N).
Proof.
  induction N as [|N IH]; [intros z hz; destruct (ZFinempty z hz)|].
  exact (tsumS_mono _ _ _ IH).
Qed.

Lemma Abig_le N M : N <= M -> Abig N ⊂ Abig M.
Proof.
  induction 1 as [|M _ IH]; [exact (fun z hz => hz)|].
  exact (fun z hz => Abig_S M z (IH z hz)).
Qed.

Lemma Abig_small n N : Abig N ∈ 𝕍 n.
Proof. induction N as [|N IH]; [apply empty_in_univ|exact (AC.tsumS_small n _ _ (oneS_in_univ n) IH)]. Qed.

(** Finitely many bodies, selected by the tag of the code. *)
Lemma acc_bodies {T : Type} n (l : list T) (c : ZFSet) (F : nat -> T -> (ZFSet -> ZFSet) -> ZFSet) A
    (B : nat -> T -> ZFSet -> ZFSet) (g : nat -> T -> ZFSet -> ZFSet -> ZFSet) :
  (forall j t, nth_error l j = Some t -> AC.AccR n (F j t) A (B j t) (g j t)) ->
  AC.AccR n (fun Z => union_list (mapi (fun j t => { x ϵ F j t Z ∣ pfst c ≡ tag j }) l)) A
    (fun x => AC.selk l (fun j t => B j t x) (pfst c)) (fun x b => AC.selk l (fun j t => g j t x b) (pfst c)).
Proof.
  intros h X hX x hx. destruct (AC.in_union_list_mapi_inv _ l 0 x hx) as [j hj].
  unfold AC.at_nth in hj. destruct (nth_error l j) as [t|] eqn:ht; [|destruct hj].
  apply ZFincomp in hj. destruct hj as [hx' ec].
  assert (eB : AC.selk l (fun j t => B j t x) (pfst c) ≡ B j t x).
  { refine (trans (fequal (AC.selk l _) ec) _). exact (AC.selk_tag l (fun j t => B j t x) j t ht). }
  assert (eg : forall b, AC.selk l (fun j t => g j t x b) (pfst c) ≡ g j t x b).
  { intros b. refine (trans (fequal (AC.selk l _) ec) _). exact (AC.selk_tag l (fun j t => g j t x b) j t ht). }
  destruct (h j t ht X hX x hx') as [hB [hg hc]].
  split; [|split].
  - exact (transpS (fun s => s ⊂ A) (sym eB) hB).
  - intros b hb. apply (transpS (fun s => b ∈ s) eB) in hb.
    exact (transpS (AC.InT X) (sym (eg b)) (hg b hb)).
  - intros X' hX' hit. apply (in_union_list_mapi_rec _ _ j t _ 0 ht). cbn.
    apply ZFincomp. split; [|exact ec]. apply (hc X' hX').
    intros b hb. exact (transpS (AC.InT X') (eg b) (hit b (transpS (fun s => b ∈ s) (sym eB) hb))).
Qed.

Lemma acc_sub_hole n C i :
  AC.AccR n (fun Z => { a ϵ C ∣ a ∈ Z i }) oneS (fun _ => oneS) (fun x _ => ⟨ i ; x ⟩).
Proof.
  intros X hX x hx. apply ZFincomp in hx. destruct hx as [hC hXi].
  split; [exact (fun z hz => hz)|split].
  - intros _ _. apply AC.InT_pair. exact hXi.
  - intros X' _ hit. apply ZFincomp. split; [exact hC|].
    exact (InT_pair_inv X' i x (hit ∅ empty_in_oneS)).
Qed.

Lemma empty_subS A : ∅ ⊂ A.
Proof. intros z hz. destruct (ZFinempty z hz). Qed.

Lemma union_list_mapi_ext {T : Type} (f f' : nat -> T -> ZFSet) l m :
  (forall k t, f k t ≡ f' k t) -> union_list (mapi_rec f l m) ≡ union_list (mapi_rec f' l m).
Proof.
  intros e. induction l as [|t l IH] in m |- *; cbn; [reflexivity|].
  exact (fequal2 (fun a b => a ∪ b) (e m t) (IH (S m))).
Qed.

Lemma all_in_mapi {T : Type} n (f : nat -> T -> ZFSet) l m :
  (forall k t, nth_error l k = Some t -> f (m + k) t ∈ 𝕍 n) -> all_in (fun x => x ∈ 𝕍 n) (mapi_rec f l m).
Proof.
  induction l as [|t l IH] in m |- *; cbn; intros h; [exact ttS|].
  split.
  - specialize (h 0 t eq_refl). now rw Nat.add_0_r in h.
  - apply IH. intros k a hk. specialize (h (S k) a hk). now rw Nat.add_succ_r in h.
Qed.

Lemma nat_eqS_eq (a b : nat) : a ≡ b -> a = b.
Proof.
  intros e. pose proof (transpS (fun c => match Nat.eq_dec a c with left _ => TrueS | right _ => FalseS end) e) as f. cbn beta in f.
  destruct (Nat.eq_dec a a) as [_|n]; [|now elim n]. specialize (f ttS).
  destruct (Nat.eq_dec a b); [assumption|destruct f].
Qed.

Lemma list_eqS_len (l l' : list ZFSet) : l ≡ l' -> #|l| = #|l'|.
Proof. intros e. apply nat_eqS_eq. exact (transpS (fun l' => #|l| ≡ #|l'|) e (eqS_refl _)). Qed.

(** ** The class of containers and their joint operator *)

Section Gen.
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body) (pk : nat).
Let ai := abstract_ind_instance mdecl.
Let wa (w : valuation) : valuation := subst_instance_valuation ai w.

(** Free of the nested parameter (at [k]) and of the block, and stored at
    the block's own instance. *)
Definition free_t (k : nat) (t : term) : bool :=
  noccur_between k 1 t && no_ind_occ kn t && (t@[ai] == t).

Definition is_par (k : nat) (t : term) : bool :=
  match t with tRel m => m =? k | _ => false end.

Definition rview (k : nat) (t : term) : option (nat * list term) :=
  match t with
  | tInd ind u (tRel m :: l) =>
    if (inductive_mind ind == kn) && (u == ai) && (m =? k) && forallb (free_t k) l
    then Some (inductive_ind ind, l) else None
  | _ => None
  end.

Definition kind_ok (k : nat) (t : term) : bool :=
  is_par k t || match rview k t with Some _ => true | None => false end || free_t k t.

Fixpoint ctel_ok (k : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T => match d.(decl_body) with None => true | Some _ => false end && kind_ok k d.(decl_type) && ctel_ok (S k) T
  end.

Fixpoint free_tel (k : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T => match d.(decl_body) with None => true | Some _ => false end && free_t k d.(decl_type) && free_tel (S k) T
  end.

Definition Lb (idecl : one_inductive_body) : nat := pk + context_assumptions idecl.(ind_indices).

Definition ctor_ok (idecl : one_inductive_body) (cdecl : constructor_body) : bool :=
  ctel_ok pk (ctel cdecl) && forallb (free_t (pk + #|ctel cdecl|)) cdecl.(cstr_indices) &&
  (#|cdecl.(cstr_indices)| =? context_assumptions idecl.(ind_indices)).

Definition body_ok (idecl : one_inductive_body) : bool :=
  negb (Sort.is_propositional idecl.(ind_sort)) &&
  match idecl.(ind_projs) with [] => true | _ => false end &&
  forallb (ctor_ok idecl) idecl.(ind_ctors).

Definition γq (qs : list ZFSet) : nat -> ZFSet := pushl qs (scons ∅ junk).

Context (ptQ : list context_decl).
Definition Gq (w : valuation) (qs : list ZFSet) : SProp := tsat gb w ptQ (scons ∅ junk) qs.

(** One field, read on the joined tuple [Z]: the parameter is the hole
    [cX ∅], a recursive occurrence the hole at its code. *)
Definition FT (w : valuation) (Z : ZFSet -> ZFSet) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet :=
  if is_par k t then Z (cX ∅) else
  match rview k t with
  | Some (j', l) => { a ϵ bbnd mdecl (wa w) j' ∣ a ∈ Z (cY (AC.fcode j' (map (interp gb w γ) l))) }
  | None => interp gb w γ t
  end.

Definition FB (k : nat) (t : term) : ZFSet -> ZFSet :=
  if is_par k t then fun _ => oneS else
  match rview k t with Some _ => fun _ => oneS | None => fun _ => ∅ end.

Definition Fg (w : valuation) (γ : nat -> ZFSet) (k : nat) (t : term) : ZFSet -> ZFSet -> ZFSet :=
  if is_par k t then fun x _ => ⟨ cX ∅ ; x ⟩ else
  match rview k t with
  | Some (j', l) => fun x _ => ⟨ cY (AC.fcode j' (map (interp gb w γ) l)) ; x ⟩
  | None => fun _ _ => ∅
  end.

Fixpoint TS (w : valuation) (Z : ZFSet -> ZFSet) (γ : nat -> ZFSet) (k : nat) (T : list context_decl)
    (cidx : list term) (iv : list ZFSet) : ZFSet :=
  match T with
  | [] => { e ϵ setSingl ∅ ∣ map (interp gb w γ) cidx ≡ iv }
  | d :: T => AC.dpairs (FT w Z γ k d.(decl_type)) (fun a => TS w Z (scons a γ) (S k) T cidx iv)
  end.

Fixpoint TB (γ : nat -> ZFSet) (k : nat) (T : list context_decl) (x : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.tinj (FB k d.(decl_type) (pfst x)) (TB (scons (pfst x) γ) (S k) T (psnd x))
  end.

Fixpoint Tg (w : valuation) (γ : nat -> ZFSet) (k : nat) (T : list context_decl) (x p : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T => AC.pick (pfst p) (Fg w γ k d.(decl_type) (pfst x) (psnd p))
                (Tg w (scons (pfst x) γ) (S k) T (psnd x) (psnd p))
  end.

(** A constructor at the code's second component [s] (the other parameters,
    then the indices), a body, and the joint operator. *)
Definition CF (w : valuation) (idecl : one_inductive_body) (s : ZFSet) (cdecl : constructor_body)
    (Z : ZFSet -> ZFSet) : ZFSet :=
  { e ϵ TS w Z (γq (firstn pk (dec (Lb idecl) s))) pk (ctel cdecl) cdecl.(cstr_indices)
          (skipn pk (dec (Lb idecl) s)) ∣ s ≡ enc (dec (Lb idecl) s) ∧ Gq w (firstn pk (dec (Lb idecl) s)) }.

Definition CB (w : valuation) (idecl : one_inductive_body) (s : ZFSet) (Z : ZFSet -> ZFSet) : ZFSet :=
  AC.tagsum idecl.(ind_ctors) (fun _ cdecl => CF w idecl s cdecl) Z.

Definition Φg (w : valuation) (Z : ZFSet -> ZFSet) (c : ZFSet) : ZFSet :=
  union_list (mapi (fun j idecl => { x ϵ CB w idecl (psnd c) Z ∣ pfst c ≡ tag j }) mdecl.(ind_bodies)).

Definition Θg (w : valuation) := jΘ (Φg w).

Definition Dm : nat :=
  list_max (map (fun idecl => list_max (map (fun cdecl => #|ctel cdecl|) idecl.(ind_ctors))) mdecl.(ind_bodies)).

Lemma list_max_ge (l : list nat) x : In x l -> x <= list_max l.
Proof. intros h. have h2 := proj1 (list_max_le l (list_max l)) (le_n _). rewrite Forall_forall in h2. now apply h2. Qed.

Lemma Dm_ge j idecl k cdecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> #|ctel cdecl| <= Dm.
Proof.
  intros hj hk. unfold Dm. etransitivity; [|apply list_max_ge, in_map, (nth_error_In _ _ hj)].
  apply list_max_ge. apply (in_map (fun cdecl => #|ctel cdecl|)). exact (nth_error_In _ _ hk).
Qed.

Definition BΦ (w : valuation) (c x : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun _ idecl => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
    TB (γq (firstn pk (dec (Lb idecl) (psnd c)))) pk (ctel cdecl) (psnd x)) (pfst x)) (pfst c).

Definition gΦ (w : valuation) (c x b : ZFSet) : ZFSet :=
  AC.selk mdecl.(ind_bodies) (fun _ idecl => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
    Tg w (γq (firstn pk (dec (Lb idecl) (psnd c)))) pk (ctel cdecl) (psnd x) b) (pfst x)) (pfst c).

(** *** Accessibility *)

Lemma FT_acc n w γ k t : AC.AccR n (fun Z => FT w Z γ k t) oneS (FB k t) (Fg w γ k t).
Proof.
  unfold FT, FB, Fg. destruct (is_par k t); [exact (AC.acc_hole n _)|].
  destruct (rview k t) as [[j' l]|]; [exact (acc_sub_hole n _ _)|].
  exact (acc_widen n _ _ _ _ _ (empty_subS _) (AC.acc_const n _)).
Qed.

Lemma TS_acc n w γ k T cidx iv :
  AC.AccR n (fun Z => TS w Z γ k T cidx iv) (Abig #|T|) (TB γ k T) (Tg w γ k T).
Proof.
  induction T as [|d T IH] in γ, k |- *; cbn.
  - exact (acc_guard n (fun _ => setSingl ∅) _ ∅ _ _ (AC.acc_const n _)).
  - exact (AC.acc_sigma n _ oneS _ _ _ (Abig #|T|) _ _ (FT_acc n w γ k _) (fun a => IH (scons a γ) (S k))).
Qed.

Lemma Φg_acc n w : AC.AccC n (Φg w) (Abig Dm) (BΦ w) (gΦ w).
Proof.
  intros c.
  refine (acc_bodies n mdecl.(ind_bodies) c (fun _ idecl Z => CB w idecl (psnd c) Z) (Abig Dm)
    (fun _ idecl x => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
       TB (γq (firstn pk (dec (Lb idecl) (psnd c)))) pk (ctel cdecl) (psnd x)) (pfst x))
    (fun _ idecl x b => AC.selk idecl.(ind_ctors) (fun _ cdecl =>
       Tg w (γq (firstn pk (dec (Lb idecl) (psnd c)))) pk (ctel cdecl) (psnd x) b) (pfst x)) _).
  intros j idecl hj.
  refine (AC.acc_tagsum n idecl.(ind_ctors) (fun _ cdecl => CF w idecl (psnd c) cdecl) (Abig Dm)
    (fun _ cdecl => TB (γq (firstn pk (dec (Lb idecl) (psnd c)))) pk (ctel cdecl))
    (fun _ cdecl => Tg w (γq (firstn pk (dec (Lb idecl) (psnd c)))) pk (ctel cdecl)) _).
  intros k cdecl hk.
  apply acc_guard. refine (acc_widen n _ _ _ _ _ (Abig_le _ _ (Dm_ge j idecl k cdecl hj hk)) _).
  apply TS_acc.
Qed.

(** *** Syntactic facts *)

Ltac andb3 h a b c := let H := fresh "H" in apply andb_prop in h; destruct h as [H c]; apply andb_prop in H; destruct H as [a b].

Lemma rview_inv k t j' l : rview k t = Some (j', l) ->
  exists ind, t = tInd ind ai (tRel k :: l) /\ inductive_mind ind = kn /\ inductive_ind ind = j' /\
    forallb (free_t k) l.
Proof.
  unfold rview. destruct t; try discriminate.
  lazymatch goal with |- context [tInd ?i ?u ?a] => rename i into ind; rename u into u0; rename a into args end.
  destruct args as [|t0 l0]; try discriminate. destruct t0; try discriminate.
  lazymatch goal with |- context [tRel ?m] => rename m into m0 end.
  destruct (inductive_mind ind == kn) eqn:h1, (u0 == ai) eqn:h2, (m0 =? k) eqn:h3,
    (forallb (free_t k) l0) eqn:h4; cbn; intros e; try discriminate.
  injection e as <- <-. exists ind.
  revert h1 h2. destruct (eqb_spec (inductive_mind ind) kn) as [e1|]; [|discriminate].
  destruct (eqb_spec u0 ai) as [e2|]; [|discriminate]. intros _ _.
  move/Nat.eqb_eq: h3 => h3. subst. now repeat split.
Qed.

Lemma rview_free k t j' l : rview k t = Some (j', l) -> forallb (free_t k) l.
Proof. intros h. destruct (rview_inv k t j' l h) as [ind [_ [_ [_ h4]]]]. exact h4. Qed.

Lemma ctel_ca k T : ctel_ok k T -> context_assumptions T = #|T|.
Proof.
  induction T as [|d T IH] in k |- *; cbn; [reflexivity|].
  intros hT0. andb3 hT0 hb h__ hT. destruct (decl_body d); [discriminate|]. cbn. now rw (IH _ hT).
Qed.

Lemma tenv_free g v k T γ bs : free_tel k T -> #|bs| = #|T| -> forall i, tenv g v T γ bs i ≡ pushl bs γ i.
Proof.
  induction T as [|d T IH] in k, γ, bs |- *; cbn; intros hT hl i.
  - destruct bs; [reflexivity|discriminate].
  - andb3 hT hb h__ hT. destruct (decl_body d); [discriminate|].
    destruct bs as [|b bs]; [discriminate|]. cbn. injection hl as hl. exact (IH _ _ _ hT hl i).
Qed.

(** *** Reading the free terms in two global interpretations *)

Definition IR (g1 : genv) (v1 : valuation) (g2 : genv) (v2 : valuation) : SProp :=
  forall k t δ δ', free_t k t -> (forall i, (i =? k) = false -> δ i ≡ δ' i) ->
    interp g1 v1 δ t ≡ interp g2 v2 δ' t.

Lemma IR_sym g1 v1 g2 v2 : IR g1 v1 g2 v2 -> IR g2 v2 g1 v1.
Proof. intros h k t δ δ' hf hd. apply sym, (h k t δ' δ hf). intros i hi. exact (sym (hd i hi)). Qed.

Lemma noccur_slot g v k t δ δ' : noccur_between k 1 t ->
  (forall i, (i =? k) = false -> δ i ≡ δ' i) -> interp g v δ t ≡ interp g v δ' t.
Proof.
  intros hn hd. apply (interp_noccur g v t (fun i => i =? k) δ δ'); [|exact hd].
  intros k' hk. apply Nat.eqb_eq in hk. subst k'. exact hn.
Qed.

Lemma gb_gV_agree R : genv_agree (fun c => negb (kn == c)) gb (gV gb kn mdecl R).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
  intros h. now rw (fr _ h).
Qed.

Lemma gV_gb_agree R : genv_agree (fun c => negb (kn == c)) (gV gb kn mdecl R) gb.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
  intros h. now rw (fr _ h).
Qed.

Lemma IR_gV R w : IR gb w (gV gb kn mdecl R) w.
Proof.
  intros k t δ δ' hf hd. andb3 hf hn hk h___.
  refine (trans (noccur_slot gb w k t δ δ' hn hd) _).
  exact (interp_genv_noocc gb (gV gb kn mdecl R) w t δ' kn (fun _ _ _ => eqS_refl _) (gb_gV_agree R) hk).
Qed.

Lemma IR_Vg R w : IR (gV gb kn mdecl R) w gb w.
Proof. apply IR_sym, IR_gV. Qed.

Lemma IR_refl_slot g w : IR g w g w.
Proof. intros k t δ δ' hf hd. andb3 hf hn h__ h___. exact (noccur_slot g w k t δ δ' hn hd). Qed.

Lemma map_IR g1 v1 g2 v2 k l δ δ' : IR g1 v1 g2 v2 -> forallb (free_t k) l ->
  (forall i, (i =? k) = false -> δ i ≡ δ' i) -> map (interp g1 v1 δ) l ≡ map (interp g2 v2 δ') l.
Proof.
  intros h hl hd. induction l as [|t l IH]; cbn in hl |- *; [reflexivity|].
  apply andb_prop in hl; destruct hl as [ht hl]. exact (fequal2 (fun a b => a :: b) (h k t δ δ' ht hd) (IH hl)).
Qed.

Lemma tsat_IR g1 v1 g2 v2 k T γ γ' bs : IR g1 v1 g2 v2 -> free_tel k T ->
  (forall i, (i =? k) = false -> γ i ≡ γ' i) -> tsat g1 v1 T γ bs -> tsat g2 v2 T γ' bs.
Proof.
  intros h. induction T as [|d T IH] in k, γ, γ', bs |- *; cbn; intros hT hd hs; [exact ttS|].
  andb3 hT hb hf hT. destruct (decl_body d); [discriminate|].
  destruct hs as [h1 h2]. split.
  - exact (transpS (fun s => _ ∈ s) (h k _ γ γ' hf hd) h1).
  - refine (IH (S k) (scons (List.hd ∅ bs) γ) (scons (List.hd ∅ bs) γ') (tl bs) hT _ h2). intros [|i] hi; [reflexivity|exact (hd i hi)].
Qed.

Lemma scons_slot a γ γ' k : (forall i, (i =? k) = false -> γ i ≡ γ' i) ->
  forall i, (i =? S k) = false -> scons a γ i ≡ scons a γ' i.
Proof. intros hd [|i] hi; [reflexivity|exact (hd i hi)]. Qed.

(** *** The block's facts *)

Context (hg : genv_ok gb) (nw : valuation -> nat) (dP : context_decl)
  (hnp : mdecl.(ind_npars) = S pk) (hpt : ptel mdecl = dP :: ptQ) (hdP : dP.(decl_body) = None)
  (hPkn : no_ind_occ kn dP.(decl_type)) (hQ : free_tel 0 ptQ) (hQl : #|ptQ| = pk)
  (hbodies : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> body_ok idecl).

Lemma ctor_okP j idecl k cdecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  Sort.is_propositional idecl.(ind_sort) = false /\ idecl.(ind_projs) = [] /\
  ctel_ok pk (ctel cdecl) /\ forallb (free_t (pk + #|ctel cdecl|)) cdecl.(cstr_indices) /\
  #|cdecl.(cstr_indices)| = context_assumptions idecl.(ind_indices).
Proof.
  intros hj hk. have hb := hbodies j idecl hj. unfold body_ok in hb.
  andb3 hb hp hpr hcs.
  have hc := proj1 (forallb_forall _ _) hcs cdecl (nth_error_In _ _ hk).
  unfold ctor_ok in hc. andb3 hc h1 h2 h3. apply Nat.eqb_eq in h3.
  destruct (Sort.is_propositional (ind_sort idecl)); [discriminate|].
  destruct (ind_projs idecl); [|discriminate]. now repeat split.
Qed.

Lemma penv_eq g w P qs : #|qs| = pk -> forall i, penv g w mdecl (P :: qs) i ≡ upd (γq qs) pk P i.
Proof.
  intros hl i. unfold penv. rw hpt. cbn. rw hdP. cbn.
  refine (trans (tenv_free g w 0 ptQ _ qs hQ (eq_trans hl (eq_sym hQl)) i) _).
  refine (trans (pushl_ext qs _ (upd (scons ∅ junk) 0 P) _ i) _).
  { intros [|m]; reflexivity. }
  refine (trans (pushl_upd qs _ 0 P i) _). rw Nat.add_0_r hl. reflexivity.
Qed.

Lemma gV_ind_kn R ind u v args : inductive_mind ind = kn ->
  g_ind (gV gb kn mdecl R) ind u v args =
  fib (bbnd mdecl (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) (inductive_ind ind) args.
Proof. intros h. cbn. now rw h eqb_refl. Qed.

(** *** The joint operator agrees with the block's *)

Section Agree.
Context (R : vfam) (w : valuation) (P : ZFSet) (Z : ZFSet -> ZFSet) (hX : Z (cX ∅) ≡ P).

Lemma FT_in (hin : forall j' idx', Z (cY (AC.fcode j' idx')) ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx'))
  k t γ γ' x : kind_ok k t -> (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ P ->
  x ∈ FT w Z γ k t -> x ∈ interp (gV gb kn mdecl R) w γ' t.
Proof.
  intros hk hd hP hx. unfold FT, kind_ok in *. destruct (is_par k t) eqn:hp.
  - destruct t; try discriminate. cbn in hp |- *. apply Nat.eqb_eq in hp. subst.
    exact (transpS (fun s => x ∈ s) (trans hX (sym hP)) hx).
  - destruct (rview k t) as [[j' l]|] eqn:hr.
    + have hl := rview_free k t j' l hr. destruct (rview_inv k t j' l hr) as [ind [-> [hm [hj _]]]].
      apply ZFincomp in hx. destruct hx as [hb hz]. have h := hin _ _ x hz.
      cbn [interp map]. rw (gV_ind_kn R ind ai w _ hm) hj.
      refine (transpS (fun a => x ∈ fib (bbnd mdecl (wa w)) (R (wa w)) j' a) _ h).
      exact (fequal2 (fun a b => a :: b) (sym hP) (map_IR _ _ _ _ k l γ γ' (IR_gV R w) hl hd)).
    + cbn in hk. exact (transpS (fun s => x ∈ s) (IR_gV R w k t γ γ' hk hd) hx).
Qed.

Lemma FT_out (hout : forall j' idx', fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx') ⊂ Z (cY (AC.fcode j' idx')))
  k t γ γ' x : kind_ok k t -> (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ P ->
  x ∈ interp (gV gb kn mdecl R) w γ' t -> x ∈ FT w Z γ k t.
Proof.
  intros hk hd hP hx. unfold FT, kind_ok in *. destruct (is_par k t) eqn:hp.
  - destruct t; try discriminate. cbn in hp, hx. apply Nat.eqb_eq in hp. subst.
    exact (transpS (fun s => x ∈ s) (trans hP (sym hX)) hx).
  - destruct (rview k t) as [[j' l]|] eqn:hr.
    + have hl := rview_free k t j' l hr. destruct (rview_inv k t j' l hr) as [ind [-> [hm [hj _]]]].
      cbn [interp map] in hx. rw (gV_ind_kn R ind ai w _ hm) hj in hx.
      assert (hx' : x ∈ fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: map (interp gb w γ) l)).
      { refine (transpS (fun a => x ∈ fib (bbnd mdecl (wa w)) (R (wa w)) j' a) _ hx).
        exact (fequal2 (fun a b => a :: b) hP (map_IR _ _ _ _ k l γ' γ (IR_Vg R w) hl
          (fun i hi => sym (hd i hi)))). }
      apply ZFincomp. split; [|exact (hout _ _ x hx')].
      apply ZFincomp in hx'. exact (fstS hx').
    + cbn in hk. exact (transpS (fun s => x ∈ s) (IR_Vg R w k t γ' γ hk (fun i hi => sym (hd i hi))) hx).
Qed.

Lemma TS_in (hin : forall j' idx', Z (cY (AC.fcode j' idx')) ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx'))
  T k γ γ' cidx iv z : ctel_ok k T -> forallb (free_t (k + #|T|)) cidx ->
  (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ P ->
  z ∈ TS w Z γ k T cidx iv ->
  exS (list ZFSet) (fun bs => z ≡ enc bs ∧ #|bs| ≡ #|T| ∧ tsat (gV gb kn mdecl R) w T γ' bs ∧
    map (interp (gV gb kn mdecl R) w (tenv (gV gb kn mdecl R) w T γ' bs)) cidx ≡ iv).
Proof.
  induction T as [|d T IH] in k, γ, γ', z |- *; cbn; intros hT hc hd hP hz.
  - apply ZFincomp in hz. destruct hz as [hz e]. apply inSetSingl in hz.
    exists []. split; [exact hz|split; [reflexivity|split; [exact ttS|]]].
    rw Nat.add_0_r in hc. exact (trans (sym (map_IR _ _ _ _ k cidx γ γ' (IR_gV R w) hc hd)) e).
  - andb3 hT hb hk hT. destruct (decl_body d) eqn:hdb; [discriminate|].
    destruct (AC.dpairs_eta _ _ _ hz) as [h1 [h2 ez]].
    rw Nat.add_succ_r -Nat.add_succ_l in hc.
    destruct (IH (S k) _ _ _ hT hc (scons_slot _ _ _ _ hd) hP h2) as [bs [e1 [e2 [e3 e4]]]].
    exists (pfst z :: bs). split; [|split; [|split]].
    + exact (trans ez (fequal (fun b => ⟨ pfst z ; b ⟩) e1)).
    + exact (fequal S e2).
    + try rw hdb. split; [exact (FT_in hin k _ γ γ' _ hk hd hP h1)|exact e3].
    + cbn. try rw hdb. exact e4.
Qed.

Lemma TS_out (hout : forall j' idx', fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx') ⊂ Z (cY (AC.fcode j' idx')))
  T k γ γ' cidx iv bs : ctel_ok k T -> forallb (free_t (k + #|T|)) cidx ->
  (forall i, (i =? k) = false -> γ i ≡ γ' i) -> γ' k ≡ P -> #|bs| ≡ #|T| ->
  tsat (gV gb kn mdecl R) w T γ' bs ->
  map (interp (gV gb kn mdecl R) w (tenv (gV gb kn mdecl R) w T γ' bs)) cidx ≡ iv ->
  enc bs ∈ TS w Z γ k T cidx iv.
Proof.
  induction T as [|d T IH] in k, γ, γ', bs |- *; cbn; intros hT hc hd hP hl hs he.
  - destruct bs as [|b bs]; [|discriminate (nat_eqS_eq _ _ hl)]. cbn. apply ZFincomp.
    split; [apply inSetSingl; reflexivity|].
    rw Nat.add_0_r in hc. exact (trans (map_IR _ _ _ _ k cidx γ γ' (IR_gV R w) hc hd) he).
  - andb3 hT hb hk hT. destruct (decl_body d) eqn:hdb; [discriminate|].
    destruct bs as [|b bs]; [discriminate (nat_eqS_eq _ _ hl)|]. cbn in hs, he |- *. try rw hdb in hs he.
    destruct hs as [h1 h2]. rw Nat.add_succ_r -Nat.add_succ_l in hc.
    apply AC.dpairs_intro; [exact (FT_out hout k _ γ γ' _ hk hd hP h1)|].
    refine (IH (S k) _ _ bs hT hc (scons_slot _ _ _ _ hd) hP _ h2 he).
    have e := nat_eqS_eq _ _ hl. injection e as e. now rw e.
Qed.

End Agree.

Context (hPin : forall w P, P ∈ 𝕍 (nw w) -> P ∈ interp gb w junk dP.(decl_type))
  (hPout : forall w P, P ∈ interp gb w junk dP.(decl_type) -> P ∈ 𝕍 (nw w)).

Lemma interp_dP R w P : P ∈ interp gb w junk dP.(decl_type) -> P ∈ interp (gV gb kn mdecl R) w junk dP.(decl_type).
Proof.
  intros h. refine (transpS (fun A => P ∈ A) (interp_genv_noocc gb (gV gb kn mdecl R) w _ junk kn _ (gb_gV_agree R) hPkn) h).
  intros; reflexivity.
Qed.

Lemma interp_dP' R w P : P ∈ interp (gV gb kn mdecl R) w junk dP.(decl_type) -> P ∈ interp gb w junk dP.(decl_type).
Proof.
  intros h. refine (transpS (fun A => P ∈ A) (interp_genv_noocc (gV gb kn mdecl R) gb w _ junk kn _ (gV_gb_agree R) hPkn) h).
  intros; reflexivity.
Qed.

Lemma slot0 P i : (i =? 0) = false -> scons ∅ junk i ≡ scons P junk i.
Proof. destruct i; [discriminate|reflexivity]. Qed.

Lemma len_firstn_pk (idx : list ZFSet) : pk <= #|idx| -> #|firstn pk idx| = pk.
Proof. intros h. rewrite length_firstn. lia. Qed.

Lemma ca_ctel cdecl : ctel_ok pk (ctel cdecl) -> context_assumptions cdecl.(cstr_args) = #|ctel cdecl|.
Proof. intros h. rewrite <- (ctel_ca pk _ h). unfold ctel. now rewrite context_assumptions_rev. Qed.

Lemma Θg_in R w j P idx x Y : P ∈ 𝕍 (nw w) -> AC.TSp (nw w) Y ->
  (forall j' idx', Y (AC.fcode j' idx') ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx')) ->
  x ∈ Θg w (fun _ => P) Y (AC.fcode j idx) -> blockΨ gb kn mdecl R w j (P :: idx) x.
Proof.
  intros hP hY hin hx. unfold Θg, jΘ, Φg in hx.
  destruct (AC.in_union_list_mapi_inv _ _ 0 x hx) as [j1 hj1]. unfold AC.at_nth in hj1.
  destruct (nth_error (ind_bodies mdecl) j1) as [idecl|] eqn:hb; [|destruct hj1].
  apply ZFincomp in hj1. destruct hj1 as [hc htag].
  unfold AC.fcode in htag, hc.
  assert (ej : j = j1) by exact (nat_eqS_eq _ _ (tag_inj _ _ (trans (sym (pfst_pair _ _)) htag))). subst j1.
  apply (transpS (fun s => x ∈ CB w idecl s _) (psnd_pair _ _)) in hc.
  unfold CB in hc. destruct (AC.in_tagsum _ _ _ _ hc) as [k hk]. unfold AC.at_nth in hk.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hck; [|destruct hk].
  destruct hk as [hpf [hps hxe]].
  unfold CF in hps. apply ZFincomp in hps. destruct hps as [hts [hidx hGq]].
  assert (eid : dec (Lb idecl) (enc idx) ≡ idx) by exact (sym (AC.enc_inj_any _ _ hidx)).
  have hlen : #|idx| = Lb idecl.
  { rewrite <- (list_eqS_len _ _ eid). apply length_dec. }
  apply (transpS (fun l => psnd x ∈ TS w (jn (fun _ => P) Y) (γq (firstn pk l)) pk (ctel cdecl)
    cdecl.(cstr_indices) (skipn pk l)) eid) in hts.
  apply (transpS (fun l => Gq w (firstn pk l)) eid) in hGq.
  destruct (ctor_okP j idecl k cdecl hb hck) as [hnprop [hproj [hct [hci hcl]]]].
  assert (hinZ : forall j' idx', jn (fun _ => P) Y (cY (AC.fcode j' idx')) ⊂ fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx')).
  { intros j' idx' z hz. apply hin. exact (transpS (fun A => z ∈ A) (jn_Y _ _ _) hz). }
  destruct (TS_in R w P (jn (fun _ => P) Y) (jn_X _ _ _) hinZ (ctel cdecl) pk (γq (firstn pk idx))
    (upd (γq (firstn pk idx)) pk P) cdecl.(cstr_indices) (skipn pk idx) (psnd x) hct hci
    (fun i hi => sym (upd_neq _ _ _ _ hi)) (upd_eq _ _ _) hts) as [bs [ex [ebl [hsat hind]]]].
  have hl : #|firstn pk idx| = pk by (apply len_firstn_pk; unfold Lb in hlen; lia).
  unfold blockΨ. rewrite hb hnp hpt. cbn [firstn skipn length]. split; [|split; [|split]].
  - assert (e : (S pk <=? S #|idx|) = true) by (apply Nat.leb_le; unfold Lb in hlen; lia).
    rewrite e. exact ttS.
  - cbn. rewrite hdP. cbn. split; [exact (interp_dP R w P (hPin w P hP))|].
    exact (tsat_IR gb w (gV gb kn mdecl R) w 0 ptQ _ _ _ (IR_gV R w) hQ (slot0 P) hGq).
  - apply (in_ind_sem_v (gV gb kn mdecl R) mdecl idecl w (P :: idx) x). rewrite hnp. cbn [firstn skipn].
    apply (exS_intro _ _ k). apply (exS_intro _ _ bs). split.
    + unfold ctor_val. rewrite hnprop. exact (trans hxe (fequal (fun e => ⟨ tag k ; e ⟩) ex)).
    + unfold ctor_fits. rewrite hck. split; [|split].
      * rewrite (ca_ctel cdecl hct). exact ebl.
      * exact (tsat_ext (gV gb kn mdecl R) w _ _ _ bs (fun i => sym (penv_eq _ w P _ hl i)) hsat).
      * unfold cindices. refine (trans (map_interp_ext _ _ _ _ _ _) hind).
        apply tenv_ext. exact (penv_eq _ w P _ hl).
  - unfold projs_ok. rewrite hnprop hproj. intros [|i] pdecl h; discriminate.
Qed.

Lemma Θg_out R w j P idx x Y : P ∈ 𝕍 (nw w) -> AC.TSp (nw w) Y ->
  (forall j' idx', fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx') ⊂ Y (AC.fcode j' idx')) ->
  blockΨ gb kn mdecl R w j (P :: idx) x -> x ∈ Θg w (fun _ => P) Y (AC.fcode j idx).
Proof.
  intros hP hY hout h. unfold blockΨ in h.
  destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hb; [|destruct h].
  destruct h as [hle [hpar [hsem _]]].
  destruct (in_ind_sem_v (gV gb kn mdecl R) mdecl idecl w (P :: idx) x) as [hi _]. apply hi in hsem. clear hi.
  rewrite hnp in hle. rewrite hnp in hpar. rewrite hnp in hsem.
  cbn [firstn skipn length] in hle. cbn [firstn skipn length] in hpar. cbn [firstn skipn length] in hsem.
  destruct hsem as [k [bs [hxv hfit]]]. unfold ctor_fits in hfit.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hck; [|destruct hfit].
  destruct hfit as [hbl [hsat hci]].
  destruct (ctor_okP j idecl k cdecl hb hck) as [hnprop [hproj [hct [hcf hcl]]]].
  have hle' : pk <= #|idx|.
  { destruct (S pk <=? S #|idx|) eqn:e; [apply Nat.leb_le in e; lia|destruct hle]. }
  have hl : #|firstn pk idx| = pk by apply len_firstn_pk.
  have hlen : #|idx| = Lb idecl.
  { have e := list_eqS_len _ _ hci. unfold cindices in e. rewrite length_map length_skipn in e.
    unfold Lb. lia. }
  assert (eid : dec (Lb idecl) (enc idx) ≡ idx) by (rewrite <- hlen; apply dec_enc).
  rewrite hpt in hpar. cbn in hpar. rewrite hdP in hpar. destruct hpar as [_ hq].
  unfold Θg, jΘ, Φg. apply (in_union_list_mapi_rec _ _ j idecl x 0 hb).
  apply ZFincomp. unfold AC.fcode. split; [|exact (pfst_pair _ _)].
  apply (transpS (fun s => x ∈ CB w idecl s (jn (fun _ => P) Y)) (sym (psnd_pair _ _))).
  apply (transpS (fun y => y ∈ CB w idecl (enc idx) (jn (fun _ => P) Y)) (sym hxv)).
  unfold ctor_val. rewrite hnprop. unfold CB.
  apply (AC.tagsum_intro _ _ _ k cdecl _ hck). unfold CF.
  apply (transpS (fun l => enc bs ∈ { e ϵ TS w (jn (fun _ => P) Y) (γq (firstn pk l)) pk (ctel cdecl)
    cdecl.(cstr_indices) (skipn pk l) ∣ enc idx ≡ enc l ∧ Gq w (firstn pk l) }) (sym eid)).
  apply ZFincomp. split; [|split; [reflexivity|]].
  - assert (houtZ : forall j' idx', fib (bbnd mdecl (wa w)) (R (wa w)) j' (P :: idx') ⊂ jn (fun _ => P) Y (cY (AC.fcode j' idx'))).
    { intros j' idx' z hz. exact (transpS (fun A => z ∈ A) (sym (jn_Y _ _ _)) (hout j' idx' z hz)). }
    refine (TS_out R w P (jn (fun _ => P) Y) (jn_X _ _ _) houtZ (ctel cdecl) pk (γq (firstn pk idx))
      (upd (γq (firstn pk idx)) pk P) cdecl.(cstr_indices) (skipn pk idx) bs hct hcf
      (fun i hi => sym (upd_neq _ _ _ _ hi)) (upd_eq _ _ _) _ _ _).
    + rewrite <- (ca_ctel cdecl hct). exact hbl.
    + exact (tsat_ext (gV gb kn mdecl R) w _ _ _ bs (penv_eq _ w P _ hl) hsat).
    + unfold cindices in hci. refine (trans (map_interp_ext _ _ _ _ _ _) hci).
      apply tenv_ext. intros i. exact (sym (penv_eq _ w P _ hl i)).
  - exact (tsat_IR (gV gb kn mdecl R) w gb w 0 ptQ _ _ _ (IR_Vg R w) hQ (fun i hi => sym (slot0 P i hi)) hq).
Qed.

Lemma Θg_shape R w j args x : blockΨ gb kn mdecl R w j args x ->
  match args with P :: _ => P ∈ 𝕍 (nw w) | [] => FalseS end.
Proof.
  intros h. unfold blockΨ in h.
  destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|destruct h].
  destruct h as [hle [hpar _]]. rewrite hnp in hle hpar.
  destruct args as [|P idx]; [exact hle|].
  rewrite hpt in hpar. cbn in hpar. rewrite hdP in hpar. destruct hpar as [hp _].
  exact (hPout w P (interp_dP' R w P hp)).
Qed.


(** *** Dependence on the valuation *)

Lemma union_list_mapi_ext_nth {T : Type} (f f' : nat -> T -> ZFSet) l m :
  (forall k t, nth_error l k = Some t -> f (m + k) t ≡ f' (m + k) t) ->
  union_list (mapi_rec f l m) ≡ union_list (mapi_rec f' l m).
Proof.
  induction l as [|t l IH] in m |- *; cbn; intros e; [reflexivity|].
  refine (fequal2 (fun a b => a ∪ b) _ (IH (S m) _)).
  - have h := e 0 t eq_refl. rewrite Nat.add_0_r in h. exact h.
  - intros k t' hk. have h := e (S k) t' hk. rewrite Nat.add_succ_r in h. exact h.
Qed.

Section Valuation.
Context (w w' : valuation) (hIR : IR gb w gb w') (hbb : forall j, bbnd mdecl (wa w) j = bbnd mdecl (wa w') j).

Lemma FT_IR Z γ k t : kind_ok k t -> FT w Z γ k t ≡ FT w' Z γ k t.
Proof.
  intros hk. unfold FT, kind_ok in *. destruct (is_par k t); [reflexivity|].
  destruct (rview k t) as [[j' l]|] eqn:hr.
  - rewrite hbb. apply comp_ext; [reflexivity| |]; intros a ha.
    + exact (transpS (fun l' => a ∈ Z (cY (AC.fcode j' l'))) (map_IR _ _ _ _ k l γ γ hIR (rview_free _ _ _ _ hr) (fun _ _ => eqS_refl _)) ha).
    + exact (transpS (fun l' => a ∈ Z (cY (AC.fcode j' l'))) (sym (map_IR _ _ _ _ k l γ γ hIR (rview_free _ _ _ _ hr) (fun _ _ => eqS_refl _))) ha).
  - cbn in hk. exact (hIR k t γ γ hk (fun _ _ => eqS_refl _)).
Qed.

Lemma TS_IR Z γ k T cidx iv : ctel_ok k T -> forallb (free_t (k + #|T|)) cidx ->
  TS w Z γ k T cidx iv ≡ TS w' Z γ k T cidx iv.
Proof.
  induction T as [|d T IH] in k, γ |- *; cbn; intros hT hc.
  - rewrite Nat.add_0_r in hc. have e := map_IR _ _ _ _ k cidx γ γ hIR hc (fun _ _ => eqS_refl _).
    apply comp_ext; [reflexivity| |]; intros x hx.
    + exact (trans (sym e) hx).
    + exact (trans e hx).
  - andb3 hT hb hk hT. apply dpairs_ext; [exact (FT_IR Z γ k _ hk)|].
    intros a. apply IH; [exact hT|]. now rewrite Nat.add_succ_r -Nat.add_succ_l in hc.
Qed.

Lemma Gq_IR qs : Gq w qs -> Gq w' qs.
Proof. exact (tsat_IR gb w gb w' 0 ptQ _ _ qs hIR hQ (fun _ _ => eqS_refl _)). Qed.
End Valuation.

Lemma Φg_IR w w' : IR gb w gb w' -> (forall j, bbnd mdecl (wa w) j = bbnd mdecl (wa w') j) ->
  forall Z c, Φg w Z c ≡ Φg w' Z c.
Proof.
  intros h hb Z c. have h' := IR_sym _ _ _ _ h.
  unfold Φg. apply union_list_mapi_ext_nth. intros j idecl hj. cbn.
  apply comp_ext; [|intros x hx; exact hx|intros x hx; exact hx].
  unfold CB, AC.tagsum. apply union_list_mapi_ext_nth. intros k cdecl hk. cbn.
  destruct (ctor_okP j idecl k cdecl hj hk) as [_ [_ [hct [hci _]]]].
  apply (fequal (fun A => repl A _)). unfold CF.
  apply comp_ext; [exact (TS_IR w w' h hb _ _ _ _ _ _ hct hci)| |]; intros x [e1 e2]; split; try exact e1.
  - exact (Gq_IR w w' h _ e2).
  - exact (Gq_IR w' w h' _ e2).
Qed.

Lemma vagree_subst u v v' : vagree v v' -> vagree (subst_instance_valuation u v) (subst_instance_valuation u v').
Proof. intros h. split; [apply h|intros n; cbn; now apply val_agree]. Qed.

Lemma IR_vagree w w' : vagree w w' -> IR gb w gb w'.
Proof.
  intros hv k t δ δ' hf hd. andb3 hf hn _h1 _h2.
  exact (trans (noccur_slot gb w k t δ δ' hn hd) (interp_agree gb w w' t δ' hg hv)).
Qed.

Lemma IR_wa w : IR gb (wa w) gb w.
Proof.
  intros k t δ δ' hf hd. andb3 hf hn _h1 hu.
  refine (trans (noccur_slot gb (wa w) k t δ δ' hn hd) _).
  destruct (eqb_spec (t@[ai]) t) as [e|]; [|discriminate].
  refine (trans (sym (interp_subst_instance gb w ai t δ' hg)) _). rewrite e. reflexivity.
Qed.

Lemma wa_wa w : vagree (wa (wa w)) (wa w).
Proof.
  apply vagree_abstract. unfold ai, abstract_ind_instance, Instance.of_level_instance. now rewrite length_map.
Qed.

Lemma Θg_vagree w w' : vagree w w' -> forall X Y c, Θg w X Y c ≡ Θg w' X Y c.
Proof.
  intros hv X Y c. apply Φg_IR; [exact (IR_vagree w w' hv)|].
  intros j. apply bbnd_vagree. exact (vagree_subst _ _ _ hv).
Qed.

Lemma Θg_wa w : forall X Y c, Θg (wa w) X Y c ≡ Θg w X Y c.
Proof.
  intros X Y c. apply Φg_IR; [exact (IR_wa w)|].
  intros j. apply bbnd_vagree. exact (wa_wa w).
Qed.

(** *** Smallness *)

Lemma comp_small n A (Q : ZFSet -> SProp) : A ∈ 𝕍 n -> { x ϵ A ∣ Q x } ∈ 𝕍 n.
Proof. intros h. refine (sub_in_univ n _ A _ h). intros x hx. apply ZFincomp in hx. now destruct hx. Qed.

Context (hlvl : forall w j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = nw w)
  (hfs : forall w j idecl k cdecl i d γ, nth_error mdecl.(ind_bodies) j = Some idecl ->
     nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
     is_par (pk + i) d.(decl_type) = false -> rview (pk + i) d.(decl_type) = None ->
     (forall m, γ m ∈ 𝕍 (nw w)) -> interp gb w γ d.(decl_type) ∈ 𝕍 (nw w))
  (hqs : forall w qs, #|qs| = pk -> Gq w qs -> forall m, γq qs m ∈ 𝕍 (nw w)).

(** A comprehension under a guard that does not depend on the element. *)
Lemma comp_guard_small n A (G : SProp) : (G -> A ∈ 𝕍 n) -> { x ϵ A ∣ G } ∈ 𝕍 n.
Proof.
  intros hA.
  assert (h : { x ϵ A ∣ G } ≡ ⋃ (repl ({ z ϵ setSingl ∅ ∣ G }) (fun _ => A))).
  { apply ZFext.
    - intros x hx. apply ZFincomp in hx. destruct hx as [hx hgd]. apply ZFinunion. exists A. split; [|exact hx].
      apply in_repl. exists ∅. split; [|reflexivity]. apply ZFincomp. split; [apply inSetSingl; reflexivity|exact hgd].
    - intros x hx. apply ZFinunion in hx. destruct hx as [y [hy hx]]. apply in_repl in hy.
      destruct hy as [z [hz e]]. apply ZFincomp in hz. apply ZFincomp.
      split; [exact (transpS (fun Y => x ∈ Y) e hx)|exact (sndS hz)]. }
  refine (transpS (fun X => X ∈ 𝕍 n) (sym h) _).
  apply union_in_univ.
  - apply repl_in_univ; [apply comp_small, setSingl_sorting, empty_in_univ|].
    intros z hz. apply ZFincomp in hz. exact (hA (sndS hz)).
  - intros y hy. apply in_repl in hy. destruct hy as [z [hz e]]. apply ZFincomp in hz.
    exact (transpS (fun Y => Y ∈ 𝕍 n) (sym e) (hA (sndS hz))).
Qed.

Lemma TS_small w Z γ k T cidx iv : AC.TSp (nw w) Z -> (forall m, γ m ∈ 𝕍 (nw w)) ->
  (forall i d γ, nth_error T i = Some d -> is_par (k + i) d.(decl_type) = false ->
     rview (k + i) d.(decl_type) = None -> (forall m, γ m ∈ 𝕍 (nw w)) ->
     interp gb w γ d.(decl_type) ∈ 𝕍 (nw w)) ->
  TS w Z γ k T cidx iv ∈ 𝕍 (nw w).
Proof.
  intros hZ. induction T as [|d T IH] in k, γ |- *; cbn; intros hγ hf.
  - apply comp_small. apply setSingl_sorting. apply empty_in_univ.
  - assert (hF : FT w Z γ k (decl_type d) ∈ 𝕍 (nw w)).
    { unfold FT. destruct (is_par k (decl_type d)) eqn:hp; [apply hZ|].
      destruct (rview k (decl_type d)) as [[j' l]|] eqn:hr.
      - refine (sub_in_univ _ _ _ _ (hZ _)). intros a ha. apply ZFincomp in ha. now destruct ha.
      - apply (hf 0 d γ eq_refl); [now rewrite Nat.add_0_r|now rewrite Nat.add_0_r|exact hγ]. }
    apply dpairs_in_univ; [exact hF|].
    intros a ha. apply IH.
    + intros [|m]; [exact (ZFuniv_trans _ _ _ ha hF)|exact (hγ m)].
    + intros i d' γ' hi hp hr hγ'. apply (hf (S i) d' γ' hi); [rewrite Nat.add_succ_r; exact hp|rewrite Nat.add_succ_r; exact hr|exact hγ'].
Qed.

Lemma Φg_maps w : AC.Maps (nw w) (Φg w).
Proof.
  intros Z hZ c. unfold Φg. apply union_list_in_univ. apply all_in_mapi. intros j idecl hj. cbn.
  apply comp_small. unfold CB, AC.tagsum. apply union_list_in_univ. apply all_in_mapi. intros k cdecl hk. cbn.
  assert (hCF : CF w idecl (psnd c) cdecl Z ∈ 𝕍 (nw w)).
  { unfold CF. apply comp_guard_small. intros [_ hG].
    apply TS_small; [exact hZ| |].
    - refine (hqs w _ _ hG). rewrite length_firstn length_dec. unfold Lb. lia.
    - intros i d γ hi hp hr hγ. exact (hfs w j idecl k cdecl i d γ hj hk hi hp hr hγ). }
  apply repl_in_univ; [exact hCF|]. intros e he.
  exact (setMkPair_sorting (tag_in_univ _ _) (ZFuniv_trans _ _ _ he hCF)).
Qed.

Lemma Θg_bnd w j idecl : nth_error mdecl.(ind_bodies) j = Some idecl -> 𝕍 (nw w) ⊂ bbnd mdecl w j.
Proof.
  intros hj x hx. unfold bbnd. rewrite hj. have hb := hbodies j idecl hj. unfold body_ok in hb.
  andb3 hb hp _h1 _h2. destruct (Sort.is_propositional (ind_sort idecl)); [discriminate|].
  rewrite (hlvl w j idecl hj). exact hx.
Qed.

(** *** The container invariant of a generic plain block *)

Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV gb kn mdecl R) w (gV gb kn mdecl R') w (ptel mdecl))
  (hmono : ctor_mono gb kn mdecl)
  (hΨ : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
          vfam_le (blockΨ gb kn mdecl R) (blockΨ gb kn mdecl S))
  (hinv_n : forall w w', vagree w w' -> nw w = nw w') (hwa_n : forall w, nw (wa w) = nw w).

Theorem container_inv_gen (g : genv) ind j0 u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  container_inv (nw (subst_instance_valuation u v)) g ind u v.
Proof.
  exact (container_inv_of_block gb kn mdecl hnpars hpar hmono hΨ nw Θg (Abig Dm) (Abig Dm)
    (fun w => Abig_small _ _) (fun w => Abig_small _ _)
    (fun w => jB (BΦ w) (gΦ w) ∅) (fun w => jB (BΦ w) (gΦ w) oneS) (fun w => jg (gΦ w)) (fun w => jg (gΦ w))
    (fun w => jΘ_maps _ _ (Φg_maps w)) (fun w => jΘ_acc _ _ _ _ _ (Φg_acc _ w))
    hinv_n (fun w w' hv X Y c _ _ => Θg_vagree w w' hv X Y c) hwa_n (fun w X Y c _ _ => Θg_wa w X Y c)
    Θg_bnd Θg_shape Θg_in Θg_out g ind j0 u v heq).
Qed.

Lemma fib_lfp_small_gen w j P idx : P ∈ 𝕍 (nw w) ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (P :: idx) ∈ 𝕍 (nw w).
Proof.
  intros hP.
  refine (transpS (fun A => A ∈ 𝕍 (nw w)) (sym (fib_lfp_Nest gb kn mdecl hnpars hpar hmono hΨ nw Θg (Abig Dm) (Abig Dm)
    (fun w => Abig_small _ _)
    (fun w => jB (BΦ w) (gΦ w) ∅) (fun w => jB (BΦ w) (gΦ w) oneS) (fun w => jg (gΦ w)) (fun w => jg (gΦ w))
    (fun w => jΘ_maps _ _ (Φg_maps w)) (fun w => jΘ_acc _ _ _ _ _ (Φg_acc _ w))
    hinv_n (fun w w' hv X Y c _ _ => Θg_vagree w w' hv X Y c) hwa_n (fun w X Y c _ _ => Θg_wa w X Y c)
    Θg_bnd Θg_shape Θg_in Θg_out w P j idx hP)) _).
  exact (Nw_small nw Θg (Abig Dm) (Abig Dm) (fun w => Abig_small _ _) _ _ _ _
    (fun w => jΘ_maps _ _ (Φg_maps w)) (fun w => jΘ_acc _ _ _ _ _ (Φg_acc _ w)) w P hP _).
Qed.
End Gen.

End ModelContainerGen.
