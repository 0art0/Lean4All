(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelW.

(** * Functional recursive arguments in the model

    A recursive argument of a constructor of a block in [Type] has a type
    [forall Δ, I pars idx], products ending in one of the block's types.
    Its value is a curried function, which is determined by its values at
    the tuples of [Δ]: [unc] reads them off, [cur] builds the function back
    from them, and [dset] is the set of the tuples.  A product into a
    proposition has the one value [∅] and no tuples.  These are what the
    values of a recursive block are trees of.


    Two environments that differ only at variables a term does not mention
    interpret it alike: this is how the arguments of a constructor that do
    not depend on its recursive arguments are seen to be independent of
    them. *)

Module ModelRel (Import Z : IZFU).
Include ModelW.ModelW Z.
Import L.

Set Default Goal Selector "!".

(** ** Variables a term does not mention *)

(** [P], shifted under [m] binders. *)
Definition pshift (m : nat) (P : nat -> bool) : nat -> bool :=
  fun i => if i <? m then false else P (i - m).

Lemma pshift_noccur (P : nat -> bool) m t :
  (forall k, P k -> noccur_between (m + k) 1 t) -> forall k, pshift m P k -> noccur_between k 1 t.
Proof.
  intros h k. unfold pshift. destruct (Nat.ltb_spec k m); [discriminate|].
  intros hk. specialize (h _ hk). now replace (m + (k - m)) with k in h by lia.
Qed.

Lemma pshift_scons (P : nat -> bool) a γ γ' :
  (forall i, P i = false -> γ i ≡ γ' i) ->
  forall i, pshift 1 P i = false -> scons a γ i ≡ scons a γ' i.
Proof.
  intros h [|i] hi; [reflexivity|]. apply h. unfold pshift in hi.
  destruct (Nat.ltb_spec (S i) 1); [lia|]. now replace (S i - 1) with i in hi by lia.
Qed.

Lemma pshift_ctx_env (P : nat -> bool) m vals γ γ' :
  (forall i, P i = false -> γ i ≡ γ' i) ->
  forall i, pshift m P i = false -> ctx_env m vals γ i ≡ ctx_env m vals γ' i.
Proof.
  intros h i hi. unfold ctx_env, pshift in *.
  destruct (i <? m); [reflexivity|]. now apply h.
Qed.

Lemma noccur_forallb (P : nat -> bool) l :
  (forall k, P k -> forallb (noccur_between k 1) l) ->
  All (fun t => forall k, P k -> noccur_between k 1 t) l.
Proof.
  intros h. induction l as [|t l IH]; constructor.
  - intros k hk. specialize (h k hk). cbn in h. now rtoProp.
  - apply IH. intros k hk. specialize (h k hk). cbn in h. now rtoProp.
Qed.

Lemma map_interp_noccur_box g v (P : nat -> bool) γ γ' l :
  All (fun t => Box (forall (P : nat -> bool) γ γ', (forall k, P k -> noccur_between k 1 t) ->
         (forall i, P i = false -> γ i ≡ γ' i) -> interp g v γ t ≡ interp g v γ' t)) l ->
  All (fun t => forall k, P k -> noccur_between k 1 t) l ->
  (forall i, P i = false -> γ i ≡ γ' i) ->
  map (interp g v γ) l ≡ map (interp g v γ') l.
Proof.
  intros h hn e. induction h as [|t l [ht] _ IH]; [reflexivity|]. inversion hn as [|? ? h1 h2]; subst.
  exact (fequal2 (fun x y => x :: y) (ht P γ γ' h1 e) (IH h2)).
Qed.

Lemma noccur_fix_All (P : nat -> bool) n (m : mfixpoint) :
  (forall k, P k -> forallb (test_def (noccur_between k 1) (noccur_between (n + k) 1)) m) ->
  All (fun d => ((forall k, P k -> noccur_between k 1 d.(dtype)) ×
                 (forall k, P k -> noccur_between (n + k) 1 d.(dbody)))%type) m.
Proof.
  induction m as [|d m IH]; intros h; constructor.
  - split; intros k hk; specialize (h k hk); cbn in h; unfold test_def in h; now rtoProp.
  - apply IH. intros k hk. specialize (h k hk). cbn in h. now rtoProp.
Qed.

Lemma interp_noccur_box g v t : Box (forall (P : nat -> bool) γ γ',
  (forall k, P k -> noccur_between k 1 t) -> (forall i, P i = false -> γ i ≡ γ' i) ->
  interp g v γ t ≡ interp g v γ' t).
Proof.
  induction t using term_forall_list_ind; constructor; intros P γ γ' hP e; cbn; try reflexivity.
  - destruct (P n) eqn:hn.
    + specialize (hP n hn). cbn in hP.
      destruct (Nat.ltb_spec n n), (Nat.leb_spec (n + 1) n); cbn in hP; try discriminate; lia.
    + now apply e.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    have h1 : forall k, P k -> noccur_between k 1 t1 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    have h2 : forall k, P k -> noccur_between (1 + k) 1 t2 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    pose proof (IHt1 P γ γ' h1 e) as hA.
    assert (hB : forall a, interp g v (scons a γ) t2 ≡ interp g v (scons a γ') t2).
    { intros a. apply (IHt2 (pshift 1 P)); [exact (pshift_noccur _ _ _ h2)|exact (pshift_scons _ _ _ _ e)]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact hA|intros a _; apply hB].
    + apply setPi_ext; [exact hA|intros a _; apply hB].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    have h1 : forall k, P k -> noccur_between k 1 t1 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    have h3 : forall k, P k -> noccur_between (1 + k) 1 t3 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (IHt1 P γ γ' h1 e)|].
    intros a _. apply (IHt3 (pshift 1 P)); [exact (pshift_noccur _ _ _ h3)|exact (pshift_scons _ _ _ _ e)].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    have h1 : forall k, P k -> noccur_between k 1 t1 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    have h3 : forall k, P k -> noccur_between (1 + k) 1 t3 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    refine (trans (IHt3 (pshift 1 P) _ _ (pshift_noccur _ _ _ h3) (pshift_scons _ _ _ _ e)) _).
    apply interp_ext. intros [|j]; [exact (IHt1 P γ γ' h1 e)|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    have h3 : forall k, P k -> noccur_between k 1 t3 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    have h4 : forall k, P k -> noccur_between k 1 t4 by (intros k hk; specialize (hP k hk); cbn in hP; now rtoProp).
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 P γ γ' h3 e) (IHt4 P γ γ' h4 e)).
  - apply fequal. exact (map_interp_noccur_box _ _ P γ γ' _ X (noccur_forallb _ _ hP) e).
  - apply fequal. exact (map_interp_noccur_box _ _ P γ γ' _ X (noccur_forallb _ _ hP) e).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    have hpp : forall k, P k -> forallb (noccur_between k 1) p.(pparams).
    { intros k hk. specialize (hP k hk). cbn in hP. unfold test_predicate_k in hP. now rtoProp. }
    have hc : forall k, P k -> noccur_between k 1 t.
    { intros k hk. specialize (hP k hk). cbn in hP. now rtoProp. }
    have hbr : forall k, P k -> test_branches_k p (fun k => noccur_between k 1) k l.
    { intros k hk. specialize (hP k hk). cbn in hP. now rtoProp. }
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g v γ' ind p l (map (interp g v γ') (pparams p)) (interp g v γ' t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + exact (map_interp_noccur_box _ _ P γ γ' _ hpars (noccur_forallb _ _ hpp) e).
    + exact (IHt P γ γ' hc e).
    + unfold case_val. apply fequal. apply mapi_eqS.
      assert (hb : All (fun br => forall k, P k -> noccur_between (#|bcontext br| + k) 1 (bbody br)) l).
      { clear -hbr. induction l as [|br l IH]; constructor.
        - intros k hk. specialize (hbr k hk). cbn in hbr. unfold test_branch_k in hbr. now rtoProp.
        - apply IH. intros k hk. specialize (hbr k hk). cbn in hbr. now rtoProp. }
      clear hbr hP. induction X0 as [|br l [_ [hbx]] _ IHl]; constructor.
      * inversion hb as [|? ? hb1 _]; subst. constructor. intros j.
        apply (hbx (pshift #|bcontext br| P)); [exact (pshift_noccur _ _ _ hb1)|].
        exact (pshift_ctx_env _ _ _ _ _ e).
      * apply IHl. now inversion hb.
  - destruct IHt as [IHt].
    have hc : forall k, P k -> noccur_between k 1 t.
    { intros k hk. specialize (hP k hk). cbn in hP. now rtoProp. }
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt P γ γ' hc e)).
  - have ha := noccur_fix_All P #|m| m hP. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] [h1 _]]. constructor.
      exact (h P γ γ' h1 e).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] [_ h2]]. constructor.
      intros vals. apply (h (pshift #|m| P)); [exact (pshift_noccur _ _ _ h2)|exact (pshift_ctx_env _ _ _ _ _ e)].
  - destruct IHt as [IHt]. exact (IHt P γ γ' (fun k hk => hP k hk) e).
  - destruct IHt2 as [IHt2]. apply (IHt2 P γ γ'); [|exact e].
    intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
  - (* string literal *) destruct IHt as [IHt]. exact (IHt P γ γ' (fun k hk => hP k hk) e).
Qed.

Lemma interp_noccur g v t (P : nat -> bool) γ γ' :
  (forall k, P k -> noccur_between k 1 t) -> (forall i, P i = false -> γ i ≡ γ' i) ->
  interp g v γ t ≡ interp g v γ' t.
Proof. destruct (interp_noccur_box g v t) as [h]. apply h. Qed.

(** ** Curried functions along a product *)

Lemma repl_ext A A' f f' : A ≡ A' -> (∀ a ∈ A, f a ≡ f' a) -> repl A f ≡ repl A' f'.
Proof.
  intros eA ef. destruct eA. apply ZFext; intros y hy; apply in_repl in hy;
    destruct hy as [x [hx e]]; apply in_repl; exists x; split; try exact hx.
  - exact (trans e (ef x hx)).
  - exact (trans e (sym (ef x hx))).
Qed.

Section Shapes.
Context (g : genv) (v : valuation).

(** The tuples of the domains of a product.  A product into a proposition
    has one value, [∅], which records nothing: it has no tuples. *)
Fixpoint dset (t : term) (γ : nat -> ZFSet) : ZFSet :=
  match t with
  | tProd _ _ s2 A B =>
    if Sort.is_propositional s2 then ∅ else
    ⋃ (repl (interp g v γ A) (fun a => repl (dset B (scons a γ)) (fun e => ⟨ a ; e ⟩)))
  | tLetIn _ _ b _ B _ => dset B (scons (interp g v γ b) γ)
  | _ => oneS
  end.

(** The curried function of [F] on the tuples. *)
Fixpoint cur (t : term) (γ : nat -> ZFSet) (F : ZFSet -> ZFSet) : ZFSet :=
  match t with
  | tProd _ _ s2 A B =>
    if Sort.is_propositional s2 then ∅ else
    lam (interp g v γ A) (fun a => cur B (scons a γ) (fun e => F ⟨ a ; e ⟩))
  | tLetIn _ _ b _ B _ => cur B (scons (interp g v γ b) γ) F
  | _ => F ∅
  end.

(** The domains of a product are in a universe. *)
Fixpoint dsmall (n : nat) (t : term) (γ : nat -> ZFSet) : SProp :=
  match t with
  | tProd _ _ s2 A B =>
    if Sort.is_propositional s2 then TrueS else
    interp g v γ A ∈ 𝕍 n ∧ (∀ a ∈ interp g v γ A, dsmall n B (scons a γ))
  | tLetIn _ _ b _ B _ => dsmall n B (scons (interp g v γ b) γ)
  | _ => TrueS
  end.

End Shapes.

(** A curried function, read at a tuple. *)
Fixpoint unc (t : term) (f e : ZFSet) : ZFSet :=
  match t with
  | tProd _ _ _ _ B => unc B (app f (pfst e)) (psnd e)
  | tLetIn _ _ _ _ B _ => unc B f e
  | _ => f
  end.

(** The environment at the conclusion: products consume tuple entries;
    lets bind their interpreted value without consuming an entry. *)
Fixpoint denv (g : genv) (v : valuation) (t : term) (γ : nat -> ZFSet) (e : ZFSet) : nat -> ZFSet :=
  match t with
  | tProd _ _ _ _ B => denv g v B (scons (pfst e) γ) (psnd e)
  | tLetIn _ _ b _ B _ => denv g v B (scons (interp g v γ b) γ) e
  | _ => γ
  end.

Fixpoint dconcl (t : term) : term :=
  match t with
  | tProd _ _ _ _ B => dconcl B
  | tLetIn _ _ _ _ B _ => dconcl B
  | _ => t
  end.

(** Products and lets ending in an inductive type. *)
Fixpoint rshape (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => rshape B
  | tLetIn _ _ _ _ B _ => rshape B
  | tInd _ _ _ => true
  | _ => false
  end.

Lemma in_dset_prod g v na s1 s2 A B γ e :
  Sort.is_propositional s2 = false ->
  e ∈ dset g v (tProd na s1 s2 A B) γ ↔
  (∃ a ∈ interp g v γ A, exS ZFSet (fun e' => e' ∈ dset g v B (scons a γ) ∧ e ≡ ⟨ a ; e' ⟩)).
Proof.
  intros hs2. cbn. rw hs2. split.
  - intros h. apply ZFinunion in h. destruct h as [y [hy he]].
    apply in_repl in hy. destruct hy as [a [ha ey]].
    pose proof (transpS (fun Y => e ∈ Y) ey he) as he'.
    apply in_repl in he'. destruct he' as [e' [he' ee]].
    exists a. split; [exact ha|]. exists e'. split; [exact he'|exact ee].
  - intros [a [ha [e' [he' ee]]]]. apply ZFinunion.
    exists (repl (dset g v B (scons a γ)) (fun e => ⟨ a ; e ⟩)). split.
    + apply in_repl. exists a. split; [exact ha|reflexivity].
    + apply in_repl. exists e'. split; [exact he'|exact ee].
Qed.

Lemma pair_in_dset g v na s1 s2 A B γ a e' :
  Sort.is_propositional s2 = false ->
  a ∈ interp g v γ A -> e' ∈ dset g v B (scons a γ) -> ⟨ a ; e' ⟩ ∈ dset g v (tProd na s1 s2 A B) γ.
Proof.
  intros hs2 ha he. apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2). exists a. split; [exact ha|]. exists e'. split; [exact he|reflexivity].
Qed.

Lemma unc_cur g v t γ F e : e ∈ dset g v t γ -> unc t (cur g v t γ F) e ≡ F e.
Proof.
  induction t in γ, F, e |- *;
    try (cbn; intros he; apply in_oneS in he; exact (fequal F (sym he))).
  all: try solve [apply IHt3].
  intros he. destruct (Sort.is_propositional sB) eqn:hs2; [cbn in he; rw hs2 in he; destruct (ZFinempty _ he)|].
  apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]].
  destruct (sym ee). cbn. rw hs2.
  refine (trans (fequal2 (fun x y => unc t2 (app (lam (interp g v γ t1) _) x) y) (pfst_pair a e') (psnd_pair a e')) _).
  refine (trans (fequal (fun f => unc t2 f e') (app_lam _ _ _ ha)) _).
  exact (IHt2 _ _ _ he').
Qed.

Lemma cur_ext g v t γ F F' : (∀ e ∈ dset g v t γ, F e ≡ F' e) -> cur g v t γ F ≡ cur g v t γ F'.
Proof.
  induction t in γ, F, F' |- *; try (cbn; intros h; exact (h ∅ empty_in_oneS)).
  all: try solve [apply IHt3].
  intros h. cbn. destruct (Sort.is_propositional sB) eqn:hs2; [reflexivity|].
  apply lam_ext; [reflexivity|]. intros a ha. apply IHt2.
  intros e' he'. apply h. exact (pair_in_dset _ _ _ _ _ _ _ _ _ _ hs2 ha he').
Qed.

Lemma cur_ext_all g v t γ F F' : (forall e, F e ≡ F' e) -> cur g v t γ F ≡ cur g v t γ F'.
Proof. intros h. apply cur_ext. intros e _. apply h. Qed.

Lemma lam_app_eta n A B f : f ∈ setPi n A B -> lam A (app f) ≡ f.
Proof.
  intros hf. apply ZFincomp in hf. destruct hf as [harr _].
  assert (hv : ∀ a ∈ A, app f a ∈ 𝕍 n).
  { intros a ha. refine (transpS (fun X => X ∈ 𝕍 n) (sym (app_graph _ _ _ _ harr ha)) _).
    exact (setAppArr_typing harr ha). }
  have hl := lam_in_arr n A (app f) hv.
  apply (setArr_funext hl harr). intros a ha.
  refine (trans (sym (app_graph _ _ _ _ hl ha)) _).
  refine (trans (app_lam _ _ _ ha) _).
  exact (app_graph _ _ _ _ harr ha).
Qed.

Lemma interp_prod_rel g v γ na s1 s2 A B :
  Sort.is_propositional s2 = false ->
  interp g v γ (tProd na s1 s2 A B) =
  setPi (lvl v (Sort.sort_of_product s1 s2)) (interp g v γ A) (fun a => interp g v (scons a γ) B).
Proof. intros h. cbn. now rw h. Qed.

Lemma cur_unc g v t γ f : rshape t -> f ∈ interp g v γ t -> cur g v t γ (unc t f) ≡ f.
Proof.
  induction t in γ, f |- *; cbn [rshape]; try discriminate; try solve [intros _ _; reflexivity];
    try solve [intros hs hf; exact (IHt3 _ _ hs hf)].
  intros hs hf. destruct (Sort.is_propositional sB) eqn:hs2.
  { cbn in hf |- *. rw hs2 in hf |- *. apply sym, in_oneS. exact (propPi_sub _ _ _ hf). }
  rw interp_prod_rel in hf; [exact hs2|].
  cbn [cur]. rw hs2. refine (trans _ (lam_app_eta _ _ _ _ hf)).
  apply lam_ext; [reflexivity|]. intros a ha.
  refine (trans _ (IHt2 _ _ hs (app_in_pi _ _ _ _ _ hf ha))).
  apply cur_ext_all. intros e. cbn [unc].
  exact (fequal2 (fun x y => unc t2 (app f x) y) (pfst_pair a e) (psnd_pair a e)).
Qed.

Lemma unc_in g v t γ f e :
  rshape t -> f ∈ interp g v γ t -> e ∈ dset g v t γ ->
  unc t f e ∈ interp g v (denv g v t γ e) (dconcl t).
Proof.
  induction t in γ, f, e |- *; cbn [rshape]; try discriminate; try solve [intros _ hf _; exact hf];
    try solve [intros hs hf he; exact (IHt3 _ _ _ hs hf he)].
  intros hs hf he. destruct (Sort.is_propositional sB) eqn:hs2; [cbn in he; rw hs2 in he; destruct (ZFinempty _ he)|].
  rw interp_prod_rel in hf; [exact hs2|].
  apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]].
  destruct (sym ee). cbn [unc denv dconcl].
  have h := IHt2 _ _ _ hs (app_in_pi _ _ _ _ _ hf ha) he'.
  refine (transp2S (fun x y => unc t2 (app f x) y ∈ interp g v (denv g v t2 (scons x γ) y) (dconcl t2))
            (sym (pfst_pair a e')) (sym (psnd_pair a e')) h).
Qed.

Lemma dset_in_univ g v n t γ : dsmall g v n t γ -> dset g v t γ ∈ 𝕍 n.
Proof.
  induction t in γ |- *; cbn [dsmall dset]; try (intros _; apply oneS_in_univ).
  all: try solve [apply IHt3].
  destruct (Sort.is_propositional sB); [intros _; apply empty_in_univ|].
  intros [hA hB].
  assert (hrepl : ∀ a ∈ interp g v γ t1, repl (dset g v t2 (scons a γ)) (fun e => ⟨ a ; e ⟩) ∈ 𝕍 n).
  { intros a ha. apply repl_in_univ; [exact (IHt2 _ (hB a ha))|].
    intros e he. apply setMkPair_sorting.
    - exact (ZFuniv_trans _ _ _ ha hA).
    - exact (ZFuniv_trans _ _ _ he (IHt2 _ (hB a ha))). }
  apply union_in_univ.
  - apply repl_in_univ; [exact hA|exact hrepl].
  - intros y hy. apply in_repl in hy. destruct hy as [a [ha ey]].
    exact (transpS (fun Y => Y ∈ 𝕍 n) (sym ey) (hrepl a ha)).
Qed.

Lemma cur_in_univ g v n t γ F :
  dsmall g v n t γ -> (∀ e ∈ dset g v t γ, F e ∈ 𝕍 n) -> cur g v t γ F ∈ 𝕍 n.
Proof.
  induction t in γ, F |- *; cbn [dsmall cur]; try (intros _ h; exact (h ∅ empty_in_oneS)).
  all: try solve [apply IHt3].
  destruct (Sort.is_propositional sB) eqn:hs2; [intros _ _; apply empty_in_univ|].
  intros [hA hB] hF.
  change (repl (interp g v γ t1) (fun a => ⟨ a ; cur g v t2 (scons a γ) (fun e => F ⟨ a ; e ⟩) ⟩) ∈ 𝕍 n).
  apply repl_in_univ; [exact hA|]. intros a ha. apply setMkPair_sorting.
  - exact (ZFuniv_trans _ _ _ ha hA).
  - apply IHt2; [exact (hB a ha)|]. intros e he. apply hF.
    exact (pair_in_dset _ _ _ _ _ _ _ _ _ _ hs2 ha he).
Qed.

(** A product whose conclusion has at most one element, [∅], has one
    element. *)
Lemma rshape_unique g v t γ f f' :
  rshape t -> f ∈ interp g v γ t -> f' ∈ interp g v γ t ->
  (forall e x, e ∈ dset g v t γ -> x ∈ interp g v (denv g v t γ e) (dconcl t) -> x ≡ ∅) ->
  f ≡ f'.
Proof.
  intros hs hf hf' h.
  refine (trans (sym (cur_unc _ _ _ _ _ hs hf)) (trans _ (cur_unc _ _ _ _ _ hs hf'))).
  apply cur_ext. intros e he.
  exact (trans (h e _ he (unc_in _ _ _ _ _ _ hs hf he)) (sym (h e _ he (unc_in _ _ _ _ _ _ hs hf' he)))).
Qed.

(** ** Two interpretations of the domains of a product *)

Fixpoint dagree (g1 g2 : genv) (v : valuation) (t : term) (γ γ' : nat -> ZFSet) : SProp :=
  match t with
  | tProd _ _ _ A B => interp g1 v γ A ≡ interp g2 v γ' A ∧ (forall a, dagree g1 g2 v B (scons a γ) (scons a γ'))
  | tLetIn _ _ b _ B _ =>
    dagree g1 g2 v B (scons (interp g1 v γ b) γ) (scons (interp g2 v γ' b) γ')
  | _ => TrueS
  end.

Lemma dagree_cur g1 g2 v t γ γ' F : dagree g1 g2 v t γ γ' -> cur g1 v t γ F ≡ cur g2 v t γ' F.
Proof.
  induction t in γ, γ', F |- *; cbn [dagree cur]; try (intros _; reflexivity).
  all: try solve [apply IHt3].
  intros [hA hB]. destruct Sort.is_propositional; [reflexivity|]. apply lam_ext; [exact hA|]. intros a _. apply IHt2, hB.
Qed.

Lemma dagree_dset g1 g2 v t γ γ' : dagree g1 g2 v t γ γ' -> dset g1 v t γ ≡ dset g2 v t γ'.
Proof.
  induction t in γ, γ' |- *; cbn [dagree dset]; try (intros _; reflexivity).
  all: try solve [apply IHt3].
  intros [hA hB]. destruct Sort.is_propositional; [reflexivity|]. apply fequal. apply repl_ext; [exact hA|]. intros a _.
  apply repl_ext; [exact (IHt2 _ _ (hB a))|]. intros e _. reflexivity.
Qed.

Lemma dagree_dsmall g1 g2 v n t γ γ' : dagree g1 g2 v t γ γ' -> dsmall g1 v n t γ -> dsmall g2 v n t γ'.
Proof.
  induction t in γ, γ' |- *; cbn [dagree dsmall]; try (intros _ h; exact h).
  all: try solve [apply IHt3].
  intros [hA hB]. destruct Sort.is_propositional; [intros _; exact ttS|]. intros [h1 h2].
 split; [exact (transpS (fun X => X ∈ 𝕍 n) hA h1)|].
  intros a ha. apply (IHt2 _ _ (hB a)). apply h2. exact (transpS (fun X => a ∈ X) (sym hA) ha).
Qed.

(** The domains of a product that do not mention a block. *)
Fixpoint dom_noocc (kn : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && dom_noocc kn B
  | tUp _ _ A => dom_noocc kn A
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && dom_noocc kn B
  | _ => true
  end.

Lemma dagree_of g1 g2 v kn t (P : nat -> bool) γ γ' :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  dom_noocc kn t -> (forall k, P k -> noccur_between k 1 t) ->
  (forall i, P i = false -> γ i ≡ γ' i) -> dagree g1 g2 v t γ γ'.
Proof.
  intros hc hg. induction t in P, γ, γ' |- *; cbn [dom_noocc dagree]; try (intros; exact ttS).
  - intros hd hP e. apply andb_prop in hd as [hd1 hd2].
    split.
    + refine (trans (interp_genv_noocc g1 g2 v t1 γ kn hc hg hd1) _).
      apply (interp_noccur _ _ _ P); [|exact e].
      intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
    + intros a. apply (IHt2 (pshift 1 P)); [exact hd2| |exact (pshift_scons _ _ _ _ e)].
      apply pshift_noccur. intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
  - intros hd hP e. apply andb_prop in hd as [prefix body].
    apply andb_prop in prefix as [value domain].
    assert (hb : interp g1 v γ t1 ≡ interp g2 v γ' t1).
    { refine (trans (interp_genv_noocc g1 g2 v t1 γ kn hc hg value) _).
      apply (interp_noccur _ _ _ P); [|exact e].
      intros k hk. specialize (hP k hk). cbn in hP. now rtoProp. }
    destruct hb. apply (IHt3 (pshift 1 P)); [exact body| |].
    + apply pshift_noccur. intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
    + exact (pshift_scons _ _ _ _ e).
Qed.

End ModelRel.
