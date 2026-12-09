(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICContextSubst PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICEquality.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp.

(** * Telescopes in the model

    The arguments of a saturated node, the variables a branch binds and the
    arguments a motive is applied to all run along a telescope, possibly with
    lets.  [tenv T γ bs] extends the environment [γ] by the values of the
    telescope [T], outermost declaration first, taking the values of its
    assumptions from [bs] and computing the values of its lets; [tsat T γ bs]
    says that each of those values belongs to the interpretation of its
    declared type.  Typing a telescope's arguments ([ctx_inst]) establishes
    [tsat], and the substitution a telescope's arguments make
    ([context_subst]) denotes [tenv]. *)

Module ModelTelescope (Import Z : IZFU).
Include ModelInterp.ModelInterp Z.
Import L.

Set Default Goal Selector "!".

Section Tel.
Context (g : genv) (v : valuation).

(** ** Substitution *)

Definition subst_env (s : list term) (k : nat) (E : nat -> ZFSet) : nat -> ZFSet :=
  fun i =>
    if i <? k then E i
    else if i - k <? #|s| then interp g v (fun n => E (k + n)) (nth (i - k) s (tRel 0))
    else E (i - #|s|).

Lemma interp_subst s k t E :
  interp g v E (subst s k t) ≡ interp g v (subst_env s k E) t.
Proof.
  rw subst_inst_aux. refine (trans (interp_inst _ _ _ _ _) _). apply interp_ext. intros i.
  unfold up, subst_env, subst_fn. destruct (Nat.leb_spec k i) as [h|h].
  - rw (proj2 (Nat.ltb_ge _ _) h).
    destruct (nth_error s (i - k)) as [x|] eqn:e.
    + have hlt : i - k < #|s| by (now apply nth_error_Some_length in e).
      rw (proj2 (Nat.ltb_lt _ _) hlt) (nth_error_nth _ _ _ e).
      refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext. intros n. reflexivity.
    + have hge : #|s| <= i - k by (now apply nth_error_None in e).
      rw (proj2 (Nat.ltb_ge _ _) hge). cbn.
      now replace (k + (i - k - #|s|)) with (i - #|s|) by lia.
  - cbn. now rw (proj2 (Nat.ltb_lt _ _) h).
Qed.

Lemma interp_subst_list s t E :
  interp g v E (subst0 s t) ≡ interp g v (ctx_env #|s| (map (interp g v E) s) E) t.
Proof.
  refine (trans (interp_subst _ _ _ _) _). apply interp_ext. intros i.
  unfold subst_env, ctx_env. cbn. rw Nat.sub_0_r.
  destruct (Nat.ltb_spec i #|s|) as [h|h]; [|reflexivity].
  rw (nth_indep _ _ (interp g v E (tRel 0))); [now len|]. rw map_nth.
  apply interp_ext. intros n. reflexivity.
Qed.

(** ** Telescopes *)

Fixpoint tenv (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) : nat -> ZFSet :=
  match T with
  | [] => γ
  | d :: T =>
    match d.(decl_body) with
    | Some b => tenv T (scons (interp g v γ b) γ) bs
    | None => tenv T (scons (hd ∅ bs) γ) (tl bs)
    end
  end.

Fixpoint tsat (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tsat T (scons (interp g v γ b) γ) bs
    | None => hd ∅ bs ∈ interp g v γ d.(decl_type) ∧ tsat T (scons (hd ∅ bs) γ) (tl bs)
    end
  end.

Lemma scons_ext a a' γ γ' :
  a ≡ a' -> (forall i, γ i ≡ γ' i) -> forall i, scons a γ i ≡ scons a' γ' i.
Proof. intros ha hγ [|i]; [exact ha|apply hγ]. Qed.

Lemma tenv_ext T γ γ' bs :
  (forall i, γ i ≡ γ' i) -> forall i, tenv T γ bs i ≡ tenv T γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; intros e; cbn; [exact e|].
  destruct decl_body as [b|]; apply IH; apply scons_ext; try reflexivity; try exact e.
  now apply interp_ext.
Qed.

Lemma tsat_ext T γ γ' bs :
  (forall i, γ i ≡ γ' i) -> tsat T γ bs -> tsat T γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; intros e; cbn; [easy|].
  destruct decl_body as [b|].
  - apply IH. apply scons_ext; [now apply interp_ext|exact e].
  - intros [h1 h2]. split.
    + exact (transpS (fun X => _ ∈ X) (interp_ext _ _ _ _ _ e) h1).
    + exact (IH _ _ _ (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

Lemma tenv_shift T γ bs n : tenv T γ bs (#|T| + n) ≡ γ n.
Proof.
  induction T as [|d T IH] in γ, bs, n |- *; cbn; [reflexivity|].
  destruct decl_body; rw -Nat.add_succ_r; exact (IH _ _ (S n)).
Qed.

Lemma tenv_app T1 T2 γ bs :
  forall i, tenv (T1 ++ T2) γ bs i ≡
            tenv T2 (tenv T1 γ bs) (skipn (context_assumptions T1) bs) i.
Proof.
  induction T1 as [|d T1 IH] in γ, bs |- *; intros i; cbn; [reflexivity|].
  destruct decl_body; [apply IH|].
  refine (trans (IH _ _ i) _). destruct bs as [|b bs]; cbn; [|reflexivity].
  now rw skipn_nil.
Qed.

Lemma tsat_app T1 T2 γ bs :
  tsat (T1 ++ T2) γ bs ↔
  (tsat T1 γ bs ∧ tsat T2 (tenv T1 γ bs) (skipn (context_assumptions T1) bs)).
Proof.
  induction T1 as [|d T1 IH] in γ, bs |- *; cbn.
  - split; [intros h; split; [exact ttS|exact h]|intros [_ h]; exact h].
  - destruct decl_body; [apply IH|]. split.
    + intros [h1 h2]. apply IH in h2. destruct h2 as [h2 h3]. split; [split; assumption|].
      destruct bs; cbn in *; [now rw skipn_nil in h3|exact h3].
    + intros [[h1 h2] h3]. split; [exact h1|]. apply IH. split; [exact h2|].
      destruct bs; cbn in *; [now rw skipn_nil|exact h3].
Qed.

Lemma tenv_args_app T γ bs bs' :
  context_assumptions T <= #|bs| -> forall i, tenv T γ (bs ++ bs') i ≡ tenv T γ bs i.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; intros h i; [reflexivity|].
  destruct decl_body; [now apply IH|].
  destruct bs as [|b bs]; cbn in *; [lia|]. apply IH. lia.
Qed.

Lemma tsat_args_app T γ bs bs' :
  context_assumptions T <= #|bs| -> tsat T γ (bs ++ bs') -> tsat T γ bs.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; intros h; [easy|].
  destruct decl_body; [now apply IH|].
  destruct bs as [|b bs]; cbn in *; [lia|]. intros [h1 h2]. split; [exact h1|].
  exact (IH (scons b γ) bs ltac:(lia) h2).
Qed.

(** ** Substituting into a telescope *)

Definition ins (k : nat) (a : ZFSet) (E : nat -> ZFSet) : nat -> ZFSet :=
  fun i => if i <? k then E i else if i =? k then a else E (i - 1).

Lemma subst_env_single x k E :
  forall i, subst_env [x] k E i ≡ ins k (interp g v (fun n => E (k + n)) x) E i.
Proof.
  intros i. unfold subst_env, ins. destruct (Nat.ltb_spec i k); [reflexivity|].
  destruct (Nat.eqb_spec i k) as [->|hne].
  - rw Nat.sub_diag. cbn. reflexivity.
  - cbn [length]. destruct (Nat.ltb_spec (i - k) 1); [lia|]. reflexivity.
Qed.

Lemma ins_scons k a b E :
  forall i, ins (S k) a (scons b E) i ≡ scons b (ins k a E) i.
Proof.
  intros [|i]; unfold ins; cbn [scons]; [reflexivity|].
  destruct (Nat.ltb_spec (S i) (S k)); destruct (Nat.ltb_spec i k); try lia; [reflexivity|].
  destruct (Nat.eqb_spec (S i) (S k)); destruct (Nat.eqb_spec i k); try lia; [reflexivity|].
  destruct i as [|i]; [lia|]. replace (S (S i) - 1) with (S i) by lia. replace (S i - 1) with i by lia. reflexivity.
Qed.

Lemma ins_0 a E : forall i, ins 0 a E i ≡ scons a E i.
Proof.
  intros [|i]; unfold ins; [reflexivity|].
  destruct (Nat.ltb_spec (S i) 0); [lia|]. destruct (Nat.eqb_spec (S i) 0); [lia|].
  replace (S i - 1) with i by lia. reflexivity.
Qed.

Lemma tsat_subst_telescope x k T E bs :
  tsat (subst_telescope [x] k T) E bs ->
  tsat T (ins k (interp g v (fun n => E (k + n)) x) E) bs.
Proof.
  induction T as [|d T IH] in k, E, bs |- *; [easy|].
  rw subst_telescope_cons. destruct d as [na [b|] ty s]; cbn.
  - intros h. apply IH in h. refine (tsat_ext _ _ _ _ _ h).
    intros i. refine (trans (ins_scons _ _ _ _ i) _). apply scons_ext; [|reflexivity].
    refine (trans (interp_subst _ _ _ _) _). apply interp_ext. apply subst_env_single.
  - intros [h1 h2]. split.
    + refine (transpS (fun X => _ ∈ X) _ h1).
      refine (trans (interp_subst _ _ _ _) _). apply interp_ext. apply subst_env_single.
    + apply IH in h2. refine (tsat_ext _ _ _ _ _ h2).
      intros i. refine (trans _ (ins_scons _ _ _ _ i)). reflexivity.
Qed.

(** ** Typed arguments satisfy their telescope *)

Lemma ctx_inst_tsat (S : (nat -> ZFSet) -> SProp) Γ args T :
  ctx_inst (fun _ t T => Box (forall γ, S γ -> interp g v γ t ∈ interp g v γ T)) Γ args T ->
  forall γ, S γ -> tsat T γ (map (interp g v γ) args).
Proof.
  induction 1 as [|na s t i inst Δ [hi] _ IH|na s b t inst Δ _ IH]; intros γ hγ; cbn.
  - exact ttS.
  - split; [exact (hi γ hγ)|].
    pose proof (IH γ hγ) as h. apply tsat_subst_telescope in h.
    refine (tsat_ext _ _ _ _ _ h). intros j. apply ins_0.
  - pose proof (IH γ hγ) as h. apply tsat_subst_telescope in h.
    refine (tsat_ext _ _ _ _ _ h). intros j. apply ins_0.
Qed.

(** ** The substitution a telescope's arguments make *)

Lemma context_subst_tenv Δ args s :
  context_subst Δ args s ->
  forall γ i, i < #|Δ| ->
  interp g v γ (nth i s (tRel 0)) ≡ tenv (List.rev Δ) γ (map (interp g v γ) args) i.
Proof.
  induction 1 as [|Δ args s na sT t a hs IH|Δ args s na sT b t hs IH]; intros γ i hi; cbn in *.
  - lia.
  - have hlen : context_assumptions (List.rev Δ) = #|args|.
    { rw context_assumptions_rev. exact (eq_sym (context_subst_length2 hs)). }
    refine (trans _ (sym (tenv_app _ _ _ _ i))).
    rw map_app hlen. rw skipn_all_app_eq; [now len|]. cbn.
    destruct i as [|i]; cbn; [reflexivity|].
    refine (trans (IH γ i ltac:(lia)) _).
    apply sym, tenv_args_app. now rw hlen length_map.
  - refine (trans _ (sym (tenv_app _ _ _ _ i))). cbn.
    destruct i as [|i]; cbn.
    + refine (trans (interp_subst_list _ _ _) _). apply interp_ext. intros j.
      unfold ctx_env. rw -(context_subst_length hs).
      destruct (Nat.ltb_spec j #|Δ|) as [h|h].
      * rw (nth_indep _ _ (interp g v γ (tRel 0))); [rw length_map -(context_subst_length hs); exact h|].
        rw map_nth. refine (trans (IH γ j h) _). apply sym.
        reflexivity.
      * have e := tenv_shift (List.rev Δ) γ (map (interp g v γ) args) (j - #|Δ|).
        rw List.length_rev in e. replace (#|Δ| + (j - #|Δ|)) with j in e by lia. exact (sym e).
    + refine (trans (IH γ i ltac:(lia)) _). reflexivity.
Qed.

Lemma context_subst_env Δ args s :
  context_subst Δ args s ->
  forall γ j, ctx_env #|s| (map (interp g v γ) s) γ j ≡ tenv (List.rev Δ) γ (map (interp g v γ) args) j.
Proof.
  intros hs γ j. unfold ctx_env. rw -(context_subst_length hs).
  destruct (Nat.ltb_spec j #|Δ|) as [h|h].
  - rw (nth_indep _ _ (interp g v γ (tRel 0))); [now rw length_map -(context_subst_length hs)|].
    rw map_nth. exact (context_subst_tenv _ _ _ hs γ j h).
  - have e := tenv_shift (List.rev Δ) γ (map (interp g v γ) args) (j - #|Δ|).
    rw List.length_rev in e. replace (#|Δ| + (j - #|Δ|)) with j in e by lia. exact (sym e).
Qed.

(** ** Contexts *)

(** The values of the first [#|Δ|] variables of [E]: each assumption in its
    type, each let equal to its body. *)
Fixpoint sat_ass (E : nat -> ZFSet) (Δ : context) : SProp :=
  match Δ with
  | [] => TrueS
  | d :: Δ =>
    sat_ass (fun n => E (S n)) Δ ∧
    match d.(decl_body) with
    | Some b => E 0 ≡ interp g v (fun n => E (S n)) b
    | None => E 0 ∈ interp g v (fun n => E (S n)) d.(decl_type)
    end
  end.

Lemma sat_ass_ext Δ E E' : (forall i, E i ≡ E' i) -> sat_ass E Δ -> sat_ass E' Δ.
Proof.
  induction Δ as [|d Δ IH] in E, E' |- *; intros e; cbn; [easy|].
  intros [h1 h2]. split; [exact (IH _ _ (fun i => e (S i)) h1)|].
  assert (e' : forall i, E (S i) ≡ E' (S i)) by (intros i; apply e).
  destruct decl_body.
  - refine (trans (sym (e 0)) (trans h2 _)). now apply interp_ext.
  - refine (transp2S (fun x X => x ∈ X) (e 0) _ h2). now apply interp_ext.
Qed.

Lemma tsat_sat_ass Δ γ bs : tsat (List.rev Δ) γ bs -> sat_ass (tenv (List.rev Δ) γ bs) Δ.
Proof.
  induction Δ as [|d Δ IH] in γ, bs |- *; cbn; [easy|].
  intros h. apply tsat_app in h. destruct h as [h1 h2].
  have e := tenv_app (List.rev Δ) [d] γ bs.
  apply (sat_ass_ext (d :: Δ) _ _ (fun i => sym (e i))). cbn.
  set (E := tenv (List.rev Δ) γ bs) in *.
  destruct d as [na [b|] ty s]; cbn in *.
  - split; [exact (IH _ _ h1)|reflexivity].
  - split; [exact (IH _ _ h1)|exact (fstS h2)].
Qed.

(** ** Applying a curried function along a telescope *)

Fixpoint apps (F : ZFSet) (l : list ZFSet) : ZFSet :=
  match l with
  | [] => F
  | a :: l => apps (app F a) l
  end.

Lemma apps_app F l l' : apps F (l ++ l') = apps (apps F l) l'.
Proof. induction l in F |- *; cbn; auto. Qed.

Lemma sort_of_product_propositional (s1 s2 : sort) :
  Sort.is_propositional (Sort.sort_of_product s1 s2) = Sort.is_propositional s2.
Proof. destruct s1, s2; reflexivity. Qed.

Lemma it_sort_of_prod_propositional (Δ : context) (s : sort) :
  Sort.is_propositional (it_sort_of_prod Δ s) = Sort.is_propositional s.
Proof.
  induction Δ as [|d Δ IH] in s |- *; cbn; [reflexivity|].
  rw IH. unfold sort_of_prod_or_LetIn. destruct decl_body; [reflexivity|].
  apply sort_of_product_propositional.
Qed.

Lemma interp_mkApps_spine f T s U σ args γ :
  Sort.is_propositional s = false ->
  #|args| = context_assumptions T ->
  interp g v γ (mkApps f (app_spine_tel T s U σ args)) ≡
  apps (interp g v γ f) (map (interp g v γ) args).
Proof.
  intros hs. induction T as [|d T IH] in f, σ, args |- *; cbn; intros hargs.
  - destruct args; [reflexivity|discriminate].
  - destruct decl_body; [now apply IH|].
    destruct args as [|a args]; [discriminate|]. cbn in hargs |- *.
    refine (trans (IH _ (a :: σ) args ltac:(lia)) _). cbn.
    rw it_sort_of_prod_propositional hs. reflexivity.
Qed.

Lemma apps_it_mkLambda Δ T s t γ bs :
  Sort.is_propositional s = false ->
  #|bs| = context_assumptions Δ ->
  tsat (List.rev Δ) γ bs ->
  apps (interp g v γ (it_mkLambda_or_LetIn Δ T s t)) bs ≡
  interp g v (tenv (List.rev Δ) γ bs) t.
Proof.
  induction Δ as [|d Δ IH] in T, s, t, bs |- *; intros hs hl hsat.
  - destruct bs; [reflexivity|discriminate].
  - rw it_mkLambda_or_LetIn_cons. cbn in hsat |- *.
    apply tsat_app in hsat. destruct hsat as [hsat hd].
    have hlen : context_assumptions (List.rev Δ) <= #|bs|.
    { rw context_assumptions_rev. cbn in hl. destruct decl_body; lia. }
    have hs' : Sort.is_propositional (type_of_lambda_or_LetIn d (T, s)).2 = false.
    { unfold type_of_lambda_or_LetIn. destruct decl_body; cbn; [exact hs|].
      now rw sort_of_product_propositional. }
    rw -(firstn_skipn (context_assumptions (List.rev Δ)) bs).
    rw apps_app.
    have hfirst : #|firstn (context_assumptions (List.rev Δ)) bs| = context_assumptions Δ.
    { rw length_firstn. rw context_assumptions_rev in hlen |- *. lia. }
    assert (hsat' : tsat (List.rev Δ) γ (firstn (context_assumptions (List.rev Δ)) bs)).
    { apply (tsat_args_app _ _ _ (skipn (context_assumptions (List.rev Δ)) bs));
        [rw length_firstn; lia|now rw firstn_skipn]. }
    refine (trans (fequal (fun F => apps F _) (IH _ _ _ _ hs' hfirst hsat')) _).
    refine (trans _ (sym (interp_ext _ _ _ _ _ (tenv_app _ _ _ _)))).
    set (E := tenv (List.rev Δ) γ (firstn (context_assumptions (List.rev Δ)) bs)).
    assert (hE : forall i, tenv (List.rev Δ) γ bs i ≡ E i).
    { intros i. rw -{1}(firstn_skipn (context_assumptions (List.rev Δ)) bs).
      apply tenv_args_app. rw length_firstn. lia. }
    destruct d as [na [b|] ty sd]; cbn in hd, hl |- *.
    + have hnil : skipn (context_assumptions (List.rev Δ)) bs = [].
      { apply skipn_all2. rw context_assumptions_rev. lia. }
      rw hnil app_nil_r. reflexivity.
    + destruct (skipn (context_assumptions (List.rev Δ)) bs) as [|a rest] eqn:hsk.
      { exfalso. have := length_skipn (context_assumptions (List.rev Δ)) bs.
        rw hsk context_assumptions_rev. cbn. lia. }
      have hrest : rest = [].
      { have := length_skipn (context_assumptions (List.rev Δ)) bs.
        rw hsk context_assumptions_rev. cbn. destruct rest; cbn; [reflexivity|lia]. }
      subst rest. cbn in hd |- *. rw hs.
      destruct hd as [ha _].
      assert (ha' : a ∈ interp g v E ty).
      { exact (transpS (fun X => a ∈ X) (interp_ext _ _ _ _ _ hE) ha). }
      refine (trans (app_lam _ _ _ ha') _).
      rw skipn_all_app_eq; [rw length_firstn; lia|]. cbn.
      apply interp_ext. apply scons_ext; [reflexivity|].
      intros i. apply sym. apply tenv_args_app. rw length_firstn. lia.
Qed.

(** ** Telescopes whose declarations are transformed depth by depth *)

(** The [j]-th declaration of [map_tel F T] is the [j]-th of [T] under [F j]:
    this is what a context transformation such as [subst_context] or
    [lift_context] does to the telescope of the context. *)
Definition map_tel (F : nat -> term -> term) (T : list context_decl) : list context_decl :=
  mapi (fun j d => map_decl (F j) d) T.

Lemma rev_fold_context_k f Δ : List.rev (fold_context_k f Δ) = map_tel f (List.rev Δ).
Proof. unfold fold_context_k, map_tel. now rw List.rev_involutive. Qed.

(** [F j] turns the semantics over [E'], [j] variables deep, into the
    semantics over [E]. *)
Definition sem_shift (F : nat -> term -> term) (E E' : nat -> ZFSet) : SProp :=
  forall j t (Ea Eb : nat -> ZFSet),
    (forall i, i < j -> Ea i ≡ Eb i) ->
    (forall i, Ea (j + i) ≡ E i) -> (forall i, Eb (j + i) ≡ E' i) ->
    interp g v Ea (F j t) ≡ interp g v Eb t.

Lemma map_tel_rec_sem F T E E' n Ea Eb bs :
  sem_shift F E E' ->
  (forall i, i < n -> Ea i ≡ Eb i) ->
  (forall i, Ea (n + i) ≡ E i) -> (forall i, Eb (n + i) ≡ E' i) ->
  (tsat (mapi_rec (fun j d => map_decl (F j) d) T n) Ea bs ↔ tsat T Eb bs) ∧
  (forall i, i < #|T| + n ->
     tenv (mapi_rec (fun j d => map_decl (F j) d) T n) Ea bs i ≡ tenv T Eb bs i).
Proof.
  intros hF. induction T as [|d T IH] in n, Ea, Eb, bs |- *; intros hlo hEa hEb; cbn.
  - split; [split; intros h; exact h|]. intros i hi. apply hlo. lia.
  - assert (hcons : forall x, (forall i, i < S n -> scons x Ea i ≡ scons x Eb i))
      by (intros x [|i] hi; [reflexivity|apply hlo; lia]).
    destruct d as [na [b|] ty s]; cbn.
    + pose proof (hF n b Ea Eb hlo hEa hEb) as hb.
      assert (hlo' : forall i, i < S n -> scons (interp g v Ea (F n b)) Ea i ≡ scons (interp g v Eb b) Eb i)
        by (intros [|i] hi; [exact hb|apply hlo; lia]).
      destruct (IH (S n) _ _ bs hlo' (fun i => hEa i) (fun i => hEb i)) as [h1 h2].
      split; [exact h1|]. intros i hi. apply h2. lia.
    + pose proof (hF n ty Ea Eb hlo hEa hEb) as hty.
      destruct (IH (S n) (scons (hd ∅ bs) Ea) (scons (hd ∅ bs) Eb) (tl bs) (hcons _)
                  (fun i => hEa i) (fun i => hEb i)) as [h1 h2].
      split.
      * split.
        -- intros [ha hs]. split; [exact (transpS (fun X => _ ∈ X) hty ha)|exact (fstS h1 hs)].
        -- intros [ha hs]. split; [exact (transpS (fun X => _ ∈ X) (sym hty) ha)|exact (sndS h1 hs)].
      * intros i hi. apply h2. lia.
Qed.

Lemma map_tel_sem F T E E' bs :
  sem_shift F E E' ->
  (tsat (map_tel F T) E bs ↔ tsat T E' bs) ∧
  (forall i, i < #|T| -> tenv (map_tel F T) E bs i ≡ tenv T E' bs i).
Proof.
  intros hF.
  destruct (map_tel_rec_sem F T E E' 0 E E' bs hF
              (fun i hi => match Nat.nlt_0_r i hi with end)
              (fun i => eqS_refl _) (fun i => eqS_refl _)) as [h1 h2].
  split; [exact h1|]. intros i hi. apply h2. lia.
Qed.

(** ** Substitution and lifting of a context *)

Lemma sem_shift_subst s k E : sem_shift (fun j => subst s (j + k)) E (subst_env s k E).
Proof.
  intros j t Ea Eb hlo hEa hEb. refine (trans (interp_subst _ _ _ _) _).
  apply interp_ext. intros m. unfold subst_env at 1.
  destruct (Nat.ltb_spec m j) as [hm|hm].
  { rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : m < j + k)). apply hlo. exact hm. }
  replace m with (j + (m - j)) by lia. set (i := m - j).
  refine (trans _ (sym (hEb i))). unfold subst_env.
  destruct (Nat.ltb_spec (j + i) (j + k)); destruct (Nat.ltb_spec i k); try lia.
  - exact (hEa i).
  - replace (j + i - (j + k)) with (i - k) by lia.
    destruct (Nat.ltb_spec (i - k) #|s|).
    + apply interp_ext. intros n. replace (j + k + n) with (j + (k + n)) by lia. apply hEa.
    + replace (j + i - #|s|) with (j + (i - #|s|)) by lia. apply hEa.
Qed.

Lemma sem_shift_lift n k E :
  sem_shift (fun j => lift n (j + k)) E (fun i => if i <? k then E i else E (n + i)).
Proof.
  intros j t Ea Eb hlo hEa hEb. rw lift_rename. refine (trans (interp_rename _ _ _ _ _) _).
  apply interp_ext. intros m. unfold lift_renaming.
  destruct (Nat.ltb_spec m j) as [hm|hm].
  { rw (proj2 (Nat.leb_gt _ _) (ltac:(lia) : m < j + k)). apply hlo. exact hm. }
  replace m with (j + (m - j)) by lia. set (i := m - j).
  refine (trans _ (sym (hEb i))).
  destruct (Nat.leb_spec (j + k) (j + i)); destruct (Nat.ltb_spec i k); try lia.
  - replace (n + (j + i)) with (j + (n + i)) by lia. apply hEa.
  - apply hEa.
Qed.

Lemma tsat_subst_context s k Δ E bs :
  tsat (List.rev (subst_context s k Δ)) E bs ↔ tsat (List.rev Δ) (subst_env s k E) bs.
Proof.
  unfold subst_context. rw rev_fold_context_k. exact (fstS (map_tel_sem _ _ _ _ bs (sem_shift_subst s k E))).
Qed.

Lemma tenv_subst_context s k Δ E bs i : i < #|Δ| ->
  tenv (List.rev (subst_context s k Δ)) E bs i ≡ tenv (List.rev Δ) (subst_env s k E) bs i.
Proof.
  intros hi. unfold subst_context. rw rev_fold_context_k.
  apply (sndS (map_tel_sem _ _ _ _ bs (sem_shift_subst s k E))). now rw List.length_rev.
Qed.

Lemma tsat_lift_context n k Δ E bs :
  tsat (List.rev (lift_context n k Δ)) E bs ↔
  tsat (List.rev Δ) (fun i => if i <? k then E i else E (n + i)) bs.
Proof.
  unfold lift_context. rw rev_fold_context_k. exact (fstS (map_tel_sem _ _ _ _ bs (sem_shift_lift n k E))).
Qed.

Lemma tenv_lift_context n k Δ E bs i : i < #|Δ| ->
  tenv (List.rev (lift_context n k Δ)) E bs i ≡
  tenv (List.rev Δ) (fun i => if i <? k then E i else E (n + i)) bs i.
Proof.
  intros hi. unfold lift_context. rw rev_fold_context_k.
  apply (sndS (map_tel_sem _ _ _ _ bs (sem_shift_lift n k E))). now rw List.length_rev.
Qed.

(** ** Contexts of the same shape *)

Record same_shape (d d' : context_decl) : Type := {
  same_shape_body : d.(decl_body) = d'.(decl_body);
  same_shape_type : d.(decl_type) = d'.(decl_type)
}.

Scheme All2_induction_sprop := Induction for All2 Sort SProp.

Lemma tsat_same_shape T T' E bs :
  All2 same_shape T T' -> (tsat T E bs ↔ tsat T' E bs) ∧ (forall i, tenv T E bs i ≡ tenv T' E bs i).
Proof.
  induction 1 as [|d d' T T' [hb ht] _ IH] in E, bs |- * using All2_induction_sprop; cbn.
  - split; [split; intros h; exact h|intros; reflexivity].
  - rw hb ht. destruct (decl_body d') as [b|]; [apply IH|].
    destruct (IH (scons (hd ∅ bs) E) (tl bs)) as [h1 h2]. split; [|exact h2].
    split; intros [ha hs]; split; try exact ha; [exact (fstS h1 hs)|exact (sndS h1 hs)].
Qed.

Lemma eq_upto_names_same_shape Δ Δ' :
  eq_context_upto_names Δ Δ' -> All2 same_shape (List.rev Δ) (List.rev Δ').
Proof.
  intros h. apply All2_rev. eapply All2_impl; [exact h|].
  intros d d' e. destruct e; split; reflexivity.
Qed.

Lemma map2_set_binder_name_same_shape (nas : list aname) Δ :
  #|nas| = #|Δ| -> All2 same_shape (List.rev (map2 set_binder_name nas Δ)) (List.rev Δ).
Proof.
  intros hl. apply All2_rev.
  induction nas as [|na nas IH] in Δ, hl |- *; destruct Δ as [|d Δ]; cbn in *; try lia;
    constructor.
  - split; reflexivity.
  - apply IH. lia.
Qed.

(** ** Closed telescopes *)

Fixpoint tclosed (P : kername -> bool) (k : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    wfm P k d.(decl_type) && option_default (wfm P k) d.(decl_body) true && tclosed P (S k) T
  end.

Lemma tclosed_sem P k T Ea Eb bs :
  tclosed P k T -> (forall i, i < k -> Ea i ≡ Eb i) ->
  (tsat T Ea bs ↔ tsat T Eb bs) ∧ (forall i, i < #|T| + k -> tenv T Ea bs i ≡ tenv T Eb bs i).
Proof.
  induction T as [|d T IH] in k, Ea, Eb, bs |- *; cbn; intros hc hlo; rtoProp.
  - split; [split; intros h; exact h|]. intros i hi. apply hlo. lia.
  - destruct d as [na [b|] ty s]; cbn in *.
    + pose proof (interp_closed g v k b Ea Eb P H1 hlo) as hb.
      assert (hlo' : forall i, i < S k ->
                scons (interp g v Ea b) Ea i ≡ scons (interp g v Eb b) Eb i)
        by (intros [|i] hi; [exact hb|apply hlo; lia]).
      destruct (IH (S k) _ _ bs H0 hlo') as [h1 h2].
      split; [exact h1|]. intros i hi. apply h2. lia.
    + pose proof (interp_closed g v k ty Ea Eb P H hlo) as hty.
      assert (hlo' : forall i, i < S k ->
                scons (hd ∅ bs) Ea i ≡ scons (hd ∅ bs) Eb i)
        by (intros [|i] hi; [reflexivity|apply hlo; lia]).
      destruct (IH (S k) _ _ (tl bs) H0 hlo') as [h1 h2]. split.
      * split; intros [ha hs]; split.
        -- exact (transpS (fun X => _ ∈ X) hty ha).
        -- exact (fstS h1 hs).
        -- exact (transpS (fun X => _ ∈ X) (sym hty) ha).
        -- exact (sndS h1 hs).
      * intros i hi. apply h2. lia.
Qed.

End Tel.

(** ** Universe instances *)

Lemma tsat_subst_instance g v u Δ E bs :
  genv_ok g ->
  (tsat g v (List.rev Δ@[u]) E bs ↔
   tsat g (subst_instance_valuation u v) (List.rev Δ) E bs) ∧
  (forall i, tenv g v (List.rev Δ@[u]) E bs i ≡
             tenv g (subst_instance_valuation u v) (List.rev Δ) E bs i).
Proof.
  intros hg. rw /subst_instance /subst_instance_context /map_context_su.
  rw -List.map_rev. generalize (List.rev Δ) as T.
  intros T. induction T as [|d T IH] in E, bs |- *; cbn.
  - split; [split; intros h; exact h|intros; reflexivity].
  - destruct d as [na [b|] ty s]; cbn.
    + assert (hb : interp g v E (subst_instance u b) ≡
                   interp g (subst_instance_valuation u v) E b)
        by (apply interp_subst_instance, hg).
      destruct (IH (scons (interp g v E (subst_instance u b)) E) bs) as [h1 h2].
      have e := tenv_ext g (subst_instance_valuation u v) T
                  (scons (interp g v E (subst_instance u b)) E)
                  (scons (interp g (subst_instance_valuation u v) E b) E) bs
                  (scons_ext _ _ _ _ hb (fun i => eqS_refl _)).
      split.
      * split; intros h.
        -- apply (tsat_ext _ _ _ _ _ _ (scons_ext _ _ _ _ hb (fun i => eqS_refl _))).
           exact (fstS h1 h).
        -- apply (sndS h1). refine (tsat_ext _ _ _ _ _ _ _ h).
           exact (scons_ext _ _ _ _ (sym hb) (fun i => eqS_refl _)).
      * intros i. exact (trans (h2 i) (e i)).
    + assert (hty : interp g v E (subst_instance u ty) ≡
                    interp g (subst_instance_valuation u v) E ty)
        by (apply interp_subst_instance, hg).
      destruct (IH (scons (hd ∅ bs) E) (tl bs)) as [h1 h2]. split; [|exact h2].
      split; intros [ha hs]; split.
      * exact (transpS (fun X => _ ∈ X) hty ha).
      * exact (fstS h1 hs).
      * exact (transpS (fun X => _ ∈ X) (sym hty) ha).
      * exact (sndS h1 hs).
Qed.
End ModelTelescope.
