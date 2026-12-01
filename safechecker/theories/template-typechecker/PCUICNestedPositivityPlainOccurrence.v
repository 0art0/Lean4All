(* Distributed under the terms of the MIT license. *)

(** * Positivity reduction preserves plain non-occurrence

    [noccur_plain] tests variable occurrences on the computational
    skeleton. We relate it to [on_free_vars] on a view that erases every
    annotation (including match indices, which [noccur_plain] skips), and
    deduce that positivity steps never create such occurrences. The nested
    capture condition relies on this to transport recursive flags when a
    binder type is normalized. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICUnivSubst PCUICClosed PCUICCases PCUICAnnotationSkeleton PCUICOnFreeVars
  PCUICPositivityReduction PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool Lia.
Local Open Scope type_scope.

Fixpoint plain_view (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map plain_view args)
  | tSort s => tSort s
  | tProd na _ _ A B => tProd na Sort.type0 Sort.type0 (plain_view A) (plain_view B)
  | tLambda na _ _ A _ b => tLambda na Sort.type0 Sort.type0 (plain_view A) (tSort Sort.type0) (plain_view b)
  | tLetIn na _ b A t _ => tLetIn na Sort.type0 (plain_view b) (plain_view A) (plain_view t) (tSort Sort.type0)
  | tApp _ _ _ _ _ f a => tApp {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (plain_view f) (plain_view a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map plain_view args)
  | tConstruct ind k u args => tConstruct ind k u (map plain_view args)
  | tCase ci p c brs => tCase ci
      {| puinst := p.(puinst); psort := Sort.type0;
         pparams := map plain_view p.(pparams); pindices := [];
         pcontext := erased_context p.(pcontext); preturn := plain_view p.(preturn) |}
      (plain_view c)
      (map (fun b => {| bcontext := erased_context b.(bcontext); bbody := plain_view b.(bbody) |}) brs)
  | tProj p _ _ _ c => tProj p Instance.empty [] Sort.type0 (plain_view c)
  | tUp _ _ A => plain_view A
  | tUpA _ _ f => plain_view f
  | tFix ds i => tFix (map (map_def_su (fun _ => Sort.type0) plain_view plain_view) ds) i
  | tCoFix ds i => tCoFix (map (map_def_su (fun _ => Sort.type0) plain_view plain_view) ds) i
  | tPrim p => tPrim (map_prim plain_view p)
  | tNat ind value => tNat ind value
  (* a literal is ground: its expansion is not read *)
  | tStr n p _ => tStr n p (tSort Sort.type0)
  end.

Definition plain_view_context (Γ : context) : context := map_context plain_view Γ.

Definition noccP (k n : nat) : nat -> bool := fun i => (i <? k) || (k + n <=? i).

Lemma noccP_shift m P k n : P ≐1 noccP k n -> shiftnP m P ≐1 noccP (m + k) n.
Proof.
  intros e i. rw /shiftnP e /noccP.
  destruct (Nat.ltb_spec i m), (Nat.ltb_spec (i - m) k), (Nat.leb_spec (k + n) (i - m)),
    (Nat.ltb_spec i (m + k)), (Nat.leb_spec (m + k + n) i); cbn; lia.
Qed.

Lemma erased_context_test n Γ :
  test_context_k (fun k => on_free_vars (closedP k xpredT)) n (erased_context Γ).
Proof. induction Γ as [|d Γ IH]; [reflexivity|]. cbn. now rw IH. Qed.

Lemma erased_context_length Γ : #|erased_context Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma plain_view_noccur t : forall P k n, P ≐1 noccP k n ->
  noccur_plain k n t = on_free_vars P (plain_view t).
Proof.
  induction t using term_forall_list_ind; intros P k nn e; cbn.
  all: try reflexivity.
  1: now rw (e n) /noccP.
  all: try solve [rw forallb_map; eapply All_forallb_eq_forallb; [exact X|]; intros x ih; now apply ih].
  - rw (IHt1 P k nn e) (IHt2 (shiftnP 1 P) (S k) nn (noccP_shift 1 P k nn e)). reflexivity.
  - rw (IHt1 P k nn e) (IHt3 (shiftnP 1 P) (S k) nn (noccP_shift 1 P k nn e)). reflexivity.
  - rw (IHt1 P k nn e) (IHt2 P k nn e) (IHt3 (shiftnP 1 P) (S k) nn (noccP_shift 1 P k nn e)). cbn.
    destruct (on_free_vars P (plain_view t1)), (on_free_vars P (plain_view t2)),
      (on_free_vars (shiftnP 1 P) (plain_view t3)); reflexivity.
  - rw (IHt3 P k nn e) (IHt4 P k nn e). reflexivity.
  - destruct X as (hpars & _ & _ & hret).
    rw andb_true_r erased_context_length erased_context_test (IHt P k nn e)
      (hret (shiftnP (List.length (pcontext p)) P) (List.length (pcontext p) + k)%nat nn (noccP_shift _ P k nn e)).
    assert (pe : forallb (noccur_plain k nn) (pparams p) = forallb (on_free_vars P) (map plain_view (pparams p)))
      by (rw forallb_map; eapply All_forallb_eq_forallb; [exact hpars|]; intros x ih; now apply ih).
    assert (be : forallb (fun b : branch term => noccur_plain (#|bcontext b| + k) nn (bbody b)) l =
      forallb (fun br : branch term => test_context_k (fun k0 : nat => on_free_vars (closedP k0 xpredT))
        #|map plain_view (pparams p)| (bcontext br) && on_free_vars (shiftnP #|bcontext br| P) (bbody br))
        (map (fun b : branch term => {| bcontext := erased_context (bcontext b); bbody := plain_view (bbody b) |}) l)).
    { rw forallb_map. eapply All_forallb_eq_forallb; [exact X0|]. intros x [_ ih]. cbn.
      rw erased_context_test erased_context_length. now apply ih, noccP_shift. }
    rw pe be. destruct (forallb _ (map plain_view _)), (on_free_vars (shiftnP _ P) _),
      (on_free_vars P (plain_view t)), (forallb _ (map _ l)); reflexivity.
  - now apply IHt.
  - rw forallb_map length_map. eapply All_forallb_eq_forallb; [exact X|].
    intros [? ? ? ? ?] [ih1 ih2]; cbn in *. unfold test_def; cbn.
    rw (ih1 P k nn e) (ih2 _ _ nn (noccP_shift _ P k nn e)). reflexivity.
  - rw forallb_map length_map. eapply All_forallb_eq_forallb; [exact X|].
    intros [? ? ? ? ?] [ih1 ih2]; cbn in *. unfold test_def; cbn.
    rw (ih1 P k nn e) (ih2 _ _ nn (noccP_shift _ P k nn e)). reflexivity.
  - destruct p as [? []]; cbn in *; try reflexivity; intuition auto.
    rw (a0 P k nn e) (a1 P k nn e) forallb_map. f_equal. f_equal.
    eapply All_forallb_eq_forallb; [exact b0|]. intros y ih. now apply ih.
  - cbn. now apply IHt.
  - now apply IHt2.
Qed.

Lemma plain_view_lift t n k :
  plain_view (lift n k t) = lift n k (plain_view t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma plain_view_subst t σ k :
  plain_view (subst σ k t) = subst (map plain_view σ) k (plain_view t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; try (repeat progress (f_equal; solve_all)).
  destruct (Nat.leb k n); cbn; [|reflexivity].
  rw nth_error_map. destruct (nth_error σ (n - k)); cbn; [now rw plain_view_lift|reflexivity].
Qed.

Lemma plain_view_instance u t :
  plain_view t@[u] = (plain_view t)@[u].
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; try (repeat progress (f_equal; solve_all)).
  all: rw closedu_subst_instance_level_expr; reflexivity.
Qed.

(** Erasing annotations does not add free variables. *)
Lemma plain_view_on_free_vars P t :
  on_free_vars P t -> on_free_vars P (plain_view t).
Proof.
  induction t in P |- * using term_forall_list_ind; cbn; auto; intros H;
    rw ?forallb_map ?length_map; repeat (move/andP: H => [H ?]).
  all: rw ?erased_context_test ?erased_context_length /=; rw ?andb_true_r ?erased_context_test /=.
  all: rw ?erased_context_length; try solve [solve_all; rtoProp; intuition eauto].
  - destruct X as (hpars & _ & _ & hret).
    match goal with h : is_true [&& _, _, _ & _] |- _ => move/and4P: h => [hr _ hc hb] end.
    apply/and4P; split; [solve_all|now apply hret|now apply IHt|].
    solve_all; [apply erased_context_test|rw erased_context_length; now apply b0].
  - solve_all. unfold test_def in *; cbn in *; rtoProp. split; eauto.
  - solve_all. unfold test_def in *; cbn in *; rtoProp. split; eauto.
Qed.

Definition plain_annot (a : app_annot) : app_annot :=
  mk_app_annot {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0
    (tSort Sort.type0) (tSort Sort.type0) (plain_view a.(aa_arg)).

Lemma plain_view_mkApps f args :
  plain_view (mkApps f args) = mkApps (plain_view f) (map plain_annot args).
Proof. induction args in f |- *; [reflexivity|]. cbn. rw IHargs. reflexivity. Qed.

Definition plain_def : def sort term -> def sort term :=
  map_def_su (fun _ : sort => Sort.type0) plain_view plain_view.

Lemma plain_view_fix_subst m :
  map plain_view (fix_subst m) = fix_subst (map plain_def m).
Proof.
  unfold fix_subst. rw length_map. generalize #|m| as n.
  induction n; [reflexivity|]. cbn. now rw IHn.
Qed.

Lemma plain_view_cofix_subst m :
  map plain_view (cofix_subst m) = cofix_subst (map plain_def m).
Proof.
  unfold cofix_subst. rw length_map. generalize #|m| as n.
  induction n; [reflexivity|]. cbn. now rw IHn.
Qed.

Lemma plain_view_unfold_fix m idx narg fn :
  unfold_fix m idx = Some (narg, fn) -> unfold_fix (map plain_def m) idx = Some (narg, plain_view fn).
Proof.
  unfold unfold_fix. rw nth_error_map.
  destruct (nth_error m idx) as [d|]; cbn; [|discriminate]. intros e; injection e as <- <-.
  now rw plain_view_subst plain_view_fix_subst.
Qed.

Lemma plain_view_unfold_cofix m idx narg fn :
  unfold_cofix m idx = Some (narg, fn) -> unfold_cofix (map plain_def m) idx = Some (narg, plain_view fn).
Proof.
  unfold unfold_cofix. rw nth_error_map.
  destruct (nth_error m idx) as [d|]; cbn; [|discriminate]. intros e; injection e as <- <-.
  now rw plain_view_subst plain_view_cofix_subst.
Qed.

Lemma plain_view_extended_subst Γ k :
  map plain_view (extended_subst Γ k) = extended_subst (plain_view_context Γ) k.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH] in k |- *; [reflexivity| |].
  - cbn. rw IH plain_view_subst plain_view_lift.
    unfold plain_view_context. rw context_assumptions_map !extended_subst_length map_context_length.
    rw IH. reflexivity.
  - cbn. rw IH. reflexivity.
Qed.

Lemma plain_view_expand_lets Γ t :
  plain_view (expand_lets Γ t) = expand_lets (plain_view_context Γ) (plain_view t).
Proof.
  unfold expand_lets, expand_lets_k.
  rw plain_view_subst plain_view_lift plain_view_extended_subst.
  unfold plain_view_context. now rw context_assumptions_map map_context_length.
Qed.

Lemma plain_view_subst_context σ k Γ :
  plain_view_context (subst_context σ k Γ) = subst_context (map plain_view σ) k (plain_view_context Γ).
Proof.
  unfold plain_view_context, subst_context, map_context.
  rw map_fold_context_k -/(map_context _ _) fold_context_k_map.
  apply fold_context_k_ext. intros i t. cbn. apply plain_view_subst.
Qed.

Lemma plain_view_context_instance u Γ :
  plain_view_context Γ@[u] = (plain_view_context Γ)@[u].
Proof.
  rw /plain_view_context. unfold subst_instance; cbn.
  unfold subst_instance_context, map_context, map_context_su. rw !map_map. apply map_ext.
  intros [na [b|] ty]; unfold map_decl, map_decl_su; cbn; now rw ?plain_view_instance.
Qed.

Lemma plain_view_context_closed n Γ :
  test_context_k (fun k => on_free_vars (closedP k xpredT)) n Γ ->
  test_context_k (fun k => on_free_vars (closedP k xpredT)) n (plain_view_context Γ).
Proof.
  induction Γ as [|[na [b|] ty] Γ IH]; [easy| |]; cbn; rw map_context_length;
    move/andP => [h hd]; rw (IH h) /=; unfold test_decl in *; cbn in *.
  - move/andP: hd => [hb ht]. now rw !plain_view_on_free_vars.
  - now apply plain_view_on_free_vars.
Qed.

Lemma plain_view_iota ind mdecl cdecl npar (p : predicate term) args br :
  plain_view (positivity_iota_red ind mdecl cdecl npar p args br) =
  subst (List.rev (List.skipn npar (map plain_view args))) 0
    (expand_lets
      (inst_case_context (map plain_view p.(pparams)) p.(puinst)
        (plain_view_context (cstr_branch_context ind mdecl cdecl)))
      (plain_view br.(bbody))).
Proof.
  unfold positivity_iota_red, pre_case_branch_context_gen, inst_case_context.
  rw plain_view_subst plain_view_expand_lets plain_view_subst_context plain_view_context_instance.
  now rw !map_rev map_skipn.
Qed.

Lemma plain_view_up_at T s' g : plain_view (up_at T s' g) = plain_view g.
Proof. destruct T; reflexivity. Qed.

Section Steps.
Context (Σ : global_env_ext).

Lemma positivity_step_plain_view Γ t u :
  positivity_step Σ Γ t u -> forall P, on_free_vars P (plain_view t) -> on_free_vars P (plain_view u).
Proof.
  induction 1; intros P; cbn [plain_view]; rw ?plain_view_mkApps ?on_free_vars_mkApps; cbn.
  - move/andP => [/andP [_ hb] ha]. rw plain_view_subst.
    apply on_free_vars_subst; cbn; [now rw ha|exact hb].
  - move/and4P => [hb _ ht _]. rw plain_view_subst.
    apply on_free_vars_subst; cbn; [now rw hb|exact ht].
  - intros _. rw plain_view_instance on_free_vars_subst_instance.
    rw -(on_free_vars_ext _ _ _ (shiftnP0 P)). apply closedn_on_free_vars.
    rw closedP_on_free_vars. apply plain_view_on_free_vars. now rw -closedP_on_free_vars.
  - move/and5P => [hpars _ _ hargs hbrs]. rw andb_true_r in hpars.
    rw plain_view_iota. apply on_free_vars_subst.
    { rw forallb_rev -map_skipn forallb_map. rw forallb_map in hargs. now apply forallb_skipn. }
    rw List.length_rev length_skipn length_map e3.
    replace (ci_npar ci + context_assumptions (cstr_args cdecl) - ci_npar ci)%nat
      with (context_assumptions (cstr_args cdecl)) by lia.
    unfold expand_lets. apply on_free_vars_expand_lets_k.
    { rw inst_case_context_assumptions /plain_view_context context_assumptions_map.
      now rw cstr_branch_context_assumptions. }
    { eapply on_free_vars_ctx_inst_case_context; [reflexivity|exact hpars|].
      rw length_map e4. apply plain_view_context_closed.
      now rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars. }
    rw inst_case_context_length /plain_view_context map_context_length cstr_branch_context_length -e5.
    rw forallb_map in hbrs. pose proof (nth_error_forallb e2 hbrs) as hb. cbn in hb.
    move/andP: hb => [_ hb]. now rw erased_context_length in hb.
  - rw !on_free_vars_mkApps. move/andP => [hf ha]. rw ha andb_true_r.
    exact (on_free_vars_unfold_cofix P _ idx narg _ (plain_view_unfold_cofix _ _ _ _ e) hf).
  - rw forallb_map. intros h. eapply nth_error_forallb in h; [exact h|exact e].
  - move/andP => [hf ha]. rw ha andb_true_r.
    exact (on_free_vars_unfold_fix P _ idx narg _ (plain_view_unfold_fix _ _ _ _ e0)
      (hf : on_free_vars P (tFix _ idx))).
  - move/andP => [hf ha]. rw hf /=. rw !map_app !forallb_app /= in ha |- *.
    move/andP: ha => [hpre /andP [ha hsuf]]. rw hpre hsuf /= andb_true_r.
    move/and3P: ha => [_ _ ha]. cbn in ha |- *. now apply IHX.
  - (* pos_up_app: lifts are invisible to [plain_view] *) exact id.
  - exact id.
  - exact id.
  - move/andP => [hf ha]. rw hf /=. rw !map_app !forallb_app /= in ha |- *.
    move/andP: ha => [hpre /andP [ha hsuf]]. rw hpre hsuf /= andb_true_r.
    move: ha. rw /plain_annot e2 /=. exact id.
  - move/andP => [hf ha]. now rw (IHX P hf) ha.
  - move/and5P => [h1 h2 h3 h4 h5]. apply/and5P; split; auto.
  - exact (IHX P).
  - exact (IHX P).
  - (* pos_upA_beta: the pushed lift is invisible to [plain_view] *)
    rw plain_view_up_at. exact id.
  - (* the drops of an arity lift, invisible as well (TO_REVIEW note 101) *) exact id.
  - exact id.
  - exact id.
  - move/andP => [hf ha]. rw hf /=. rw !map_app !forallb_app /= in ha |- *.
    move/andP: ha => [hpre /andP [ha hsuf]]. rw hpre hsuf /= andb_true_r.
    move: ha. rw /plain_annot e2 /=. exact id.
  - exact id.
  - rw plain_view_up_at. exact id.
Qed.

(** Positivity steps never create plain occurrences of a variable range. *)
Lemma positivity_step_noccur Γ t u k n :
  positivity_step Σ Γ t u -> noccur_plain k n t -> noccur_plain k n u.
Proof.
  intros step. rw !(plain_view_noccur _ (noccP k n) k n (fun i => eq_refl)).
  exact (positivity_step_plain_view Γ t u step (noccP k n)).
Qed.

Lemma positivity_reduction_noccur Γ t u k n :
  positivity_reduction Σ Γ t u -> noccur_plain k n t -> noccur_plain k n u.
Proof.
  induction 1; [trivial|]. intros h. apply IHX. exact (positivity_step_noccur Γ _ _ k n p h).
Qed.
End Steps.
