(* Distributed under the terms of the MIT license. *)
(* Syntactic renaming lemmas for contexts, case data, and generated
   projections. Typing and typed conversion are transported in
   [PCUICRenameTyp]. Longer notes: [proof-commentary.md#pcuicrenameconv]. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICPrimitive PCUICAst PCUICOnOne PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst
  PCUICGlobalEnv PCUICClosed PCUICEquality PCUICRenameDef PCUICWeakeningEnvConv
  PCUICSigmaCalculus PCUICClosed PCUICOnFreeVars
  PCUICClosedConv PCUICViews
  PCUICCumulativitySpec PCUICOnFreeVarsConv.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
Set Equations With UIP.

(** * Type preservation for σ-calculus operations *)

Open Scope sigma_scope.
Set Keyed Unification.

Set Default Goal Selector "!".

(* [isConstruct_app] is a test on the HEAD CONSTRUCTOR of the term, since a
   constructor node is fully applied and no longer hides under a spine, so
   renaming cannot change it. *)
Lemma isConstruct_app_rename r t :
  isConstruct_app t = isConstruct_app (rename r t).
Proof. destruct t => //. Qed.

Lemma is_constructor_rename x l r : is_constructor x l = is_constructor x (map (rename r) l).
Proof.
  rw /is_constructor nth_error_map.
  elim: nth_error_spec => //.
  move=> n hnth xl /=.
  now apply isConstruct_app_rename.
Qed.

Lemma isFixLambda_app_rename r t : ~~ isFixLambda_app t -> ~~ isFixLambda_app (rename r t).
Proof.
  induction t; simpl; auto.
  (* an application's FUNCTION is its sixth field *)
  destruct t3; simpl in *; auto.
Qed.

Lemma construct_cofix_rename r t : discr_construct_cofix t -> discr_construct_cofix (rename r t).
Proof.
  destruct t; simpl; try congruence.
Qed.

(* A spine is a list of ANNOTATIONS, each of which carries a domain, a codomain
   under one binder, and an argument: what a renaming maps over it is
   [map_annot_shift rename shiftn]. *)
Lemma rename_mkApps :
  forall f t l,
    rename f (mkApps t l) = mkApps (rename f t) (map (map_annot_shift rename shiftn f) l).
Proof.
  intros f t l. induction l in t |- * => //=.
Qed.

Lemma decompose_app_rec_rename r t l :
  forall hd args,
  decompose_app_rec t l = (hd, args) ->
  decompose_app_rec (rename r t) (map (map_annot_shift rename shiftn r) l)
  = (rename r hd, map (map_annot_shift rename shiftn r) args).
Proof.
  (* [args'] rather than [args]: a saturated node's own arguments take that
     name in the goals its case produces. *)
  induction t in l |- *; simpl; try intros hd args' [= <- <-]; auto.
  now apply IHt3.
Qed.

Lemma decompose_app_rename {r t hd args} :
  decompose_app t = (hd, args) ->
  decompose_app (rename r t) = (rename r hd, map (map_annot_shift rename shiftn r) args).
Proof. apply decompose_app_rec_rename. Qed.

Lemma rename_subst_instance :
  forall u t f,
    rename f (subst_instance u t) = subst_instance u (rename f t).
Proof.
  intros u t f.
  rw /subst_instance /=.
  (* Every node commutes field by field, so one [f_equal] and [solve_all] serve
     for all of them; only the predicate and a branch need their maps unfolded
     first. *)
  induction t in f |- * using term_forall_list_ind; simpl; f_equal; auto; solve_all.
  1: rw /rename_predicate /map_predicate /=; f_equal; solve_all.
  1: rw /rename_branch /map_branch /=; f_equal; solve_all.
  (* A definition's sort moves under the instance and renaming leaves it
     alone. *)
  1-2: rw /map_def_su /map_def /=; f_equal; auto.
Qed.

Lemma rename_context_snoc0 :
  forall f Γ d,
    rename_context f (d :: Γ) =
    rename_context f Γ ,, rename_decl (shiftn #|Γ| f) d.
Proof.
  intros f Γ d.
  unfold rename_context. now rw fold_context_k_snoc0.
Qed.
#[global]
Hint Rewrite rename_context_snoc0 : sigma.

Lemma rename_context_snoc r Γ d : rename_context r (Γ ,, d) = rename_context r Γ ,, map_decl (rename (shiftn #|Γ| r)) d.
Proof.
  unfold snoc. apply rename_context_snoc0.
Qed.
#[global]
Hint Rewrite rename_context_snoc : sigma.

Lemma rename_context_alt r Γ :
  rename_context r Γ =
  mapi (fun k' d => map_decl (rename (shiftn (Nat.pred #|Γ| - k') r)) d) Γ.
Proof.
  unfold rename_context. apply: fold_context_k_alt.
Qed.


Lemma rename_context_telescope r Γ : List.rev (rename_context r Γ) = rename_telescope r (List.rev Γ).
Proof.
  rw !rename_context_alt /rename_telescope.
  rw mapi_rev.
  f_equal. apply mapi_ext => k' d.
  apply map_decl_ext => t. lia_f_equal.
Qed.

Lemma rename_subst0 :
  forall f l t,
    rename f (subst0 l t) =
    subst0 (map (rename f) l) (rename (shiftn #|l| f) t).
Proof.
  intros f l t.
  autorewrite with sigma.
  eapply inst_ext.
  now rw -ren_shiftn up_Upn Upn_comp; len.
Qed.

Lemma rename_subst10 :
  forall f t u,
    rename f (t{ 0 := u }) = (rename (shiftn 1 f) t){ 0 := rename f u }.
Proof.
  intros f t u.
  eapply rename_subst0.
Qed.

Lemma rename_context_nth_error :
  forall f Γ i decl,
    nth_error Γ i = Some decl ->
    nth_error (rename_context f Γ) i =
    Some (rename_decl (shiftn (#|Γ| - S i) f) decl).
Proof.
  intros f Γ i decl h.
  induction Γ in f, i, decl, h |- *.
  - destruct i. all: discriminate.
  - destruct i.
    + simpl in h. inversion h. subst. clear h.
      rw rename_context_snoc0. simpl.
      f_equal. f_equal. f_equal. lia.
    + simpl in h. rw rename_context_snoc0. simpl.
      eapply IHΓ. eassumption.
Qed.

Lemma rename_context_decl_body :
  forall f Γ i body,
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    option_map decl_body (nth_error (rename_context f Γ) i) =
    Some (Some (rename (shiftn (#|Γ| - S i) f) body)).
Proof.
  intros f Γ i body h.
  destruct (nth_error Γ i) eqn: e. 2: discriminate.
  simpl in h.
  eapply rename_context_nth_error with (f := f) in e. rw e. simpl.
  destruct c as [na bo ty]. simpl in h. inversion h. subst.
  simpl. reflexivity.
Qed.

(* A definition of a mutual block records the sort of its type, and the
   declaration [fix_context] makes records it too. *)
Lemma map_vass_map_def g l r :
  (mapi (fun i (d : def sort term) => vass (dname d) (dsort d) (lift0 i (dtype d)))
        (map (map_def (rename r) g) l)) =
  (mapi (fun i d => map_decl (rename (shiftn i r)) d)
        (mapi (fun i (d : def sort term) => vass (dname d) (dsort d) (lift0 i (dtype d))) l)).
Proof.
  rw mapi_mapi mapi_map. apply mapi_ext.
  intros. unfold map_decl, vass; simpl; f_equal.
  sigma. rw -Upn_ren. now rw shiftn_Upn.
Qed.

Lemma rename_fix_context r :
  forall (mfix : list (def sort term)),
    fix_context (map (map_def (rename r) (rename (shiftn #|mfix| r))) mfix) =
    rename_context r (fix_context mfix).
Proof.
  intros mfix. unfold fix_context.
  rw map_vass_map_def rev_mapi.
  fold (fix_context mfix).
  rw (rename_context_alt r (fix_context mfix)).
  unfold map_decl. now rw mapi_length fix_context_length.
Qed.

Section Renaming.

Context `{cf : checker_flags}.

Lemma eq_term_upto_univ_rename Σ cmp_universe cmp_sort pb napp u v f :
    eq_term_upto_univ_napp Σ cmp_universe cmp_sort pb napp u v ->
    eq_term_upto_univ_napp Σ cmp_universe cmp_sort pb napp (rename f u) (rename f v).
Proof using Type.
  intros h.
  induction u in v, napp, pb, f, h |- * using term_forall_list_ind.
  all: dependent destruction h.
  all: try solve [
    simpl ; constructor ; eauto
  ].
  - simpl. constructor.
    induction X in a, args' |- *.
    + inversion a. constructor.
    + inversion a. subst. simpl. constructor.
      all: eauto.
  (* The two saturated nodes: their variance is compared at the length of their
     OWN arguments, which renaming does not change, and the arguments are
     compared pairwise. *)
  - simpl. constructor.
    + rw length_map. assumption.
    + solve_all.
  - simpl. constructor.
    + rw length_map. assumption.
    + solve_all.
  - simpl. constructor. all: eauto.
    * rw /rename_predicate.
      destruct X; destruct e as [? [? [? [ectx ?]]]].
      (* the predicate records its sort, so the context equality has moved one
         component down *)
      rw (All2_length p1.1). red.
      intuition auto; simpl; solve_all.
    * red in X0. unfold eq_branches, eq_branch in *. solve_all.
      rw -(All2_length a2).
      now eapply b1.
  (* A projection carries the parameters of its scrutinee's type. *)
  - simpl. constructor; eauto. solve_all.
  - simpl. constructor. unfold eq_mfixpoint in *.
    apply All2_length in e as eq. rewrite <- eq.
    generalize #|m|. intro k.
    solve_all.
  - simpl. constructor. unfold eq_mfixpoint in *.
    apply All2_length in e as eq. rewrite <- eq.
    generalize #|m|. intro k.
    solve_all.
  - simpl. constructor.
    eapply onPrims_map_prop; tea. cbn; intuition eauto.
Qed.

Lemma urenaming_impl :
  forall (P P' : nat -> bool) Γ Δ f,
    (forall i, P' i -> P i) ->
    urenaming P Δ Γ f ->
    urenaming P' Δ Γ f.
Proof using Type.
  intros P P' Γ Δ f hP h.
  intros i decl p e.
  specialize (h i decl (hP _ p) e) as [decl' [h1 [h2 h3]]].
  exists decl'. split ; [| split ]; eauto.
Qed.

Lemma inst_closed σ k t : closedn k t -> t.[⇑^k σ] = t.
Proof using Type.
  intros Hs.
  induction t in σ, k, Hs |- * using term_forall_list_ind; intros; sigma;
    simpl in *;
    rewrite -> ?map_map_compose, ?compose_on_snd, ?compose_map_def, ?map_branch_map_branch,
      ?length_map, ?Nat.add_assoc in *;
      unfold test_def, map_branch, test_branch_k, test_predicate_k in *; simpl in *; eauto with all;
    simpl closed in *; repeat (rtoProp; f_equal; solve_all); try change_Sk.

  - revert Hs.
    unfold Upn.
    elim (Nat.ltb_spec n k) => //; intros; simpl in *.
    now apply subst_idsn_consn_lt.
  (* One goal per field an annotated node puts under its binder: a product's
     codomain, a lambda's codomain and body, a let's body and its body's type,
     and an application's codomain.  The same step serves for all six, so it is
     matched rather than named. *)
  - match goal with
    | ih : forall σ k, _ -> ?u.[_] = ?u |- ?u.[⇑ (⇑^k σ)] = ?u =>
      specialize (ih σ (S k) ltac:(assumption)); rw -{2}ih; now sigma
    end.
  - match goal with
    | ih : forall σ k, _ -> ?u.[_] = ?u |- ?u.[⇑ (⇑^k σ)] = ?u =>
      specialize (ih σ (S k) ltac:(assumption)); rw -{2}ih; now sigma
    end.
  - match goal with
    | ih : forall σ k, _ -> ?u.[_] = ?u |- ?u.[⇑ (⇑^k σ)] = ?u =>
      specialize (ih σ (S k) ltac:(assumption)); rw -{2}ih; now sigma
    end.
  - match goal with
    | ih : forall σ k, _ -> ?u.[_] = ?u |- ?u.[⇑ (⇑^k σ)] = ?u =>
      specialize (ih σ (S k) ltac:(assumption)); rw -{2}ih; now sigma
    end.
  - match goal with
    | ih : forall σ k, _ -> ?u.[_] = ?u |- ?u.[⇑ (⇑^k σ)] = ?u =>
      specialize (ih σ (S k) ltac:(assumption)); rw -{2}ih; now sigma
    end.
  - match goal with
    | ih : forall σ k, _ -> ?u.[_] = ?u |- ?u.[⇑ (⇑^k σ)] = ?u =>
      specialize (ih σ (S k) ltac:(assumption)); rw -{2}ih; now sigma
    end.
  - eapply map_predicate_shift_id_spec.
    * solve_all.
    * solve_all.
    * solve_all.
    * setoid_rewrite up_Upn; setoid_rewrite <- Upn_Upn.
      fold (shiftf (fun k => inst (⇑^k σ)) k). simpl; solve_all.
  - rtoProp.
    match goal with h : forall σ k, _ -> _ = bbody x |- _ =>
      specialize (h σ (#|bcontext x| + k) ltac:(assumption)); revert h end.
    now sigma.
  - rtoProp. specialize (b0 σ (#|m| + k) H0).
    revert b0. now sigma.
  - rw -Upn_Upn. eauto.
Qed.

Lemma rename_closedn :
  forall f n t,
    closedn n t ->
    rename (shiftn n f) t = t.
Proof using Type.
  intros f n t e.
  autorewrite with sigma.
  erewrite <- inst_closed with (σ := ren f) by eassumption.
  eapply inst_ext. intro i.
  unfold ren, shiftn, Upn, subst_consn, subst_compose, shift, shiftk.
  rw idsn_length.
  destruct (Nat.ltb_spec i n).
  - rw nth_error_idsn_Some. all: auto.
  - rw nth_error_idsn_None. 1: lia.
    simpl. reflexivity.
Qed.

Lemma rename_closed :
  forall f t,
    closed t ->
    rename f t = t.
Proof using Type.
  intros f t h.
  replace (rename f t) with (rename (shiftn 0 f) t).
  - apply rename_closedn. assumption.
  - now sigma.
Qed.

Lemma rename_closed_decl k f (d : context_decl) :
  closed_decl k d -> map_decl (rename (shiftn k f)) d = d.
Proof using Type.
  rw /map_decl.
  destruct d as [? [] ? ?] => /=.
  - move/andP=> [] clt clty.
    rw !rename_closedn //.
  - move=> clt. rw !rename_closedn //.
Qed.

Lemma rename_closedn_ctx f n Γ :
  closedn_ctx n Γ ->
  rename_context (shiftn n f) Γ = Γ.
Proof using Type.
  rw test_context_k_eq /rename_context.
  apply alli_fold_context_k.
  intros. rw shiftn_add.
  intros. apply rename_closed_decl.
  now rw Nat.add_comm.
Qed.

Lemma rename_closedn_terms f n ts :
  forallb (closedn n) ts -> map (rename (shiftn n f)) ts = ts.
Proof using Type.
  solve_all. now apply rename_closedn.
Qed.

Lemma rename_closed_extended_subst f Γ :
  closed_ctx Γ ->
  map (rename (shiftn (context_assumptions Γ) f)) (extended_subst Γ 0) = extended_subst Γ 0.
Proof using Type.
  intros cl. apply rename_closedn_terms.
  now apply (closedn_extended_subst_gen Γ 0 0).
Qed.

Arguments Nat.sub !_ !_.

(* A declaration records the sort of its type, which a renaming leaves alone. *)
Lemma urenaming_vass :
  forall P Γ Δ na s A f,
    urenaming P Γ Δ f ->
    urenaming (shiftnP 1 P) (Γ ,, vass na s A) (Δ ,, vass na s (rename f A)) (shiftn 1 f).
Proof using Type.
  intros P Γ Δ na s A f h. unfold urenaming in *.
  intros [|i] decl hP e.
  - simpl in e. inversion e. subst. clear e.
    simpl. eexists. split. 1: reflexivity.
    repeat split.
    now sigma.
  - simpl in e. simpl.
    replace (i - 0) with i by lia.
    eapply h in e as [decl' [? [? [h1 h2]]]].
    2:{ unfold shiftnP in hP. simpl in hP. now rw Nat.sub_0_r in hP. }
    eexists. split. 1: eassumption.
    repeat split.
    + tas.
    + setoid_rewrite shiftn_1_S.
      rw -rename_compose h1.
      now sigma.
    + move: h2.
      destruct (decl_body decl) => /= //; destruct (decl_body decl') => /= //.
      setoid_rewrite shiftn_1_S => [=] h2.
      now rw -rename_compose h2; sigma.
Qed.


Lemma urenaming_vdef :
  forall P Γ Δ na s b B f,
    urenaming P Γ Δ f ->
    urenaming (shiftnP 1 P) (Γ ,, vdef na s b B)
      (Δ ,, vdef na s (rename f b) (rename f B)) (shiftn 1 f).
Proof using Type.
  intros P Γ Δ na s b B f h. unfold urenaming in *.
  intros [|i] decl hP e.
  - simpl in e. inversion e. subst. clear e.
    simpl. eexists. split. 1: reflexivity.
    repeat split.
    + now sigma.
    + simpl. now sigma.
  - simpl in e. simpl.
    replace (i - 0) with i by lia.
    eapply h in e as [decl' [? [? [h1 h2]]]].
    2:{ rw /shiftnP /= Nat.sub_0_r // in hP. }
    eexists. split. 1: eassumption.
    repeat split => //.
    + setoid_rewrite shiftn_1_S.
      rw -rename_compose h1.
      now sigma.
    + move: h2.
      destruct (decl_body decl) => /= //; destruct (decl_body decl') => /= //.
      setoid_rewrite shiftn_1_S => [=] h2.
      now rw -rename_compose h2; sigma.
Qed.

Lemma urenaming_ext :
  forall P P' Γ Δ f g,
    P ≐1 P' ->
    f ≐1 g ->
    urenaming P Δ Γ f ->
    urenaming P' Δ Γ g.
Proof using Type.
  intros P P' Γ Δ f g hP hfg h.
  intros i decl p e.
  rewrite <-hP in p.
  specialize (h i decl p e) as [decl' [? [h1 [h2 h3]]]].
  exists decl'. repeat split => //.
  - rewrite <- (hfg i). assumption.
  - rewrite <- (hfg i). rewrite <- h2.
    eapply rename_ext. intros j. symmetry. apply hfg.
  - move: h3. destruct (decl_body decl) => /= //.
    rw /rshiftk.
    destruct (decl_body decl') => /= //.
    intros [=]; f_equal.
    now setoid_rewrite <- (hfg _).
Qed.

Lemma renaming_extP P P' Σ Γ Δ f :
  P ≐1 P' ->
  renaming P Σ Γ Δ f -> renaming P' Σ Γ Δ f.
Proof using Type.
  intros hP; rw /renaming.
  intros []; split; eauto.
  eapply urenaming_ext; eauto. reflexivity.
Qed.

Lemma urenaming_context :
  forall P Γ Δ Ξ f,
    urenaming P Γ Δ f ->
    urenaming (shiftnP #|Ξ| P) (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof using Type.
  intros P Γ Δ Ξ f h.
  induction Ξ as [| [na [bo|] ty] Ξ ih] in Γ, Δ, f, h |- *.
  - simpl. eapply urenaming_ext. 3: eassumption.
    * now rw shiftnP0.
    * intros []. all: reflexivity.
  - simpl. rw rename_context_snoc.
    rw app_context_cons. simpl. unfold rename_decl. unfold map_decl. simpl.
    eapply urenaming_ext.
    3:{ eapply urenaming_vdef; tea. eapply ih; assumption. }
    * now rw shiftnP_add.
    * now rw shiftn_add.
  - simpl. rw rename_context_snoc.
    rw app_context_cons. simpl. unfold rename_decl. unfold map_decl. simpl.
    eapply urenaming_ext.
    3:{eapply urenaming_vass; tea. eapply ih; assumption. }
    * now rw shiftnP_add.
    * now rw shiftn_add.
Qed.

Definition rename_branch := (map_branch_shift rename shiftn).

(* TODO MOVE *)
Lemma isLambda_rename :
  forall t f,
    isLambda t ->
    isLambda (rename f t).
Proof using Type.
  intros t f h.
  destruct t.
  all: try discriminate.
  simpl. reflexivity.
Qed.

(* TODO MOVE *)
Lemma rename_unfold_fix :
  forall mfix idx narg fn f,
    unfold_fix mfix idx = Some (narg, fn) ->
    unfold_fix (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix) idx
    = Some (narg, rename f fn).
Proof using Type.
  intros mfix idx narg fn f h.
  unfold unfold_fix in *. rw nth_error_map.
  case_eq (nth_error mfix idx).
  2: intro neq ; rw neq in h ; discriminate.
  intros d e. rw e in h.
  inversion h. clear h.
  simpl.
  f_equal. f_equal.
  rw rename_subst0. rw fix_subst_length.
  f_equal.
  unfold fix_subst. rw length_map.
  generalize #|mfix| at 2 3. intro n.
  induction n.
  - reflexivity.
  - simpl.
    f_equal. rw IHn. reflexivity.
Qed.

(* TODO MOVE *)
Lemma rename_unfold_cofix :
  forall mfix idx narg fn f,
    unfold_cofix mfix idx = Some (narg, fn) ->
    unfold_cofix (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix) idx
    = Some (narg, rename f fn).
Proof using Type.
  intros mfix idx narg fn f h.
  unfold unfold_cofix in *. rw nth_error_map.
  case_eq (nth_error mfix idx).
  2: intro neq ; rw neq in h ; discriminate.
  intros d e. rw e in h.
  inversion h.
  simpl. f_equal. f_equal.
  rw rename_subst0. rw cofix_subst_length.
  f_equal.
  unfold cofix_subst. rw length_map.
  generalize #|mfix| at 2 3. intro n.
  induction n.
  - reflexivity.
  - simpl.
    f_equal. rw IHn. reflexivity.
Qed.

(* A constructor's type is CLOSED and names its block, so nothing is mapped
   over the block's inductives any more: only the parameters' length is
   needed. *)
Definition rename_constructor_body mdecl f c :=
  map_constructor_body #|mdecl.(ind_params)| (fun k => rename (shiftn k f)) c.

(* TODO move *)
Lemma map2_set_binder_name_fold bctx f Γ :
  #|bctx| = #|Γ| ->
  map2 set_binder_name bctx (fold_context_k f Γ) =
  fold_context_k f (map2 set_binder_name bctx Γ).
Proof using Type.
  intros hl.
  rw !fold_context_k_alt mapi_map2 -{1}(map_id bctx).
  rw -mapi_cst_map map2_mapi.
  rw map2_length; len => //.
  eapply map2i_ext => i x y.
  rw hl.
  destruct y; reflexivity.
Qed.

Lemma rename_subst :
  forall f s n t,
    rename (shiftn n f) (subst s n t) =
    subst (map (rename f) s) n (rename (shiftn n (shiftn #|s| f)) t).
Proof using Type.
  intros f s n t.
  autorewrite with sigma.
  eapply inst_ext. intro i. unfold Upn.
  unfold ren, subst_consn, shiftn, subst_compose. simpl.
  rw nth_error_map.
  destruct (Nat.ltb_spec i n).
  - rw idsn_lt //. simpl.
    destruct (Nat.ltb_spec i n) => //. lia.
  - rw nth_error_idsn_None //.
    destruct (Nat.ltb_spec (i - n) #|s|).
    * rw nth_error_idsn_None //; try lia.
      len.
      replace (n + (i - n) - n) with (i - n) by lia.
      destruct nth_error eqn:hnth => /=.
      ** sigma. apply inst_ext.
        intros k. cbn.
        replace (match n with 0 => false | S m' => n + k <=? m' end)
          with (n + k <? n) by reflexivity.
        destruct (Nat.ltb_spec (n + k) n); [lia|].
        eapply nth_error_Some_length in hnth.
        unfold shiftk. lia_f_equal.
      ** eapply nth_error_None in hnth. lia.
    * len.
      replace (n + (#|s| + f (i - n - #|s|)) - n) with
        (#|s| + f (i - n - #|s|)) by lia.
      rw nth_error_idsn_None; try lia.
      destruct nth_error eqn:hnth.
      ** eapply nth_error_Some_length in hnth. lia.
      ** simpl.
        eapply nth_error_None in hnth.
        destruct nth_error eqn:hnth'.
        + eapply nth_error_Some_length in hnth'. lia.
        + simpl. unfold shiftk.
          (* the test the [tRel] case of [inst] produces is a [match] on the
             shift, as in the branch above *)
          replace (match n with 0 => false | S m' => n + (i - n - #|s|) <=? m' end)
            with (n + (i - n - #|s|) <? n) by reflexivity.
          destruct (Nat.ltb_spec (n + (i - n - #|s|)) n); [lia|].
          lia_f_equal.
          assert (n + (i - n - #|s|) - n = (i - n - #|s|)) as -> by lia.
          lia.
Qed.

Lemma rename_context_subst f s Γ :
  rename_context f (subst_context s 0 Γ) =
  subst_context (map (rename f) s) 0 (rename_context (shiftn #|s| f) Γ).
Proof using Type.
  rw !rename_context_alt !subst_context_alt.
  rw !mapi_mapi. apply mapi_ext => i x.
  rw /subst_decl !compose_map_decl.
  apply map_decl_ext => t.
  len.
  generalize (Nat.pred #|Γ| - i).
  intros.
  now rw rename_subst.
Qed.

Lemma rename_shiftnk :
  forall f n k t,
    rename (shiftn (n + k) f) (lift n k t) = lift n k (rename (shiftn k f) t).
Proof using Type.
  intros f n k t.
  rw !lift_rename.
  autorewrite with sigma.
  rw - !Upn_ren. sigma.
  rw Upn_compose.
  rw -Upn_Upn Nat.add_comm Upn_Upn Upn_compose.
  now rw shiftn_Upn.
Qed.

Lemma rename_context_lift f n k Γ :
  rename_context (shiftn (n + k) f) (lift_context n k Γ) =
  lift_context n k (rename_context (shiftn k f) Γ).
Proof using Type.
  rw !rename_context_alt !lift_context_alt.
  rw !mapi_mapi. apply mapi_ext => i x.
  rw /lift_decl !compose_map_decl.
  apply map_decl_ext => t; len.
  generalize (Nat.pred #|Γ| - i).
  intros.
  rw shiftn_add.
  rw (Nat.add_comm n k) Nat.add_assoc Nat.add_comm.
  now rw rename_shiftnk shiftn_add.
Qed.

(* [rename_inds] is DELETED: [inds] is gone with the substitution of a block's
   inductives, since a constructor's type is closed and names its block. *)


End Renaming.

#[global] Instance rename_context_ext : Proper (`≐1` ==> Logic.eq ==> Logic.eq) rename_context.
Proof.
  intros f g Hfg x y ->.
  apply fold_context_k_ext => i t.
  now rw Hfg.
Qed.


Section Renaming2.

Context `{cf : checker_flags}.


Lemma rename_context_subst_instance f u Γ :
  rename_context f (subst_instance u Γ) =
  subst_instance u (rename_context f Γ).
Proof using Type. unfold rename_context.
  (* A declaration records a SORT, so substituting an instance in a context maps
     the sorts too ([map_context_su]) and the generic fold/map interchange
     lemmas, which are about [map_context], no longer apply. *)
  rw /subst_instance /subst_instance_context /map_context_su.
  rw !fold_context_k_alt map_mapi mapi_map.
  apply mapi_ext => i d. len.
  rw /map_decl /map_decl_su /=. f_equal.
  - destruct (decl_body d) => //=. now rw rename_subst_instance.
  - now rw rename_subst_instance.
Qed.

Lemma rename_context_subst_k f s k Γ :
  rename_context (shiftn k f) (subst_context s k Γ) =
  subst_context (map (rename f) s) k (rename_context (shiftn (k + #|s|) f) Γ).
Proof using Type.
  rw /rename_context /subst_context.
  rw !fold_context_k_compose.
  apply fold_context_k_ext => i t.
  rw shiftn_add.
  now rw rename_subst !shiftn_add Nat.add_assoc.
Qed.

(* The arguments are renamed under the PARAMETERS alone: the block's inductives
   are no longer substituted away. *)
Lemma rename_cstr_args mdecl f cdecl :
  cstr_args (rename_constructor_body mdecl f cdecl) =
  rename_context (shiftn #|mdecl.(ind_params)| f) (cstr_args cdecl).
Proof using Type.
  simpl. unfold rename_context.
  apply fold_context_k_ext => i t.
  now rw shiftn_add Nat.add_comm.
Qed.

Lemma rename_reln f ctx n acc :
  forallb (closedn (n + #|ctx|)) acc ->
  map (rename (shiftn (n + #|ctx|) f)) (reln acc n ctx) =
  reln acc n ctx.
Proof using Type.
  induction ctx in n, acc |- *; simpl; auto.
  - intros clacc. solve_all. now rw rename_closedn.
  - intros clacc.
    destruct a as [? [] ?].
    * rw Nat.add_succ_r.
      change (S (n + #|ctx|)) with (S n + #|ctx|).
      rw Nat.add_1_r IHctx // /= -Nat.add_succ_r //.
    * rw Nat.add_succ_r Nat.add_1_r. rw (IHctx (S n)) /= // -Nat.add_succ_r //.
      simpl. rw clacc andb_true_r.
      eapply Nat.ltb_lt. lia.
Qed.

Lemma rename_to_extended_list f ctx :
  map (rename (shiftn #|ctx| f)) (to_extended_list ctx) = to_extended_list ctx.
Proof using Type.
  unfold to_extended_list, to_extended_list_k.
  now apply (rename_reln _ _ 0).
Qed.

Lemma to_extended_list_rename f ctx :
  to_extended_list (rename_context f ctx) = to_extended_list ctx.
Proof using Type.
  unfold to_extended_list, to_extended_list_k.
  now rw (reln_fold _ _ 0).
Qed.

Lemma rename_context_set_binder_name f ctx ctx' :
  #|ctx| = #|ctx'| ->
  rename_context f (map2 set_binder_name ctx ctx') =
  map2 set_binder_name ctx (rename_context f ctx').
Proof using Type.
  induction ctx in ctx' |- *; destruct ctx'; simpl; auto.
  rw !rename_context_snoc /= /snoc.
  intros [=]. f_equal; auto.
  rw /set_binder_name /map_decl /=; f_equal.
  - rw map2_length // H0 //.
  - rw map2_length // H0 //.
Qed.

Lemma rename_inst_case_context f pars puinst ctx :
  rename_context f (inst_case_context pars puinst ctx) =
  inst_case_context (map (rename f) pars) puinst
    (rename_context (shiftn #|pars| f) ctx).
Proof using Type.
  rw /inst_case_context.
  now rw rename_context_subst map_rev rename_context_subst_instance; len.
Qed.

Lemma rename_inst_case_context_wf f pars puinst ctx :
  test_context_k (fun k : nat => on_free_vars (closedP k xpredT)) #|pars| ctx ->
  rename_context f (inst_case_context pars puinst ctx) =
    inst_case_context (map (rename f) pars) puinst ctx.
Proof using Type.
  rw test_context_k_closed_on_free_vars_ctx => H.
  rw rename_inst_case_context. f_equal.
  now rw rename_closedn_ctx // closedn_ctx_on_free_vars.
Qed.

Lemma rename_cstr_branch_context f ind mdecl cdecl :
  closed_ctx (ind_params mdecl) ->
  rename_context (shiftn (context_assumptions (ind_params mdecl)) f) (cstr_branch_context ind mdecl cdecl) =
  cstr_branch_context ind mdecl (rename_constructor_body mdecl f cdecl).
Proof using Type.
  intros clctx.
  rw /cstr_branch_context.
  rw /expand_lets_ctx /expand_lets_k_ctx.
  rw rename_context_subst.
  rw rename_closed_extended_subst //. f_equal.
  rw shiftn_add Nat.add_comm. len.
  rw rename_context_lift. f_equal.
  (* What is left is the renaming of the arguments under the parameters, since
     the block's inductives are no longer substituted away. *)
  rw /rename_context. apply fold_context_k_ext => i t.
  now rw shiftn_add Nat.add_comm.
Qed.

Lemma rename_case_branch_context_gen ind mdecl f p bctx cdecl :
  closed_ctx (ind_params mdecl) ->
  #|bctx| = #|cstr_args cdecl| ->
  #|pparams p| = context_assumptions (ind_params mdecl) ->
  rename_context f (case_branch_context ind mdecl p bctx cdecl) =
  case_branch_context ind mdecl (rename_predicate f p) bctx
    (rename_constructor_body mdecl f cdecl).
Proof using Type.
  intros clpars. unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  cbn -[fold_context_k].
  intros hlen hlen'.
  rw rename_context_set_binder_name; len => //. f_equal.
  rw rename_inst_case_context; f_equal.
  rw hlen' rename_cstr_branch_context //.
Qed.

Lemma forget_types_mapi_context (f : nat -> term -> term) (ctx : context) :
  forget_types (mapi_context f ctx) = forget_types ctx.
Proof using Type.
  now rw /forget_types map_mapi_context /= mapi_cst_map.
Qed.

Lemma forget_types_map_context (f : term -> term) (ctx : context) :
  forget_types (map_context f ctx) = forget_types ctx.
Proof using Type.
  now rw /forget_types map_map_compose.
Qed.

Lemma rename_closed_constructor_body mdecl cdecl f :
  closed_constructor_body mdecl cdecl ->
  rename_constructor_body mdecl f cdecl = cdecl.
Proof using Type.
  rw /closed_constructor_body /rename_constructor_body /map_constructor_body.
  move/andP=> [] /andP [] clctx clind clty.
  destruct cdecl; cbn -[fold_context_k] in *; f_equal.
  + move: clctx. rw test_context_k_eq.
    apply alli_fold_context_k => i d cldecl.
    rw rename_closed_decl //.
    red; rw -cldecl; lia_f_equal.
  (* The indices are closed under the parameters and the arguments, at the very
     bound the renaming shifts by, and the stored type is CLOSED. *)
  + solve_all. rw rename_closedn //.
  + now rw rename_closedn.
Qed.

(* An annotated [tLambda] records its codomain, so [mkLambda_or_LetIn] threads
   the body's TYPE and that type's sort along with the body; a renaming leaves
   the sorts alone. *)
Lemma rename_mkLambda_or_LetIn f d T s t :
  rename f (mkLambda_or_LetIn d T s t) =
  mkLambda_or_LetIn (rename_decl f d) (rename (shiftn 1 f) T) s
    (rename (shiftn 1 f) t).
Proof using Type.
  destruct d as [na [] ty ds]; rw /= /mkLambda_or_LetIn /=; f_equal.
Qed.

(* The type the fold threads is built from the declaration and the previous
   type, so a renaming commutes with it, and the sort it carries is unchanged. *)
Lemma rename_type_of_lambda_or_LetIn f d T s :
  type_of_lambda_or_LetIn (rename_decl f d) (rename (shiftn 1 f) T, s)
  = (rename f (type_of_lambda_or_LetIn d (T, s)).1,
     (type_of_lambda_or_LetIn d (T, s)).2).
Proof using Type.
  destruct d as [na [b|] ty ds]; rw /type_of_lambda_or_LetIn /= //.
  now rw rename_subst10.
Qed.

(* [shiftn (S k) f] and [shiftn 1 (shiftn k f)] agree pointwise, which is what
   lets the one-binder lemmas above serve under a context.  It is stated as an
   equation between two renamings rather than used as a pointwise rewrite, since
   rewriting with the pointwise equality itself drags in setoid rewriting and is
   ruinously slow here. *)
Lemma rename_shiftn_S f k t :
  rename (shiftn (S k) f) t = rename (shiftn 1 (shiftn k f)) t.
Proof using Type. symmetry. exact (rename_ext _ _ (shiftn_add 1 k f) t). Qed.

Lemma rename_it_mkLambda_or_LetIn f ctx T s t :
  rename f (it_mkLambda_or_LetIn ctx T s t) =
  it_mkLambda_or_LetIn (rename_context f ctx) (rename (shiftn #|ctx| f) T) s
    (rename (shiftn #|ctx| f) t).
Proof using Type.
  move: T s t.
  induction ctx; simpl => T s t.
  - now rw !shiftn0.
  - change (a :: ctx) with ([a] ++ ctx).
    rw it_mkLambda_or_LetIn_app /= rename_context_snoc0 /snoc /=.
    rw IHctx.
    change (rename_decl (shiftn #|ctx| f) a :: rename_context f ctx)
      with ([rename_decl (shiftn #|ctx| f) a] ++ rename_context f ctx).
    rw it_mkLambda_or_LetIn_app /=.
    (* The two shifts are given explicitly: the repeating form [rw !] of this
       rewrite loops. *)
    rw (rename_shiftn_S f #|ctx| T) (rename_shiftn_S f #|ctx| t).
    rw rename_type_of_lambda_or_LetIn /= rename_mkLambda_or_LetIn //.
Qed.

Lemma rename_mkProd_or_LetIn f d s t :
  rename f (mkProd_or_LetIn d s t) =
  mkProd_or_LetIn (rename_decl f d) s (rename (shiftn 1 f) t).
Proof using Type.
  destruct d as [na [] ty ds]; rw /= /mkProd_or_LetIn /=; f_equal.
Qed.

Lemma rename_it_mkProd_or_LetIn f ctx s t :
  rename f (it_mkProd_or_LetIn ctx s t) =
  it_mkProd_or_LetIn (rename_context f ctx) s (rename (shiftn #|ctx| f) t).
Proof using Type.
  move: s t.
  induction ctx; simpl => s t.
  - now rw shiftn0.
  (* As for the lambdas, the fold is peeled with [it_mkProd_or_LetIn_app]; the
     sort the walk accumulates reads only the declarations' sorts, which a
     renaming leaves alone. *)
  - change (a :: ctx) with ([a] ++ ctx).
    rw it_mkProd_or_LetIn_app /= rename_context_snoc0 /snoc /=.
    rw IHctx.
    change (rename_decl (shiftn #|ctx| f) a :: rename_context f ctx)
      with ([rename_decl (shiftn #|ctx| f) a] ++ rename_context f ctx).
    rw it_mkProd_or_LetIn_app /=.
    rw (rename_shiftn_S f #|ctx| t) rename_mkProd_or_LetIn
      /sort_of_prod_or_LetIn /=.
    destruct (decl_body a) => //.
Qed.

Lemma rename_wf_predicate mdecl idecl f p :
  wf_predicate mdecl idecl p ->
  wf_predicate mdecl idecl (rename_predicate f p).
Proof using Type.
  intros []. split => //. now len.
Qed.

Lemma rename_wf_branch cdecl f br :
  wf_branch cdecl br ->
  wf_branch cdecl (rename_branch f br).
Proof using Type. intros x; exact x. Qed.

Lemma rename_wf_branches cdecl f brs :
  wf_branches cdecl brs ->
  wf_branches cdecl (map (rename_branch f) brs).
Proof using Type.
  unfold wf_branches, wf_branches_gen.
  intros h. solve_all.
Qed.

Lemma rename_compose f f' x : rename f (rename f' x) = rename (f ∘ f') x.
Proof using Type. now rw (rename_compose _ _ _). Qed.

Lemma rename_predicate_set_pparams f p params :
  rename_predicate f (set_pparams p params) =
  set_pparams (rename_predicate f p) (map (rename f) params).
Proof using Type. reflexivity. Qed.

(* Lemma rename_predicate_set_pcontext f p pcontext' :
  #|pcontext'| = #|p.(pcontext)| ->
  rename_predicate f (set_pcontext p pcontext') =
  set_pcontext (rename_predicate f p)
  (mapi_context (fun k => rename (shiftn k f)) pcontext').
Proof. rewrite /rename_predicate /= /set_pcontext. simpl. intros ->. reflexivity. Qed. *)

Lemma rename_predicate_set_preturn f p pret :
  rename_predicate f (set_preturn p pret) =
  set_preturn (rename_predicate f p) (rename (shiftn #|pcontext p| f) pret).
Proof using Type. reflexivity. Qed.

Lemma rename_extended_subst f Γ :
  map (rename (shiftn (context_assumptions Γ) f)) (extended_subst Γ 0) = extended_subst (rename_context f Γ) 0.
Proof using Type.
  induction Γ as [|[na [b|] ty ds] Γ]; auto; rw rename_context_snoc /=; len.
  - rw rename_subst0.
    rw IHΓ. len. f_equal. f_equal.
    now rw shiftn_add Nat.add_comm rename_shiftnk.
  - f_equal; auto.
    rw !(lift_extended_subst _ 1).
    rw map_map_compose.
    setoid_rewrite <- (shiftn_add 1 (context_assumptions Γ)).
    setoid_rewrite rename_shiftn.
    rw -map_map_compose. now f_equal.
Qed.

Lemma rename_iota_red :
  forall f p pars args br,
  #|skipn pars args| = context_assumptions br.(bcontext) ->
  closedn_ctx #|pparams p| br.(bcontext) ->
  rename f (iota_red pars p args br) =
  iota_red pars (rename_predicate f p) (map (rename f) args) (rename_branch f br).
Proof using Type.
  intros f p pars args br hlen hlen'.
  unfold iota_red.
  rw rename_subst0 map_rev map_skipn. f_equal.
  rw List.length_rev /expand_lets /expand_lets_k.
  rw rename_subst0. len.
  rw shiftn_add -hlen Nat.add_comm rename_shiftnk.
  rw hlen.
  relativize (context_assumptions _); [erewrite rename_extended_subst|now len].
  f_equal. f_equal.
  rw rename_inst_case_context. f_equal. f_equal.
  rw /inst_case_branch_context.
  now rw rename_closedn_ctx.
Qed.


End Renaming2.

(** ** Lemmas held back from [Conversion/PCUICOnFreeVarsConv.v]

    The four lemmas below are stated over [on_free_vars] but their proofs need
    [urenaming_context] and [rename_inst_case_context], which live here, so
    they are held back from PCUICOnFreeVarsConv and stated here instead. *)

Lemma urename_on_free_vars_shift P Γ Δ f u (Ξ : context) :
   let sP := shiftnP #|Γ| P in
   urenaming sP Γ Δ f ->
   is_closed_context Γ ->
   is_closed_context Δ ->
   on_free_vars (shiftnP #|Ξ| (shiftnP #|Γ| xpred0)) u ->
   on_free_vars (shiftnP #|Ξ| (shiftnP #|Δ| xpred0))
                (rename (shiftn #|Ξ| f) u).
Proof.
  intros sP hf HΓ HΔ Hu. rw on_free_vars_rename.
  eapply on_free_vars_impl. 2: tea. clear Hu. intros n Hn.
  apply urenaming_context with (Ξ:=Ξ) in hf.
  unfold urenaming in hf.
  specialize (hf n). destruct (nth_error (Γ,,, Ξ) n) eqn : Hnth.
  - specialize (hf c); cbn in hf. forward hf.
    * unfold shiftnP in Hn. unfold sP , shiftnP.
      toProp. toProp Hn. destruct Hn.
      + intuition.
      + right. toProp. toProp H. destruct H; intuition auto with *.
    * destruct (hf eq_refl) as [decl' [Hfn _]].
      clear hf Hn. unfold sP , shiftnP. rw orb_false_r.
      assert (shiftn #|Ξ| f n < #|Δ,,, rename_context f Ξ|).
      { eapply nth_error_Some'. exists decl'. eauto. }
      rw app_context_length in H.
      rw rename_context_length in H.
      toProp. clear -H.
      repeat rw PeanoNat.Nat.ltb_lt. lia.
  - rw nth_error_None in Hnth. rw app_context_length in Hnth.
    unfold shiftnP in *. toProp Hn. toProp. unfold shiftn.
    clear -Hn Hnth. destruct Hn.
    * toProp H. intuition auto with *.
    * toProp H. destruct H; [toProp H |]; intuition auto with *.
Defined.

Lemma urename_is_open_term P Γ Δ f u : let sP := shiftnP #|Γ| P in
   urenaming sP Γ Δ f -> is_closed_context Γ -> is_closed_context Δ ->
   is_open_term Γ u -> is_open_term Δ (rename f u).
Proof.
  intros sP hf HΓ HΔ Hu.
  unfold is_open_term.
  rewrite <- (shiftnP0 (shiftnP #|Δ| xpred0)).
  rewrite <- (shiftn0 f).
  eapply urename_on_free_vars_shift with (Ξ:=[]); eauto.
  rw shiftnP0; eauto.
Defined.

Lemma inst_case_predicate_context_rename f p :
  on_free_vars_ctx (closedP #|pparams p| xpredT) (pcontext p) ->
  inst_case_predicate_context (rename_predicate f p) = rename_context f (inst_case_predicate_context p).
Proof.
  intro Hclosed. unfold inst_case_predicate_context.
  unfold pparams at 1. cbn.
  replace (pcontext p) with
  (rename_context (shiftn #|(pparams p)| f) (pcontext p)) at 1.
  - rewrite <- rename_inst_case_context. reflexivity.
  - apply rename_context_on_free_vars; eauto.
Defined.

Lemma inst_case_branch_context_rename f p x :
  on_free_vars_ctx (closedP #|pparams p| xpredT) (bcontext x) ->
  inst_case_branch_context (rename_predicate f p) (rename_branch f x) =
  rename_context f (inst_case_branch_context p x).
Proof.
  intro Hclosed. unfold inst_case_branch_context. cbn.
  replace (bcontext x) with
  (rename_context (shiftn #|(pparams p)| f) (bcontext x)) at 1.
  - rewrite <- rename_inst_case_context. reflexivity.
  - apply rename_context_on_free_vars; eauto.
Defined.


(** Renaming commutes with the expanded field types used by
   [make_projections]. The lift in each motive keeps the accumulator and
   scrutinee at the same ambient binder depth throughout the recursion. *)
Lemma rename_expand_lets f Gamma t :
  rename (shiftn (context_assumptions Gamma) f) (expand_lets Gamma t) =
  expand_lets (rename_context f Gamma) (rename (shiftn #|Gamma| f) t).
Proof using Type.
  rw /expand_lets /expand_lets_k.
  rw rename_subst0. len.
  rw rename_extended_subst.
  rw shiftn_add Nat.add_comm rename_shiftnk.
  reflexivity.
Qed.

Lemma rename_make_projections f ci c pparams pindices puinst pcontext bctx ctx ctx_args :
  #|bctx| = #|ctx| ->
  #|ctx_args| <= #|ctx| ->
  map (rename f) (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args) =
  make_projections ci (rename f c) (map (rename f) pparams) (map (rename f) pindices) puinst pcontext bctx ctx
    (rename_context f ctx_args).
Proof using Type.
  intros hlenb hlen. revert hlen.
  induction ctx_args as [|d ctx_args ih]; intros hlen.
  1: reflexivity.
  simpl in hlen. forward ih by lia.
  rw rename_context_snoc.
  destruct d as [na [b|] ty ds]; cbn [make_projections decl_body map_decl] => //=.
  rw -ih.
  cbn [map].
  f_equal.
  cbn [rename].
  unfold map_predicate_shift, map_branch_shift; cbn [map].
  f_equal.
  (* The predicate records the field's SORT, which the renaming leaves alone, so
     the record's only moving field is still its return type. *)
  - cbn. f_equal.
    replace (shiftn #|pcontext| f) with (shiftn (#|pcontext| + 0) f)
      by now rw Nat.add_0_r.
    rw rename_shiftnk (rename_ext _ _ (shiftn0 f)).
    rw rename_subst0 make_projections_length.
    now rw rename_expand_lets.
  - cbn. do 3 f_equal.
    rw /shiftn hlenb. len.
    (* the test [shiftn] produces is a [match] on the context's length *)
    replace (match #|ctx| with 0 => false | S m' => #|ctx| - S #|ctx_args| <=? m' end)
      with (#|ctx| - S #|ctx_args| <? #|ctx|) by reflexivity.
    destruct (Nat.ltb_spec (#|ctx| - S #|ctx_args|) #|ctx|); [reflexivity|lia].
Qed.

(** The shape [cumul_iota_irrel] needs, where [ctx_args = ctx]: the projections
    of the renamed context are the renamings of the projections. *)
Corollary rename_make_projections_ctx f ci c pparams pindices puinst pcontext bctx ctx :
  #|bctx| = #|ctx| ->
  map (rename f)
    (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx) =
  make_projections ci (rename f c) (map (rename f) pparams) (map (rename f) pindices) puinst pcontext bctx
    (rename_context f ctx) (rename_context f ctx).
Proof using Type.
  intros hlenb.
  rw (rename_make_projections f ci c pparams pindices puinst pcontext bctx ctx _
             hlenb (Nat.le_refl _)).
  now rw (make_projections_ctx_length _ _ _ _ _ _ _ ctx (rename_context f ctx));
    [len|].
Qed.
