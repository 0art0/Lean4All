(* Distributed under the terms of the MIT license. *)

(** * The abstract instance of a declaration.

    Two facts about the ABSTRACT INSTANCE of a universe declaration, in the
    environment that declaration's own universes make:

    - it is a CONSISTENT instance of that declaration
      ([consistent_instance_ext_abstract_instance]);
    - it acts as the IDENTITY on anything typed there
      ([typed_subst_abstract_instance], [subst_instance_id]).

    Both are upstream lemmas of the [SubstIdentity] section of
    [Conversion/PCUICUnivSubstitutionConv.v].  That file exists on this branch
    but stops just short of them: it keeps [subst_instance_id_mdecl],
    [declared_inductive_wf_ext_wk] and [declared_inductive_wf_global_ext] and
    ends there.  The material is repeated here rather than added there because
    the whole of [Conversion/] is off limits in the work this file was written
    for; it is upstream's, verbatim, with six local repairs, all of them
    caused by changes this branch made elsewhere:

    - [AUContext.levels] and [AUContext.repr] are not unfolded by [simpl]
      here, so three [rewrite (mapi_unfold Level.lvar)] steps need the
      projections unfolded by hand first (in
      [consistent_instance_ext_abstract_instance] twice, in [subst_abs_level]
      once);
    - [valid_constraints] on this branch no longer carries the
      [if check_univs then ... else True] guard, so the [destruct check_univs]
      that opened the last step of [consistent_instance_ext_abstract_instance]
      is dropped; the branch kept is the one upstream proves anyway, so the
      statement is if anything stronger here;
    - two [rewrite [subst_instance_universe _ _]...] steps, in
      [consistent_instance_ext_subst_abs] and
      [consistent_instance_ext_subst_abs_inds], do not find their pattern and
      are replaced by [change] plus [f_equal].

    Nothing is admitted and this file declares no axiom; through
    [subst_abstract_instance_id], which is an induction on the typing
    judgement, it inherits the branch's usual [guard_checking] axioms. *)

From Stdlib Require Import ssreflect ssrbool ssrfun CRelationClasses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCases PCUICClosed
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
     PCUICUnivSubstitutionConv.
From Equations Require Import Equations.

Import Universe.NES.
Import Universes.

Set SimplIsCbn.

Implicit Types (cf : checker_flags).

Section SubstIdentity.
Context {cf : checker_flags}.

  Lemma subst_instance_level_abs l n Σ :
    wf Σ ->
    LevelSet.In l (LevelSet.union
     (fold_right LevelSet.add LevelSet.empty
        (unfold n Level.lvar)) (global_levels Σ)) ->
    subst_level_instance_level (unfold n Level.lvar) l = l.
  Proof using Type.
    intros wfΣ lin.
    eapply LevelSet.union_spec in lin.
    destruct lin.
    - apply LevelSet_In_fold_right_add in H.
      destruct l; simpl; auto.
      eapply In_unfold_inj in H; [|congruence].
      pose proof (proj1 (nth_error_unfold Level.lvar n n0) H).
      now rewrite (nth_error_nth _ _ _ H0).
    - eapply not_var_global_levels in wfΣ.
      specialize (wfΣ l H). simpl in wfΣ.
      destruct l => //.
  Qed.

  Lemma subst_instance_universe_abs (l : Universe.t) n Σ :
    wf Σ ->
    LevelSet.Subset (Universe.levels l) (LevelSet.union
     (fold_right LevelSet.add LevelSet.empty
        (unfold n Level.lvar)) (global_levels Σ)) ->
    l@@[unfold n Level.lvar] = l.
  Proof using Type.
    intros wfΣ lin.
    apply equal_exprsets => l'.
    rewrite /subst_level_instance_universe.
    rewrite Universe.map_spec.
    rewrite /subst_level_instance_level_expr.
    split.
    - move=> -[e [hin hs]]. subst l'.
      erewrite subst_instance_level_abs; eauto.
      * destruct e => //.
      * apply lin. apply levels_spec. exists e.2. now destruct e.
    - move=> hin. exists l'. split => //. erewrite subst_instance_level_abs; eauto.
      * destruct l' => //.
      * apply lin, levels_spec. exists l'.2; now destruct l'.
  Qed.

  Lemma subst_level_instance_level_instance_level {i} {l : Level.t} :
    Universe.of_level (subst_level_instance_level i l) = subst_instance_level i l.
  Proof.
    destruct l => //=.
    rewrite (nth_nth_error n i).
    rewrite nth_error_map.
    destruct nth_error => //=.
  Qed.

  Lemma plus_of_level n l : Universe.plus n (Universe.of_level l) = Universe.make (l, n).
  Proof using Type.
    clear cf.
    apply equal_exprsets => lk.
    rewrite Universe.map_spec /Universe.make singleton_spec /Universe.of_level.
    setoid_rewrite singleton_spec. firstorder subst.
    - now rewrite add_make.
    - exists (l, 0). split => //; rewrite /LevelExpr.add //= Nat.add_0_r //.
  Qed.

  Lemma subst_level_instance_singleton {i le} :
    (singleton le)@@[i] = Universe.singleton (subst_level_instance_level_expr i le).
  Proof. rewrite /subst_level_instance /subst_instance_level_expr; cbn.
    rewrite /subst_level_instance_universe map_singleton.
    rewrite /subst_level_instance_level_expr. destruct le as [l k]; cbn.
    reflexivity.
  Qed.

  Lemma subst_level_instance_singleton_level_expr {i le} :
    (singleton le)@@[i] = subst_instance_level_expr i le.
  Proof. rewrite /subst_level_instance /subst_instance_level_expr; cbn.
    rewrite /subst_level_instance_universe map_singleton.
    rewrite /subst_level_instance_level_expr. destruct le as [l k]; cbn.
    now rewrite -subst_level_instance_level_instance_level plus_of_level.
  Qed.

  Lemma subst_level_instance_add {i le u} :
    (add le u)@@[i] = (subst_instance_level_expr i le ∪ u@@[i])%nes.
  Proof. rewrite /subst_level_instance; cbn.
    rewrite [subst_level_instance_universe _ _]map_add.
    rewrite -subst_level_instance_singleton_level_expr.
    rewrite -Universe.union_add_singleton union_comm.
    now rewrite subst_level_instance_singleton.
  Qed.

  Lemma subst_level_instance_subst_instance_univ {u : Universe.t} {i} :
    u@@[i] = u@[i].
  Proof.
    apply equal_exprsets => l.
    move: u; apply elim.
    - move=> le. now rewrite subst_level_instance_singleton_level_expr.
    - move=> le x ih hnin.
      now rewrite subst_level_instance_add add_subst !LevelExprSet.union_spec ih.
  Qed.

  Lemma subst_level_instance_subst_instance_instance {u i} :
    u@@[i] = u@[i].
  Proof.
    apply map_ext.
    intros x.
    apply subst_level_instance_subst_instance_univ.
  Qed.

  Lemma subst_level_instance_instance_cstr {u cstr} :
    subst_level_instance_univ_cstr u cstr = subst_instance_univ_cstr u cstr.
  Proof.
    destruct cstr as [[l d] r]; cbn.
    rewrite /subst_level_instance_univ_cstr /subst_instance_univ_cstr //=.
    now rewrite !subst_level_instance_subst_instance_univ.
  Qed.

  Lemma subst_level_instance_instance_cstrs {u cstrs} :
    subst_level_instance_cstrs u cstrs =_ucset subst_instance_cstrs u cstrs.
  Proof.
    intros c.
    rewrite In_subst_instance_cstrs In_subst_level_instance_cstrs.
    split => -[cstr [-> hin]]; exists cstr; now rewrite subst_level_instance_instance_cstr.
  Qed.

  Lemma consistent_instance_ext_abstract_instance Σ udecl :
    wf Σ ->
    wf_global_ext Σ udecl ->
    consistent_instance_ext (Σ, udecl) udecl (abstract_instance udecl).
  Proof using Type.
    intros wfΣ wf_glob_ext.
    red. red.
    destruct udecl as [|[univs cst]] eqn:indu.
    { simpl. reflexivity. }
    split; [|split].
    - simpl abstract_instance.
      rewrite forallb_map.
      eapply forallb_mapi => //.
      intros i Hi. unfold global_ext_levels.
      apply LevelSet.subset_spec. rewrite levels_singleton subset_singleton //=.
      apply LevelSet.union_spec. left.
      rewrite /levels_of_udecl /AUContext.levels /= mapi_unfold.
      eapply (proj2 (LevelSetProp.of_list_1 _ _)).
      apply SetoidList.InA_alt. eexists; split; [reflexivity|].
      eapply In_unfold_var. exists i; split; [exact Hi|reflexivity].
    - now rewrite length_map mapi_length.
    - simpl. rewrite (mapi_unfold Level.lvar).
      assert(UCS.Equal (subst_level_instance_cstrs (unfold #|univs| Level.lvar) cst) cst).
      { unfold UCS.Equal; intros a.
        unfold subst_level_instance_cstrs.
        red in wf_glob_ext.
        destruct wf_glob_ext as [_ wfext].
        unfold on_udecl_prop in wfext.
        simpl constraints_of_udecl in wfext.
        rewrite /levels_of_udecl /AUContext.levels /= mapi_unfold in wfext.
        rewrite /LevelSetProp.of_list in wfext.
        clear indu.
        simpl fst in wfext.
        revert wfext.
        eapply UnivConstraintSetProp.fold_rec_weak; auto.
        2:reflexivity.
        * intros s s' a' eqs H.
          intros Hf.
          rewrite <- eqs in Hf. rewrite -eqs; auto.
        * intros x a0 s nin equiv.
          intros cadd.
          eapply CS_For_all_add in cadd as [cadd Ps].
          specialize (equiv Ps). clear Ps.
          destruct x as [[l c] r]. destruct cadd as [inl inr].
          unfold subst_level_instance_univ_cstr. simpl.
          eapply subst_instance_universe_abs in inl; auto.
          + eapply subst_instance_universe_abs in inr; auto.
            rewrite inl inr.
          rewrite !UCS.add_spec.
          intuition auto. }
      unfold valid_constraints.
      unfold valid_constraints0. simpl.
      unfold satisfies.
      intros v.
      rewrite subst_level_instance_instance_cstrs in H.
      rewrite H.
      eapply CS_For_all_union.
  Qed.

  Lemma udecl_prop_in_var_poly {Σ n} : on_udecl_prop Σ.1 Σ.2 -> LevelSet.In (Level.lvar n) (levels_of_udecl Σ.2) ->
    ∑ ctx, Σ.2 = Polymorphic_ctx ctx.
  Proof using cf.
    intros onu lin.
    destruct (Σ.2); intuition eauto.
    simpl in lin, onu. lsets.
  Qed.

  Lemma subst_abs_level Σ u :
    wf_ext_wk Σ ->
    LevelSet.In u (global_ext_levels Σ) ->
    subst_instance_level (abstract_instance Σ.2) u = Universe.of_level u.
  Proof using Type.
    intros [wfΣ onu] decl'.
    destruct u; simpl; auto. cbn -[LevelSet.subset global_ext_levels] in decl'.
    eapply in_var_global_ext in decl'; auto.
    destruct (udecl_prop_in_var_poly onu decl') as [[univs csts] eq].
    rewrite eq in decl' |- *. simpl in *.
    rewrite mapi_unfold in decl' |- *.
    eapply LevelSet_In_fold_right_add in decl'.
    rewrite /AUContext.repr /= in decl'.
    rewrite ?mapi_unfold in decl'.
    eapply In_unfold_inj in decl'; try congruence.
    eapply (nth_error_unfold Level.lvar) in decl'.
    rewrite nth_error_map decl' //=.
  Qed.

  Lemma subst_abs_level_expr Σ (u : LevelExpr.t) :
    wf_ext_wk Σ ->
    LevelSet.In u.1 (global_ext_levels Σ) ->
    subst_instance_level_expr (abstract_instance Σ.2) u = Universe.make u.
  Proof using Type.
    intros [wfΣ onu] decl'.
    destruct u; simpl; auto. cbn -[LevelSet.subset global_ext_levels] in decl'.
    rewrite /subst_instance_level_expr subst_abs_level //=.
    now rewrite plus_of_level.
  Qed.

  Lemma subst_abs_universe Σ u :
    wf_ext_wk Σ ->
    LevelSet.Subset (levels u) (global_ext_levels Σ) ->
    subst_instance (abstract_instance Σ.2) u = u.
  Proof using Type.
    intros [wfΣ onu] decl'.
    apply equal_exprsets => l.
    rewrite In_subst_instance.
    split.
    + intros [x' [hin hin']].
      rewrite subst_abs_level_expr in hin' => //.
      * apply decl', levels_spec. exists x'.2; now destruct x'.
      * apply LevelExprSet.singleton_spec in hin'. now subst.
    + intros hin. exists l. split => //.
      rewrite subst_abs_level_expr //.
      * apply decl', levels_spec. now exists l.2; destruct l.
      * now apply LevelExprSet.singleton_spec.
  Qed.


  Lemma consistent_instance_ext_subst_abs Σ decl u :
    wf_ext_wk Σ ->
    consistent_instance_ext Σ decl u ->
    subst_instance (abstract_instance Σ.2) u = u.
  Proof.
    intros [wfΣ onu] cu.
    destruct decl.
    - simpl in cu. destruct u; simpl in *; try discriminate; auto.
    - destruct cu as [decl' [sizeu vc]].
      clear sizeu vc.
      induction u; simpl; auto. cbn in decl'.
      move/andb_and: decl' => [ina au]. specialize (IHu au).
      change ((a :: u)@[abstract_instance Σ.2])
        with (a@[abstract_instance Σ.2] :: u@[abstract_instance Σ.2]).
      f_equal; [|exact IHu].
      apply (subst_abs_universe Σ a (wfΣ, onu)).
      now apply LevelSet.subset_spec in ina.
  Qed.

  Lemma consistent_instance_ext_subst_abs_univ Σ u :
    wf_ext_wk Σ ->
    wf_sort Σ u ->
    subst_instance_sort (abstract_instance Σ.2) u = u.
  Proof using Type.
    intros wf cu.
    destruct u; simpl; auto. f_equal.
    rewrite subst_abs_universe //. cbn in cu.
    move=> l /levels_spec -[] k; apply cu.
  Qed.

  Lemma consistent_instance_ext_subst_abs_inds Σ decl ind u bodies :
    wf_ext_wk Σ ->
    consistent_instance_ext Σ decl u ->
    subst_instance (abstract_instance Σ.2) (inds ind u bodies) =
      (inds ind u bodies).
  Proof using Type.
    intros wf cu.
    assert (hu : subst_instance (abstract_instance Σ.2) u = u)
      by exact (consistent_instance_ext_subst_abs Σ decl u wf cu).
    unfold inds. generalize #|bodies|; intros n.
    induction n as [|n ihn]; simpl; [reflexivity|].
    change ((tInd {| inductive_mind := ind; inductive_ind := n |} u :: _)
              @[abstract_instance Σ.2])
      with ((tInd {| inductive_mind := ind; inductive_ind := n |} u)
              @[abstract_instance Σ.2]
            :: (((fix aux (k : nat) : list term :=
                    match k with
                    | 0 => []
                    | S k' => tInd {| inductive_mind := ind; inductive_ind := k' |} u
                                :: aux k'
                    end) n))@[abstract_instance Σ.2]).
    rewrite ihn. f_equal.
    change ((tInd {| inductive_mind := ind; inductive_ind := n |} u)
              @[abstract_instance Σ.2])
      with (tInd {| inductive_mind := ind; inductive_ind := n |}
              (u@[abstract_instance Σ.2])).
    f_equal. exact hu.
  Qed.

  Lemma wf_sort_type1 Σ : wf_sort Σ Sort.type1.
  Proof using Type.
    simpl.
    intros l hin%LevelExprSet.singleton_spec.
    subst l. simpl.
    apply global_ext_levels_InSet.
  Qed.

  Lemma wf_sort_super {Σ u} : wf_sort Σ u -> wf_sort Σ (Sort.super u).
  Proof using Type.
    destruct u; cbn.
    - intros _ l hin% LevelExprSet.singleton_spec.
       subst l; apply wf_sort_type1; now apply LevelExprSet.singleton_spec.
    - intros Hl.
    intros l hin.
    eapply Universes.spec_map_succ in hin as [x' [int ->]].
    simpl. now specialize (Hl _ int).
  Qed.

  Lemma app_inj {A} (l l' l0 l0' : list A) :
    #|l| = #|l0| ->
    l ++ l' = l0 ++ l0' ->
    l = l0 /\ l' = l0'.
  Proof using Type.
    induction l in l', l0, l0' |- *; destruct l0; simpl in * => //; auto.
    intros [= eq] [= -> eql].
    now destruct (IHl _ _ _ eq eql).
  Qed.

  Lemma subst_abstract_instance_id :
    env_prop (fun Σ Γ t T =>
        wf_ext_wk Σ ->
        let u := abstract_instance (snd Σ) in
        subst_instance u t = t × subst_instance u T = T)
        (fun Σ _ j => wf_ext_wk Σ ->
        let u := abstract_instance (snd Σ) in
        lift_wfu_term (fun t => subst_instance u t = t) (fun t => subst_instance u t = t) j)
        (fun Σ Γ =>
        wf_ext_wk Σ ->
        let u := abstract_instance (snd Σ) in
        subst_instance u Γ = Γ).
  Proof using Type.
    eapply typing_ind_env; intros; simpl in *; auto.
    { apply lift_typing_subjtyp with (1 := X). 2: intros s Hs; now depelim Hs.
      intros ?? []; auto. }

    { apply All_local_env_cst in X0. clear -X0 X1.
      eapply All2_eq, All2_map_left. apply All_All2 with (1 := X0) => decl IH.
      destruct IH as (? & ? & ?), decl as [na bo ty]; tas; unfold map_decl; cbn in *.
      f_equal; tas. destruct bo => //. cbn in *. now f_equal. }

    all: try ((subst u || subst u0); split; [f_equal|]; intuition eauto).

    1:{ rewrite subst_instance_lift. f_equal.
      generalize H. rewrite -H1 /subst_instance /= nth_error_map H /= => [=].
      intros Hdecl. now rewrite -{2}Hdecl. }

    all: try match goal with H : lift_wfu_term _ _ _ |- _ => destruct H as (Htm & Hty & Hs); cbn in Htm, Hty, Hs end.
    all:try (solve [f_equal; eauto; try congruence]).
    all:try (rewrite ?subst_instance_two; f_equal; eapply consistent_instance_ext_subst_abs; eauto).

    - now rewrite consistent_instance_ext_subst_abs_univ.

    - rewrite consistent_instance_ext_subst_abs_univ //.
      now apply wf_sort_super.

    - rewrite product_subst_instance. do 2 f_equal; tas.
      now noconf b0.

    - intuition auto. noconf a; noconf b; noconf b0.
      rewrite subst_instance_subst /= /subst1.
      repeat (f_equal; simpl; auto).

    - rewrite /type_of_constructor subst_instance_subst subst_instance_two.
      erewrite consistent_instance_ext_subst_abs; eauto. f_equal.
      eapply consistent_instance_ext_subst_abs_inds; eauto.

    - solve_all; simpl in *.
      * rewrite subst_instance_mkApps /= /subst_instance /= in b0.
        eapply mkApps_nApp_inj in b0 as [Hi Hpars] => //.
        now noconf Hi.
      * rewrite subst_instance_mkApps /= /subst_instance /= in b0.
        eapply mkApps_nApp_inj in b0 as [Hi Hpars] => //.
        rewrite map_app in Hpars.
        eapply app_inj in Hpars as [Hpars hinds]. 2:now len.
        rewrite -{2}(map_id (pparams p)) in Hpars.
        now apply map_eq_inj in Hpars.

    - solve_all.

    - rewrite subst_instance_mkApps. f_equal.
      * rewrite /ptm.
        rewrite subst_instance_it_mkLambda_or_LetIn.
        rewrite subst_instance_app in H.
        eapply app_inj in H as []; [|now len].
        rewrite H. now f_equal.
      * rewrite map_app.
        rewrite subst_instance_mkApps /= /subst_instance /= in b0.
        eapply mkApps_nApp_inj in b0 as [Hi Hpars] => //.
        rewrite map_app in Hpars.
        eapply app_inj in Hpars as [Hpars hinds]. 2:now len.
        now rewrite hinds /= a0.
    - rewrite subst_instance_subst /=.
      rewrite /subst_instance /=.
      rewrite subst_instance_mkApps in b.
      eapply mkApps_nApp_inj in b as [Hi Hpars] => //.
      f_equal.
      * rewrite a; f_equal.
        rewrite /subst_instance_list. now rewrite map_rev Hpars.
      * rewrite [subst_instance_constr _ _]subst_instance_two.
        noconf Hi. now rewrite [subst_instance _ u]H.
    - solve_all.
      + destruct a0 as (_ & X & _); tas.
      + destruct b as (X & _); tas.
    - eapply nth_error_all in X0 as (_ & X0 & _); tea.
    - solve_all.
      + destruct a0 as (_ & X & _); tas.
      + destruct b as (X & _); tas.
    - eapply nth_error_all in X0 as (_ & X0 & _); tea.
  Qed.

  Lemma typed_subst_abstract_instance Σ Γ t T :
    wf_ext_wk Σ ->
    Σ ;;; Γ |- t : T ->
    let u := abstract_instance Σ.2 in
    subst_instance u t = t.
  Proof using Type.
    intros [wfΣ onu] H. eapply (env_prop_typing subst_abstract_instance_id) in H as [H H']; eauto.
    split; auto.
  Qed.

  Lemma subst_instance_id Σ Γ :
    wf_ext_wk Σ ->
    wf_local Σ Γ ->
    let u := abstract_instance Σ.2 in
    subst_instance u Γ = Γ.
  Proof using Type.
    intros. eapply (env_prop_wf_local subst_abstract_instance_id) in X0; eauto.
  Qed.


End SubstIdentity.

(* ========================================================================== *)
(** * The two shapes a declaration's clients want                             *)
(*                                                                            *)
(*  Both keyed on a [declared_minductive], since that is the only way this    *)
(*  development ever reaches the environment [(Σ.1, ind_universes mdecl)].    *)
(* ========================================================================== *)

(** The abstract instance of a declaration, as an [Instance.t].  The invariant
    [on_proj_type] of common/theories/EnvironmentTyping.v writes it exactly
    this way, and so does [projection_context_gen] of PCUICValidityProj.v. *)
Definition uabs (mdecl : mutual_inductive_body) : Instance.t :=
  Instance.of_level_instance (abstract_instance mdecl.(ind_universes)).

(** [typed_subst_abstract_instance] keeps only the subject; the clients below
    need the type as well, which [subst_abstract_instance_id] proves at the
    same time. *)
Lemma typed_subst_abstract_instance_pair {cf} {Σ : global_env_ext} {Γ t T} :
  wf_ext_wk Σ ->
  Σ ;;; Γ |- t : T ->
  (subst_instance (abstract_instance Σ.2) t = t)
  × (subst_instance (abstract_instance Σ.2) T = T).
Proof.
  intros wfwk ht.
  pose proof (wf_ext_wk_wf _ wfwk) as wfΣ.
  exact (env_prop_typing subst_abstract_instance_id Σ wfΣ Γ t T ht wfwk).
Qed.

Section Declared.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The abstract instance of a declared mutual inductive is consistent for
    that declaration's own universe context. *)
Lemma abstract_instance_consistent : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  consistent_instance_ext (Σ.1, ind_universes mdecl) (ind_universes mdecl)
    (uabs mdecl).
Proof using wfΣ.
  intros mind mdecl declm.
  exact (consistent_instance_ext_abstract_instance Σ.1 (ind_universes mdecl) wfΣ
           (declared_inductive_wf_global_ext Σ.1 mdecl mind wfΣ declm)).
Qed.

(** In that declaration's own environment the abstract instance is the
    identity on anything typed. *)
Lemma abstract_instance_typed_id : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  forall Γ t T, (Σ.1, ind_universes mdecl) ;;; Γ |- t : T ->
    (t@[uabs mdecl] = t) × (T@[uabs mdecl] = T).
Proof using wfΣ.
  intros mind mdecl declm Γ t T ht.
  exact (typed_subst_abstract_instance_pair
           (declared_inductive_wf_ext_wk Σ.1 mdecl mind wfΣ declm) ht).
Qed.

End Declared.
