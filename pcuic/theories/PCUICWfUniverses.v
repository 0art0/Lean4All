(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
     PCUICLiftSubst PCUICSigmaCalculus PCUICTyping PCUICEquality
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICUnivSubst PCUICClosed PCUICSubslet.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

From MetaRocq.PCUIC Require Import PCUICInduction.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.




(** ** Universe substitution preliminaries.

    Upstream these live in [PCUICUnivSubstitutionConv], which this branch does
    not have. They are reproved here verbatim so that the well-formedness
    lemmas below can be stated as upstream states them. *)

Lemma subset_levels l s : LevelSet.Subset (Universe.levels l) s <-> (forall lk, LevelExprSet.In lk l -> LevelSet.In lk.1 s).
Proof. clear positivity_stable; try clear positivity_criterion. rw /LevelSet.Subset. setoid_rewrite Universe.levels_spec. (try clear positivity_stable; try clear positivity_criterion; firstorder).
  apply H. exists lk.2; destruct lk => //.
Qed.

Lemma monomorphic_level_notin_AUContext s φ :
  ~ LevelSet.In (Level.level s) (AUContext.levels φ).
Proof. clear positivity_stable; try clear positivity_criterion.
  destruct φ as [φ1 φ2].
  intro H. apply (proj1 (LevelSetProp.of_list_1 _ _)) in H. cbn in H.
  apply SetoidList.InA_alt in H.
  destruct H as [? [? H]]; subst. revert H.
  unfold mapi; generalize 0.
  induction φ1; cbn. 1: trivial.
  intros n [H|H].
  - discriminate.
  - eauto.
Qed.

Lemma monomorphic_level_notin_levels_of_udecl s udecl :
  LevelSet.In (Level.level s) (levels_of_udecl udecl) -> False.
Proof. clear positivity_stable; try clear positivity_criterion.
  destruct udecl; cbn.
  - lsets.
  - apply monomorphic_level_notin_AUContext.
Qed.

Lemma not_var_global_levels {cf : checker_flags} {gc : GuardChecker} {Σ} (hΣ : wf Σ) :
  LevelSet.For_all (negb ∘ Level.is_var) (global_levels Σ).
Proof. clear positivity_stable; try clear positivity_criterion.
  destruct hΣ as [onu ond]. apply onu.
Qed.

Lemma in_var_global_ext {cf : checker_flags} {gc : GuardChecker} n Σ :
  wf Σ.1 ->
  LevelSet.In (Level.lvar n) (global_ext_levels Σ) ->
  LevelSet.In (Level.lvar n) (levels_of_udecl Σ.2).
Proof. clear positivity_stable; try clear positivity_criterion.
  intros wfΣ Hin.
  eapply LevelSet.union_spec in Hin.
  destruct Hin; auto.
  eapply not_var_global_levels in wfΣ.
  specialize (wfΣ (Level.lvar n) H).
  now simpl in wfΣ.
Qed.

Lemma In_subst_instance x u (l : Universe.t) :
  LevelExprSet.In x (subst_instance u l) <->
  (exists x', LevelExprSet.In x' l /\
    LevelExprSet.In x (subst_instance_level_expr u x')).
Proof. clear positivity_stable; try clear positivity_criterion.
  unfold subst_instance; cbn.
  unfold subst_instance_universe.
  rw Universe.fold_union_spec.
  (try clear positivity_stable; try clear positivity_criterion; firstorder).
Qed.

Lemma levels_zero : Universe.levels Universe.zero =_lset LevelSet.singleton Level.lzero.
Proof. clear positivity_stable; try clear positivity_criterion.
  now intros l; rw Universe.levels_singleton.
Qed.

Lemma subset_singleton x s : LevelSet.Subset (LevelSet.singleton x) s <-> LevelSet.In x s.
Proof. clear positivity_stable; try clear positivity_criterion.
  rw /LevelSet.Subset. setoid_rewrite LevelSet.singleton_spec.
  now (try clear positivity_stable; try clear positivity_criterion; firstorder subst).
Qed.

Lemma udecl_prop_in_var_poly {cf : checker_flags} {Σ : global_env_ext} {n} :
  on_udecl_prop Σ.1 Σ.2 -> LevelSet.In (Level.lvar n) (levels_of_udecl Σ.2) ->
  ∑ ctx, Σ.2 = Polymorphic_ctx ctx.
Proof. clear positivity_stable; try clear positivity_criterion.
  intros onu lin.
  destruct (Σ.2); intuition eauto.
  simpl in lin, onu. lsets.
Qed.

Lemma LevelIn_subst_instance {cf : checker_flags} Σ l u univs :
  LevelSet.In l (global_ext_levels Σ) ->
  forallb (fun l : Universe.t => LevelSet.subset (Universe.levels l) (global_ext_levels (Σ.1, univs))) u ->
  LevelSet.Subset (Universe.levels (subst_instance_level u l)) (global_ext_levels (Σ.1, univs)).
Proof. clear positivity_stable; try clear positivity_criterion.
  intros H H'. destruct l.
  - cbn -[Universe.levels]. rw levels_zero subset_singleton.
    apply global_ext_levels_InSet.
  - move=> l; rw Universe.levels_singleton LevelSet.singleton_spec => ->.
   apply LevelSet.union_spec in H; destruct H as [H|H]; simpl in *.
    + now apply monomorphic_level_notin_levels_of_udecl in H.
    + apply LevelSet.union_spec; now right.
  - cbn.
    destruct nth_error eqn:hnth.
    + solve_all. eapply nth_error_all in hnth; tea.
      now apply LevelSet.subset_spec in hnth.
    + rw levels_zero subset_singleton.
      apply global_ext_levels_InSet.
Qed.


Lemma test_primu_mapu {term term'} pu pt fu (ft : term -> term') p :
  test_primu pu pt (mapu_prim fu ft p) =
  test_primu (pu ∘ fu) (pt ∘ ft) p.
Proof. clear positivity_stable; try clear positivity_criterion.
  destruct p as [? []] => //=. cbn.
  now rw forallb_map.
Qed.

Lemma test_primu_primProp {term} P pu (pt : term -> bool) pu' (pt' : term -> bool) p :
  tPrimProp P p ->
  (forall x, pu x = pu' x) ->
  (forall x, P x -> pt x = pt' x) ->
  test_primu pu pt p = test_primu pu' pt' p.
Proof. clear positivity_stable; try clear positivity_criterion.
  destruct p as [? []] => //=. cbn.
  intuition eauto. do 3 f_equal; eauto.
  solve_all.
Qed.

Section CheckerFlags.
  Context {cf:checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Lemma wf_sort_type0 Σ : wf_sort Σ Sort.type0.
  Proof using Type.
    simpl.
    intros l hin%LevelExprSet.singleton_spec.
    subst l. simpl.
    apply global_ext_levels_InSet.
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
    1,2: intros _; apply wf_sort_type1.
    intros Hl.
    intros l hin.
    eapply Universes.spec_map_succ in hin as [x' [int ->]].
    simpl. now specialize (Hl _ int).
  Qed.

  Lemma wf_sort_sup {Σ u u'} : wf_sort Σ u -> wf_sort Σ u' ->
    wf_sort Σ (Sort.sup u u').
  Proof using Type.
    destruct u, u'; cbn; auto.
    intros Hu Hu' l [Hl|Hl]%LevelExprSet.union_spec.
    now apply (Hu _ Hl).
    now apply (Hu' _ Hl).
  Qed.

  Lemma wf_sort_product {Σ s s'} : wf_sort Σ s -> wf_sort Σ s' ->
    wf_sort Σ (Sort.sort_of_product s s').
  Proof using Type.
    intros Hu Hu'.
    destruct s' => //=.
    now apply wf_sort_sup.
  Qed.

  Hint Resolve wf_sort_type1 wf_sort_super wf_sort_sup wf_sort_product : pcuic.


  Definition wf_levelb Σ l :=
    LevelSet.mem l (global_ext_levels Σ).

  Definition wf_level Σ l :=
    LevelSet.In l (global_ext_levels Σ).

  Definition wf_universeb Σ (u : Universe.t) : bool :=
    LevelExprSet.for_all (fun l => LevelSet.mem (LevelExpr.get_level l) (global_ext_levels Σ)) u.

  Definition wf_level_instance Σ u :=
    Forall (wf_level Σ) u.

  Definition wf_level_instanceb Σ u :=
    forallb (wf_levelb Σ) u.

  Definition wf_instance Σ (u : Instance.t) :=
    Forall (wf_universe Σ) u.

  Definition wf_instanceb Σ (u : Instance.t) :=
    forallb (wf_universeb Σ) u.


  Lemma declared_instance_univs_equiv Σ u :
    forallb (fun l : Universe.t => LS.subset (Universe.levels l) (global_ext_levels Σ)) u <->
    wf_instance Σ u.
  Proof.
    rw -forallb_Forall /wf_instance. solve_all.
    move/LevelSet.subset_spec/subset_levels: H => //.
    now apply LevelSet.subset_spec, subset_levels.
  Qed.

  Lemma wf_levelP {Σ l} : reflect (wf_level Σ l) (wf_levelb Σ l).
  Proof using Type.
    unfold wf_level, wf_levelb.
    destruct LevelSet.mem eqn:ls; constructor.
    now apply LevelSet.mem_spec in ls.
    intros hin.
    now apply LevelSet.mem_spec in hin.
  Qed.

  Lemma wf_universeP Σ {u : Universe.t} :
    reflect (wf_universe Σ u) (wf_universeb Σ u).
  Proof using Type.
    eapply iff_reflect.
    rw LevelExprSet.for_all_spec.
    split; intros.
    - intros l Hl; specialize (H l Hl).
      now eapply LS.mem_spec.
    - intros l Hl. specialize (H l Hl).
      now eapply LS.mem_spec in H.
  Qed.

  Lemma wf_level_instanceP {Σ u} : reflect (wf_level_instance Σ u) (wf_level_instanceb Σ u).
  Proof using Type.
    unfold wf_instance, wf_instanceb.
    apply forallbP. intros x; apply wf_levelP.
  Qed.

  Lemma wf_instanceP {Σ u} : reflect (wf_instance Σ u) (wf_instanceb Σ u).
  Proof using Type.
    unfold wf_instance, wf_instanceb.
    apply forallbP. intros x; apply wf_universeP.
  Qed.

  Lemma wf_universe_subst_instance_univ (Σ : global_env_ext) univs ui u :
    wf Σ ->
    wf_universe Σ u ->
    wf_instance (Σ.1, univs) ui ->
    wf_universe (Σ.1, univs) (subst_instance ui u).
  Proof using Type.
    intros wfΣ Hl Hu e [[l n] [inl eq]]%In_subst_instance.
    apply Universe.map_spec in eq as [e' [hin ->]]. cbn in *.
    eapply declared_instance_univs_equiv in Hu.
    eapply LevelIn_subst_instance, subset_levels in Hu; tea.
    now apply (Hl (l, n)).
  Qed.

  Lemma wf_sort_subst_instance_sort (Σ : global_env_ext) univs u s :
    wf Σ ->
    wf_sort Σ s ->
    wf_instance (Σ.1, univs) u ->
    wf_sort (Σ.1, univs) (subst_instance u s).
  Proof using Type.
    destruct s as [| |t]; cbn; auto.
    apply wf_universe_subst_instance_univ.
  Qed.

  Lemma wf_sort_instantiate Σ univs s u φ :
    wf Σ ->
    wf_sort (Σ, univs) s ->
    wf_instance (Σ, φ) u ->
    wf_sort (Σ, φ) (subst_instance_sort u s).
  Proof using Type.
    intros wfΣ Hs.
    apply (wf_sort_subst_instance_sort (Σ, univs) φ); auto.
  Qed.

  Lemma subst_level_instance_empty u :
    forallb (fun x => ~~ Level.is_var x) u ->
    subst_level_instance [] u = u.
  Proof using Type.
    induction u; simpl; intros Hu; auto.
    rw subst_level_instance_cons.
    move/andP: Hu => [] isv Hf.
    rw IHu //.
    now destruct a => /= //; auto.
  Qed.

  Lemma wf_level_mono_level Σ u :
    wf Σ ->
    on_udecl_prop Σ (Monomorphic_ctx) ->
    Forall (wf_level (Σ, Monomorphic_ctx)) u ->
    forallb (fun x => ~~ Level.is_var x) u.
  Proof using Type.
    intros wf uprop.
    induction 1 => /= //.
    destruct x eqn:isv => /= //.
    apply LS.union_spec in H as [H|H]; simpl in H.
    epose proof (@udecl_prop_in_var_poly _ (Σ, _) _ uprop H) as [ctx' eq].
    discriminate.
    now pose proof (not_var_global_levels wf _ H).
  Qed.

  Lemma wf_level_mono Σ u :
    wf Σ ->
    on_udecl_prop Σ (Monomorphic_ctx) ->
    Forall (wf_universe (Σ, Monomorphic_ctx)) u ->
    forallb (fun x => LevelSet.for_all (negb ∘ Level.is_var) (Universe.levels x)) u.
  Proof using Type gcc positivity_stable.
    move=> wf onu hf.
    rw All_forallb => //. solve_all.
    apply/LevelSet.for_all_spec => l /Universe.levels_spec [k] /H //=.
    destruct l => // /in_var_global_ext //=. lsets.
  Qed.

  Lemma wf_level_sub Σ univs u :
    wf_level (Σ, Monomorphic_ctx) u ->
    wf_level (Σ, univs) u.
  Proof using cf gc gcc positivity_stable.
    intros wfx.
    red in wfx |- *.
    eapply LevelSet.union_spec in wfx; simpl in *.
    destruct wfx as [wfx|wfx]. lsets.
    eapply LevelSet.union_spec. now right.
  Qed.

  Lemma wf_universe_sub Σ univs u :
    wf_universe (Σ, Monomorphic_ctx) u ->
    wf_universe (Σ, univs) u.
  Proof using cf gc gcc positivity_stable.
    intros wfx.
    red in wfx |- *.
    move=> l /wfx /wf_level_sub. apply.
  Qed.

  Lemma wf_instance_sub Σ univs u :
    wf_instance (Σ, Monomorphic_ctx) u ->
    wf_instance (Σ, univs) u.
  Proof using cf gc gcc positivity_stable.
    intros wfu.
    red in wfu |- *.
    eapply Forall_impl; eauto.
    intros. red in H. cbn in H. eapply wf_universe_sub; eauto.
  Qed.

  Lemma In_Level_global_ext_poly s Σ cst :
    LS.In (Level.level s) (global_ext_levels (Σ, Polymorphic_ctx cst)) ->
    LS.In (Level.level s) (global_levels Σ).
  Proof using Type.
    intros [hin|hin]%LS.union_spec.
    simpl in hin.
    now apply monomorphic_level_notin_AUContext in hin.
    apply hin.
  Qed.

  Lemma Forall_In (A : Type) (P : A -> Prop) (l : list A) :
    Forall P l -> (forall x : A, In x l -> P x).
  Proof using Type.
    induction 1; simpl; auto.
    intros x' [->|inx]; auto.
  Qed.

  Lemma wf_instance_subst_instance Σ univs u u' φ :
    wf Σ ->
    on_udecl_prop Σ univs ->
    wf_instance (Σ, univs) u' ->
    wf_instance (Σ, φ) u ->
    wf_instance (Σ, φ) (subst_instance u u').
  Proof using Type gcc positivity_stable.
    intros wfΣ onup Hs cu.
    destruct univs.
    - red in Hs |- *.
      unshelve epose proof (wf_level_mono _ _ _ _ Hs); eauto.
      eapply forallb_Forall in H. apply Forall_map.
      solve_all.
      apply (wf_universe_subst_instance_univ (Σ, Monomorphic_ctx)); auto.
    - clear onup.
      red in Hs |- *.
      eapply Forall_map, Forall_impl; eauto.
      intros x wfx.
      eapply (wf_universe_subst_instance_univ (Σ, _)); eauto.
  Qed.

  Section WfUniverses.
    Context (Σ : global_env_ext).

    Definition on_sortb (fu : Universe.t -> bool) (s : sort) :=
      match s with
      | sSProp => use_sprop
      | sProp => negb use_sprop
      | sType u => fu u
      end.

    Fixpoint on_universes fu fc t :=
      match t with
      | tSort s => on_sortb fu s
      (* An annotated node carries SORTS beside its subterms, and they are
         universes like any other, so the traversal checks them too. *)
      | tProd _ sA sB A B =>
        [&& on_sortb fu sA, on_sortb fu sB,
            on_universes fu fc A & on_universes fu fc B]
      | tLambda _ sA sB A B b =>
        [&& on_sortb fu sA, on_sortb fu sB,
            on_universes fu fc A, on_universes fu fc B
          & on_universes fu fc b]
      | tApp _ sA sB A B f a =>
        [&& on_sortb fu sA, on_sortb fu sB,
            on_universes fu fc A, on_universes fu fc B,
            on_universes fu fc f & on_universes fu fc a]
      | tCase _ p c brs =>
        [&&
        forallb fu p.(puinst),
        forallb (on_universes fu fc) p.(pparams) && forallb (on_universes fu fc) p.(pindices) ,
        test_context (fc #|p.(puinst)|) p.(pcontext) ,
        on_sortb fu p.(psort) && on_universes fu fc p.(preturn) ,
        on_universes fu fc c &
        forallb (test_branch (fc #|p.(puinst)|) (on_universes fu fc)) brs ]
      | tLetIn _ s b B t' T =>
        [&& on_sortb fu s, on_universes fu fc b,
            on_universes fu fc B, on_universes fu fc t'
          & on_universes fu fc T]
      (* A projection node records the instance, the parameters and the sort of
         the instantiated projection type. *)
      | tProj _ u pars sp c =>
        [&& forallb fu u, forallb (on_universes fu fc) pars,
            on_sortb fu sp & on_universes fu fc c]
      | tFix mfix _ | tCoFix mfix _ =>
        forallb (fun d => [&& on_sortb fu d.(dsort),
                              on_universes fu fc d.(dtype)
                            & on_universes fu fc d.(dbody)]) mfix
      | tConst _ u => forallb fu u
      (* The two saturated nodes carry their arguments. *)
      | tInd _ u args
      | tConstruct _ _ u args => forallb fu u && forallb (on_universes fu fc) args
      | tEvar _ args => forallb (on_universes fu fc) args
      | tUp s s' A => on_sortb fu s && on_sortb fu s' && on_universes fu fc A
      | tUpA T s' f => on_universes fu fc T && on_sortb fu s' && on_universes fu fc f
      | tPrim p => test_primu (fun x => fu x) (on_universes fu fc) p
      | _ => true
      end.

    Definition wf_universes t := on_universes (wf_universeb Σ) closedu t.
    Definition wf_sortb s := on_sortb (wf_universeb Σ) s.

    Lemma wf_sort_reflect {s : sort} :
      reflect (wf_sort Σ s) (wf_sortb s).
    Proof using Type.
      destruct s; cbn [wf_sort wf_sortb on_sortb].
      - apply idP.
      - destruct use_sprop; constructor; congruence.
      - apply wf_universeP.
    Qed.

    Lemma wf_universeb_instance_forall u :
      forallb (wf_universeb Σ) u = wf_instanceb Σ u.
    Proof using Type.
      induction u => //=.
    Qed.

    (* Lemma All_forallb {A} (P : A -> Type) l (H : All P l) p p' : (forall x, P x -> p x = p' x) -> forallb p l = forallb p' l.
    Proof.
      intros; induction H; simpl; auto.
      now rewrite IHAll H0.
    Qed. *)

    Lemma test_context_mapi (p : term -> bool) f (ctx : context) k :
      test_context p (mapi_context (shiftf f k) ctx) = test_context_k (fun k => p ∘ f k) k ctx.
    Proof using Type.
      induction ctx; simpl; auto.
      rw IHctx. f_equal.
      now rw test_decl_map_decl.
    Qed.
    Hint Rewrite test_context_mapi : map.

    Lemma test_context_k_ctx (p : term -> bool) (ctx : context) k :
      test_context p ctx = test_context_k (fun k => p) k ctx.
    Proof using Type.
      induction ctx; simpl; auto.
    Qed.

    (** The traversal checks a node's SORTS beside its subterms, and lifting
        touches neither, so each case is the induction hypotheses of the node's
        terms and nothing else.  [tInd], [tConstruct] and [tProj] carry lists of
        plain terms, which [solve_all] handles; the predicate, the branches and
        the two mfixpoints need their own walk. *)
    Lemma on_universes_lift pu pc n k t : on_universes pu pc (lift n k t) = on_universes pu pc t.
    Proof using Type.
      induction t in n, k |- * using term_forall_list_ind; simpl ; auto ; try
        rw ?IHt1 ?IHt2 ?IHt3 ?IHt4; auto.
      all: try solve [solve_all].
      1: destruct X as [hpars [hinds [hctx hret]]].
      1:{ rw /id !forallb_map. rw hret. rw IHt.
          f_equal. 1: solve_all.
          f_equal. 1: solve_all.
          solve_all. do 3 f_equal.
          eapply All_forallb_eq_forallb; tea.
          intros x [hc hb]. rw /test_branch /map_branch_k /=. now rw hb. }
      1:{ rw IHt forallb_map. do 2 f_equal.
          eapply All_forallb_eq_forallb; tea. intros x hx. now rw hx. }
      1-2: rw forallb_map; eapply All_forallb_eq_forallb; tea;
             intros [dna ds dty dbo] [h1 h2]; cbn in *; now rw h1 h2.
      rw test_primu_mapu; eapply test_primu_primProp; tea; eauto.
    Qed.

    Corollary wf_universes_lift n k t : wf_universes (lift n k t) = wf_universes t.
    Proof using cf Σ.
      by apply on_universes_lift.
    Qed.

    Lemma on_universes_subst s k pu pc t :
      All (on_universes pu pc) s ->
      on_universes pu pc (subst s k t) = on_universes pu pc t.
    Proof using cf Σ.
      intros Hs.
      induction t in k |- * using term_forall_list_ind; simpl; auto; try
        rw ?IHt1 ?IHt2 ?IHt3 ?IHt4; auto.
      1:{ destruct (Nat.leb_spec k n); auto.
          destruct nth_error eqn:nth; simpl; auto.
          eapply nth_error_all in nth; eauto.
          simpl in nth. now rw on_universes_lift. }
      all: try solve [solve_all].
      1: destruct X as [hpars [hinds [hctx hret]]].
      1:{ assert (ep : forallb (fun x : term => on_universes pu pc (subst s k x))
                        (pparams p) = forallb (on_universes pu pc) (pparams p))
            by solve_all.
          assert (ei : forallb (fun x : term => on_universes pu pc (subst s k x))
                        (pindices p) = forallb (on_universes pu pc) (pindices p))
            by solve_all.
          assert (eb : forallb (fun x : branch term =>
                         test_branch (pc #|puinst p|) (on_universes pu pc)
                           (map_branch_k (subst s)
                              (fun x0 : list context_decl => x0) k x)) l
                       = forallb (test_branch (pc #|puinst p|)
                                    (on_universes pu pc)) l).
          { eapply All_forallb_eq_forallb; tea.
            intros x [hc hb]. rw /test_branch /map_branch_k /=. now rw hb. }
          rw /id !forallb_map hret IHt. now rw ep ei eb. }
      1:{ rw IHt forallb_map. do 2 f_equal.
          eapply All_forallb_eq_forallb; tea. intros x hx. now rw hx. }
      1-2: rw forallb_map; eapply All_forallb_eq_forallb; tea;
             intros [dna ds dty dbo] [h1 h2]; cbn in *; now rw h1 h2.
      rw test_primu_mapu; eapply test_primu_primProp; tea; eauto.
    Qed.

    Corollary wf_universes_subst s k t :
      All wf_universes s ->
      wf_universes (subst s k t) = wf_universes t.
    Proof using cf Σ.
      by apply on_universes_subst.
    Qed.

  End WfUniverses.
  Arguments wf_universeP {Σ u}.

  Ltac to_prop :=
    repeat match goal with
    | [ H: is_true (?x && ?y) |- _ ] =>
     let x := fresh in let y := fresh in move/andP: H; move=> [x y]; rw ?x ?y; simpl
    end.

  Ltac to_wfu :=
    repeat match goal with
    | [ H: is_true (wf_universeb _ ?x) |- _ ] => apply (elimT (@wf_universeP _ x)) in H
    | [ |- is_true (wf_universeb _ ?x) ] => apply (introT (@wf_universeP _ x))
    | [ H: is_true (on_sortb (wf_universeb _) ?x) |- _ ] => apply (elimT (@wf_sort_reflect _ x)) in H
    | [ |- is_true (on_sortb (wf_universeb _) ?x) ] => apply (introT (@wf_sort_reflect _ x))
    | [ H: is_true (wf_sortb _ ?x) |- _ ] => apply (elimT (@wf_sort_reflect _ x)) in H
    | [ |- is_true (wf_sortb _ ?x) ] => apply (introT (@wf_sort_reflect _ x))
    end.

  Lemma wf_universes_inst {Σ : global_env_ext} univs t u :
    wf Σ ->
    on_udecl_prop Σ.1 univs ->
    wf_instance Σ u  ->
    wf_universes (Σ.1, univs) t ->
    wf_universes Σ (subst_instance u t).
  (** Two facts carry every case: a sort of the declaration's universes is well
      formed at the instance, and so is an instance of them.  What is left is
      the traversal, and the nodes that carry a list of plain terms or a sort
      beside their subterms are then closed by [solve_all]. *)
  Proof using Type gcc positivity_stable.
    intros wfΣ onudecl cu.
    destruct Σ as [Σ0 univs']. cbn in *.
    assert (hsort : forall s, on_sortb (wf_universeb (Σ0, univs)) s ->
              on_sortb (wf_universeb (Σ0, univs')) (subst_instance_sort u s)).
    { intros s hs. to_wfu.
      now eapply (wf_sort_subst_instance_sort (Σ0, univs) univs'). }
    assert (hinst : forall v, forallb (wf_universeb (Σ0, univs)) v ->
              forallb (wf_universeb (Σ0, univs')) (subst_instance_instance u v)).
    { intros v hv.
      rw wf_universeb_instance_forall in hv |- *.
      apply/wf_instanceP.
      eapply (wf_instance_subst_instance Σ0 univs); tea.
      now move/wf_instanceP: hv. }
    induction t using term_forall_list_ind; cbn in *; auto.
    all: try solve [move=> /andP[] *; rtoProp; repeat split; eauto].
    1:{ move=> h. solve_all. }
    (* the two saturated nodes: the instance and then the arguments *)
    1-2: move=> /andP[] hu hargs; apply/andP; split; [now apply hinst|solve_all].
    (* the projection node: the instance, the parameters and the field's sort *)
    2:{ move=> /and4P[] h1 h2 h3 h4. apply/and4P; split; eauto. solve_all. }
    (* the two mfixpoints, whose definitions record a sort *)
    2-3: move=> h; solve_all; rw /map_def_su /=; rtoProp; repeat split; eauto.
    1:{ destruct X as (hpar & hind & hctx & hret).
        move=> h; rtoProp.
        rw [#|subst_instance_instance _ _|]subst_instance_instance_length.
        repeat split; eauto; solve_all.
        rw /test_branch /map_branch /= in b |- *.
        move: b => /andP[] hb1 hb2.
        apply/andP; split; eauto. }
    intro h.
    eapply test_primu_test_primu_tPrimProp; tea; cbn; eauto.
    intros v hv. to_wfu.
    now eapply (wf_universe_subst_instance_univ (Σ0, univs)).
  Qed.

  Lemma weaken_wf_universe Σ Σ' t : wf Σ' -> extends Σ.1 Σ' ->
    wf_universe Σ t ->
    wf_universe (Σ', Σ.2) t.
  Proof using Type.
    intros wfΣ ext.
    intros Hl l inl; specialize (Hl l inl).
    apply LS.union_spec. apply LS.union_spec in Hl as [Hl|Hl]; simpl.
    left; auto.
    right. now eapply global_levels_sub; [apply ext|].
  Qed.

  Lemma weaken_wf_level {Σ : global_env_ext} Σ' t : wf Σ -> wf Σ' -> extends Σ Σ' ->
    wf_level Σ t ->
    wf_level (Σ', Σ.2) t.
  Proof using Type.
    intros wfΣ wfΣ' ext.
    unfold wf_level.
    destruct t; simpl; auto using global_ext_levels_InSet;
    intros; apply LS.union_spec.
    - eapply LS.union_spec in H as [H|H].
      left; auto.
      right; auto. simpl.
      eapply global_levels_sub. apply ext. apply H.
    - cbn. eapply in_var_global_ext in H; eauto.
  Qed.

  Lemma weaken_wf_instance {Σ : global_env_ext} Σ' t : wf Σ -> wf Σ' -> extends Σ.1 Σ' ->
    wf_instance Σ t ->
    wf_instance (Σ', Σ.2) t.
  Proof using Type.
    intros wfΣ wfΣ' ext.
    unfold wf_instance.
    intros H; eapply Forall_impl; eauto.
    intros. now eapply weaken_wf_universe.
  Qed.

  Arguments Universe.of_level : simpl never.
  Lemma test_primu_test_primu_tPrimProp {P : term -> Type} {pu put} {pu' : Universe.t -> bool} {put' : term -> bool} p :
    tPrimProp P p -> test_primu pu put p ->
    (forall u, pu u -> pu' u) ->
    (forall t, P t -> put t -> put' t) ->
    test_primu pu' put' p.
  Proof.
    intros hp ht hf hg.
    destruct p as [? []]; cbn => //.
    destruct a; destruct hp; cbn in *.
    rtoProp. destruct p0. intuition eauto.
    eapply forallb_All in H2. eapply All_prod in a; tea.
    eapply All_forallb, All_impl; tea. intuition eauto. apply hg; intuition auto.
  Qed.

  Lemma weaken_wf_universes {Σ : global_env_ext} Σ' t : wf Σ -> wf Σ' -> extends Σ.1 Σ' ->
    wf_universes Σ t ->
    wf_universes (Σ', Σ.2) t.
  (** The same two facts as at [wf_universes_inst], read at a larger
      environment rather than at an instance, and then the same traversal. *)
  Proof using Type.
    intros wfΣ wfΣ' ext.
    assert (hsort : forall s, on_sortb (wf_universeb Σ) s ->
              on_sortb (wf_universeb (Σ', Σ.2)) s).
    { intros s hs. to_wfu. move: hs. destruct s => //=.
      now apply weaken_wf_universe. }
    assert (hinst : forall v, forallb (wf_universeb Σ) v ->
              forallb (wf_universeb (Σ', Σ.2)) v).
    { intros v hv. eapply forallb_impl; tea.
      now move => ? _ /wf_universeP /weaken_wf_universe /wf_universeP. }
    induction t using term_forall_list_ind; cbn in *; auto.
    all: try solve [move=> /andP[] *; rtoProp; repeat split; eauto].
    1:{ move=> h. solve_all. }
    1-2: move=> /andP[] hu hargs; apply/andP; split; [now apply hinst|solve_all].
    2:{ move=> /and4P[] h1 h2 h3 h4. apply/and4P; split; eauto. solve_all. }
    2-3: move=> h; solve_all; rtoProp; repeat split; eauto.
    1:{ destruct X as (hpar & hind & hctx & hret).
        move=> h; rtoProp. repeat split; eauto; solve_all.
        rw /test_branch in b |- *.
        move: b => /andP[] hb1 hb2.
        apply/andP; split; eauto. }
    intro h.
    eapply test_primu_test_primu_tPrimProp; tea; cbn; eauto.
    intros v hv. to_wfu. now eapply weaken_wf_universe.
  Qed.

  Lemma wf_universes_weaken_full :
    weaken_env_prop_full (lift_typing typing)
      (fun Σ _ t T => wf_universes Σ t && wf_universes Σ T).
  Proof using Type.
    do 2 red. intros.
    to_prop; apply /andP; split; now apply weaken_wf_universes.
  Qed.

  Lemma wf_universes_weaken :
    weaken_env_prop (lift_typing typing)
      (fun Σ _ j => option_default (wf_universes Σ) (j_term j) true && wf_universes Σ (j_typ j) && option_default (wf_sortb Σ) (j_univ j) true).
  Proof using Type.
    intros Σ Σ' φ wfΣ wfΣ' Hext _ j Hj.
    pose proof (fun t => @weaken_wf_universes (Σ, φ) Σ' t wfΣ wfΣ' Hext).
    rtoProp; repeat split; auto.
    1: destruct j_term => //; cbn in *; auto.
    1: destruct j_univ => //; cbn in *; now apply (H (tSort _)).
  Qed.

  (** Weakening between the two ARITIES environments, which a constructor's
      premises are stated at.  It is a named property because it is not a
      consequence of the ambient one, but for [wf_universes] it is the ambient
      one: [arities_env] adds a DECLARATION and no universe, and the levels a
      term's universes are checked against are the environment's
      [universes] field, which [add_global_decl] copies across.  So the property
      at the arities environment IS the property at the environment. *)
  Lemma wf_universes_weaken_arities :
    weaken_arities_strictly_decls_prop (lift_typing typing)
      (fun Σ _ j => option_default (wf_universes Σ) (j_term j) true && wf_universes Σ (j_typ j) && option_default (wf_sortb Σ) (j_univ j) true).
  Proof using Type.
    intros Σ Σ' φ kn mdecl wfΣ wfΣ' Hext Γ j Hj.
    exact (wf_universes_weaken Σ Σ' φ wfΣ wfΣ'
             (strictly_extends_decls_extends_subrel _ _ Hext) Γ j Hj).
  Qed.

  (* [wf_universes_inds] and [wf_universes_mkApps] are DROPPED.  The first was
     about [inds], the substitution that closed a context of arities, which a
     fully applied constructor does not need: its type names its own block
     instead of binding it, so there is no arities substitution to be well
     formed.  The second read the universes of an application SPINE, and a spine
     is now a list of [app_annot], each carrying a domain, a codomain and two
     sorts of its own; the saturated [tInd] and [tConstruct] nodes that used to
     be spines carry their arguments directly, and [on_universes] walks them
     there.  Both are restated, if at all, by whoever needs them: the only
     reader was [wf_types] below, whose inductive and constructor cases read
     the saturated nodes. *)

  Lemma type_local_ctx_wf Σ Γ Δ s : type_local_ctx (fun Σ _ => lift_wf_term (fun t => wf_universes Σ t)) Σ Γ Δ s ->
      All (fun d => option_default (wf_universes Σ) (decl_body d) true && wf_universes Σ (decl_type d)) Δ.
  (** An assumption's walk now also records that the declaration's sort is the
      one the walk is indexed by, so that case carries one component more. *)
  Proof using Type.
    induction Δ as [|[na [b|] ty ds] ?]; simpl.
    1: constructor.
    1: intros [X [Hb Ht]]; constructor; cbn; auto.
    intros [X [[Hb Ht] heq]]; constructor; cbn; auto.
  Qed.

  Lemma consistent_instance_ext_wf Σ univs u : consistent_instance_ext Σ univs u ->
    wf_instance Σ u.
  Proof using Type.
    destruct univs; simpl.
    - destruct u => // /=.
      intros _. constructor.
    - intros [H%forallb_Forall [H' H'']].
      eapply Forall_impl; eauto.
      simpl; intros. eapply LS.subset_spec in H0. now move/subset_levels: H0.
  Qed.

  Ltac specIH :=
    repeat match goal with
    | [ H : on_udecl _ _, H' : on_udecl _ _ -> _ |- _ ] => specialize (H' H)
    end.

  (* [wf_universes_local_ctx_smash] is DROPPED for the same reason: a
     constructor's arguments were typed in [arities_context (ind_bodies mdecl)],
     and this branch has no such context.  Smashing that walk is therefore not a
     statement about anything here. *)

  Lemma wf_universes_local_ctx_nth_error Σ P Pu Γ Δ s n d :
    sorts_local_ctx (fun Σ _ => lift_wfbu_term (P Σ) (Pu Σ)) Σ Γ Δ s ->
    nth_error Δ n = Some d ->
    P Σ (decl_type d).
  (** The walk now records each assumption's sort, and the judgement of a [vass]
      has no term component, so the two cases split the conjunction at different
      widths. *)
  Proof using Type.
    induction Δ as [|[na [b|] ty] Δ] in n, s |- *; simpl; auto.
    1: now rw nth_error_nil.
    1:{ move => [] h hj. rw /lift_wfbu_term /= in hj.
        destruct n; simpl.
        1:{ move=> [= <-] /=. now move/andP: hj => [] /andP[] _ h' _. }
        now eapply IHΔ. }
    destruct s => //.
    move=> [] h [] hj heq. rw /lift_wfbu_term /= in hj.
    destruct n; simpl.
    1:{ move=> [= <-] /=. now move/andP: hj => []. }
    now eapply IHΔ.
  Qed.

  Lemma In_unfold_var x n : In x (unfold n Level.lvar) <-> exists k, k < n /\ (x = Level.lvar k).
  Proof using Type.
    split.
    - induction n => /= //.
      intros [hin|hin]%in_app_or.
      destruct (IHn hin) as [k [lt eq]].
      exists k; auto.
      destruct hin => //. subst x.
      eexists; eauto.
    - intros [k [lt ->]].
      induction n in k, lt |- *. lia.
      simpl. apply in_or_app.
      destruct (lt_dec k n). left; auto.
      right. left. f_equal. lia.
  Qed.

  Lemma wf_abstract_instance Σ decl :
    wf_instance (Σ, decl) (abstract_instance decl).
  Proof using Type.
    destruct decl as [|[u cst]]=> /=.
    red. constructor.
    rw /UContext.instance /AUContext.repr /=.
    rw mapi_unfold.
    red. eapply In_Forall.
    intros x hin. rw in_map_iff in hin. destruct hin as [x' [<- hin]].
    eapply In_unfold_var in hin as [k [lt eq]].
    subst x'. red. cbn.
    intros l; rw LevelExprSet.singleton_spec => -> //=.
    eapply LS.union_spec; left. simpl.
    rw /AUContext.levels /= mapi_unfold.
    eapply (proj2 (LevelSetProp.of_list_1 _ _)).
    apply SetoidList.InA_alt. eexists; split; eauto.
    eapply In_unfold_var. exists k; split; eauto.
  Qed.

  (* A declaration RECORDS the sort of its type, and [mkProd_or_LetIn] puts that
     sort on the binder node it builds, so it is a universe of the declaration
     and is checked here.  Without it [wf_universes_it_mkProd_or_LetIn] cannot
     hold: the fold's result carries sorts that the context alone would not have
     accounted for. *)
  Definition on_decl_universes (fu : Universe.t -> bool) (fc : nat -> term -> bool)
      (d : context_decl) :=
      [&& option_default (on_universes fu fc) d.(decl_body) true,
          on_universes fu fc d.(decl_type)
        & on_sortb fu d.(decl_sort)].

  Definition wf_decl_universes Σ := on_decl_universes (wf_universeb Σ) closedu.

  Definition on_ctx_universes (fu : Universe.t -> bool) (fc : nat -> term -> bool) Γ :=
    forallb (on_decl_universes fu fc) Γ.

  Definition wf_ctx_universes Σ Γ :=
    forallb (wf_decl_universes Σ) Γ.

  (* The two context builders and [projs] are DROPPED here, and each for a
     reason of the same kind.

     [it_mkProd_or_LetIn] and [it_mkLambda_or_LetIn] now thread the SORTS they
     put on the nodes they build, so the fold's result carries one intermediate
     sort per declaration, each built by [sort_of_prod_or_LetIn] out of a
     declaration's recorded sort and the sort below it.  An EQUATION between the
     result's universes and the context's is therefore no longer available: the
     sorts of the intermediate products are well formed as soon as the
     declarations' and the body's are, but the converse fails, since
     [Sort.sort_of_product] collapses into [sSProp].  The statement has to become
     the implication in the direction its reader uses, and its only reader here
     is [wf_types] below.

     [projs] likewise takes the parameters and their sorts now, because each
     projection it emits is an annotated node.  Nothing reads the lemma. *)

  (** The direction of the product builder's equation that survives, and the one
      its readers use: the fold's result carries every sort it puts on a node,
      so the universes of the result give back those of the context and of the
      body.  The converse fails, since [Sort.sort_of_product] can collapse into
      [sSProp] and lose what it was built from. *)
  Lemma wf_universes_it_mkProd_or_LetIn_inv {Σ Γ s T} :
    wf_universes Σ (it_mkProd_or_LetIn Γ s T) ->
    wf_ctx_universes Σ Γ && wf_universes Σ T.
  Proof using Type.
    induction Γ as [|d Γ ih] in s, T |- *; cbn.
    1: auto.
    rw it_mkProd_or_LetIn_cons => /ih.
    rw /wf_ctx_universes /= /wf_decl_universes /on_decl_universes /mkProd_or_LetIn.
    destruct d as [na [b|] ty ds]; cbn; rtoProp; intuition auto.
  Qed.

  (** And the other direction, which the readers that BUILD a type out of a
      context need.  It has to be given the sort as well, since the fold puts one
      on every node it makes, and a sort the fold computes is well formed as soon
      as the declarations' and the body's are: that is
      [wf_sortb_it_sort_of_prod], and the [pcuic] hints for [Sort.sort_of_product]
      are what make it hold. *)
  Lemma wf_sortb_it_sort_of_prod {Σ Γ s} :
    wf_ctx_universes Σ Γ -> wf_sortb Σ s -> wf_sortb Σ (it_sort_of_prod Γ s).
  Proof using Type.
    induction Γ as [|d Γ ih] in s |- *; cbn; auto.
    rw /wf_ctx_universes /= /wf_decl_universes /on_decl_universes
       /sort_of_prod_or_LetIn.
    move=> /andP[] hd hΓ hs. apply ih => //.
    destruct d as [na [b|] ty ds]; cbn in hd |- * => //.
    move: hd => /andP[] _ hds.
    rw /wf_sortb in hs hds |- *. to_wfu. eauto with pcuic.
  Qed.

  Lemma wf_universes_it_mkProd_or_LetIn {Σ Γ s T} :
    wf_ctx_universes Σ Γ -> wf_sortb Σ s -> wf_universes Σ T ->
    wf_universes Σ (it_mkProd_or_LetIn Γ s T).
  Proof using Type.
    induction Γ as [|d Γ ih] in s, T |- *; cbn; auto.
    rw /wf_ctx_universes /= => /andP[] hd hΓ hs hT.
    rw it_mkProd_or_LetIn_cons. apply ih => //.
    1:{ rw /sort_of_prod_or_LetIn.
        move: hd; rw /wf_decl_universes /on_decl_universes.
        destruct d as [na [b|] ty ds]; cbn => /andP[] _ hds => //.
        rw /wf_sortb in hs hds |- *. to_wfu. eauto with pcuic. }
    rw /mkProd_or_LetIn.
    move: hd; rw /wf_decl_universes /on_decl_universes.
    destruct d as [na [b|] ty ds]; cbn.
    1:{ move=> /and3P[] hb hty hds. rtoProp; repeat split => //. }
    move=> /andP[] hty hds. rtoProp; repeat split => //.
  Qed.

  (** The lambda builder threads the TYPE of the term it abstracts as well as
      that type's sort, so this one takes both. *)
  Lemma wf_universes_it_mkLambda_or_LetIn {Σ Γ T s t} :
    wf_ctx_universes Σ Γ -> wf_universes Σ T -> wf_sortb Σ s ->
    wf_universes Σ t ->
    wf_universes Σ (it_mkLambda_or_LetIn Γ T s t).
  Proof using cf gc gcc positivity_stable.
    induction Γ as [|d Γ ih] in T, s, t |- *; cbn; auto.
    rw /wf_ctx_universes /= => /andP[] hd hΓ hT hs ht.
    rw it_mkLambda_or_LetIn_cons. apply ih => //.
    (* the type of the abstraction, which is the product or the zeta reduct *)
    - rw /type_of_lambda_or_LetIn.
      move: hd; rw /wf_decl_universes /on_decl_universes.
      destruct d as [na [b|] ty ds]; cbn.
      1:{ move=> /and3P[] hb hty hds.
          rw -/(wf_universes _ _) wf_universes_subst //. now constructor. }
      move=> /andP[] hty hds. rtoProp; repeat split => //.
    - rw /type_of_lambda_or_LetIn.
      move: hd; rw /wf_decl_universes /on_decl_universes.
      destruct d as [na [b|] ty ds]; cbn => // /andP[] hty hds.
      rw /wf_sortb in hs hds |- *. to_wfu. eauto with pcuic.
    - rw /mkLambda_or_LetIn.
      move: hd; rw /wf_decl_universes /on_decl_universes.
      destruct d as [na [b|] ty ds]; cbn.
      1:{ move=> /and3P[] hb hty hds. rtoProp; repeat split => //. }
      move=> /andP[] hty hds. rtoProp; repeat split => //.
  Qed.

  Lemma wf_extended_subst Σ Γ n :
    wf_ctx_universes Σ Γ ->
    All (fun t : term => wf_universes Σ t) (extended_subst Γ n).
  Proof using cf.
    induction Γ as [|[na [b|] ty] Γ] in n |- *; simpl; auto.
    move=> /andP []; rw /wf_decl_universes /= => /andP [] wfb wfty wfΓ.
    constructor; eauto. rw wf_universes_subst //. now apply IHΓ.
    now rw wf_universes_lift. eauto.
    move=> /andP []; rw /wf_decl_universes /= => wfty wfΓ.
    constructor; eauto.
  Qed.

  (** Expanding a context's lets substitutes its extended substitution into a
      lifted term, so it leaves a term's universes alone. *)
  Lemma wf_universes_expand_lets Σ Γ t :
    wf_ctx_universes Σ Γ ->
    wf_universes Σ (expand_lets Γ t) = wf_universes Σ t.
  Proof using cf.
    intro hΓ. rw /expand_lets /expand_lets_k.
    rw wf_universes_subst; [now apply wf_extended_subst|].
    now rw wf_universes_lift.
  Qed.

  (** A context's universes under an instance, which is [wf_universes_inst] on
      each of a declaration's three components. *)
  Lemma wf_ctx_universes_inst {Σ : global_env_ext} univs Δ u :
    wf Σ ->
    on_udecl_prop Σ.1 univs ->
    wf_instance Σ u ->
    wf_ctx_universes (Σ.1, univs) Δ ->
    wf_ctx_universes Σ (subst_instance u Δ).
  Proof using Type gcc positivity_stable.
    intros wfΣ ond cu.
    rw /wf_ctx_universes /subst_instance /subst_instance_context /map_context_su
       forallb_map.
    apply forallb_impl => d _.
    rw /wf_decl_universes /on_decl_universes /map_decl_su /=.
    move=> /and3P[] hb hty hds. apply/and3P; split.
    - destruct d.(decl_body) => //=. now eapply wf_universes_inst.
    - now eapply wf_universes_inst.
    - move: hds. rw /wf_sortb. to_wfu.
      destruct Σ as [Σ0 φ]; cbn in *.
      move=> hds. to_wfu.
      now eapply (wf_sort_subst_instance_sort (Σ0, univs) φ).
  Qed.

  Lemma closedu_compare_decls k Γ Δ :
    PCUICEquality.eq_context_upto_names Γ Δ ->
    test_context (closedu k) Γ = test_context (closedu k) Δ.
  Proof using Type.
    induction 1; cbn; auto.
    f_equal; auto. destruct r; subst; auto.
  Qed.

  (* [closedu_mkApps] is DROPPED, as [wf_universes_mkApps] is: a spine is a list
     of [app_annot] now.  Its one reader was
     [closed_ind_predicate_context] below, and the type it looks at is a
     saturated [tInd] node rather than a spine, so it reads the node. *)

  (* ======================================================================= *)
  (** ** Application spines                                                   *)
  (*                                                                           *)
  (*  A spine is a list of ANNOTATIONS now, each carrying a domain, a codomain  *)
  (*  and their two sorts beside the argument, so the universes of an           *)
  (*  application are those of its head together with those of every            *)
  (*  annotation.  The two lemmas below are what a COMPUTED application needs,  *)
  (*  and the type of a match is one: [app_spine] reads its annotations off the  *)
  (*  telescope the head's type presents, so they are well formed as soon as    *)
  (*  that telescope, its sort and its conclusion are.                          *)
  (* ======================================================================= *)

  Definition on_annot_universes (fu : Universe.t -> bool)
      (fc : nat -> term -> bool) (a : app_annot) :=
    [&& on_sortb fu a.(aa_sdom), on_sortb fu a.(aa_scod),
        on_universes fu fc a.(aa_dom), on_universes fu fc a.(aa_cod)
      & on_universes fu fc a.(aa_arg)].

  Definition wf_annot_universes Σ := on_annot_universes (wf_universeb Σ) closedu.

  Lemma wf_universes_mkApps Σ f args :
    wf_universes Σ (mkApps f args)
    = wf_universes Σ f && forallb (wf_annot_universes Σ) args.
  Proof using Type.
    induction args as [|a args ih] in f |- *; cbn.
    1: now rw andb_true_r.
    rw -/(wf_universes _ _) ih /mkApp /wf_universes /wf_annot_universes
       /on_annot_universes /=.
    ring.
  Qed.

  Lemma wf_universes_app_spine_tel {Σ Δt s T σ args} :
    wf_ctx_universes Σ Δt -> wf_sortb Σ s -> wf_universes Σ T ->
    All (fun t => wf_universes Σ t) σ ->
    All (fun t => wf_universes Σ t) args ->
    forallb (wf_annot_universes Σ) (app_spine_tel Δt s T σ args).
  Proof using cf gc gcc positivity_stable.
    induction Δt as [|d Δt ih] in T, s, σ, args |- *; cbn; auto.
    rw /wf_ctx_universes /= => /andP[] hd hΔ hs hT hσ hargs.
    move: hd; rw /wf_decl_universes /on_decl_universes.
    destruct d as [na [b|] ty ds]; cbn.
    (* a let consumes no argument and contributes its own body *)
    1:{ move=> /and3P[] hb hty hds. apply ih => //.
        constructor => //. rw -/(wf_universes _ _) wf_universes_subst //. }
    move=> /andP[] hty hds.
    destruct args as [|a args] => //=.
    (* the [wf_ctx_universes] of the remaining telescope, read in either order *)
    assert (hrev : wf_ctx_universes Σ (List.rev Δt))
      by (rw /wf_ctx_universes forallb_rev; exact hΔ).
    depelim hargs.
    rw /wf_annot_universes /on_annot_universes /mk_app_annot /=.
    apply/andP; split.
    1:{ apply/and5P; split.
        (* the binder's own sort, then the sort of the residual product *)
        - exact hds.
        - exact (wf_sortb_it_sort_of_prod hrev hs).
        (* the domain and the codomain, both under the arguments taken so far *)
        - rw -/(wf_universes _ _) wf_universes_subst //.
        - rw -/(wf_universes _ _) wf_universes_subst //.
          exact (wf_universes_it_mkProd_or_LetIn hrev hs hT).
        - exact i. }
    apply ih => //. now constructor.
  Qed.

  Corollary wf_universes_app_spine {Σ Δ s T args} :
    wf_ctx_universes Σ Δ -> wf_sortb Σ s -> wf_universes Σ T ->
    All (fun t => wf_universes Σ t) args ->
    forallb (wf_annot_universes Σ) (app_spine Δ s T args).
  Proof using cf gc gcc positivity_stable.
    intros hΔ hs hT hargs. rw /app_spine.
    apply wf_universes_app_spine_tel => //; try constructor.
    rw /wf_ctx_universes forallb_rev. exact hΔ.
  Qed.

  Lemma closedu_abstract_instance univs : closedu_instance #|abstract_instance univs| (abstract_instance univs).
  Proof using Type.
    destruct univs as [|[l csts]] => // /=.
    rw /UContext.instance /AUContext.repr.
    rw /closedu_instance //= /closedu_universe forallb_map forallb_mapi //.
    intros i hi. cbn; len. apply LevelExprSet.for_all_spec; tc.
    move=> l' /LevelExprSet.singleton_spec => -> //=.
    rw /closedu_level_expr //=. now eapply Nat.ltb_lt.
  Qed.

  Abbreviation closedu_ctx k := (test_context (closedu k)).

  Lemma closedu_lift k n k' t :
    closedu k (lift n k' t) = closedu k t.
  Proof using Type.
    induction t in k' |- * using term_forall_list_ind; cbn; auto; intros; solve_all.
    - rw IHt.
      rw /map_predicate_k /= /test_predicate /test_predicate_ku /= /id.
      rw b.
      f_equal. f_equal. f_equal. f_equal. f_equal. f_equal.
      all: solve_all.
      rw /map_branch_k /test_branch /=. f_equal.
      now rw b0.
    - rw /test_def /map_def /=. now rw a b.
    - rw /test_def /map_def /=. now rw a b.
    - rw test_primu_mapu; eapply test_primu_primProp; tea; eauto.
  Qed.

  Ltac try_hyp :=
    multimatch goal with H : _ |- _ => eapply H end.

  Ltac crush := repeat (solve_all; try try_hyp; cbn).


  Lemma closedu_subst k s k' t :
    forallb (closedu k) s && closedu k t ->
    closedu k (subst s k' t).
  Proof using Type.
    Ltac t := repeat (solve_all; try try_hyp).
    induction t in k' |- * using term_forall_list_ind; cbn; auto; intros;
      try solve [t].
    - destruct Nat.leb => //.
      destruct nth_error eqn:eq => //.
      rw closedu_lift.
      eapply nth_error_forallb in eq; tea. solve_all.
    - unfold test_predicate_ku in *. unfold test_branch in *. crush.
    - unfold test_def in *; crush.
    - unfold test_def in *; crush.
  Qed.

  Lemma closedu_subst_context k s k' Γ :
    forallb (closedu k) s && closedu_ctx k Γ ->
    closedu_ctx k (subst_context s k' Γ).
  Proof using Type.
    rw /subst_context.
    induction Γ.
    * cbn; auto.
    * rtoProp. intros []. cbn in H0. rtoProp.
      rw fold_context_k_snoc0 /= IHΓ //. crush.
      unfold test_decl in *. crush.
      destruct decl_body eqn:heq => /= //.
      rw closedu_subst //. crush.
      rw closedu_subst //. crush.
  Qed.

  Lemma closedu_lift_context k n k' Γ :
    closedu_ctx k (lift_context n k' Γ) = closedu_ctx k Γ.
  Proof using Type.
    rw /lift_context.
    induction Γ.
    * cbn; auto.
    * rtoProp.
      rw fold_context_k_snoc0 /= IHΓ //.
      unfold test_decl in *.
      cbn.
      rw closedu_lift.
      destruct (decl_body a) => /= //.
      rw closedu_lift //.
  Qed.

  Lemma closedu_extended_subst k Γ k' :
    closedu_ctx k Γ ->
    forallb (closedu k) (extended_subst Γ k').
  Proof using Type.
    induction Γ in k' |- *; cbn; auto. destruct a as [na [b|] ty] => /= //.
    unfold test_decl; move/andP=> [] clΓ /= cld. apply/andP. split.
    eapply closedu_subst. rw IHΓ // /= closedu_lift. crush.
    now rw IHΓ.
    unfold test_decl; move/andP=> [] clΓ /= cld. now apply IHΓ.
  Qed.

  Lemma closedu_expand_lets_ctx k Γ Δ :
    closedu_ctx k Γ && closedu_ctx k Δ ->
    closedu_ctx k (expand_lets_ctx Γ Δ).
  Proof using Type.
    rw /expand_lets_ctx /expand_lets_k_ctx.
    move/andP => [] clΓ clΔ.
    apply closedu_subst_context.
    rw closedu_extended_subst // /= closedu_lift_context //.
  Qed.

  Lemma closedu_smash_context_gen k Γ Δ :
    closedu_ctx k Γ -> closedu_ctx k Δ ->
    closedu_ctx k (smash_context Γ Δ).
  Proof using Type.
    induction Δ in Γ |- *; cbn; auto.
    move=> clΓ /andP[] clΔ cla.
    destruct a as [na [b|] ty] => //.
    - apply IHΔ => //. apply closedu_subst_context => /= //.
      now move/andP: cla => [] /= -> clty.
    - apply IHΔ => //.
      now rw test_context_app clΓ /= andb_true_r.
  Qed.

  Lemma closedu_smash_context k Δ :
    closedu_ctx k Δ ->
    closedu_ctx k (smash_context [] Δ).
  Proof using Type.
    apply closedu_smash_context_gen => //.
  Qed.

  Lemma wf_level_closed {Σ : global_env} {wfΣ : wf Σ} univs l :
    on_udecl_prop Σ univs ->
    wf_level (Σ, univs) l -> closedu_level #|polymorphic_instance univs| l.
  Proof using Type.
    intros ond Ht; destruct l => //.
    cbn in Ht. unfold closedu_level.
    cbn. red in Ht.
    eapply in_var_global_ext in Ht => //.
    cbn in Ht.
    destruct (udecl_prop_in_var_poly (Σ := (Σ, univs)) ond Ht) as [ctx eq].
    cbn in eq. subst univs.
    cbn in Ht. cbn. unfold AUContext.levels in Ht.
    eapply (proj1 (LevelSetProp.of_list_1 _ _)) in Ht.
    eapply InA_In_eq in Ht.
    destruct ctx as [names cstrs].
    unfold AUContext.repr in Ht |- *. cbn in *. len.
    rw mapi_unfold in Ht. eapply In_unfold_var in Ht as [k []].
    eapply Nat.leb_le. noconf H0. lia.
  Qed.

  Lemma wf_universe_closed {Σ : global_env} {wfΣ : wf Σ} univs u :
    on_udecl_prop Σ univs ->
    wf_universe (Σ, univs) u -> closedu_universe #|polymorphic_instance univs| u.
  Proof using Type.
    intros ond Ht.
    cbn in Ht. unfold closedu_universe.
    eapply LevelExprSet.for_all_spec.
    intros x y ?; subst; auto.
    intros i hi. specialize (Ht i hi).
    unfold closedu_level_expr.
    apply (wf_level_closed (Σ := Σ)) => //.
  Qed.

  Lemma wf_sort_closed {Σ : global_env} {wfΣ : wf Σ} univs s :
    on_udecl_prop Σ univs ->
    wf_sort (Σ, univs) s -> closedu_sort #|polymorphic_instance univs| s.
  Proof using Type.
    destruct s => //=.
    apply wf_universe_closed.
  Qed.

  Lemma wf_instance_closed {Σ : global_env} {wfΣ : wf Σ} {univs u} :
    on_udecl_prop Σ univs ->
    wf_instance (Σ, univs) u ->
    closedu_instance #|polymorphic_instance univs| u.
  Proof using Type.
    intros ond Ht.
    red in Ht. unfold closedu_instance. solve_all.
    now eapply (wf_universe_closed (Σ := Σ)).
  Qed.

  Lemma wf_universe_make Σ u : wf_universe Σ (Universe.of_level u) -> wf_level Σ u.
  Proof.
    rw /wf_universe /= => hl; rw /wf_level.
    apply (hl (u, 0)). lsets.
  Qed.

  Lemma wf_universes_closedu {Σ : global_env} {wfΣ : wf Σ} {univs t} :
    on_udecl_prop Σ univs ->
    wf_universes (Σ, univs) t -> closedu #|polymorphic_instance univs| t.
  Proof using Type.
    intros ond.
    assert (hsort : forall s, on_sortb (wf_universeb (Σ, univs)) s ->
              closedu_sort #|polymorphic_instance univs| s).
    { intros s hs. apply (wf_sort_closed (Σ := Σ)) => //.
      to_wfu. exact hs. }
    assert (hinst : forall v, forallb (wf_universeb (Σ, univs)) v ->
              closedu_instance #|polymorphic_instance univs| v).
    { intros v hv. eapply (wf_instance_closed (Σ := Σ)) => //.
      rw wf_universeb_instance_forall in hv. now move/wf_instanceP: hv. }
    induction t using term_forall_list_ind; cbn in *; auto.
    all: try solve [move=> /andP[] *; rtoProp; repeat split; eauto].
    1:{ move=> h. solve_all. }
    1-2: move=> /andP[] hu hargs; apply/andP; split; [now apply hinst|solve_all].
    2:{ move=> /and4P[] h1 h2 h3 h4. rtoProp; repeat split; eauto; solve_all. }
    2-3: move=> h; solve_all; rw /test_def /=; rtoProp; repeat split; eauto.
    1:{ destruct X as (hpar & hind & hctx & hret).
        move=> h; rtoProp.
        rw /test_predicate_ku /=.
        rtoProp; repeat split; eauto; solve_all.
        rw /test_branch in b |- *.
        move: b => /andP[] hb1 hb2.
        apply/andP; split; eauto. }
    intro h.
    eapply test_primu_test_primu_tPrimProp; tea; cbn; eauto.
    intros v hv. to_wfu.
    now eapply (wf_universe_closed (Σ := Σ)).
  Qed.

  Lemma wf_ctx_universes_closed {Σ} {wfΣ : wf Σ} {univs ctx} :
    on_udecl_prop Σ univs ->
    wf_ctx_universes (Σ, univs) ctx ->
    closedu_ctx #|polymorphic_instance univs| ctx.
  Proof using Type.
    intros ond. induction ctx => //.
    rw /wf_ctx_universes /= => /andP[] wfa wfctx.
    rw IHctx // /=.
    (* [wf_decl_universes] tests the declaration's SORT as well, which
       [closedu_ctx] does not look at, so the hypothesis is one conjunct wider
       than the goal, and a declaration with no body one narrower than one with
       a body. *)
    unfold wf_decl_universes, on_decl_universes, test_decl in *.
    destruct a as [na [b|] ty ds]; cbn in *.
    - move/and3P: wfa => [] hb hty _.
      now rw (wf_universes_closedu ond hb) (wf_universes_closedu ond hty).
    - move/andP: wfa => [] hty _.
      now rw (wf_universes_closedu ond hty).
  Qed.


  Lemma closedu_reln k Γ k' acc :
    closedu_ctx k Γ ->
    forallb (closedu k) acc ->
    forallb (closedu k) (reln acc k' Γ).
  Proof using Type.
    induction Γ in acc, k' |- *; cbn; auto.
    destruct a as [na [b|] ty] => /= //.
    - unfold test_decl; move/andP=> [] clΓ /= cld. now eapply IHΓ.
    - unfold test_decl; move/andP=> [] clΓ /= cld clacc; now apply IHΓ => //.
  Qed.

  Lemma closedu_to_extended_list_k k Γ k' :
    closedu_ctx k Γ ->
    forallb (closedu k) (to_extended_list_k Γ k').
  Proof using Type.
    intros clΓ. apply closedu_reln => //.
  Qed.

  Lemma closed_ind_predicate_context {Σ ind mdecl idecl} {wfΣ : wf Σ} :
    declared_inductive Σ ind mdecl idecl ->
    closedu_ctx #|polymorphic_instance (ind_universes mdecl)|
        (ind_params mdecl) ->
    closedu_ctx #|polymorphic_instance (ind_universes mdecl)|
            (ind_indices idecl) ->
    test_context (closedu #|abstract_instance (ind_universes mdecl)|) (ind_predicate_context ind mdecl idecl).
  Proof using Type.
    intros decli.
    (* the declaration the context puts in front is typed by a SATURATED [tInd]
       node, whose universes are the abstract instance and its arguments *)
    rw /ind_predicate_context; cbn.
    rw closedu_abstract_instance /= => clpars clinds.
    apply/andP; split.
    * apply closedu_expand_lets_ctx. now rw clpars clinds.
    * apply closedu_to_extended_list_k.
      rw test_context_app.
      rw (closedu_smash_context _ _ clpars).
      apply closedu_expand_lets_ctx => //.
      now rw clpars.
  Qed.

  (* [closedu_inds] is DROPPED with [wf_universes_inds]: there is no arities
     substitution to be closed. *)

  Theorem wf_types :
    env_prop (fun Σ Γ t T => wf_universes Σ t && wf_universes Σ T)
      (fun Σ _ j => lift_wfbu_term (wf_universes Σ) (wf_sortb Σ) j)
      (fun Σ Γ => wf_ctx_universes Σ Γ).
  Proof using Type gcc positivity_stable.
    apply typing_ind_env; unfold lift_wfbu_term; intros; rename_all_hyps; cbn;
      rw -!/(wf_universes _ _); specIH; to_prop; cbn; auto.
    (* the judgement *)
    1:{ eapply MRReflect.introT. 1: apply lift_wfu_wfbu_term.
        apply lift_typing_subjtyp with (1 := X) => //= t T [] _ /andP[] //. }
    (* the context: a declaration's recorded SORT is one of its universes *)
    1:{ apply All_local_env_cst, All_forallb in X0.
        apply forallb_impl with (2 := X0) => [] [na bo ty ds] _ //=.
        rw /wf_decl_universes /on_decl_universes /=.
        move=> /andP[] /andP[] h1 h2 h3. apply/and3P; split; assumption. }
    (* a variable *)
    1:{ rw wf_universes_lift. eapply forallb_nth_error with (n := n) in H0.
        rw heq_nth_error /= in H0.
        rw /wf_decl_universes /on_decl_universes /= in H0.
        now move/and3P: H0 => []. }
    (* the sort and the product *)
    1-2: rtoProp; repeat split; to_wfu; cbn in *; eauto with pcuic.
    1-3: to_wfu; eauto with pcuic.
    (* the let and the application, whose types are substituted *)
    1-2: rtoProp; repeat split; cbn in *; auto; rw wf_universes_subst;
           [constructor; auto; constructor|assumption].
    (* a constant, at the instance the node records *)
    1:{ apply/andP; split.
        1:{ rw wf_universeb_instance_forall. apply/wf_instanceP.
            eapply consistent_instance_ext_wf; eauto. }
        pose proof (declared_constant_inv _ _ _ _ wf_universes_weaken
                      wf_universes_weaken_arities wf X H0) as hcst.
        move: hcst => [] /andP[] /andP[] _ hty _ _.
        unshelve eapply declared_constant_to_gen in H0; eauto.
        epose proof (weaken_lookup_on_global_env' Σ.1 _ _ wf H0).
        eapply wf_universes_inst. 2:eauto. all:eauto.
        now eapply consistent_instance_ext_wf. }
    (* a fully applied inductive type: the instance, the arguments the node
       carries, and the DECLARED sort at that instance, which the arity's own
       well-formedness gives through the product builder *)
    1:{ assert (hargs : All (fun t => wf_universes Σ t) args).
        { clear -X0. induction X0; try constructor; auto.
          now move/andP: (snd t0) => []. }
        pose proof (oib := declared_inductive_inv wf_universes_weaken
                             wf_universes_weaken_arities wf X isdecl).
        move: (onArity oib) => /andP[] /andP[] _ hty _.
        rw (ind_arity_eq oib) in hty.
        move: (wf_universes_it_mkProd_or_LetIn_inv hty) => /andP[] _.
        move/wf_universes_it_mkProd_or_LetIn_inv => /andP[] _ hsort.
        apply/andP; split.
        1:{ apply/andP; split.
            1: (rw wf_universeb_instance_forall; apply/wf_instanceP;
                now eapply consistent_instance_ext_wf).
            now apply All_forallb. }
        cbn in hsort. to_wfu.
        eapply (wf_sort_subst_instance_sort (Σ.1, ind_universes mdecl) Σ.2); eauto.
        now eapply consistent_instance_ext_wf. }
    (* a projection: every universe of the node is a premise of the rule *)
    3:{ (* the recorded instance's consistency is a premise now, so the two
           induction hypotheses this case reads are found by their shape *)
        match goal with
        | hc : is_true (wf_universes _ (tInd _ _ _)) ,
          hs : is_true (wf_universes _ (tSort _)) |- _ =>
            cbn in hc, hs; move/andP: hc => [] hu hargs; rw hu hargs hs //
        end. }
    (* the two fixpoints: a definition's recorded sort is one of its
       universes, and [on_def_type] types its type AT that sort *)
    3:{ clear X X1. rw /on_def_type /on_def_body in X0, X2. cbn in *.
        apply/andP; split.
        1:{ apply All_forallb. eapply All_prod in X2; [|exact X0]. solve_all. }
        eapply nth_error_all in X0; tea. cbn in X0. now move/andP: X0 => []. }
    3:{ clear X X1. rw /on_def_type /on_def_body in X0, X2. cbn in *.
        apply/andP; split.
        1:{ apply All_forallb. eapply All_prod in X2; [|exact X0]. solve_all. }
        eapply nth_error_all in X0; tea. cbn in X0. now move/andP: X0 => []. }
    (* A fully applied CONSTRUCTOR.  Its type is computed: the parameters the
       node carries, followed by [cstr_node_indices], the declared indices at
       the node's instance with the arguments substituted.  The declaration's
       own well-formedness supplies the three pieces that computation reads,
       and it supplies them through [cstr_eq]: the constructor's type is the
       parameters, then its arguments, then a conclusion which is a saturated
       [tInd] node carrying the indices. *)
    1:{ assert (hargs : All (fun t => wf_universes Σ t) args).
        { clear -X0. induction X0; try constructor; auto.
          now move/andP: (snd t0) => []. }
        assert (hcu : wf_instance Σ u) by (now eapply consistent_instance_ext_wf).
        assert (hu : forallb (wf_universeb Σ) u)
          by (rw wf_universeb_instance_forall; now apply/wf_instanceP).
        pose proof (onc := declared_constructor_inv wf_universes_weaken
                             wf_universes_weaken_arities wf X isdecl).
        destruct onc as [cs [hnth onc]].
        move: (on_ctype onc) => /andP[] /andP[] _ hcty _.
        rw (cstr_eq onc) in hcty.
        move: (wf_universes_it_mkProd_or_LetIn_inv hcty) => /andP[] hpars.
        move/wf_universes_it_mkProd_or_LetIn_inv => /andP[] hcargs hconcl.
        (* the declared indices, read off the conclusion's [tInd] node *)
        cbn in hconcl. move: hconcl => /andP[] _.
        rw forallb_app => /andP[] _ hcind.
        pose proof (isdecl' := isdecl).
        unshelve eapply declared_constructor_to_gen in isdecl'; eauto.
        have ond : on_udecl_prop Σ.1 (ind_universes mdecl)
          by exact (weaken_lookup_on_global_env' Σ.1 _ _ wf
                      (proj1 (proj1 isdecl'))).
        (* the telescope the arguments run along, at the node's instance *)
        assert (htel : wf_ctx_universes Σ (cstr_telescope ind mdecl cdecl u)).
        { rw /cstr_telescope /app_context /wf_ctx_universes forallb_app.
          apply/andP; split;
            apply (wf_ctx_universes_inst (ind_universes mdecl)) => //. }
        assert (hcind' : All (fun t => wf_universes Σ t)
                           (subst_instance u (cstr_indices cdecl))).
        { apply forallb_All in hcind. rw /subst_instance /subst_instance_list.
          apply All_map. eapply All_impl; tea. cbn. intros t ht.
          now eapply wf_universes_inst. }
        assert (hind : All (fun t => wf_universes Σ t)
                         (cstr_node_indices ind mdecl cdecl u args)).
        { rw /cstr_node_indices. apply All_map. eapply All_impl; tea. cbn.
          intros t ht.
          rw wf_universes_subst; [now apply All_rev|].
          now rw wf_universes_expand_lets. }
        apply/and3P; split.
        - rw hu. now apply All_forallb.
        - exact hu.
        - rw forallb_app. apply/andP; split; apply All_forallb;
            [now apply All_firstn|exact hind]. }
    (* A match.  Its type is computed too: the motive, which abstracts the
       return type over the predicate context, applied along the spine that
       context presents.  [wf_universes_mkApps], [wf_universes_app_spine] and
       the lambda builder are what read those annotations, and every input they
       ask for is a premise of the rule.  The predicate's and the branches'
       contexts are compared to the DECLARED ones, so their [closedu] tests go
       through the declaration, as in the legacy proof. *)
    pose proof (oib := declared_inductive_inv wf_universes_weaken
                         wf_universes_weaken_arities wf X isdecl).
    move: (onArity oib) => /andP[] /andP[] _ hty _.
    rw (ind_arity_eq oib) in hty.
    move: (wf_universes_it_mkProd_or_LetIn_inv hty) => /andP[] hpars.
    move/wf_universes_it_mkProd_or_LetIn_inv => /andP[] hinds _.
    pose proof (isdecl' := isdecl).
    unshelve eapply declared_inductive_to_gen in isdecl'; eauto.
    have ond : on_udecl_prop Σ.1 (ind_universes mdecl)
      by exact (weaken_lookup_on_global_env' Σ.1 _ _ wf (proj1 isdecl')).
    pose proof (clpars := wf_ctx_universes_closed ond hpars).
    pose proof (clinds := wf_ctx_universes_closed ond hinds).
    cbn in H10. move: H10 => /andP[] hpu. rw forallb_app => /andP[] hpp hpi.
    apply/andP; split.
    1:{ apply/and5P; split.
        - exact hpu.
        - rw heq_pindices hpp hpi //.
        - rw (consistent_instance_length H2).
          erewrite closedu_compare_decls; [|exact X0].
          now apply (closed_ind_predicate_context (Σ := Σ.1) isdecl).
        - rw heq_psort. cbn in H6. rw H6 //.
        - have wfbrctx : All (fun cdecl =>
              closedu_ctx #|polymorphic_instance (ind_universes mdecl)|
                (cstr_args cdecl)) (ind_ctors idecl).
          { pose proof (onc := onConstructors oib).
            clear -wf ond onc. red in onc. solve_all.
            move: (on_ctype X) => /andP[] /andP[] _ wfty _.
            rw (cstr_eq X) in wfty.
            move: (wf_universes_it_mkProd_or_LetIn_inv wfty) => /andP[] _.
            move/wf_universes_it_mkProd_or_LetIn_inv => /andP[] clargs _.
            now apply (wf_ctx_universes_closed ond clargs). }
          rw (consistent_instance_length H2). solve_all.
          rw /test_branch. apply/andP; split; [|exact H12].
          erewrite closedu_compare_decls; [|exact a0].
          rw /cstr_branch_context. apply closedu_expand_lets_ctx.
          now rw clpars a. }
    reflexivity.
    (* A primitive value.  A scalar's type is a constant at the empty
       instance; an array's universe is a premise of the rule, its type
       applies the array constant at that universe to the element type, under
       the sort annotations the universe determines. *)
    1:{ destruct X0 as [i|f|s|a wfl hty hdef hvals]; cbn.
        1-3: reflexivity.
        move: hty => /andP[] hty _. move: hdef => /andP[] hdef _.
        have hvals' : forallb (wf_universes Σ) a.(array_value).
        { apply All_forallb. eapply All_impl; tea. move=> t /andP[] //. }
        have hu : wf_universeb Σ a.(array_universe) by apply/wf_universeP.
        rw -!/(wf_universes _ _) hu hvals' hty hdef /=.
        rw prim_type_equation_4 /wf_universes /=.
        rw -!/(wf_universes _ _) hty hu /=.
        have hsucc : wf_universeb Σ (Universe.succ a.(array_universe)).
        { apply/wf_universeP. exact (wf_sort_super (u := sType a.(array_universe)) wfl). }
        now rw hsucc. }
    (* the lift rules: the two sorts of a lift are well formed *)
    all: rtoProp; repeat split; to_wfu; cbn in *; rtoProp; eauto with pcuic.
    all: match goal with H : is_true (on_sortb (wf_universeb _) ?x) |- wf_sort _ ?x =>
           exact (elimT (@wf_sort_reflect _ x) H) end.
Qed.

  Lemma typing_wf_universes {Σ : global_env_ext} {Γ t T} :
    wf Σ ->
    Σ ;;; Γ |- t : T -> wf_universes Σ t && wf_universes Σ T.
  Proof using Type gcc positivity_stable.
    intros wfΣ Hty.
    exact (env_prop_typing wf_types _ wfΣ _ _ _ Hty).
  Qed.

  Lemma typing_sort_wf {Σ : global_env_ext} {Γ s T} :
    wf Σ ->
    Σ ;;; Γ |- tSort s : T -> wf_sort Σ s.
  Proof using Type gcc positivity_stable.
    intros wfΣ Hty.
    apply typing_wf_universes in Hty as [wfs _]%andb_and; auto.
    cbn in wfs. now to_wfu.
  Qed.

  (** One checker configuration cannot type both propositional sorts, even
      in different local contexts. *)
  Lemma typing_propositional_exclusive {Σ : global_env_ext} {Γ Δ T U} :
    wf Σ ->
    Σ ;;; Γ |- tSort sProp : T ->
    Σ ;;; Δ |- tSort sSProp : U -> False.
  Proof using Type gcc positivity_stable.
    intros wfΣ hProp hSProp.
    apply (wf_sort_propositional_exclusive Σ).
    split; eapply typing_sort_wf; eassumption.
  Qed.

  Lemma typing_wf_sort {Σ : global_env_ext} {Γ t s} :
    wf Σ ->
    Σ ;;; Γ |- t : tSort s -> wf_sort Σ s.
  Proof using Type gcc positivity_stable.
    intros wfΣ Hty.
    apply typing_wf_universes in Hty as [_ wfs]%andb_and; auto.
    cbn in wfs. now to_wfu.
  Qed.

  Lemma isType_wf_universes {Σ Γ T} : wf Σ.1 -> isType Σ Γ T -> wf_universes Σ T.
  Proof using Type gcc positivity_stable.
    intros wfΣ (_ & s & Hs & _). now eapply typing_wf_universes in Hs as [HT _]%andb_and.
  Qed.

End CheckerFlags.

Arguments wf_universeP {Σ u}.
#[local] Hint Resolve wf_sort_type1 wf_sort_super wf_sort_sup wf_sort_product : pcuic.

#[local] Hint Extern 4 (wf_sort _ ?u) =>
  match goal with
  [ H : typing _ _ _ (tSort u) |- _ ] => apply (typing_wf_sort _ H)
  end : pcuic.

End AbstractPositivity.

Arguments wf_universeP {Σ u}.

#[global] Hint Resolve wf_sort_type1 wf_sort_super wf_sort_sup wf_sort_product : pcuic.
#[global]
Hint Extern 4 (wf_sort _ ?u) =>
  match goal with
  [ H : typing _ _ _ (tSort u) |- _ ] => apply (typing_wf_sort _ H)
  end : pcuic.
