(* Distributed under the terms of the MIT license. *)
(** Universe substitution for syntax and universe constraints. These lemmas
   establish consistency transport and commutation with the syntactic
   operations used by typing. Longer notes:
   [proof-commentary.md#pcuicunivsubstitutionconv]. *)
From Stdlib Require Import ssreflect ssrbool ssrfun CRelationClasses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes uGraph.
(* [PCUICReduction] is DROPPED from the import list: it is the legacy reduction
   theory, stated for the unannotated syntax, and it is out of this branch.
   Nothing here reads it. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICInduction
     PCUICLiftSubst PCUICEquality PCUICUnivSubst
     PCUICCases PCUICTyping PCUICCumulativitySpec
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICClosed PCUICPosition PCUICWfUniverses.

From Equations.Prop Require Import DepElim.
From Equations Require Import Equations.

Implicit Types (cf : checker_flags).

Local Set Keyed Unification.

Set Default Goal Selector "!".

Create HintDb univ_subst.

Local Ltac aa := rdest; eauto with univ_subst.

Import Universe.NES.
Import Universes.
Lemma map_singleton f le : Universe.map f (singleton le) = singleton (f le).
Proof.
  apply equal_exprsets=> l; rw Universe.map_spec. firstorder subst.
  * apply LevelExprSet.singleton_spec. now apply LevelExprSet.singleton_spec in H; subst.
  * apply LevelExprSet.singleton_spec in H. subst l. exists le. split => //. now apply LevelExprSet.singleton_spec.
Qed.

Lemma map_add f le u : Universe.map f (add le u) = add (f le) (Universe.map f u).
Proof using Type.
  apply equal_exprsets=> l; rw Universe.map_spec. firstorder subst.
  * apply LevelExprSet.add_spec. apply LevelExprSet.add_spec in H as [H|H]; subst; auto.
    right. apply map_spec. now exists x.
  * setoid_rewrite LevelExprSet.add_spec. apply LevelExprSet.add_spec in H as [H|H].
    + subst l. now exists le; split.
    + apply map_spec in H as [e []]. exists e. split => //. now right.
Qed.

Lemma levelexpr_add_0 e : LevelExpr.add 0 e = e.
Proof. rw /LevelExpr.add //=. now destruct e. Qed.

Lemma plus_0 u : Universe.plus 0 u = u.
Proof.
  apply equal_exprsets => l.
  rw Universe.map_spec.
  setoid_rewrite levelexpr_add_0.
  now firstorder subst.
Qed.


Lemma subst_instance_level_expr_val {u l v} v'
      (H1 : forall s, valuation_mono v s = valuation_mono v' s)
      (H2 : forall n, val v (nth n u Universe.zero) = valuation_poly v' n)
  : val v (subst_instance_level_expr u l) = val v' l.
Proof.
  destruct l as [l k]; cbn. destruct l; cbn; try congruence.
  - cbn. lia.
  - rw H1. lia.
  - rw /subst_instance_level_expr //=.
    have hn := nth_nth_error n u Universe.zero.
    move: (H2 n); rw hn.
    destruct nth_error eqn:he => //.
    * intros <-. rw val_plus //. lia.
    * intros <-. cbn. lia.
Qed.

Lemma subst_instance_universe_val u l v v'
      (H1 : forall s, valuation_mono v s = valuation_mono v' s)
      (H2 : forall n, val v (nth n u Universe.zero) = valuation_poly v' n)
  : val v (subst_instance_universe u l) = val v' l.
Proof.
  move: l; eapply Universe.NES.elim.
  - intros le; cbn. rw (subst_instance_level_expr_val v') //.
  - intros le x ih hin.
    rw /subst_instance_universe.
    rw val_add /Universe.concat_map.
    rw -ih.
    rw Universe.fold_union_add /Universe.sup.
    rw val_sup. f_equal.
    now apply subst_instance_level_expr_val.
Qed.

Lemma eq_valuation v v'
      (H1 : forall s, valuation_mono v s = valuation_mono v' s)
      (H2 : forall n, valuation_poly v n = valuation_poly v' n)
  : forall u : sort, Sort.to_csort v u = Sort.to_csort v' u.
Proof.
  intros [| | u]; cbnr. f_equal.
  assert (He : forall e : LevelExpr.t, val v e = val v' e). {
    intros [[] b]; cbnr; rw ?H1 ?H2; reflexivity. }
  eapply val_eq_levels_alg. 2:{ reflexivity. }
  intros l _. specialize (He (l, 0)). now cbn in He.
Qed.
(*
Lemma is_prop_subst_instance_level u l
    : Level.is_sprop (subst_instance_level u l) = Level.is_sprop l.
Proof.
  destruct l; cbn; try reflexivity.
  destruct (le_lt_dec #|u| n) as [HH|HH].
  + now rewrite nth_overflow.
  + eapply (forallb_nth _ _ _ Level.lzero Hu) in HH.
    destruct HH as [l [HH1 HH2]]. rewrite HH1. now apply ssrbool.negbTE.
Qed. *)

Lemma subst_instance_sort_val u s v v'
      (H1 : forall s, valuation_mono v s = valuation_mono v' s)
      (H2 : forall n, val v (nth n u Universe.zero) = valuation_poly v' n)
  : Sort.to_csort v (subst_instance_sort u s) = Sort.to_csort v' s.
Proof.
  destruct s as [| | exprs]; cbnr.
  f_equal; now apply subst_instance_universe_val.
Qed.

Definition subst_instance_valuation (u : Instance.t) (v : valuation) :=
  {| valuation_mono := valuation_mono v ;
     valuation_poly := fun i => val v (nth i u Universe.zero) |}.

Lemma subst_instance_level_val' u l v
  : val v (subst_instance_level_expr u l) = val (subst_instance_valuation u v) l.
Proof.
  now apply subst_instance_level_expr_val.
Qed.

Lemma subst_instance_universe_val' u exprs v
  : val v (subst_instance_universe u exprs) = val (subst_instance_valuation u v) exprs.
Proof.
  now apply subst_instance_universe_val.
Qed.

Lemma subst_instance_sort_val' u l v
  : Sort.to_csort v (subst_instance_sort u l) = Sort.to_csort (subst_instance_valuation u v) l.
Proof.
  now apply subst_instance_sort_val.
Qed.

Lemma subst_instance_universe_make' (l : LevelExpr.t) u :
  subst_instance u (Universe.make l) = subst_instance_level_expr u l.
Proof. reflexivity. Qed.

(* Lemma subst_instance_universe_make l u :
  subst_instance_universe u (Universe.of_level l)
  = Universe.of_level (subst_instance u l).
Proof.
  destruct l; cbnr. rewrite nth_nth_error.
  destruct nth_error; cbnr.
Qed. *)


Class SubstUnivPreserving eq_universe {A} `{UnivSubst A} (eqA : A -> A -> Prop) := Build_SubstUnivPreserving :
  forall u u1 u2, cmp_universe_instance eq_universe u1 u2 ->
    eqA (subst_instance u1 u) (subst_instance u2 u).

Lemma subst_equal_inst_inst Re Re' :
  SubstUnivPreserving Re Re' ->
  forall u u1 u2, cmp_universe_instance Re u1 u2 ->
             cmp_universe_instance Re' (subst_instance u1 u)
                                    (subst_instance u2 u).
Proof.
  intros hRe u. induction u; cbnr; try now constructor.
  intros u1 u2; unfold cmp_universe_instance; cbn; constructor.
  - apply (hRe a u1 u2 H).
  - exact (IHu u1 u2 H).
Qed.

Lemma subst_equal_inst_global_inst Σ cmp_universe pb gr napp :
  SubstUnivPreserving (cmp_universe Conv) (cmp_universe Conv) ->
  forall u u1 u2, cmp_universe_instance (cmp_universe Conv) u1 u2 ->
             cmp_global_instance Σ cmp_universe pb gr napp (subst_instance u1 u)
                                    (subst_instance u2 u).
Proof.
  intros subst_conv u u1 u2 Ru1u2.
  unfold cmp_global_instance, cmp_global_instance_gen, cmp_opt_variance.
  destruct global_variance_gen as [| |v].
  - now eapply subst_equal_inst_inst.
  - len.
  - left. now eapply subst_equal_inst_inst.
Qed.


Lemma add_subst le u i : (add le u)@[i] = union (subst_instance_level_expr i le) u@[i].
Proof.
  apply equal_exprsets => l.
  rw [_@[i]]Universe.fold_union_add //=.
Qed.

(* Lemma interp_nes_union (val : valuation): Universe.interp_nes val () *)

#[global]
Instance eq_universe_SubstUnivPreserving {cf:checker_flags} φ :
  SubstUnivPreserving (eq_universe φ) (eq_universe φ).
Proof.
  intros exprs u1 u2 hu.
  unfold_univ_rel.
  assert (He : forall e, val v (subst_instance_level_expr u1 e)
                    = val v (subst_instance_level_expr u2 e)). {
    destruct e as [[] b]; cbnr.
    case_eq (nth_error u1 n).
    - intros l1 X. eapply Forall2_nth_error_Some_l in hu; tea.
      rw /subst_instance_level_expr //=.
      destruct hu as [l2 [-> H2]].
      specialize (H2 v Hv).
      cbn in *. rw !val_plus X. lia.
    - intros X. eapply Forall2_nth_error_None_l in hu; tea.
      rw /subst_instance_level_expr //= X.
      destruct (nth_error u2 n); [discriminate|reflexivity]. }
  simpl.
  move: exprs.
  apply: Universe.NES.elim.
  - intros le; cbn. apply He.
  - intros le x hv hnin.
    now rw -!interp_nes_val !add_subst !interp_nes_val !val_sup hv He.
Qed.

#[global]
Instance leq_universe_SubstUnivPreserving {cf:checker_flags} φ :
  SubstUnivPreserving (leq_universe φ) (leq_universe φ).
Proof.
  intros exprs u1 u2 hu.
  unfold_univ_rel.
  assert (He : forall e, val v (subst_instance_level_expr u1 e)
                    <= val v (subst_instance_level_expr u2 e)). {
    destruct e as [[] b]; cbnr.
    case_eq (nth_error u1 n).
    - intros l1 X. eapply Forall2_nth_error_Some_l in hu; tea.
      rw /subst_instance_level_expr //= X.
      destruct hu as [l2 [-> H2]].
      specialize (H2 v Hv).
      cbn in *. rw !val_plus; lia.
    - intros X. eapply Forall2_nth_error_None_l in hu; tea.
      rw /subst_instance_level_expr //= X.
      destruct (nth_error u2 n); [discriminate|reflexivity]. }
  simpl.
  move: exprs.
  apply: Universe.NES.elim.
  - intros le; cbn. apply He.
  - intros le x hv hnin.
    rw -!interp_nes_val !add_subst !interp_nes_val !val_sup.
    specialize (He le). lia.
Qed.

#[global]
Instance compare_universe_substu {cf} φ pb : SubstUnivPreserving (eq_universe φ) (compare_universe φ pb).
Proof.
  destruct pb; tc.
  intros u ui ui' H.
  apply leq_universe_SubstUnivPreserving.
  eapply cmp_universe_instance_impl'; tea. tc.
Qed.

#[global]
Instance compare_sort_substu {cf:checker_flags} φ pb :
  SubstUnivPreserving (eq_universe φ) (compare_sort φ pb).
Proof.
  intros s u1 u2 hu.
  destruct s as [| | u]; cbnr. rw compare_sort_type.
  now eapply Build_SubstUnivPreserving.
Qed.

(* A definition records the SORT of its type beside the type and the body, and
   the instance moves it, exactly as it does in the [tFix] case of
   [subst_instance_constr]: hence [map_def_su] and two type parameters. *)
Global Instance subst_instance_def {S A} `(UnivSubst S) `(UnivSubst A)
  : UnivSubst (def S A)
  := fun u => map_def_su (subst_instance u) (subst_instance u) (subst_instance u).

Global Instance subst_instance_prod {A B} `(UnivSubst A) `(UnivSubst B)
  : UnivSubst (A × B)
  := fun u => map_pair (subst_instance u) (subst_instance u).

Global Instance subst_instance_nat : UnivSubst nat
  := fun _ n => n.

Lemma subst_instance_level_expr_make u l :
  subst_instance_level_expr u l = Universe.plus l.2 (subst_instance_level u l.1).
Proof.
  destruct l; simpl; auto.
Qed.

Lemma plus_plus n m u : Universe.plus n (Universe.plus m u) = Universe.plus (n + m) u.
Proof.
  apply equal_exprsets => -[l k]. rw /Universe.plus.
  rw Universe.map_spec.
  setoid_rewrite Universe.map_spec.
  split.
  - move=> -[] e [] [] e1 [] hin -> ->.
    exists e1. split => //. rw /LevelExpr.add //=. lia_f_equal.
  - move=> -[] [l' k'] [] hin he. noconf he.
    exists (l', m + k').  rw /LevelExpr.add.
    split.
    * eexists; split; trea. lia_f_equal.
    * cbn. lia_f_equal.
Qed.

Lemma subst_instance_level_expr_add i n u :
  subst_instance_level_expr i (LevelExpr.add n u) = Universe.plus n (subst_instance_level_expr i u).
Proof.
  apply equal_exprsets => -[l k']; destruct u as [[] k].
  1-2:cbn; rw ?LevelExprSet.singleton_spec ?LevelExprSet.add_spec /LevelExpr.add //=.
  - firstorder; rw H; left; lia_f_equal.
  - firstorder; rw H; left; lia_f_equal.
  - rw /LevelExpr.add. cbn -[subst_instance_level_expr Universe.plus].
    rw !subst_instance_level_expr_make plus_plus. cbn. reflexivity.
Qed.

Lemma subst_instance_universe_plus i n u :
  subst_instance_universe i (Universe.plus n u) = Universe.plus n (subst_instance_universe i u).
Proof.
  apply equal_exprsets => -[l k]; rw /subst_instance_universe.
  rw /Universe.concat_map Universe.fold_union_spec.
  rw Universe.map_spec. setoid_rewrite Universe.map_spec.
  setoid_rewrite Universe.fold_union_spec. firstorder.
  - subst. destruct x0; noconf H1. destruct x1. cbn in H0. cbn.
    exists (t0, n1 + n0).
    split => //.
    * eexists; split; trea.
      apply Universe.map_spec. exists (t0, n0) => //.
    * rw /LevelExpr.add //=. lia_f_equal.
  - destruct x; noconf H0.
    destruct x0.
    rw subst_instance_level_expr_make in H1.
    apply Universe.map_spec in H1 as [? []].
    destruct x; noconf H1.
    exists (t1, n + n1). split.
    * eexists; split; trea. rw /LevelExpr.add. lia_f_equal.
    * cbn. eexists. split.
      + exact H0.
      + cbn. rw /LevelExpr.add. cbn. lia_f_equal.
Qed.

Lemma subst_instance_level_expr_two u1 u2 (l : LevelExpr.t) :
  subst_instance_universe u1 (subst_instance_level_expr u2 l)
  = subst_instance_level_expr (subst_instance u1 u2) l.
Proof.
  destruct l as [[] k]; cbn; try reflexivity.
  - rw !subst_instance_level_expr_make.
    cbn. now rw Nat.add_0_r.
  - rw !subst_instance_level_expr_make.
    cbn. now rw Nat.add_0_r.
  - rw !subst_instance_level_expr_make.
    cbn -[subst_instance_level].
    rw subst_instance_universe_plus. f_equal.
    cbn.
    rw nth_error_map.
    destruct nth_error => //=.
    apply equal_exprsets => l. rw Universe.fold_union_spec.
    rw !LevelExprSet.singleton_spec.
    setoid_rewrite Universe.map_spec.
    setoid_rewrite LevelExprSet.singleton_spec.
    split.
    * intros [le' [hin hs]]. subst le'.
      destruct hs as [e []]. subst l. cbn.
      apply LevelExprSet.singleton_spec in H.
      subst e. reflexivity.
    * move=> ->.
      exists (LevelExpr.make Level.lzero). split => //.
      exists (LevelExpr.make Level.lzero). split => //.
      apply LevelExprSet.singleton_spec. reflexivity.
Qed.

(* [subst_instance_universe_sup], [sup_subst_instance_univ0],
   [sup_subst_instance_univ] and [product_subst_instance] moved to
   [PCUICUnivSubst.v]: the annotated syntax makes [it_mkProd_or_LetIn] thread a
   sort, so the syntax layer needs them. *)

Lemma subst_instance_univ0_two u1 u2 (exprs : Universe.t) :
  exprs@[u2]@[u1] = exprs@[u2@[u1]].
Proof.
  move: exprs; apply elim.
  - intros le. cbn.
    apply subst_instance_level_expr_two.
  - intros le x eq hnin.
    rw [_@[u2]]add_subst //= [_@[u2@[u1]]]add_subst.
    rw -subst_instance_level_expr_two -[x@[u2@[u1]]]eq.
    rw -[union (subst_instance_universe u1 (subst_instance_level_expr u2 le)) _](subst_instance_universe_sup u1).
    reflexivity.
Qed.

Lemma subst_instance_univ_two u1 u2 s :
  subst_instance_sort u1 (subst_instance_sort u2 s)
  = subst_instance_sort (subst_instance u1 u2) s.
Proof.
  destruct s; cbnr. f_equal.
  apply subst_instance_univ0_two.
Qed.

Lemma subst_instance_two_instance u1 u2 (u : Instance.t) :
  subst_instance u1 (subst_instance u2 u)
  = subst_instance (subst_instance u1 u2) u.
Proof.
  rw /subst_instance /= /subst_instance_instance.
  rw List.map_map.
  apply map_ext, subst_instance_univ0_two.
Qed.

Import Lists.List (map_map).

Lemma subst_instance_two u1 u2 (t : term) :
  subst_instance u1 (subst_instance u2 t)
  = subst_instance (subst_instance u1 u2) t.
Proof.
  rw /subst_instance /=.
  induction t using term_forall_list_ind; cbn; f_equal;
    auto using subst_instance_two_instance.
  (* every SORT a node carries, and every list of plain terms *)
  all: try solve [apply subst_instance_univ_two].
  all: try solve [rw map_map; apply All_map_eq; solve_all].
  (* the predicate, which carries its return type's sort *)
  1:{ destruct X as (Xpar & Xind & Xctx & Xret).
      rw map_predicate_map_predicate.
      apply map_predicate_eq_spec; cbn; solve_all.
      1: now rw [subst_instance_instance _ _]subst_instance_two_instance.
      1: apply subst_instance_univ_two. }
  (* the two mfixpoints, whose definitions carry theirs *)
  1-2: rw map_map; apply All_map_eq; solve_all;
         rw /map_def_su /=; f_equal; auto; apply subst_instance_univ_two.
  rw !mapu_prim_compose_rew. solve_all.
  intro. eapply subst_instance_univ0_two.
Qed.

Lemma subst_instance_two_context u1 u2 (Γ : context) :
  subst_instance u1 (subst_instance u2 Γ)
  = subst_instance (subst_instance u1 u2) Γ.
Proof.
  rw /subst_instance /=.
  induction Γ; try reflexivity.
  simpl. rw IHΓ; f_equal.
  (* a declaration carries a sort too, so this is [map_decl_su] *)
  destruct a as [? [] ? ?]; unfold map_decl_su; cbn.
  all: f_equal; rw ?subst_instance_two; try apply subst_instance_univ_two.
  all: reflexivity.
Qed.

Lemma subst_instance_univ_cstr_two u1 u2 c :
  subst_instance_univ_cstr u1 (subst_instance_univ_cstr u2 c)
  = subst_instance_univ_cstr (subst_instance u1 u2) c.
Proof.
  destruct c as [[? ?] ?]; unfold subst_instance_univ_cstr; cbn.
  now rw !subst_instance_univ0_two.
Qed.

Lemma In_subst_instance_cstrs u c ctrs :
  UCS.In c (subst_instance_cstrs u ctrs)
  <-> exists c', c = subst_instance_univ_cstr u c' /\ UCS.In c' ctrs.
Proof.
  unfold subst_instance_cstrs.
  rw UCS.fold_spec.
  transitivity (UCS.In c UCS.empty \/
                exists c', c = subst_instance_univ_cstr u c'
                      /\ In c' (UCS.elements ctrs)).
  - generalize (UCS.elements ctrs), UCS.empty.
    induction l; cbn.
    + pcuicfo. now destruct H0 as [? ?].
    + intros t. etransitivity. 1: eapply IHl.
      split; intros [HH|HH].
      * destruct a as [[l1 a] l2]. apply UCS.add_spec in HH.
        destruct HH as [HH|HH]. 2: now left.
        right; eexists. split; [|left; reflexivity]. assumption.
      * destruct HH as [c' ?]. right; exists c'; intuition.
      * left. destruct a as [[l1 a] l2]. apply UCS.add_spec.
        now right.
      * destruct HH as [c' [HH1 [?|?]]]; subst.
        -- left. destruct c' as [[l1 c'] l2];
           apply UCS.add_spec; now left.
        -- right. exists c'. intuition.
  - rw UnivConstraintSetFact.empty_iff.
    transitivity (exists c', c = subst_instance_univ_cstr u c'
                        /\ In c' (UCS.elements ctrs)).
    1: intuition.
    apply iff_ex; intro. apply and_iff_compat_l. symmetry.
    etransitivity. 1: symmetry; apply UCS.elements_spec1.
    etransitivity. 1: eapply SetoidList.InA_alt.
    split; intro; eauto.
    now destruct H as [? [[] ?]].
Qed.

Lemma In_subst_level_instance_cstrs u c ctrs :
  UCS.In c (subst_level_instance_cstrs u ctrs)
  <-> exists c', c = subst_level_instance_univ_cstr u c' /\ UCS.In c' ctrs.
Proof.
  unfold subst_level_instance_cstrs.
  rw UCS.fold_spec.
  transitivity (UCS.In c UCS.empty \/
                exists c', c = subst_level_instance_univ_cstr u c'
                      /\ In c' (UCS.elements ctrs)).
  - generalize (UCS.elements ctrs), UCS.empty.
    induction l; cbn.
    + pcuicfo. now destruct H0 as [? ?].
    + intros t. etransitivity. 1: eapply IHl.
      split; intros [HH|HH].
      * destruct a as [[l1 a] l2]. apply UCS.add_spec in HH.
        destruct HH as [HH|HH]. 2: now left.
        right; eexists. split; [|left; reflexivity]. assumption.
      * destruct HH as [c' ?]. right; exists c'; intuition.
      * left. destruct a as [[l1 a] l2]. apply UCS.add_spec.
        now right.
      * destruct HH as [c' [HH1 [?|?]]]; subst.
        -- left. destruct c' as [[l1 c'] l2];
           apply UCS.add_spec; now left.
        -- right. exists c'. intuition.
  - rw UnivConstraintSetFact.empty_iff.
    transitivity (exists c', c = subst_level_instance_univ_cstr u c'
                        /\ In c' (UCS.elements ctrs)).
    1: intuition.
    apply iff_ex; intro. apply and_iff_compat_l. symmetry.
    etransitivity. 1: symmetry; apply UCS.elements_spec1.
    etransitivity. 1: eapply SetoidList.InA_alt.
    split; intro; eauto.
    now destruct H as [? [[] ?]].
Qed.

Lemma In_subst_instance_cstrs' u c ctrs :
  UCS.In c ctrs ->
  UCS.In (subst_instance_univ_cstr u c) (subst_instance_cstrs u ctrs).
Proof.
  intro H. apply In_subst_instance_cstrs. now eexists.
Qed.

Lemma subst_instance_cstrs_two u1 u2 ctrs :
  UCS.Equal
    (subst_instance_cstrs u1 (subst_instance_cstrs u2 ctrs))
    (subst_instance_cstrs (subst_instance u1 u2) ctrs).
Proof.
  intro c; split; intro Hc; apply In_subst_instance_cstrs.
  - apply In_subst_instance_cstrs in Hc; destruct Hc as [c' [eq Hc']].
    apply In_subst_instance_cstrs in Hc'; destruct Hc' as [c'' [eq' Hc'']].
    exists c''. subst; now rw subst_instance_univ_cstr_two.
  - apply In_subst_instance_cstrs in Hc; destruct Hc as [c' [eq Hc']].
    exists (subst_instance_univ_cstr u2 c'). split.
    + now rw subst_instance_univ_cstr_two.
    + now apply In_subst_instance_cstrs'.
Qed.

Lemma is_propositional_subst_instance_univ u l
  : Sort.is_propositional (subst_instance_sort u l) = Sort.is_propositional l.
Proof.
  destruct l; cbnr.
Qed.

Lemma is_prop_subst_instance_univ u l
  : Sort.is_sprop (subst_instance_sort u l) = Sort.is_sprop l.
Proof.
  destruct l; cbnr.
Qed.

Lemma is_prop_subst_instance u x0 :
  Sort.is_sprop x0 -> Sort.is_sprop (subst_instance_sort u x0).
Proof.
  now rw is_prop_subst_instance_univ.
Qed.

Lemma consistent_instance_declared {cf: checker_flags} lvs φ uctx (u : Instance.t) :
  consistent_instance lvs φ uctx u ->
  forallb (fun l : Universe.t => LS.subset (Universe.levels l) lvs) u.
Proof.
  unfold consistent_instance. destruct uctx as [|ctx].
  1: destruct u; [reflexivity|discriminate].
  intuition auto.
Qed.


Global Instance satisfies_equal_sets v :
  Morphisms.Proper (Morphisms.respectful UCS.Equal iff) (satisfies v).
Proof.
  intros φ1 φ2 H; split; intros HH c Hc; now apply HH, H.
Qed.

Global Instance satisfies_subsets v :
  Morphisms.Proper (Morphisms.respectful UCS.Subset (fun A B : Prop => B -> A))
                   (satisfies v).
Proof.
  intros φ1 φ2 H H2 c Hc; now apply H2, H.
Qed.

#[global] Hint Resolve subst_instance_cstrs_two
     satisfies_equal_sets satisfies_subsets : univ_subst.

Lemma satisfies0_subst_instance_ctr u v c
  : satisfies0 v (subst_instance_univ_cstr u c)
    <-> satisfies0 (subst_instance_valuation u v) c.
Proof.
  destruct c as [[l1 []] l2]; unfold subst_instance_univ_cstr; cbn;
    split; intro H; constructor; inv H.
  all: rewrite <- ?subst_instance_universe_val'; tea.
  all: rw ?subst_instance_universe_val'; tea.
Qed.

Lemma satisfies_subst_instance_ctr u v ctrs
  : satisfies v (subst_instance_cstrs u ctrs)
    <-> satisfies (subst_instance_valuation u v) ctrs.
Proof.
  split; intros Hv c Hc.
  - apply satisfies0_subst_instance_ctr; tas. apply Hv.
    apply In_subst_instance_cstrs. exists c; now split.
  - apply In_subst_instance_cstrs in Hc.
    destruct Hc as [c' [? Hc']]; subst.
    apply satisfies0_subst_instance_ctr; auto.
Qed.

(** global constraints are monomorphic *)


Definition wf_ext_wk {cf : checker_flags} (Σ : global_env_ext)
  := wf Σ.1 × on_udecl_prop Σ.1 Σ.2.

Lemma wf_ext_wk_wf {cf:checker_flags} Σ : wf_ext_wk Σ -> wf Σ.
Proof. intro H; apply H. Qed.

#[global]
Hint Resolve wf_ext_wk_wf : core.

Lemma not_var_global_ext_levels {cf : checker_flags} Σ (hΣ : wf_ext_wk (Σ, Monomorphic_ctx)) :
  LS.For_all (negb ∘ Level.is_var) (global_ext_levels (Σ, Monomorphic_ctx)).
Proof. apply hΣ. Qed.

Lemma levels_global_constraint {cf : checker_flags} Σ (hΣ : wf Σ) c :
  UCS.In c (global_constraints Σ)
  -> LS.Subset (levels c.1.1) (global_levels Σ)
    /\ LS.Subset (levels c.2) (global_levels Σ).
Proof.
  intros inc.
  destruct hΣ. destruct o. specialize (H c inc).
  destruct c as [[l eq] r]; apply H.
Qed.

Lemma levels_global_ext_constraint {cf : checker_flags} Σ φ (hΣ : wf_ext_wk (Σ, φ)) c :
  UCS.In c (global_ext_constraints (Σ, φ))
  -> LS.Subset (levels c.1.1) (global_ext_levels (Σ, φ))
    /\ LS.Subset (levels c.2) (global_ext_levels (Σ, φ)).
Proof.
  intro H. apply UCS.union_spec in H; simpl in H.
  destruct hΣ as [hΣ Hφ], H as [Hc|H]; simpl in *.
  - red in Hφ. unfold global_ext_levels. simpl.
    destruct c as [[l1 c] l2]; exact (Hφ _ Hc).
  - apply levels_global_constraint in H; tas.
    destruct H. split.
    * unfold global_ext_levels. rw H. cbn. lsets.
    * unfold global_ext_levels. rw H0. cbn. lsets.
Qed.

Definition monomorphic_univ (ls : Universe.t) :=
  LevelSet.for_all (fun b => negb (Level.is_var b)) (levels ls).

Definition is_monomorphic_cstr (c : UnivConstraint.t)
  := monomorphic_univ c.1.1 && monomorphic_univ c.2.

Lemma monomorphic_global_constraint {cf : checker_flags} Σ (hΣ : wf Σ) c :
  UCS.In c (global_constraints Σ)
  -> is_monomorphic_cstr c.
Proof.
  intros H. apply levels_global_constraint in H; tas.
  apply andb_and. split; destruct H as [H1 H2].
  - now apply LevelSet.for_all_spec; tc => l /H1 /not_var_global_levels.
  - now apply LevelSet.for_all_spec; tc => l /H2 /not_var_global_levels.
Qed.

Lemma monomorphic_global_constraint_ext {cf : checker_flags} Σ
      (hΣ : wf_ext_wk (Σ, Monomorphic_ctx)) c :
  UCS.In c (global_ext_constraints (Σ, Monomorphic_ctx))
  -> is_monomorphic_cstr c.
Proof.
  intros H. apply levels_global_ext_constraint in H; tas.
  apply andb_and. split; destruct H as [H1 H2].
  - now apply LevelSet.for_all_spec; tc => l /H1 /not_var_global_ext_levels.
  - now apply LevelSet.for_all_spec; tc => l /H2 /not_var_global_ext_levels.
Qed.

#[global] Hint Resolve monomorphic_global_constraint monomorphic_global_constraint_ext
  : univ_subst.


Lemma add_make l n : LevelExpr.add n (LevelExpr.make l) = (l, n).
Proof.
  rw /LevelExpr.add //=; lia_f_equal.
Qed.

Lemma subst_instance_level_spec x i l :
  LevelExprSet.In x (subst_instance_level i l) <->
  (~ Level.is_var l /\ x = LevelExpr.make l) \/ exists n, l = Level.lvar n /\
  if nth_error i n is (Some u) then LevelExprSet.In x u
  else x = (Level.lzero, 0).
Proof.
  destruct l.
  - cbn. setoid_rewrite LevelExprSet.singleton_spec. firstorder.
    congruence.
  - cbn; rw LevelExprSet.singleton_spec. firstorder congruence.
  - cbn. destruct nth_error eqn:hnth => //.
    * firstorder subst; auto => //.
      + right. exists n; split => //. now rw hnth.
      + now noconf H; rw hnth in H0.
    * rw LevelExprSet.singleton_spec. firstorder subst.
      + right. exists n. split => //; rw hnth. reflexivity.
      + now elim H.
      + noconf H. rw hnth in H0. subst. reflexivity.
Qed.

Lemma subst_instance_level_expr_spec x i le :
  LevelExprSet.In x (subst_instance_level_expr i le) <->
  (~ Level.is_var le.1 /\ x = le) \/ exists n k, le = (Level.lvar n, k) /\
   if nth_error i n is (Some u) then LevelExprSet.In x (Universe.plus k u)
  else x = (Level.lzero, k).
Proof.
  destruct le as [l k].
  cbn -[subst_instance_level].
  rw Universe.map_spec.
  setoid_rewrite subst_instance_level_spec.
  split.
  - move=> -[] e.
    firstorder subst.
    * left. now rw add_make.
    * right. exists x0, k. split => //. destruct nth_error => //.
      + rw Universe.map_spec. exists e; split => //.
      + subst. now rw add_make.
  - move=> -[] h.
    * destruct h as []. subst x. exists (l, 0). rw add_make; split => //.
      left. split => //.
    * destruct h as [n [k' [heq hnth]]].
      destruct nth_error eqn:hnth'.
      + noconf heq.
        apply Universe.map_spec in hnth as [? []]. subst x.
        exists x0; split => //.
        right. exists n; split => //.
        now rw hnth'.
      + noconf heq. subst x. exists (LevelExpr.make Level.lzero).
        rw add_make. split => //. right. eexists; split; trea.
        now rw hnth'.
Qed.

Lemma monomorphic_univ_subst u i :
  monomorphic_univ u ->
  u@[i] = u.
Proof.
  move=> hm.
  apply equal_exprsets => l. rw In_subst_instance.
  unfold monomorphic_univ in hm. apply LevelSet.for_all_spec in hm. 2:tc.
  split.
  - case=> x' [] hin hin'.
    destruct x'.
    move: hm => /(_ t0) => /fwd.
    { apply Universe.levels_spec. now exists n. }
    move/subst_instance_level_expr_spec: hin'.
    intros [[_ ->]|] => //.
    destruct H as [? [? [h ?]]]; noconf h => //=.
  - move=> hin; exists l; split => //.
    destruct l => //=.
    apply Universe.map_spec. exists (t0, 0).
    rw /LevelExpr.add //= Nat.add_0_r. split; trea.
    move: (hm t0) => /fwd.
    { apply Universe.levels_spec; now exists n. }
    move=> hnv. apply/subst_instance_level_spec.
    left. split => //.
    now move/negP: hnv.
Qed.

Lemma subst_instance_monom_cstr inst c :
  is_monomorphic_cstr c ->
  subst_instance_univ_cstr inst c = c.
Proof.
  intro H; apply andb_and in H. destruct H.
  destruct c as [[l ?] r]; cbnr.
  rw /subst_instance_univ_cstr //= !monomorphic_univ_subst //.
Qed.

Lemma equal_subst_instance_cstrs_mono u cstrs :
  UCS.For_all is_monomorphic_cstr cstrs ->
  UCS.Equal (subst_instance_cstrs u cstrs) cstrs.
Proof.
  intros HH c. etransitivity.
  - eapply In_subst_instance_cstrs.
  - split; intro H.
    + destruct H as [c' [eq Hc']]. subst; rw subst_instance_monom_cstr; aa.
    + exists c. rw subst_instance_monom_cstr; aa.
Qed.

Lemma subst_instance_cstrs_union u φ φ' :
  UCS.Equal (subst_instance_cstrs u (UCS.union φ φ'))
           (UCS.union (subst_instance_cstrs u φ) (subst_instance_cstrs u φ')).
Proof.
  intro c; split; intro Hc.
  - apply In_subst_instance_cstrs in Hc.
    destruct Hc as [c' [eq Hc]]; subst.
    apply UCS.union_spec in Hc. apply UCS.union_spec.
    destruct Hc; [left|right]; now apply In_subst_instance_cstrs'.
  - apply In_subst_instance_cstrs.
    apply UCS.union_spec in Hc.
    destruct Hc as [Hc|Hc]; apply In_subst_instance_cstrs in Hc;
      destruct Hc as [c'[eq Hc]]; exists c'; aa; apply UCS.union_spec;
        [left|right]; aa.
Qed.

#[global] Hint Unfold UCS.For_all : univ_subst.

Definition sub_context_set (φ φ' : ContextSet.t)
  := LS.Subset φ.1 φ'.1 /\ UCS.Subset φ.2 φ'.2.

Definition global_ext_context_set Σ : ContextSet.t
  := (global_ext_levels Σ, global_ext_constraints Σ).

Global Instance sub_context_set_trans : RelationClasses.Transitive sub_context_set.
Proof.
  split; (etransitivity; [eapply H | eapply H0]).
Qed.

Lemma consistent_ext_trans_polymorphic_case_aux {cf : checker_flags} {Σ φ1 φ2 φ' udecl inst inst'} :
  wf_ext_wk (Σ, Polymorphic_ctx (φ1, φ2)) ->
  valid_constraints0 (global_ext_constraints (Σ, Polymorphic_ctx (φ1, φ2)))
                     (subst_instance_cstrs inst udecl) ->
  valid_constraints0 (global_ext_constraints (Σ, φ'))
                     (subst_instance_cstrs inst' φ2) ->
  valid_constraints0 (global_ext_constraints (Σ, φ'))
                     (subst_instance_cstrs
                        (subst_instance inst' inst) udecl).
Proof.
  intros [HΣ Hφ] H3 H2.
  intros v Hv. rewrite <- subst_instance_cstrs_two.
  apply satisfies_subst_instance_ctr; tas. apply H3.
  apply satisfies_union; simpl. split.
  - apply satisfies_subst_instance_ctr; auto.
  - apply satisfies_subst_instance_ctr; tas.
    rw equal_subst_instance_cstrs_mono; aa.
    apply satisfies_union in Hv. apply Hv.
Qed.

Lemma consistent_ext_trans_polymorphic_cases {cf : checker_flags} Σ φ φ' udecl inst inst' :
  wf_ext_wk (Σ, φ) ->
  consistent_instance_ext (Σ, φ) (Polymorphic_ctx udecl) inst ->
  consistent_instance_ext (Σ, φ') φ inst' ->
  consistent_instance_ext (Σ, φ') (Polymorphic_ctx udecl)
                          (subst_instance inst' inst).
Proof.
  intros HΣφ [H [H0 H1]] H2.
  repeat split.
  2: now rw subst_instance_instance_length.
  + rw forallb_map. apply forallb_forall.
    intros l Hl. (* unfold global_ext_levels in *; simpl in *. *)
    eapply forallb_forall in H; tea. clear -H H2 Hl.
    apply LevelSet.subset_spec in H. apply LevelSet.subset_spec.
    move=> l' /Universe.levels_spec [k] /In_subst_instance [] k' [] hin
      /subst_instance_level_expr_spec.
    move=> [[isv eq]|].
    { subst k'. cbn in isv.
      move/subset_levels: H => /(_ _ hin) //=.
      rw /global_ext_levels //= !LevelSet.union_spec //=.
      intuition auto.
      destruct φ as [|[φ1 φ2]]; simpl in *.
      { now apply LevelSetFact.empty_iff in H. }
      destruct l' => //.
      * right. right. lsets.
      * now apply monomorphic_level_notin_AUContext in H.
      * now destruct isv. }
    { apply consistent_instance_declared in H2.
      case=> n [] k0 [eq hnth].
      destruct nth_error eqn:hnth' => //.
      * eapply forallb_nth_error in H2.
        erewrite hnth' in H2. cbn in H2.
        move/LevelSet.subset_spec/subset_levels: H2.
        apply Universe.map_spec in hnth as [e [he he']].
        destruct e; noconf he'.
        move=> /(_ _ he) //=.
      * noconf hnth. subst k'.
        apply global_ext_levels_InSet. }
  + unfold consistent_instance_ext, consistent_instance in H2.
    unfold valid_constraints, valid_constraints0 in *.
    destruct φ as [|[φ1 φ2]]; simpl in *.
    * intros v Hv. rewrite <- subst_instance_cstrs_two.
      apply satisfies_subst_instance_ctr; tas.
      apply H1. apply satisfies_subst_instance_ctr; tas.
      rw equal_subst_instance_cstrs_mono; aa.
      apply satisfies_union; simpl; split.
      -- intros c Hc. now apply Hv.
      -- apply satisfies_union in Hv; apply Hv.
    * destruct H2 as [_ [_ H2]].
      eapply consistent_ext_trans_polymorphic_case_aux; try eassumption.
Qed.

Lemma consistent_ext_trans {cf : checker_flags} Σ φ φ' udecl inst inst' :
  wf_ext_wk (Σ, φ) ->
  consistent_instance_ext (Σ, φ) udecl inst ->
  consistent_instance_ext (Σ, φ') φ inst' ->
  consistent_instance_ext (Σ, φ') udecl (subst_instance inst' inst).
Proof.
  intros HΣφ H1 H2. destruct udecl as [|udecl].
  - (* udecl monomorphic *)
    cbn; now len.
  - (* udecl polymorphic *)
    eapply consistent_ext_trans_polymorphic_cases; eassumption.
Qed.

#[global] Hint Resolve consistent_ext_trans : univ_subst.

Lemma consistent_instance_valid_constraints {cf : checker_flags} Σ φ u univs :
  wf_ext_wk (Σ, φ) ->
  consistent_instance_ext (Σ, univs) φ u ->
  valid_constraints (global_ext_constraints (Σ, univs))
                    (subst_instance_cstrs u (global_ext_constraints (Σ, φ))).
Proof.
  intros HΣ HH.
  unfold valid_constraints, valid_constraints0.
  intros v Hv. apply satisfies_subst_instance_ctr; tas.
  apply satisfies_union; simpl; split.
  - destruct φ as [|[φ1 φ2]].
    + cbn. apply satisfies_subst_instance_ctr; tas.
      rw equal_subst_instance_cstrs_mono; aa.
      * intros x hin. ucsets.
      * intros x hin. ucsets.
    + destruct HH as [_ [_ H1]].
      unfold valid_constraints, valid_constraints0 in H1.
      apply satisfies_subst_instance_ctr; aa.
  - apply satisfies_subst_instance_ctr; tas.
    apply satisfies_union in Hv. destruct HΣ.
    rw equal_subst_instance_cstrs_mono; aa.
Qed.

#[global] Hint Resolve consistent_instance_valid_constraints : univ_subst.

Class SubstUnivPreserved {cf : checker_flags} {A} `{UnivSubst A} (R : UnivConstraintSet.t -> crelation A)
  := Build_SubstUnivPreserved :
       forall φ φ' (u : Instance.t),
         valid_constraints φ' (subst_instance_cstrs u φ) ->
         subrelation (R φ)
                     (precompose (R φ') (subst_instance u)).

Lemma satisfies_subst_instance {cf : checker_flags} φ φ' u :
  valid_constraints φ' (subst_instance_cstrs u φ) ->
  forall v, satisfies v φ' ->
       satisfies (subst_instance_valuation u v) φ.
Proof.
  intros HH v Hv.
  unfold valid_constraints, valid_constraints0 in HH.
  apply satisfies_subst_instance_ctr; aa.
Qed.

Global Instance leq_universe_subst_instance {cf : checker_flags} : SubstUnivPreserved leq_universe.
Proof.
  intros φ φ' u HH exprs exprs' Hle.
  unfold_univ_rel.
  rw !subst_instance_universe_val'; tas.
  apply Hle.
  eapply satisfies_subst_instance_ctr; tea.
Qed.

Global Instance eq_universe_subst_instance {cf : checker_flags} : SubstUnivPreserved eq_universe.
Proof.
  intros φ φ' u HH exprs exprs' Hle; cbnr; trivial.
  unfold_univ_rel.
  rw !subst_instance_universe_val'; tas.
  apply Hle.
  eapply satisfies_subst_instance_ctr; tea.
Qed.

Global Instance leq_sort_subst_instance {cf : checker_flags} : SubstUnivPreserved leq_sort.
Proof.
  intros φ φ' u HH [| | exprs] [| | exprs'] Hle; cbnr; trivial.
  eapply Build_SubstUnivPreserved; tea.
Qed.

Global Instance eq_sort_subst_instance {cf : checker_flags} : SubstUnivPreserved eq_sort.
Proof.
  intros φ φ' u HH [| | exprs] [| | exprs'] Hle; cbnr; trivial.
  eapply Build_SubstUnivPreserved; tea.
Qed.

Global Instance compare_universe_subst_instance {cf : checker_flags} pb : SubstUnivPreserved (fun φ => compare_universe φ pb).
Proof.
  destruct pb; tc.
Qed.

Global Instance compare_sort_subst_instance {cf : checker_flags} pb : SubstUnivPreserved (fun φ => compare_sort φ pb).
Proof.
  destruct pb; tc.
Qed.

Lemma precompose_subst_instance cmp_universe u i i' :
  precompose (cmp_universe_instance cmp_universe) (subst_instance u) i i'
  <~> cmp_universe_instance (precompose cmp_universe (subst_instance_universe u)) i i'.
Proof.
  unfold cmp_universe_instance, subst_instance, on_rel.
  split; intro H; [apply Forall2_map_inv in H | apply Forall2_map]; apply Forall2_impl with (1 := H); intros => //.
Qed.

Definition precompose_subst_instance__1 Rle u i i'
  := fst (precompose_subst_instance Rle u i i').

Definition precompose_subst_instance__2 Rle u i i'
  := snd (precompose_subst_instance Rle u i i').

Lemma subst_instance_make'_make u l :
  subst_instance u (Universe.make (LevelExpr.make l)) =
  subst_instance_level u l.
Proof.
  rw subst_instance_universe_make' subst_instance_level_expr_make.
  cbn. rw plus_0 //.
Qed.

Lemma precompose_subst_instance_global Σ cmp_universe pb gr napp u i i' :
  precompose (cmp_global_instance Σ cmp_universe pb gr napp) (subst_instance u) i i'
  <~> cmp_global_instance Σ (fun pb => precompose (cmp_universe pb) (subst_instance_universe u))
    pb gr napp i i'.
Proof.
  unfold cmp_global_instance, cmp_global_instance_gen, cmp_opt_variance, subst_instance.
  destruct global_variance_gen as [| |v].
  - apply precompose_subst_instance.
  - len.
  - split. all: intros [H|H]; [left|right].
    1,3: now apply precompose_subst_instance.
    all: [> rw -(map_id v) in H; apply Forall3_map_inv in H | rw -(map_id v); apply Forall3_map];
      apply Forall3_impl with (1 := H); clear v i i' H; intros v ??.
    all: destruct v => //=; unfold on_rel in *.
    all: rw !subst_instance_universe_make //.
Qed.

Definition precompose_subst_instance_global__1 Σ cmp_universe pb gr napp u i i'
  := fst (precompose_subst_instance_global Σ cmp_universe pb gr napp u i i').

Definition precompose_subst_instance_global__2 Σ cmp_universe pb gr napp u i i'
  := snd (precompose_subst_instance_global Σ cmp_universe pb gr napp u i i').

Lemma subst_instance_univ_super l u
  : subst_instance_sort u (Sort.super l) = Sort.super (subst_instance u l).
Proof.
  destruct l; cbnr.
  1,2: rw closedu_subst_instance_level_expr //=.
  now rw [_@[u]](subst_instance_universe_plus _ 1).
Qed.


Lemma subst_instance_extended_subst u Γ :
  subst_instance u (extended_subst Γ 0) =
  extended_subst (subst_instance u Γ) 0.
Proof.
  rw /subst_instance /= /subst_instance_list /subst_instance /=.
  induction Γ as [|[na [b|] ty] Γ]; auto; rw /=; len; f_equal; auto.
  - rw [subst_instance_constr _ _]subst_instance_subst -IHΓ. f_equal.
    now rw subst_instance_lift.
  - rw !(lift_extended_subst _ 1).
    rw map_map_compose.
    setoid_rewrite subst_instance_lift.
    now rw -map_map_compose IHΓ.
Qed.
Create Rewrite HintDb substu.
#[global] Hint Rewrite subst_instance_extended_subst : substu.

Lemma expand_lets_subst_instance u Γ t :
  subst_instance u (expand_lets Γ t) =
  expand_lets (subst_instance u Γ) (subst_instance u t).
Proof.
  rw /expand_lets /expand_lets_k.
  rw subst_instance_subst subst_instance_lift.
  now rw subst_instance_extended_subst /=; len.
Qed.
#[global] Hint Rewrite expand_lets_subst_instance : substu.

(** ** Application spines under an instance

    A COMPUTED application carries one annotation per argument, and [app_spine]
    reads each of them off the telescope the head's type presents: the binder's
    recorded sort, the sort of the residual product, the domain and the residual
    product themselves, and the argument.  An instance moves all five, so it
    passes through a spine as soon as it passes through the two builders and the
    sort the product fold computes.  That is what a [tCase]'s type and a
    branch's type need. *)

Lemma subst_instance_it_sort_of_prod u ctx s :
  subst_instance u (it_sort_of_prod ctx s)
  = it_sort_of_prod (subst_instance u ctx) (subst_instance u s).
Proof.
  induction ctx as [|d ctx ih] in s |- *; auto.
  rw subst_instance_context_cons /it_sort_of_prod /= -!/(it_sort_of_prod _ _) ih.
  f_equal. rw /sort_of_prod_or_LetIn.
  destruct d as [na [b|] ty ds]; cbn; auto.
  apply product_subst_instance.
Qed.
#[global] Hint Rewrite subst_instance_it_sort_of_prod : substu.

Lemma subst_instance_app_spine_tel u Δt s T σ args :
  subst_instance u (app_spine_tel Δt s T σ args)
  = app_spine_tel (subst_instance u Δt) (subst_instance u s)
      (subst_instance u T) (subst_instance u σ) (subst_instance u args).
Proof.
  induction Δt as [|d Δt ih] in s, T, σ, args |- *; auto.
  rw subst_instance_context_cons /=.
  destruct d as [na [b|] ty ds]; cbn.
  (* a let consumes no argument and puts its own body into the substitution *)
  1:{ rw ih. do 4 f_equal.
      rw /subst_instance /= /subst_instance_list /=. f_equal.
      exact (subst_instance_subst u b σ 0). }
  destruct args as [|a args]; auto.
  rw /= /subst_instance /= /subst_instance_annot /map_annot_su /=.
  f_equal.
  (* the annotation this argument gets: the binder's sort, the sort of the
     residual product, the domain, the residual product, the argument *)
  1:{ rw /subst_instance /subst_instance_annot /map_annot_su /=.
      f_equal.
      1:{ etransitivity;
            [exact (subst_instance_it_sort_of_prod u (List.rev Δt) s)|].
          f_equal. symmetry. apply rev_subst_instance. }
      1: exact (subst_instance_subst u ty σ 0).
      etransitivity;
        [exact (subst_instance_subst u
                  (it_mkProd_or_LetIn (List.rev Δt) s T) σ 1)|].
      f_equal.
      etransitivity;
        [exact (subst_instance_it_mkProd_or_LetIn u (List.rev Δt) s T)|].
      do 2 f_equal. symmetry. apply rev_subst_instance. }
  exact (ih s T (a :: σ) args).
Qed.

Corollary subst_instance_app_spine u Δ s T args :
  subst_instance u (app_spine Δ s T args)
  = app_spine (subst_instance u Δ) (subst_instance u s) (subst_instance u T)
      (subst_instance u args).
Proof.
  rw /app_spine subst_instance_app_spine_tel.
  do 3 f_equal. symmetry. apply rev_subst_instance.
Qed.
#[global] Hint Rewrite subst_instance_app_spine : substu.

(* The predicate records the SORT of its return type, so the map takes a
   function for it, between the instance and the two term functions.  This is
   the map the [tCase] case of [subst_instance_constr] uses. *)
Global Instance subst_instance_predicate : UnivSubst (predicate term)
  := fun u => map_predicate (subst_instance u) (subst_instance u)
                (subst_instance u) (subst_instance u) id.

(** The motive of a match and the type of a match, which is that motive applied
    along the spine the predicate context presents.  Both record the sorts they
    put on the nodes they build, which is why they are stated here rather than
    left to [substu]. *)
Lemma subst_instance_case_motive u predctx p :
  (case_motive predctx p)@[u]
  = case_motive predctx@[u] p@[u].
Proof.
  rw /case_motive subst_instance_it_mkLambda_or_LetIn /=.
  f_equal. apply subst_instance_univ_super.
Qed.

Lemma subst_instance_case_type u predctx p indices c :
  (case_type predctx p indices c)@[u]
  = case_type predctx@[u] p@[u] (List.map (subst_instance u) indices) c@[u].
Proof.
  rw /case_type subst_instance_mkApps subst_instance_case_motive.
  f_equal.
  etransitivity;
    [exact (subst_instance_app_spine u predctx (Sort.super (psort p))
              (tSort (psort p)) (indices ++ [c]))|].
  do 2 f_equal.
  1: apply subst_instance_univ_super.
  rw /subst_instance /= /subst_instance_list map_app //.
Qed.

Lemma fix_subst_instance_subst u mfix :
  subst_instance u (fix_subst mfix) = fix_subst (subst_instance u mfix).
Proof.
  rw /subst_instance /subst_instance_list.
  unfold fix_subst. rw length_map.
  generalize #|mfix|. induction n. 1: reflexivity.
  simpl. rw IHn; reflexivity.
Qed.

Lemma cofix_subst_instance_subst u mfix :
  subst_instance u (cofix_subst mfix) = cofix_subst (subst_instance u mfix).
Proof.
  rw /subst_instance /subst_instance_list.
  unfold cofix_subst. rw length_map.
  generalize #|mfix|. induction n. 1: reflexivity.
  simpl. rw IHn; reflexivity.
Qed.

Lemma isConstruct_app_subst_instance u t :
  isConstruct_app (subst_instance u t) = isConstruct_app t.
(* A constructor node is SATURATED, so the test reads the node instead of
   decomposing a spine, and the instance cannot change what it is. *)
Proof.
  rw /isConstruct_app. now destruct t.
Qed.

Lemma fix_context_subst_instance u mfix :
  subst_instance u (fix_context mfix)
  = fix_context (subst_instance u mfix).
Proof.
  (* [fix_context] builds each [vass] out of a definition's recorded sort, and
     the instance moves both, so the two maps commute field by field. *)
  rw /subst_instance /= /subst_instance_context /map_context_su /fix_context
     /subst_instance /subst_instance_list.
  rw map_rev map_mapi mapi_map.
  f_equal. eapply mapi_ext => n d.
  rw /map_decl_su /vass /map_def_su /=.
  f_equal. apply subst_instance_lift.
Qed.

Lemma subst_instance_app {A} {au : UnivSubst A} u (L1 L2 : list A) :
  subst_instance u (L1 ++ L2)
  = subst_instance u L1 ++ subst_instance u L2.
Proof.
  rw /subst_instance /= /subst_instance_list /=.
  now rw map_app.
Qed.

Lemma subst_instance_app_ctx u (L1 L2 : context) :
  subst_instance u (L1 ,,, L2)
  = subst_instance u L1 ,,, subst_instance u L2.
Proof.
  rw /app_context. now apply subst_instance_app.
Qed.

(** ** The telescopes and the node types a DECLARATION computes

    A saturated node's type is a function of the node, computed from the
    declaration, so an instance reaches it through that computation: the
    telescopes its arguments run along, and, for a constructor, the indices of
    the [tInd] node its type is. *)

Lemma subst_instance_ind_telescope u ui mdecl idecl :
  (ind_telescope mdecl idecl ui)@[u] = ind_telescope mdecl idecl ui@[u].
Proof. rw /ind_telescope. apply subst_instance_two_context. Qed.

Lemma subst_instance_cstr_telescope u ui ind mdecl cdecl :
  (cstr_telescope ind mdecl cdecl ui)@[u] = cstr_telescope ind mdecl cdecl ui@[u].
Proof.
  rw /cstr_telescope subst_instance_app_ctx.
  now rw !subst_instance_two_context.
Qed.

Lemma subst_instance_cstr_node_indices u ui ind mdecl cdecl args :
  List.map (subst_instance u) (cstr_node_indices ind mdecl cdecl ui args)
  = cstr_node_indices ind mdecl cdecl ui@[u] (List.map (subst_instance u) args).
Proof.
  rw /cstr_node_indices !map_map_compose.
  apply map_ext => x.
  etransitivity; [exact (subst_instance_subst u _ (List.rev args) 0)|].
  f_equal.
  1:{ rw /subst_instance /= /subst_instance_list map_rev //. }
  etransitivity;
    [exact (expand_lets_subst_instance u (cstr_telescope ind mdecl cdecl ui) _)|].
  rw subst_instance_cstr_telescope.
  f_equal. apply subst_instance_two.
Qed.

Lemma subst_instance_cstr_node_type u ui ind mdecl cdecl args :
  (cstr_node_type ind mdecl cdecl ui args)@[u]
  = cstr_node_type ind mdecl cdecl ui@[u] (List.map (subst_instance u) args).
Proof.
  rw /cstr_node_type /=. cbn. f_equal.
  rw map_app. f_equal.
  1: now rw firstn_map.
  apply subst_instance_cstr_node_indices.
Qed.


(** Every SORT a declaration records moves under a universe instance, as the
    sorts of a [tFix]'s definitions and of a context's declarations do, so each
    of these maps takes [fu] and applies it to every sort field: the declarations
    of a constructor's arguments and of an inductive's indices and parameters,
    which is [map_context_su], an inductive's own sort and the sort of its arity,
    and a projection's [proj_sort].  The term-level maps of
    [Common.Environment], which lift and substitution use, keep those sorts, and
    rightly so: a sort has no de Bruijn variable. *)
Definition map_constructor_body' fu f c :=
  {| cstr_name := cstr_name c;
     cstr_args := map_context_su fu f (cstr_args c);
     cstr_indices := List.map f (cstr_indices c);
     cstr_type := f (cstr_type c);
     cstr_arity := cstr_arity c |}.

Global Instance subst_instance_constructor_body : UnivSubst constructor_body
  := fun u => map_constructor_body' (subst_instance u) (subst_instance u).

Definition map_projection_body' fu f pdecl :=
  {| proj_name := pdecl.(proj_name);
     proj_relevance := pdecl.(proj_relevance);
     proj_type := f pdecl.(proj_type);
     proj_sort := fu pdecl.(proj_sort) |}.

Global Instance subst_instance_projection_body : UnivSubst projection_body
  := fun u => map_projection_body' (subst_instance u) (subst_instance u).

Definition map_one_inductive_body' fu f oib :=
	{|
    ind_name := oib.(ind_name);
    ind_indices := map_context_su fu f oib.(ind_indices);
    ind_sort := fu oib.(ind_sort);
    ind_type := f oib.(ind_type);
    ind_type_sort := fu oib.(ind_type_sort);
    ind_kelim := oib.(ind_kelim);
    ind_ctors := List.map (map_constructor_body' fu f) oib.(ind_ctors);
    ind_projs := List.map (map_projection_body' fu f) oib.(ind_projs);
    ind_relevance := oib.(ind_relevance) |}.

Global Instance subst_instance_inductive_body : UnivSubst one_inductive_body
  := fun u => map_one_inductive_body' (subst_instance u) (subst_instance u).

Definition map_mutual_inductive_body' fu f mib :=
  {| ind_finite := mib.(ind_finite);
     ind_npars := mib.(ind_npars);
     ind_params := map_context_su fu f mib.(ind_params);
     ind_bodies := List.map (map_one_inductive_body' fu f) mib.(ind_bodies);
     ind_universes := mib.(ind_universes);
     ind_variance := mib.(ind_variance) |}.

Global Instance subst_instance_mutual_inductive_body : UnivSubst mutual_inductive_body
  := fun u => map_mutual_inductive_body' (subst_instance u) (subst_instance u).

Lemma subst_instance_cstr_args u cdecl :
  cstr_args (subst_instance u cdecl) =
  subst_instance u (cstr_args cdecl).
Proof. reflexivity. Qed.

(** A declaration carries a SORT, so the map a universe instance makes on a
    context is [map_context_su], which the folds that rebuild a context do not
    touch.  The two therefore commute as soon as they commute on the terms, and
    that is the shape all three uses below have: the instance passes through
    [subst_context], [subst_telescope] and [lift_context] because it passes
    through [subst] and [lift]. *)
Lemma map_context_su_fold_context_k {S S' term}
    (fs : S -> S') (f : term -> term) (g g' : nat -> term -> term)
    (Γ : list (BasicAst.context_decl S term)) :
  (forall i t, f (g i t) = g' i (f t)) ->
  map_context_su fs f (fold_context_k g Γ)
  = fold_context_k g' (map_context_su fs f Γ).
Proof.
  intro hfg.
  rw /map_context_su /fold_context_k !map_rev !map_mapi.
  rw -map_rev mapi_map.
  f_equal. apply mapi_ext => i d.
  destruct d as [na [b|] ty s]; rw /map_decl_su /map_decl /=; f_equal; auto;
    now rw hfg.
Qed.

Lemma subst_instance_subst_context u s k ctx :
  subst_instance u (subst_context s k ctx) =
  subst_context (subst_instance u s) k (subst_instance u ctx).
Proof.
  rw /subst_instance /= /subst_instance_context /subst_context.
  apply map_context_su_fold_context_k => i t.
  now rw subst_instance_subst.
Qed.

Lemma subst_instance_subst_telescope u s k ctx :
  subst_instance u (subst_telescope s k ctx) =
  subst_telescope (subst_instance u s) k (subst_instance u ctx).
Proof.
  rw /subst_instance /= /subst_instance_context /subst_telescope /map_context_su
     map_mapi mapi_map.
  apply mapi_ext => i d.
  destruct d as [na [b|] ty ds]; rw /map_decl_su /map_decl /=; f_equal; auto;
    now rw subst_instance_subst.
Qed.

Lemma subst_instance_lift_context u n k ctx :
  subst_instance u (lift_context n k ctx) =
  lift_context n k (subst_instance u ctx).
Proof.
  rw /subst_instance /= /subst_instance_context /lift_context.
  apply map_context_su_fold_context_k => i t.
  now rw subst_instance_lift.
Qed.

(* [subst_instance_inds] is DROPPED: [inds], the substitution that closed a
   context of arities, is gone, since a fully applied constructor's type names
   its own block instead of binding it. *)

#[global] Hint Rewrite subst_instance_subst_context subst_instance_lift_context
  subst_instance_lift subst_instance_mkApps
  subst_instance_subst
  subst_instance_it_mkProd_or_LetIn
  subst_instance_it_mkLambda_or_LetIn
  : substu.
Ltac substu := autorewrite with substu.

Lemma inst_case_context_subst_instance pars puinst ctx u :
  subst_instance u (inst_case_context pars puinst ctx) =
  inst_case_context (subst_instance u pars) (subst_instance u puinst) ctx.
Proof.
  rw /inst_case_context; substu.
  rw [subst_instance _ _]map_rev.
  now rw subst_instance_two_context.
Qed.

Lemma inst_case_predicate_context_subst_instance p u :
  subst_instance u (inst_case_predicate_context p) =
  inst_case_predicate_context (subst_instance u p).
Proof.
  now rw /inst_case_predicate_context inst_case_context_subst_instance; cbn.
Qed.

Lemma inst_case_branch_context_subst_instance p br u :
  subst_instance u (inst_case_branch_context p br) =
  inst_case_branch_context (subst_instance u p) (map_branch (subst_instance u) id br).
Proof.
  now rw /inst_case_branch_context inst_case_context_subst_instance.
Qed.

Lemma iota_red_subst_instance pars p args br u :
  subst_instance u (iota_red pars p args br)
  = iota_red pars (subst_instance u p) (List.map (subst_instance u) args) (map_branch (subst_instance u) id br).
Proof.
  unfold iota_red.
  rw subst_instance_subst -map_skipn -map_rev.
  f_equal. rw expand_lets_subst_instance. f_equal.
  now rw inst_case_branch_context_subst_instance.
Qed.

Lemma map_map2 {A B C D} (f : A -> B) (g : C -> D -> A) (l : list C) (l' : list D) :
  List.map f (map2 g l l') =
  map2 (fun (x : C) (y : D) => f (g x y)) l l'.
Proof.
  induction l in l' |- *; destruct l'; simpl; auto.
  * cbn. now f_equal.
Qed.

Lemma map2_map_r {A B C D} (f : B -> C) (g : A -> C -> D) (l : list A) (l' : list B) :
  map2 g l (List.map f l') =
  map2 (fun x y => g x (f y)) l l'.
Proof.
  induction l in l' |- *; destruct l'; simpl; auto.
  * cbn. now f_equal.
Qed.

Lemma map2_set_binder_name_map bctx f Γ :
  map2 set_binder_name bctx (map_context f Γ) =
  map_context f (map2 set_binder_name bctx Γ).
Proof.
  now rw /map_context map_map2 map2_map_r.
Qed.

(* The same for the map a universe instance makes, which also moves a
   declaration's recorded sort.  Setting a binder's name touches neither. *)
Lemma map2_set_binder_name_map_su bctx fs f Γ :
  map2 set_binder_name bctx (map_context_su fs f Γ) =
  map_context_su fs f (map2 set_binder_name bctx Γ).
Proof.
  now rw /map_context_su map_map2 map2_map_r.
Qed.

Lemma subst_instance_case_branch_context ind mdecl u p bctx cdecl :
  subst_instance u (case_branch_context ind mdecl p bctx cdecl) =
  case_branch_context ind mdecl (subst_instance u p) bctx cdecl.
Proof.
  unfold case_branch_context, case_branch_context_gen.
  cbn -[fold_context_k].
  substu => /=; len.
  rw /pre_case_branch_context_gen -inst_case_context_subst_instance.
  now rw -[subst_instance _ _]map2_set_binder_name_map_su.
Qed.

Lemma subst_instance_case_predicate_context ind mdecl idecl p u :
  subst_instance u (case_predicate_context ind mdecl idecl p) =
  case_predicate_context ind mdecl idecl (subst_instance u p).
Proof.
  unfold case_predicate_context, case_predicate_context_gen.
  cbn -[fold_context_k].
  substu => /=; len.
  rw /pre_case_predicate_context_gen -inst_case_context_subst_instance.
  now rw -[subst_instance _ _]map2_set_binder_name_map_su.
Qed.

Lemma subst_instance_to_extended_list u l
  : List.map (subst_instance u) (to_extended_list l)
    = to_extended_list (subst_instance u l).
Proof.
  - unfold to_extended_list, to_extended_list_k.
    change [] with (List.map (subst_instance u) (@nil term)) at 2.
    unf_term. generalize (@nil term), 0. induction l as [|[aa [ab|] ac] bb].
    + reflexivity.
    + intros l n; cbn. now rw IHbb.
    + intros l n; cbn. now rw IHbb.
Qed.

Lemma to_extended_list_subst_instance u l
  : to_extended_list (subst_instance u l) = to_extended_list l.
Proof.
  - unfold to_extended_list, to_extended_list_k.
    unf_term. generalize (@nil term), 0. induction l as [|[aa [ab|] ac] bb].
    + reflexivity.
    + intros l n; cbn. now rw IHbb.
    + intros l n; cbn. now rw IHbb.
Qed.

Lemma subst_instance_expand_lets u Γ t :
  subst_instance u (expand_lets Γ t) =
  expand_lets (subst_instance u Γ) (subst_instance u t).
Proof.
  rw /expand_lets /expand_lets_k.
  rw subst_instance_subst.
  rw subst_instance_extended_subst.
  f_equal.
  rw subst_instance_lift. len; f_equal.
Qed.

#[global] Hint Rewrite subst_instance_expand_lets closedn_subst_instance : substu.

Lemma subst_instance_expand_lets_ctx u Γ Δ :
  subst_instance u (expand_lets_ctx Γ Δ) =
  (expand_lets_ctx (subst_instance u Γ) (subst_instance u Δ)).
Proof.
  now rw /expand_lets_ctx /expand_lets_k_ctx; substu; len.
Qed.
#[global] Hint Rewrite subst_instance_expand_lets_ctx : substu.

Lemma forget_types_subst_instance l ctx :
  forget_types (subst_instance l ctx) = forget_types ctx.
Proof.
  now rw /forget_types map_map_compose /=.
Qed.

(** The motive is [case_motive], which abstracts the return type over the
    predicate context and records the sorts it puts on the nodes it builds, so
    the statement speaks through it rather than through [it_mkLambda_or_LetIn]
    directly. *)
Lemma subst_instance_case_branch_type {cf : checker_flags} {Σ} {wfΣ : wf Σ} u (ci : case_info) mdecl idecl p predctx br i cdecl :
  case_branch_type ci mdecl idecl
     (subst_instance u p)
     (map_branch (subst_instance u) id br)
     (case_motive (subst_instance u predctx) (subst_instance u p)) i cdecl =
  map_pair (subst_instance u) (subst_instance u)
  (case_branch_type ci mdecl idecl p br (case_motive predctx p) i cdecl).
Proof.
  rw /case_branch_type /case_branch_type_gen /map_pair /=.
  rw subst_instance_case_branch_context //.
  f_equal.
  rw subst_instance_mkApps.
  rw -/(subst_instance_list app_annot u _).
  f_equal.
  (* the motive, lifted past the branch's arguments *)
  1:{ rw subst_instance_lift. f_equal.
      rw /case_motive subst_instance_it_mkLambda_or_LetIn /=.
      f_equal. symmetry. apply subst_instance_univ_super. }
  (* the spine: the predicate context it walks, its sort, and its arguments,
     which are the declared indices and the constructor NODE *)
  symmetry.
  etransitivity; [exact (subst_instance_app_spine u _ _ _ _)|].
  f_equal.
  1:{ rw subst_instance_lift_context. f_equal.
      exact (subst_instance_case_predicate_context ci mdecl idecl p u). }
  1: apply subst_instance_univ_super.
  rw subst_instance_app /=.
  f_equal.
  2:{ cbn. f_equal. f_equal. rw map_app. f_equal.
      1:{ rw !map_map_compose. apply map_ext => x. apply subst_instance_lift. }
      now rw subst_instance_to_extended_list to_extended_list_subst_instance. }
  rw /subst_instance /= /subst_instance_list !map_map_compose.
  apply map_ext => x.
  etransitivity;
    [exact (subst_instance_subst u _ (List.rev (pparams p)) #|cstr_args cdecl|)|].
  f_equal.
  1:{ rw /subst_instance /= /subst_instance_list map_rev //. }
  rw /expand_lets_k.
  etransitivity;
    [exact (subst_instance_subst u _
              (extended_subst (subst_instance_context (puinst p)
                                 (ind_params mdecl)) 0) #|cstr_args cdecl|)|].
  f_equal.
  1:{ rw subst_instance_extended_subst. do 2 f_equal.
      apply subst_instance_two_context. }
  len.
  etransitivity;
    [exact (subst_instance_lift u (subst_instance_constr (puinst p) x) _ _)|].
  f_equal. apply subst_instance_two.
Qed.

Lemma subst_instance_wf_predicate u mdecl idecl p :
  wf_predicate mdecl idecl p ->
  wf_predicate mdecl idecl (subst_instance u p).
Proof.
  intros []. split.
  - now len.
  - simpl. assumption.
Qed.

Lemma subst_instance_wf_branch u cdecl br :
  wf_branch cdecl br ->
  wf_branch cdecl (map_branch (subst_instance u) id br).
Proof.
  now unfold wf_branch, wf_branch_gen.
Qed.

Lemma subst_instance_wf_branches cdecl u brs :
  wf_branches cdecl brs ->
  wf_branches cdecl (List.map (map_branch (subst_instance u) id) brs).
Proof.
  unfold wf_branches, wf_branches_gen.
  intros h. solve_all.
Qed.
#[global] Hint Resolve subst_instance_wf_predicate
  subst_instance_wf_branch subst_instance_wf_branches : pcuic.

Lemma subst_instance_predicate_set_pparams u p params :
  subst_instance u (set_pparams p params) =
  set_pparams (subst_instance u p) (List.map (subst_instance u) params).
Proof. reflexivity. Qed.

(* Lemma subst_instance_predicate_set_pcontext u p pcontext :
  subst_instance u (set_pcontext p pcontext) =
  set_pcontext (subst_instance u p) (subst_instance u pcontext).
Proof. reflexivity. Qed. *)

Lemma subst_instance_predicate_set_preturn u p pret :
  subst_instance u (set_preturn p pret) =
  set_preturn (subst_instance u p) (subst_instance u pret).
Proof. reflexivity. Qed.


Lemma is_allowed_ind_elimination_subst_instance {cf : checker_flags} (Σ : global_env_ext) inst u al :
  is_allowed_ind_elimination al u ->
  is_allowed_ind_elimination al (subst_instance_sort inst u).
Proof.
  destruct al as [[| |]|], u as [| | u]; trivial.
Qed.


Lemma subst_instance_destArity Γ A u :
  destArity (subst_instance u Γ) (subst_instance u A)
  = match destArity Γ A with
    | Some (ctx, s) => Some (subst_instance u ctx, subst_instance_sort u s)
    | None => None
    end.
Proof.
  (* the two binders record the sort of their domain, and the declaration
     [destArity] pushes records it too *)
  induction A in Γ |- *; simpl; try reflexivity.
  - change (subst_instance u Γ ,,
              vass na (subst_instance_sort u sA) (subst_instance_constr u A1))
      with (subst_instance u (Γ ,, vass na sA A1)).
    now rw IHA2.
  - change (subst_instance u Γ ,,
              vdef na (subst_instance_sort u sB) (subst_instance_constr u A1)
                (subst_instance_constr u A2))
      with (subst_instance u (Γ ,, vdef na sB A1 A2)).
    now rw IHA3.
Qed.

Lemma subst_instance_decompose_prod_assum u Γ t :
  subst_instance u (decompose_prod_assum Γ t)
  = decompose_prod_assum (subst_instance u Γ) (subst_instance u t).
Proof.
  induction t in Γ |- *; cbnr.
  - apply IHt2.
  - apply IHt3.
Qed.

Lemma subst_instance_decompose_app_rec u Γ t
  : subst_instance u (decompose_app_rec t Γ)
    = decompose_app_rec (subst_instance u t) (subst_instance u Γ).
Proof.
  (* the head of an application node is its function field, so the induction
     hypothesis to use is the third one *)
  induction t in Γ |- *; cbnr.
  now rw IHt3.
Qed.

Lemma subst_instance_decompose_app u t
  : subst_instance u (decompose_app t) = decompose_app (subst_instance u t).
Proof.
  unfold decompose_app. now rw (subst_instance_decompose_app_rec u []).
Qed.

Lemma subst_instance_smash u Γ Δ :
  subst_instance u (smash_context Δ Γ) =
  smash_context (subst_instance u Δ) (subst_instance u Γ).
Proof.
  induction Γ as [|[? [] ?] ?] in Δ |- *; simpl; auto.
  - rw IHΓ. f_equal.
    now rw subst_instance_subst_context.
  - rw IHΓ subst_instance_app; trivial.
Qed.

Lemma destInd_subst_instance u t :
  destInd (subst_instance u t) = option_map (fun '(i, u') => (i, subst_instance u u')) (destInd t).
Proof.
  destruct t; simpl; try congruence.
  f_equal.
Qed.

(** [check_one_fix] reads the recursive argument's type off the declaration
    [decompose_prod_assum] produces, and an inductive type is a fully applied
    NODE, so it matches on that type instead of decomposing an application: the
    proof is the same walk with the spine step gone. *)
Lemma subst_instance_check_one_fix u mfix :
  List.map (fun x : def sort term => check_one_fix (subst_instance u x)) mfix
  = List.map check_one_fix mfix.
Proof.
  apply map_ext. intros [na ty bod rarg ds]; simpl.
  rw decompose_prod_assum_ctx.
  destruct (decompose_prod_assum _ ty) eqn:decomp.
  rw -(subst_instance_decompose_prod_assum u []) decomp /=.
  rw app_context_nil_l -(subst_instance_smash u _ []).
  rw /subst_instance /= /subst_instance_context /map_context_su -map_rev
     nth_error_map.
  destruct nth_error as [d|] eqn:Hnth; simpl; auto.
  rw /map_decl_su /= destInd_subst_instance.
  destruct destInd as [[i u']|]; simpl; auto.
Qed.

Lemma subst_instance_check_one_cofix u mfix :
  List.map (fun x : def sort term => check_one_cofix (subst_instance u x)) mfix
  = List.map check_one_cofix mfix.
Proof.
  apply map_ext. intros [na ty bod rarg ds]; simpl.
  rw decompose_prod_assum_ctx.
  destruct (decompose_prod_assum _ ty) eqn:decomp.
  rw -(subst_instance_decompose_prod_assum u []) decomp /=.
  rw destInd_subst_instance.
  destruct destInd as [[i u']|]; simpl; auto.
Qed.

Lemma monomorphic_level_in_global_ext l Σ :
  LevelSet.In (Level.level l) (global_ext_levels Σ) ->
  LevelSet.In (Level.level l) (global_levels Σ).
Proof.
  unfold global_ext_levels.
  intros [hin|hin] % LevelSet.union_spec.
  - now eapply monomorphic_level_notin_levels_of_udecl in hin.
  - apply hin.
Qed.

Lemma wf_universe_subst_instance {cf : checker_flags} (Σ : global_env_ext) univs ui u :
   wf Σ ->
   wf_universe Σ u ->
   consistent_instance_ext (Σ.1, univs) Σ.2 ui ->
   wf_universe (Σ.1, univs) (subst_instance ui u).
Proof.
  intros wfΣ Hl Hu e [[l n] [inl eq]]%In_subst_instance.
  apply subst_instance_level_expr_spec in eq as [H|H].
  - cbn in H. destruct H as [nvar ->].
    specialize (Hl (l, n) inl).
    destruct l => //.
    + cbn. eapply global_ext_levels_InSet.
    + cbn. apply monomorphic_level_in_global_ext in Hl.
      now eapply LS.union_spec.
  - destruct H as [n' [k [heq hnth]]].
    noconf heq.
    destruct nth_error eqn:hnth'.
    * eapply Universe.map_spec in hnth as [? []]; subst e.
      cbn.
      specialize (Hl (Level.lvar n', n) inl).
      eapply LS.union_spec in Hl as [Hl|Hl].
      + red in Hu. unfold levels_of_udecl in Hl.
        destruct Σ.2.
        { simpl in Hu. apply nth_error_Some_length in hnth'.
          destruct ui; try discriminate. lsets. }
        { destruct Hu as [declu [us vc]].
          eapply forallb_Forall in declu.
          eapply nth_error_forall in declu; eauto.
          simpl in declu. now eapply LS.subset_spec, subset_levels in declu. }
      + now apply not_var_global_levels in Hl.
   * subst e.
    now apply global_ext_levels_InSet.
Qed.

Lemma wf_sort_subst_instance {cf : checker_flags} (Σ : global_env_ext) univs ui s :
   wf Σ ->
   wf_sort Σ s ->
   consistent_instance_ext (Σ.1, univs) Σ.2 ui ->
   wf_sort (Σ.1, univs) (subst_instance ui s).
Proof.
  destruct s as [| | u]; cbn; auto.
  apply wf_universe_subst_instance.
Qed.


Definition global_context_set Σ : ContextSet.t := universes Σ.

Lemma global_context_set_sub_ext Σ φ :
  sub_context_set (global_context_set Σ) (global_ext_context_set (Σ, φ)).
Proof.
  split.
  - cbn. unfold global_ext_levels. cbn.
    unfold global_levels.
    intros x hin. apply LevelSet.union_spec; right.
    now apply LevelSet.union_spec; left.
  - apply UnivConstraintSetProp.union_subset_2.
Qed.

Definition wf_global_ext {cf : checker_flags} Σ ext := wf_ext_wk (Σ, ext).

From Stdlib Require Import Morphisms.
From Stdlib Require Import ssreflect.
Set SimplIsCbn.

Infix "$" := Basics.compose (at level 20).
Infix "@@" := Basics.apply (at level 20).

Lemma unfold_eq {A} (f : nat -> A) n x :
  (#|x| = n /\ forall i, i < n -> nth_error x i = Some (f i)) ->
  unfold n f = x.
Proof.
  intros hf.
  induction n in x, hf |- *; cbn.
  - destruct hf as [hl hf]. destruct x => //.
  - destruct x using rev_ind; destruct hf as [hl hf] => //.
    have he : #|x0| = n.
    { rw length_app //= in hl. lia. }
    f_equal.
    + eapply IHn.
      split => //.
      move=> i hlt; rw -hf; try lia.
      rw nth_error_app.
      destruct (Nat.ltb_spec i #|x0|) => //. lia.
    + f_equal. move: (hf n) => /fwd //.
      rw nth_error_app.
      destruct (Nat.ltb_spec n #|x0|) => //.
      * lia.
      * subst n. rw Nat.sub_diag nth_error_0 //=.
        now intros [= ->].
Qed.


Section SubstIdentity.
  Context `{cf:checker_flags}.

  Lemma subst_instance_id_mdecl Σ u mdecl :
    consistent_instance_ext Σ (ind_universes mdecl) u ->
    subst_instance u (Instance.of_level_instance @@ abstract_instance (ind_universes mdecl)) = u.
  Proof using Type.
    intros cu.
    red in cu. red in cu.
    destruct (ind_universes mdecl) eqn:eqi.
    - destruct u; simpl in cu; try discriminate.
      reflexivity.
    - simpl. destruct cst as [univs csts]. simpl.
      rw map_map map_mapi. simpl. simpl in cu.
      destruct cu as [Hu [sizeu vu]].
      rw mapi_unfold.
      set (f := fun i : nat => _).
      apply unfold_eq. split => //.
      move=> i h.
      subst f. cbn.
      rw subst_instance_level_expr_make //=.
      rw plus_0. elim: nth_error_spec => //. lia.
  Qed.

  Lemma declared_inductive_wf_ext_wk Σ mdecl mind :
    wf Σ ->
    declared_minductive Σ mind mdecl ->
    wf_ext_wk (Σ, ind_universes mdecl).
  Proof using Type.
    intros wfΣ decli. eapply declared_minductive_to_gen in decli.
    epose proof (weaken_lookup_on_global_env' _ _ (InductiveDecl mdecl) wfΣ decli); eauto.
    red. simpl. split; auto.
    Unshelve. all:eauto.
  Qed.

  Lemma declared_inductive_wf_global_ext Σ mdecl mind :
    wf Σ ->
    declared_minductive Σ mind mdecl ->
    wf_global_ext Σ (ind_universes mdecl).
  Proof using Type.
    intros wfΣ decli. eapply declared_minductive_to_gen in decli.
    split; auto.
    epose proof (weaken_lookup_on_global_env' _ _ (InductiveDecl mdecl) wfΣ decli); eauto.
    Unshelve. all:eauto.
  Qed.

  Hint Resolve declared_inductive_wf_ext_wk declared_inductive_wf_global_ext : pcuic.

End SubstIdentity.

(* ========================================================================= *)
(** * Additions for the typed conversion relation

    Three lemmas that upstream's file has no reason to carry: [prim_type] is
    stated in upstream's [Typing/PCUICUnivSubstitutionTyp.v] and is moved here
    with its companion, and [make_projections] is this branch's own, introduced
    by [cumul_iota_irrel] and [cumul_η_record].                              *)
(* ========================================================================= *)

Lemma subst_instance_prim_type p prim_ty u :
  (prim_type p prim_ty)@[u]
  = prim_type (mapu_prim (subst_instance_universe u) (subst_instance u) p) prim_ty.
Proof.
  destruct p as [? []]; simp prim_type => //=.
  (* the array's type is an application NODE, whose two sorts are successors of
     the array's universe *)
  cbn. rw /subst_instance_sort /=.
  f_equal. all: f_equal.
  all: now rw [_@[u]](subst_instance_universe_plus _ 1).
Qed.

Lemma subst_instance_prim_val_tag (p : PCUICPrimitive.prim_val term) u :
  prim_val_tag (mapu_prim (subst_instance_universe u) (subst_instance u) p)
  = prim_val_tag p.
Proof.
  destruct p as [? []] => //=.
Qed.

(** [subst_instance] does not move any binder, so, unlike its renaming and
    instantiation twins, this needs no hypothesis relating [#|bctx|], [#|ctx|]
    and [#|ctx_args|]: the projection list, the scrutinee and the parameters
    are substituted by the same [u] at every depth of the recursion.  The
    [pcontext] and [bcontext] slots are untouched because [subst_instance] on
    a [tCase] maps them by [id]. *)
Lemma subst_instance_make_projections u ci c pparams pindices puinst pcontext bctx ctx ctx_args :
  List.map (subst_instance u)
    (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args) =
  make_projections ci c@[u] (List.map (subst_instance u) pparams) (List.map (subst_instance u) pindices)
    (subst_instance u puinst) pcontext bctx ctx (subst_instance u ctx_args).
Proof.
  induction ctx_args as [|d ctx_args ih]; [reflexivity|].
  rw subst_instance_cons.
  destruct d as [na [b|] ty]; cbn [make_projections decl_body map_decl] => //=.
  cbn [List.map]. rw -ih. f_equal.
  cbn [subst_instance subst_instance_constr].
  unfold map_predicate, map_branch; cbn.
  f_equal.
  - f_equal.
    rw subst_instance_lift subst_instance_subst.
    now rw subst_instance_expand_lets.
  - now len.
Qed.

(** The eta expansion of a record value is a constructor NODE applied to the
    parameters and to the projections of the value, and each projection records
    the instance, the parameters and the sort of its instantiated type: the
    instance therefore reaches all three, and the recorded sort by composing two
    instances. *)
Lemma subst_instance_record_projections u ind mdecl idecl ui params x :
  List.map (subst_instance u) (record_projections ind mdecl idecl ui params x)
  = record_projections ind mdecl idecl ui@[u]
      (List.map (subst_instance u) params) x@[u].
Proof.
  rw /record_projections map_mapi. apply mapi_ext => i pdecl.
  cbn. f_equal. apply subst_instance_univ_two.
Qed.

Lemma subst_instance_record_eta u ind mdecl idecl cdecl ui params x :
  (record_eta ind mdecl idecl cdecl ui params x)@[u]
  = record_eta ind mdecl idecl cdecl ui@[u]
      (List.map (subst_instance u) params) x@[u].
Proof.
  rw /record_eta. cbn. f_equal.
  rw map_app. f_equal. apply subst_instance_record_projections.
Qed.

(** The shape [cumul_iota_irrel] and [cumul_η_record] need, where
    [ctx_args = ctx]. *)
Corollary subst_instance_make_projections_ctx u ci c pparams pindices puinst pcontext bctx ctx :
  List.map (subst_instance u)
    (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx) =
  make_projections ci c@[u] (List.map (subst_instance u) pparams) (List.map (subst_instance u) pindices)
    (subst_instance u puinst) pcontext bctx
    (subst_instance u ctx) (subst_instance u ctx).
Proof.
  rw subst_instance_make_projections.
  now rw (make_projections_ctx_length _ _ _ _ _ _ _ ctx (subst_instance u ctx));
    [len|].
Qed.

(** [PCUICUnivSubst.rev_subst_instance] is stated for a [context]; the
    [tProj] and [cumul_Proj] cases need it for a list of terms. *)
Lemma subst_instance_rev {A} {ua : UnivSubst A} u (l : list A) :
  subst_instance u (List.rev l) = List.rev (subst_instance u l).
Proof.
  rw /subst_instance /= /subst_instance_list /=. now rw map_rev.
Qed.

(* ========================================================================== *)
(** * Two instances that agree                                                *)
(*                                                                            *)
(*  Pointwise equivalent universe instances give equivalent instantiations.    *)
(*  These are facts about valuations and nothing else, and they are here       *)
(*  rather than beside their first client because a SECOND client needs them   *)
(*  much lower: Conversion/PCUICChainProdInj.v has to move a typing from one   *)
(*  instance of a declared sort to the other, which is a [compare_sort]        *)
(*  between the two instantiations.                                           *)
(* ========================================================================== *)

Section InstancesAgree.
Context {cf : checker_flags} {φ : UnivConstraintSet.t}.

(** Pointwise equivalent instances give equivalent instances of a
    universe. *)
Lemma val_instances_agree {u u' v} l :
  cmp_universe_instance (eq_universe φ) u u' -> satisfies v φ ->
  val v (subst_instance_universe u l) = val v (subst_instance_universe u' l).
Proof.
  intros hu hv.
  rw (subst_instance_universe_val u l v (subst_instance_valuation u' v));
    [reflexivity| |].
  2: now rw subst_instance_universe_val'.
  intro n. cbn. revert n.
  induction hu as [|a a' u u' ha hu IH]; intros [|n]; cbn; try reflexivity.
  - exact (ha v hv).
  - exact (IH n).
Qed.

Lemma eq_universe_instances_agree {u u'} l :
  cmp_universe_instance (eq_universe φ) u u' ->
  eq_universe φ (subst_instance_universe u l) (subst_instance_universe u' l).
Proof. intros hu v hv. exact (val_instances_agree l hu hv). Qed.

Lemma compare_sort_instances_agree {u u'} s :
  cmp_universe_instance (eq_universe φ) u u' ->
  compare_sort φ Conv (subst_instance_sort u s) (subst_instance_sort u' s).
Proof.
  intro hu. destruct s; cbn; try exact I. exact (eq_universe_instances_agree _ hu).
Qed.

End InstancesAgree.

(** Syntactic equality transports all stored sort annotations. The empty
    lookup fixes every global instance comparison to pointwise equality. *)
Lemma eq_term_subst_instances {cf : checker_flags}
  (Ru : conv_pb -> Universe.t -> Universe.t -> Prop)
  (Rs : conv_pb -> sort -> sort -> Prop) φ' ui ui' :
  (forall u v, Ru Conv u v -> eq_universe φ' u@[ui] v@[ui']) ->
  (forall s s', Rs Conv s s' -> eq_sort φ' s@[ui] s'@[ui']) ->
  forall t t' napp,
  eq_term_upto_univ_napp empty_global_env Ru Rs Conv napp t t' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ')
    (compare_sort φ') Conv napp t@[ui] t'@[ui'].
Proof.
  intros hu hs.
  assert (hi : forall u v,
    cmp_universe_instance (Ru Conv) u v ->
    cmp_universe_instance (eq_universe φ') u@[ui] v@[ui']).
  { intros u v h. induction h; cbn; constructor; auto. }
  intros t. induction t using term_forall_list_ind; intros t' napp h;
    dependent destruction h; cbn.
  all: try solve [constructor; first [assumption |
    match goal with H : ?R Conv ?s ?s' |- _ => exact (hs s s' H) end |
    match goal with H : cmp_universe_instance (?R Conv) ?u ?v |- _ => exact (hi u v H) end |
    eauto]].
  - constructor. solve_all.
  - constructor; [now apply hi|solve_all].
  - constructor; [now apply hi|solve_all].
  - constructor; [|eauto|].
    + destruct X as [hp [hind [hctx hret]]].
      destruct e as [ep [eind [es [eu [ectx eret]]]]].
      repeat split; cbn; eauto; solve_all.
    + unfold eq_branches, eq_branch in *. solve_all.
  - constructor; eauto; solve_all.
    all: match goal with H : ?R Conv ?s ?s' |- _ => exact (hs s s' H) end.
  - constructor. unfold eq_mfixpoint in *. solve_all.
    all: match goal with H : ?R Conv ?s ?s' |- _ => exact (hs s s' H) end.
  - constructor. unfold eq_mfixpoint in *. solve_all.
    all: match goal with H : ?R Conv ?s ?s' |- _ => exact (hs s s' H) end.
  - constructor. depelim o; constructor; cbn in X; intuition eauto; solve_all.
    all: try match goal with H : ?R Conv ?u ?v |- _ => exact (hu u v H) end.
all: cbn; solve_all.
Qed.

Lemma eq_term_univ_instances {cf : checker_flags} φ t u u' :
  cmp_universe_instance (compare_universe φ Conv) u u' ->
  eq_term empty_global_env φ t@[u] t@[u'].
Proof.
  intro h.
  eapply (eq_term_subst_instances (fun _ => @Logic.eq Universe.t)
    (fun _ => @Logic.eq sort)).
  - intros x y ->. now eapply eq_universe_SubstUnivPreserving.
  - intros x y ->. now eapply (compare_sort_substu _ Conv).
  - reflexivity.
Qed.
