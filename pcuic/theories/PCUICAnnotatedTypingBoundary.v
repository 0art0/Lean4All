(* Distributed under the terms of the MIT license. *)
(** The typing boundary follows from the annotations and declaration checking, without
    the conversion boundary or normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICConversionBoundary PCUICAnnotatedSpine
  PCUICWeakeningTyp PCUICWeakeningEnvTyp PCUICSubstitution PCUICWfUniverses
  PCUICGlobalEnv PCUICNatLiteralTyping PCUICUnivSubstitutionTyp PCUICUnivSubstitutionConv.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Default Goal Selector "!".


(** The type of a primitive value is sorted: a scalar's type is the declared
    constant at the empty instance, an array's type applies the declared constant
    to the element type at the array's universe. *)
Lemma subst_instance_array_universe (u : Universe.t) :
  (Universe.of_level (Level.lvar 0))@[[u]] = u.
Proof.
  apply Universe.equal_exprsets. intro e. unfold Universe.of_level.
  change (subst_instance [u] (Universe.singleton (LevelExpr.make (Level.lvar 0))))
    with (Universe.concat_map (subst_instance_level_expr [u]) (Universe.singleton (LevelExpr.make (Level.lvar 0)))).
  rw Universe.concat_map_singleton. cbn.
  rw Universe.map_spec. split.
  - intros [e0 [hin ->]]. now destruct e0.
  - intro hin. exists e. split; [exact hin|]. now destruct e.
Qed.

Lemma subst_instance_sort_lvar0 (u : Universe.t) :
  subst_instance_sort [u] (sType (Universe.of_level (Level.lvar 0))) = sType u.
Proof.
  change (sType (subst_instance [u] (Universe.of_level (Level.lvar 0))) = sType u).
  now rw subst_instance_array_universe.
Qed.

Lemma tImpl_array_instance (u : Universe.t) :
  (tImpl (Sort.super (sType (Universe.of_level (Level.lvar 0))))
         (Sort.super (sType (Universe.of_level (Level.lvar 0))))
         (tSort (sType (Universe.of_level (Level.lvar 0))))
         (tSort (sType (Universe.of_level (Level.lvar 0)))))@[[u]]
  = tProd {| binder_name := nAnon; binder_relevance := rel_of_Type |}
      (Sort.super (sType u)) (Sort.super (sType u)) (tSort (sType u)) (tSort (sType u)).
Proof.
  pose proof (e := subst_instance_array_universe u). unfold tImpl.
  rw /subst_instance. cbn [subst_instance_constr lift].
  rw !subst_instance_univ_super.
  rw /subst_instance /=. simpl in e. rw !e. reflexivity.
Qed.

Lemma consistent_instance_array {cf : checker_flags} {Σ : global_env_ext} (u : Universe.t) :
  wf_universe Σ u -> consistent_instance_ext Σ (Polymorphic_ctx array_uctx) [u].
Proof.
  intro wfu. red. cbn. repeat split.
  - apply/andP. split; [|reflexivity]. apply LevelSet.subset_spec. intros l hl.
    apply Universe.levels_spec in hl as [k hk]. exact (wfu (l, k) hk).
  - intros v _ c hc. now apply UnivConstraintSetFact.empty_iff in hc.
Qed.

Lemma prim_type_array_sorting {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ}
    {Γ} {a : array_model term} {prim_ty cdecl} :
  wf_local Σ Γ ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants primArray cdecl ->
  primitive_typing_hyps typing Σ Γ (primArray; primArrayModel a) ->
  Σ ⨾ Γ ⊢ prim_type (primArray; primArrayModel a) prim_ty : tSort (sType a.(array_universe)).
Proof.
  intros wfΓ d inv hyps.
  assert (wfl : wf_universe Σ a.(array_universe)) by (depelim hyps; assumption).
  assert (hty : Σ ;;; Γ |- a.(array_type) : tSort (sType a.(array_universe))) by (depelim hyps; assumption).
  cbn in inv. destruct inv as [hcty hbod huniv].
  set (s := sType a.(array_universe)).
  assert (wfs : wf_sort Σ s) by exact wfl.
  assert (hj : lift_typing typing Σ Γ (j_vass_s {| binder_name := nAnon; binder_relevance := rel_of_Type |} (tSort s) (Sort.super s))).
  { refine (tt, (Sort.super s; (type_Sort _ _ _ wfΓ wfs, box (conj eq_refl _)))).
    apply relevance_super. }
  rw prim_type_equation_4. cbn zeta. fold s.
  change (tSort s) with ((tSort s){0 := a.(array_type)}) at 2.
  eapply type_App.
  - exact hj.
  - apply type_Sort; [|exact wfs]. apply wf_local_c_of_wf_local, localenv_cons_abs; [exact wfΓ|exact hj].
  - pose proof (hc := type_Const _ _ prim_ty [a.(array_universe)] _ wfΓ d
      ltac:(rw huniv; apply consistent_instance_array; exact wfl)).
    rw hcty tImpl_array_instance in hc. exact hc.
  - exact hty.
Qed.

Lemma prim_type_sorting {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ}
    {Γ p prim_ty cdecl} :
  wf_local Σ Γ ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag p) cdecl ->
  primitive_typing_hyps typing Σ Γ p ->
  ∑ s, Σ ⨾ Γ ⊢ prim_type p prim_ty : tSort s.
Proof.
  intros wfΓ d inv hyps.
  destruct p as [tag m]; destruct m as [i|f|st|a].
  1-3: cbn in inv; destruct inv as [hcty hbod huniv]; exists (subst_instance_sort [] Sort.type0);
    change (tSort (subst_instance_sort [] Sort.type0)) with ((tSort Sort.type0)@[[]]);
    rw -hcty; simp prim_type;
    refine (type_Const _ _ prim_ty [] _ wfΓ d _); rw huniv; reflexivity.
  exists (sType a.(array_universe)). exact (prim_type_array_sorting wfΓ d inv hyps).
Qed.

Theorem annotated_typing_boundary {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    {wfΣ : wf Σ} {Γ t T} :
  Σ ⨾ Γ ⊢ t : T -> ∑ s, Σ ⨾ Γ ⊢ T : tSort s.
Proof.
  intro ht. revert wfΣ. induction ht; intro wfΣ.
  - match goal with hw : All_local_env_c _ _, he : nth_error _ _ = Some _ |- _ =>
      pose proof (hj := All_local_env_nth_error_weaken wfΣ (wf_local_of_wf_local_c hw) he) end.
    destruct hj as [_ [s [hs _]]]. exists s. exact hs.
  - exists (Sort.super (Sort.super s)). apply type_Sort; [assumption|].
    now apply wf_sort_super'.
  - exists (Sort.super (Sort.sort_of_product s1 s2)).
    apply type_Sort; [exact (typing_wf_local (unlift_TypUniv l))|].
    apply wf_sort_product; [exact (typing_wf_sort wfΣ (unlift_TypUniv l))|
      exact (typing_wf_sort wfΣ ht)].
  - exists (Sort.sort_of_product s1 s2). now apply type_Prod.
  - exists sA. exact (substitution_let ht1).
  - exists sB. exact (substitution0 ht1 ht3).
  - pose proof (ond := on_declared_constant wfΣ d).
    destruct ond as [[_ [s [hs _]]] _]. cbn in hs.
    exists s@[u]. eapply (conv_boundary_decl_sorting (decl := ConstantDecl decl) (c := cst)); [auto| |exact hs|exact c].
    unshelve eapply declared_constant_to_gen in d; tea.
  - match goal with hw : All_local_env_c _ _ |- _ =>
      destruct (conv_boundary_ind_telescope (wf_local_of_wf_local_c hw) d c) as [_ hs] end.
    exists (Sort.super idecl.(ind_sort)@[u]). now apply type_Sort.
  - exists idecl.(ind_sort)@[u]. now eapply conv_boundary_cstr_type_sorting.
  - exists ps. now eapply case_type_sorting.
  - exists s. exact ht2.
  - exists decl.(dsort). eapply conv_boundary_dtype_sorting;
      (eassumption || (eapply All_def_type_of_c; eassumption)).
  - exists decl.(dsort). eapply conv_boundary_dtype_sorting;
      (eassumption || (eapply All_def_type_of_c; eassumption)).
  - match goal with hw : All_local_env_c _ _, d : declared_constant _ _ _,
      inv : primitive_invariants _ _, hyps : primitive_typing_hyps _ _ _ _ |- _ =>
      exact (prim_type_sorting (wf_local_of_wf_local_c hw) d inv hyps) end.
  - exists s. exact ht2.
  (* the lift rules: a lift is typed at its target sort, a raised type by
     [type_Up], and a lowered type is the lift's body *)
  - exists (Sort.super s'). apply type_Sort; [exact (typing_wf_local ht)|].
    exact w.
  - exists s'. now apply type_Up.
  - exists s. exact ht2.
  (* a lifted family is typed at its raised arity, the rule's last premise *)
  - eexists. eassumption.
  - exists Sort.type1. eapply literal_rule_type_typing;
      first [eassumption|now apply wf_local_of_wf_local_c].
  (* a string literal has the type of its expansion *)
  - exact (IHht wfΣ).
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
