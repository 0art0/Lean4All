(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Primitive Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotationSkeleton
  PCUICNamelessDef PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICTelescopeWf PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness TemplateRecovery TemplateConversionFoundations
  TemplateDirectCheckEliminations TemplateDirectInductiveCorrectness TemplateGuardSpecification TemplateRecursiveWellformed TemplateStaged.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityNormalization.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard PCUICStructuralGuard.

Local Definition skeleton_exact t :=
  template_guard_skeleton (trans t) = nl (annotation_skeleton t).
Local Definition skeleton_judgment (j : judgment) : Prop :=
  skeleton_exact (j_typ j) /\ option_default skeleton_exact (j_term j) True.

Local Lemma skeleton_map ts :
  All (fun t => Box (skeleton_exact t)) ts ->
  map template_guard_skeleton (map trans ts) = map (fun t => nl (annotation_skeleton t)) ts.
Proof. induction 1 as [|t ts [h] hs ih]; cbn; [reflexivity|now rewrite h, ih]. Qed.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ0 : global_env_ext}
  (hInj : DeepTypeCtorInjStatement Σ0)
  (hHeads : DeclarativeNeutralInjectivity Σ0)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ0).

Local Lemma skeleton_defs Γ types defs :
  All (PCUICTyping.on_def_type (fun _ j => Σ0 = Σ0 -> Box (skeleton_judgment j)) Γ) defs ->
  All (PCUICTyping.on_def_body (fun _ j => Σ0 = Σ0 -> Box (skeleton_judgment j)) types Γ) defs ->
  map template_guard_definition (map TemplateConversionFoundations.TemplateConversionContexts.template_erased_definition defs) =
  map FixShape.guard_skeleton_def defs.
Proof.
  intro types_exact. induction types_exact as [|d defs type_exact types_exact ih];
    intro bodies_exact; [reflexivity|].
  inversion bodies_exact as [|? ? body_exact tail_exact]; subst.
  pose proof (proj1 (unbox (type_exact eq_refl))) as typ.
  pose proof (proj2 (unbox (body_exact eq_refl))) as body.
  cbn [PCUICTyping.on_def_type PCUICTyping.on_def_body j_typ j_term option_default] in typ, body.
  cbn. rewrite (ih tail_exact). f_equal.
  destruct d as [na ty tm arg s].
  unfold template_guard_definition, TemplateConversionFoundations.TemplateConversionContexts.template_erased_definition,
    FixShape.guard_skeleton_def, skeleton_def, map_def_su, map_def_anon.
  unfold skeleton_exact in typ, body. cbn in typ, body |- *. now rewrite typ, body.
Qed.

Local Lemma ctx_inst_skeleton {Γ args Δ} :
  ctx_inst (Prop_conj typing
    (fun Σ _ t _ => Σ = Σ0 -> Box (skeleton_exact t)) Σ0) Γ args Δ ->
  All (fun t => Box (skeleton_exact t)) args.
Proof.
  intro args_typed. apply ctx_inst_All in args_typed.
  eapply All_impl; [exact args_typed|].
  intros t (T & [typed ih]). exact (ih eq_refl).
Qed.

Lemma template_guard_skeleton_of_typed Γ t T :
  wf Σ0 -> Σ0 ⨾ Γ ⊢ t : T ->
  template_guard_skeleton (trans t) = nl (annotation_skeleton t).
Proof.
  intros wfΣ typed.
  enough (general : env_prop
    (fun Σ _ t _ => Σ = Σ0 -> Box (skeleton_exact t))
    (fun Σ _ j => Σ = Σ0 -> Box (skeleton_judgment j))
    (fun _ _ => unit)).
  { destruct (general _ wfΣ _ _ _ typed) as [_ [_ result]]. exact (unbox (result eq_refl)). }
  apply typing_ind_env; intros; try exact tt;
    try match goal with eq : _ = Σ0 |- _ => subst end;
    try (apply box; reflexivity).
  all: try solve [apply box; assumption].
  1: { destruct X as [subject [s [[_ type_ih] _]]].
    apply box. split; [exact (unbox (type_ih eq_refl))|].
    destruct (j_term j) as [subject_term|]; cbn in subject |- *; [|exact I].
    destruct subject as [_ subject_ih]. exact (unbox (subject_ih eq_refl)). }
  all: repeat match goal with
    | H : Σ0 = Σ0 -> Box (skeleton_exact ?t) |- _ =>
      let proof := fresh "exact_" in pose proof (unbox (H eq_refl)) as proof; clear H
    | H : Σ0 = Σ0 -> Box (skeleton_judgment ?j) |- _ =>
      let typ := fresh "exact_type" in let subject := fresh "exact_subject" in
      destruct (unbox (H eq_refl)) as [typ subject];
      cbn [j_typ j_term option_default] in typ, subject; clear H
    | H : PCUICTyping.lift_typing_conj _ _ _ _ |- _ =>
      destruct H as [? [? [[? ?] ?]]]
    end.
  all: try solve [apply box; assumption].
  all: try solve [apply box; unfold skeleton_exact in *; cbn;
    repeat match goal with H : template_guard_skeleton (trans _) = _ |- _ =>
      progress rewrite H end; reflexivity].
  - apply box. unfold skeleton_exact in *.
    cbn [trans annotation_skeleton].
    rewrite template_guard_skeleton_mkApps_ordinary.
    + cbn. repeat match goal with H : template_guard_skeleton (trans _) = _ |- _ => progress rewrite H end. reflexivity.
    + eapply (typed_function_ordinary_head wfΣ hInj hHeads hNorm); eassumption.
  - apply box. unfold skeleton_exact.
    match goal with H : PCUICTyping.ctx_inst _ _ args _ |- _ =>
      pose proof (skeleton_map _ (ctx_inst_skeleton H)) as eq end.
    destruct args; [reflexivity|]. cbn in eq |- *. rewrite (map_map annotation_skeleton nl). now rewrite eq.
  - apply box. unfold skeleton_exact.
    match goal with H : PCUICTyping.ctx_inst _ _ args _ |- _ =>
      pose proof (skeleton_map _ (ctx_inst_skeleton H)) as eq end.
    destruct args; [reflexivity|]. cbn in eq |- *. rewrite (map_map annotation_skeleton nl). now rewrite eq.
  - apply box.
    destruct (All_app (ctx_inst_skeleton X3)) as [params indices].
    assert (branches : All (fun b => Box (skeleton_exact (bbody b))) brs).
    { eapply All2i_All_right; [exact X6|].
      intros i ctor branch [_ [_ [[_ ih] _]]]. exact (ih eq_refl). }
    assert (branch_eq : map
      (fun b => {| bcontext := map TemplateStructuralGuard.skeleton_binder
        (Ast.bcontext b); bbody := template_guard_skeleton (Ast.bbody b) |})
      (map (fun b => {| Ast.bcontext := map decl_name (bcontext b);
                        Ast.bbody := trans (bbody b) |}) brs) =
      map (nl_branch nl) (map
        (fun b => {| bcontext := erased_context (bcontext b);
                     bbody := annotation_skeleton (bbody b) |}) brs)).
    { clear H7 X6. induction branches as [|b rest [ih] branches rest_eq]; cbn; [reflexivity|].
      unfold skeleton_exact in ih. rewrite ih, rest_eq.
      unfold nl_branch, erased_context. cbn. now rewrite !map_map. }
    unfold skeleton_exact in *. cbn [trans annotation_skeleton nl nl_predicate].
    cbn [template_guard_skeleton Ast.puinst Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn
      puinst pparams pindices pcontext preturn].
    rewrite exact_0, exact_1, (skeleton_map _ params), (skeleton_map _ indices), branch_eq.
    unfold nl_predicate, erased_context. cbn. now rewrite !map_map.
  - apply box. unfold skeleton_exact. cbn [trans annotation_skeleton nl template_guard_skeleton].
    rewrite !map_map. f_equal.
    pose proof (skeleton_defs _ _ _ X0 X2) as defs_exact.
    rewrite map_map in defs_exact. exact defs_exact.
  - apply box. unfold skeleton_exact. cbn [trans annotation_skeleton nl template_guard_skeleton].
    rewrite !map_map. f_equal.
    pose proof (skeleton_defs _ _ _ X0 X2) as defs_exact.
    rewrite map_map in defs_exact. exact defs_exact.
  - apply box. destruct X0 as [i|f|st|arr wf_arr typ def vals]; try reflexivity.
    assert (elems : All (fun t => Box (skeleton_exact t)) (array_value arr)).
    { eapply All_impl; [exact vals|]. intros x ih. exact (ih eq_refl). }
    pose proof (unbox (typ eq_refl)) as typ_eq.
    pose proof (unbox (def eq_refl)) as def_eq.
    unfold skeleton_exact in *; cbn [trans trans_prim template_guard_skeleton annotation_skeleton nl].
    destruct arr. cbn in *.
    rewrite typ_eq, def_eq, (skeleton_map _ elems). unfold map_array_model. cbn. now rewrite map_map.
Qed.

Lemma template_guard_definitions_of_typed Γ defs :
  wf Σ0 ->
  All_def_type_c (typing Σ0) Γ defs ->
  All_def_body_c (typing Σ0) (fix_context defs) Γ defs ->
  map template_guard_definition (map template_erased_definition defs) =
  map FixShape.guard_skeleton_def defs.
Proof.
  intros wfΣ types bodies.
  pose proof (All_def_type_of_c types) as typed_types.
  pose proof (All_def_body_of_c bodies) as typed_bodies.
  apply (skeleton_defs Γ (fix_context defs)).
  - eapply All_impl; [exact typed_types|].
    intros d [_ [s [sorted _]]] _. apply box.
    split; [eapply template_guard_skeleton_of_typed; eassumption|exact I].
  - eapply All_impl; [exact typed_bodies|].
    intros d [checked [s [sorted _]]] _. apply box.
    split; [exact (template_guard_skeleton_of_typed _ _ _ wfΣ sorted)|exact (template_guard_skeleton_of_typed _ _ _ wfΣ checked)].
Qed.

Local Lemma template_guard_context_of_typed Γ Δ :
  wf Σ0 -> wf_local Σ0 (Γ ,,, Δ) -> guard_context_exact Δ.
Proof.
  intros wfΣ checked. apply All_local_env_c_of in checked.
  induction Δ as [|[na [body|] ty s] Δ ih]; [constructor| |].
  - inversion checked as [| |? ? ? ? ? ? _ body_typed type_typed tail]; subst.
    constructor; [|exact (ih tail)]. split.
    + exact (template_guard_skeleton_of_typed _ _ _ wfΣ type_typed).
    + exact (template_guard_skeleton_of_typed _ _ _ wfΣ body_typed).
  - inversion checked as [|? ? ? ? ? _ type_typed tail|]; subst.
    constructor; [|exact (ih tail)]. split.
    + exact (template_guard_skeleton_of_typed _ _ _ wfΣ type_typed).
    + exact I.
Qed.

End Typed.

Section Declarations.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Context (assumptions : direct_kernel_assumptions).

Lemma guard_block_fields_of_wf Σ kn md :
  wf Σ -> lookup_env Σ kn = Some (InductiveDecl md) -> guard_block_fields_exact md.
Proof.
  intros wfΣ found.
  destruct (nested_lookup_checking_prefix _ _ _ wfΣ found)
    as [prefix [valid [fresh [_ formed]]]].
  change (on_inductive (lift_typing typing) (prefix, md.(ind_universes)) kn md) in formed.
  assert (wfAr : wf (arities_env (prefix, md.(ind_universes)) kn md)).
  { destruct prefix as [univs decls retro].
    destruct valid as [[[univs_ok] decls_ok] [udecl_ok]].
    eapply wf_arities_env; try eassumption.
    now apply fresh_global_iff_lookup_global_None. }
  destruct valid as [wfPrefix _].
  pose (prefixExt := (prefix, md.(ind_universes))).
  pose (arities := arities_env prefixExt kn md).
  destruct (kernel_injectivity assumptions prefixExt wfPrefix) as [inj].
  destruct (kernel_normalization assumptions prefixExt wfPrefix) as [norm].
  destruct (kernel_comparison assumptions prefixExt wfPrefix) as [comparison].
  destruct (kernel_injectivity assumptions arities wfAr) as [ar_inj].
  destruct (kernel_normalization assumptions arities wfAr) as [ar_norm].
  destruct (kernel_comparison assumptions arities wfAr) as [ar_comparison].
  pose proof (comparison_neutral_injectivity comparison) as heads.
  pose proof (comparison_neutral_injectivity ar_comparison) as ar_heads.
  split.
  - eapply (template_guard_context_of_typed inj heads norm []); [exact wfPrefix|].
    rewrite app_context_nil_l. exact formed.(onParams).
  - eapply (All_Forall (P := guard_inductive_exact)); [exact (fun _ x => x)|]. eapply Alli_All; [exact formed.(onInductives)|].
    intros i b checked. destruct checked.(onArity) as [_ [s [sorted _]]].
    repeat split.
    + change (typing prefixExt [] b.(ind_type) (tSort s)) in sorted.
      pose proof sorted as telescope. rewrite checked.(ind_arity_eq) in telescope.
      destruct (it_mkProd_or_LetIn_body (wfΣ := wfPrefix) _ _ _ _ _ telescope) as [T indices].
      rewrite app_context_nil_l in indices.
      eapply (template_guard_context_of_typed inj heads norm md.(ind_params)); [exact wfPrefix|].
      exact (it_mkProd_or_LetIn_wf_local (wfΣ := wfPrefix) _ _ _ _ _ indices).
    + exact (template_guard_skeleton_of_typed inj heads norm _ _ _ wfPrefix sorted).
    + eapply (All_Forall (P := guard_constructor_exact)); [exact (fun _ x => x)|]. eapply All2_All_left; [exact checked.(onConstructors)|].
      intros ctor sorts ctor_checked. destruct ctor_checked.(on_ctype) as [_ [q [typed _]]].
      repeat split.
      * change (typing arities [] ctor.(cstr_type) (tSort q)) in typed.
        pose proof typed as telescope. rewrite ctor_checked.(cstr_eq) in telescope.
        destruct (it_mkProd_or_LetIn_body (wfΣ := wfAr) _ _ _ _ _ telescope) as [T fields].
        rewrite app_context_nil_l in fields.
        eapply (template_guard_context_of_typed ar_inj ar_heads ar_norm md.(ind_params)); [exact wfAr|].
        exact (it_mkProd_or_LetIn_wf_local (wfΣ := wfAr) _ _ _ _ _ fields).
      * eapply (All_Forall (P := guard_term_exact)); [exact (fun _ x => x)|].
        pose proof (ctx_inst_All ctor_checked.(on_cindices)) as indices.
        eapply All_impl; [exact indices|].
        intros t [T index_typed].
        apply unlift_TermTyp in index_typed.
        exact (template_guard_skeleton_of_typed ar_inj ar_heads ar_norm _ _ _ wfAr index_typed).
      * exact (template_guard_skeleton_of_typed ar_inj ar_heads ar_norm _ _ _ wfAr typed).
Qed.

End Declarations.

(** The erased check supplies the structural and block-shape premises of
    [type_Fix]. Typing the generated obligations is a separate premise. *)
Section Structural.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf structural_guard_checker}
  {Σ : global_env_ext}.
Local Existing Instance structural_guard_checker.

Local Lemma checked_fix_signature_sort Γ defs :
  wf Σ ->
  All_def_type_c (typing Σ) Γ defs ->
  forall d, In d defs -> wf_sort Σ d.(dsort) /\
    isSortRel d.(dsort) d.(dname).(binder_relevance).
Proof.
  intros wfΣ checked.
  induction checked as [|d s defs [same] sorted tail ih].
  - contradiction.
  - intros e [<- | member]; [|now apply ih].
    destruct same as [sort_eq relevant].
    subst s. split.
    + exact (typing_wf_sort wfΣ sorted).
    + exact relevant.
Qed.

Local Lemma sprop_relevance_determines_family s t :
  use_sprop = true -> wf_sort Σ s -> wf_sort Σ t ->
  relevance_of_sort s = relevance_of_sort t ->
  Sort.to_family s = Sort.to_family t.
Proof.
  Local Transparent relevance_of_family.
  destruct s, t; cbn [wf_sort Sort.to_family relevance_of_family];
    intros flags ws wt same; try reflexivity; try discriminate;
    congruence.
Qed.

(** Lean uses the SProp configuration. In that configuration an irrelevant
    signature sorts in SProp and a relevant one sorts in Type. This compares
    sort families, so distinct informative universe levels are allowed. *)
Lemma template_fix_signature_families_uniform Γ defs :
  use_sprop = true ->
  wf Σ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  template_fix_relevance_uniform (map template_erased_definition defs) = true ->
  forall d e, In d defs -> In e defs ->
    Sort.to_family d.(dsort) = Sort.to_family e.(dsort).
Proof.
  intros flags wfΣ types uniform d e d_in e_in.
  pose proof (checked_fix_signature_sort Γ defs wfΣ (All_def_type_c_of types)) as checked.
  destruct (checked d d_in) as [d_sort d_rel].
  destruct (checked e e_in) as [e_sort e_rel].
  apply sprop_relevance_determines_family; try assumption.
  rewrite d_rel, e_rel.
  exact (template_fix_relevance_uniform_sound _ _ _ uniform
    (in_map template_erased_definition _ _ d_in)
    (in_map template_erased_definition _ _ e_in)).
Qed.

Lemma template_structural_fix_guard_of_typed
    (wfΣ : wf Σ)
    (assumptions : direct_kernel_assumptions)
    ds Γ defs :
  staged_declarations_translation Σ.1.(declarations) ds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  template_structural_fix_guard ds (map template_erased_definition defs) = true <->
  fix_guard Σ Γ defs.
Proof.
  intros translated types bodies.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
  destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  pose proof (comparison_neutral_injectivity comparison) as hHeads.
  pose proof (template_guard_definitions_of_typed hInj hHeads hNorm Γ defs wfΣ
    (All_def_type_c_of types) (All_def_body_c_of bodies)) as skeletons.
  assert (fields : forall kn md, lookup_env Σ.1 kn = Some (InductiveDecl md) ->
    guard_block_fields_exact md).
  { intros kn md found. exact (guard_block_fields_of_wf assumptions Σ kn md wfΣ found). }
  split.
  - intro accepted. apply structural_guard_spec.
    eapply template_structural_fix_guard_sound; [exact skeletons| |exact accepted].
    exact (template_guard_lookup_sound ds Σ translated fields).
  - intro accepted. apply structural_guard_spec in accepted.
    eapply template_structural_fix_guard_complete; [exact skeletons| |exact accepted].
    exact (template_guard_lookup_complete ds Σ translated fields).
Qed.

Lemma direct_structural_fix_guard_sound
    (wfΣ : wf Σ)
    (assumptions : direct_kernel_assumptions)
    ds univs udecl retro Γ defs :
  staged_declarations_translation Σ.1.(declarations) ds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  @template_recursive_guard structural_template_guard univs udecl retro ds
    false (trans_local Γ) (map template_erased_definition defs) = true ->
  fix_guard Σ Γ defs /\ wf_fixpoint Σ defs.
Proof.
  intros translated types bodies accepted.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [hInj].
  destruct (kernel_normalization assumptions Σ wfΣ) as [hNorm].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  pose proof (comparison_neutral_injectivity comparison) as hHeads.
  change ((template_fix_relevance_uniform (map template_erased_definition defs) &&
    template_structural_fix_guard ds (map template_erased_definition defs)) &&
    direct_wf_fixpoint ds (map template_erased_definition defs) = true) in accepted.
  apply Bool.andb_true_iff in accepted as [guarded wellformed].
  apply Bool.andb_true_iff in guarded as [_ guarded].
  split.
  - now apply (template_structural_fix_guard_of_typed wfΣ assumptions ds Γ defs
      translated types bodies).
  - exact (direct_wf_fixpoint_sound wfΣ hInj hNorm translated types bodies wellformed).
Qed.

End Structural.
