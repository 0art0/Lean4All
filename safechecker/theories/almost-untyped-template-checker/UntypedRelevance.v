(* Distributed under the terms of the MIT license. *)
(** Relevance without inference (TO_REVIEW.md, section 5.4, step 5).
    [Untyped.template_relevance] reads a term's relevance off its
    annotations; this file proves that it is the relevance of the sort of
    the term's type, so the proof check of the conversion step needs no
    inference. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonSteps PCUICNormalValueInjectivity.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICNatLiteralShape PCUICNatLiteralTyping PCUICSubstitution PCUICAnnotatedProjection PCUICLiftSubst PCUICGlobalEnv PCUICCaseInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp
  PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICNormalComplete.
Set Default Goal Selector "!".
Module C := TypingCertificates.

(** ** Sorts *)

Lemma relevance_of_sort_eq (s : sort) :
  relevance_of_sort s = if Sort.is_sprop s then Irrelevant else Relevant.
Proof. destruct s; reflexivity. Qed.

Lemma relevance_sprop_agree (s s' : sort) :
  Sort.is_sprop s = Sort.is_sprop s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. intro e. rewrite !relevance_of_sort_eq, e. reflexivity. Qed.

Lemma is_sprop_sort_of_product (s1 s2 : sort) :
  Sort.is_sprop (Sort.sort_of_product s1 s2) = Sort.is_sprop s2.
Proof. destruct s2; [reflexivity|reflexivity|destruct s1; reflexivity]. Qed.

Lemma is_sprop_super (s : sort) : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

(** ** Template shapes *)

Lemma template_relevance_mkApps Σ Γ f xs :
  Untyped.template_relevance Σ Γ (Ast.mkApps f xs) = Untyped.template_relevance Σ Γ f.
Proof. destruct xs; [reflexivity|]. destruct f; reflexivity. Qed.

Section Relevance.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

(** Two sorts of one type have the same relevance. *)
Lemma sort_agree Γ A s s' :
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ A : tSort s' -> relevance_of_sort s = relevance_of_sort s'.
Proof.
  intros left right.
  exact (compare_sort_relevance  _ _ (sort_of_type_compare wfΣ hNorm hInj left right)).
Qed.

(** The sort of an arity is relevant, so a function into a sort is relevant. *)
Lemma arity_sort_relevant T : forall Γ s sT, arity_concl T = Some s ->
  Σ ⨾ Γ ⊢ T : tSort sT -> relevance_of_sort sT = Relevant.
Proof.
  induction T; intros Γ s0 sT hc hT; try discriminate hc.
  - rewrite (sort_agree _ _ _ _ hT
      (type_Sort _ _ _ (typing_wf_local hT) (typing_sort_wf wfΣ hT))).
    rewrite relevance_of_sort_eq, is_sprop_super. reflexivity.
  - cbn [arity_concl] in hc.
    pose proof (hB := PCUICTelescopeWf.inversion_Prod_codom hT).
    pose proof (hj := ComputationalSoundness.inversion_Prod_dom hT).
    rewrite (sort_agree _ _ _ _ hT (type_Prod _ _ _ _ _ _ _ hj hB)).
    rewrite relevance_of_sort_eq, is_sprop_sort_of_product, <- relevance_of_sort_eq.
    exact (IHT2 _ _ _ hc hB).
Qed.

Lemma arity_up_concl T s' : arity_concl (arity_up T s') = Some s'.
Proof. induction T; cbn; auto. Qed.

(** The declared relevance of a projection is that of its declared sort. *)
Lemma projection_sort_relevance {Γ p md id cd pd u pars c}
  (hd : declared_projection Σ p md id cd pd)
  (hc : Σ ⨾ Γ ⊢ c : tInd p.(proj_ind) u pars)
  (hlen : #|pars| = md.(ind_npars))
  (hi : ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u])) :
  relevance_of_sort pd.(proj_sort) = pd.(proj_relevance).
Proof.
  pose proof (hu := annotated_scrutinee_instance (proj1 (proj1 hd)) hc).
  destruct (on_declared_projection hd) as [[_ _] [hp [hbound [_ hps]]]].
  pose proof (hw := projection_fields_wf (proj1 hd) hps hu hc hlen hi).
  set (fields := smash_context [] (md.(ind_params) ,,, cd.(cstr_args))) in *.
  change (match nth_error fields (context_assumptions cd.(cstr_args) - S p.(proj_arg)) with
    | Some decl => on_proj md id p.(proj_ind).(inductive_mind) p.(proj_ind).(inductive_ind) p.(proj_arg) pd decl
    | None => False end) in hp.
  destruct (nth_error fields (context_assumptions cd.(cstr_args) - S p.(proj_arg))) as [d|] eqn:hfield;
    [|contradiction hp].
  pose proof (hsort := on_proj_sort _ _ _ _ _ _ _ hp).
  pose proof (hrel := on_proj_relevance _ _ _ _ _ _ _ hp).
  assert (hass : assumption_context fields) by exact (assumption_context_smash_nil _).
  assert (hb : d.(decl_body) = None) by exact (annotated_assumption_nth hass hfield).
  destruct d as [na [b|] A sd]; [discriminate hb|].
  cbn in hsort, hrel.
  assert (hn : nth_error (Γ ,,, subst_instance u fields) (context_assumptions cd.(cstr_args) - S p.(proj_arg)) =
    Some (vass na (subst_instance_sort u sd) A@[u])).
  { unfold app_context.
    rewrite (nth_error_app_lt (subst_instance u fields) Γ) by (rewrite subst_instance_length; exact (nth_error_Some_length hfield)).
    change (nth_error (map (subst_instance u) fields) (context_assumptions cd.(cstr_args) - S p.(proj_arg)) =
      Some (vass na (subst_instance_sort u sd) A@[u])).
    rewrite nth_error_map, hfield. reflexivity. }
  pose proof (hj := All_local_env_nth_error hw hn).
  destruct hj as [_ (s1 & _ & [[e hrel']])]. cbn in e, hrel'. subst s1.
  rewrite hsort, hrel, <- hrel'. symmetry. apply relevance_subst_eq.
Qed.

End Relevance.

(** ** The relevance of a typed term *)

(** Outside the section: induction on typing generalises the environment. *)
Theorem relevance_typed_view {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (view : template_environment_view Σ declarations)
  Γ t A (typed : Σ ⨾ Γ ⊢ t : A) :
  forall s, Σ ⨾ Γ ⊢ A : tSort s ->
  Untyped.template_relevance declarations (trans_local Γ) (trans t) = Some (relevance_of_sort s).
Proof.
  induction typed;
    repeat match goal with IH : _ -> _ -> _ -> _ -> forall s : sort, _ |- _ => specialize (IH wfΣ hInj hNorm view) end;
    intros s0 sorted0.
  - (* variables *)
    cbn [trans Untyped.template_relevance]. unfold trans_local. rewrite nth_error_map.
    match goal with e : nth_error Γ n = Some decl |- _ => rewrite e end. cbn [option_map trans_decl].
    f_equal.
    match goal with w : All_local_env_c _ _, e : nth_error Γ n = Some decl |- _ =>
      destruct (All_local_env_nth_error_weaken wfΣ (wf_local_of_wf_local_c w) e) as [_ (s1 & hs & [[e1 hrel]])] end.
    cbn in hs, e1, hrel. rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 hs). cbn; symmetry; exact hrel.
  - (* sorts *)
    cbn [trans Untyped.template_relevance]. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 (type_Sort _ _ _ (typing_wf_local sorted0) (typing_sort_wf wfΣ sorted0))).
    rewrite relevance_of_sort_eq, is_sprop_super. reflexivity.
  - (* products *)
    cbn [trans Untyped.template_relevance]. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 (type_Sort _ _ _ (typing_wf_local sorted0) (typing_sort_wf wfΣ sorted0))).
    rewrite relevance_of_sort_eq, is_sprop_super. reflexivity.
  - (* lambdas: the body's relevance, at the codomain's sort *)
    cbn [trans Untyped.template_relevance].
    match goal with
      IH : forall s, typing _ _ B (tSort s) -> _, hB : typing _ (_ ,, vass _ _ _) B (tSort _) |- _ =>
      change (Ast.Env.vass na (trans A) :: trans_local Γ) with (trans_local (Γ ,, vass na s1 A));
      rewrite (IH _ hB); f_equal;
      match goal with l : PCUICTyping.lift_typing0 _ (j_vass_s _ _ _) |- _ =>
        rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 (type_Prod _ _ _ _ _ _ _ l hB)) end end.
    rewrite !relevance_of_sort_eq, is_sprop_sort_of_product. reflexivity.
  - (* lets: the body's relevance, at its annotated type's sort *)
    cbn [trans Untyped.template_relevance].
    match goal with
      IH : forall s, typing _ _ A (tSort s) -> _, hA : typing _ (_ ,, vdef _ _ _ _) A (tSort _) |- _ =>
      change (Ast.Env.vdef na (trans b) (trans B) :: trans_local Γ) with (trans_local (Γ ,, vdef na s b B));
      rewrite (IH _ hA);
      pose proof (subst := substitution_let (wfΣ := wfΣ) hA) end.
    cbn in subst. f_equal. symmetry. exact (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 subst).
  - (* applications: the head's relevance, at the codomain's sort *)
    cbn [trans]. rewrite template_relevance_mkApps.
    match goal with
      IH : forall s, typing _ _ (tProd _ _ _ _ _) (tSort s) -> _,
      hB : typing _ (_ ,, vass _ _ _) B (tSort _), hu : typing _ _ _ A,
      l : PCUICTyping.lift_typing0 _ (j_vass_s _ _ _) |- _ =>
      rewrite (IH _ (type_Prod _ _ _ _ _ _ _ l hB));
      pose proof (subst := substitution0 (wfΣ := wfΣ) hB hu) end.
    cbn in subst. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 subst), !relevance_of_sort_eq, is_sprop_sort_of_product. reflexivity.
  - (* constants *)
    cbn [trans Untyped.template_relevance].
    match goal with d : declared_constant _ cst decl |- _ =>
      pose proof (look := declared_constant_to_gen (wfΣ := wfΣ) d);
      destruct (on_declared_constant wfΣ d) as [[_ (s1 & hs & [[_ hrel]])] _] end.
    unfold declared_constant_gen in look.
    match goal with d : declared_constant _ cst decl |- _ =>
      rewrite (template_view_constant _ _ view cst decl d) end.
    cbn [trans_constant_body Ast.Env.cst_relevance]. f_equal.
    unfold lookup_env in look.
    cbn in hs, hrel.
    match goal with c : consistent_instance_ext _ _ u |- _ =>
      pose proof (inst := typing_subst_instance_decl Σ [] _ _ cst (ConstantDecl decl) u wfΣ look hs c) end.
    cbn in inst.
    match goal with w : All_local_env_c _ Γ |- _ =>
      pose proof (here := weaken_ctx (wfΣ := wfΣ) Γ (wf_local_of_wf_local_c w) inst) end.
    cbn in here.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 here), relevance_subst_eq. cbn; symmetry; exact hrel.
  - (* inductive types *)
    cbn [trans]. rewrite template_relevance_mkApps. cbn [Untyped.template_relevance]. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 (type_Sort _ _ _ (typing_wf_local sorted0) (typing_sort_wf wfΣ sorted0))).
    rewrite relevance_of_sort_eq, is_sprop_super. reflexivity.
  - (* constructors: the inductive's declared relevance *)
    cbn [trans]. rewrite template_relevance_mkApps. cbn [Untyped.template_relevance].
    unfold cstr_node_type in sorted0.
    match goal with d : declared_constructor _ (?ind, _) ?mdecl ?idecl _ |- _ =>
      pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 (proj1 d))) end.
    match goal with d : declared_constructor _ (?ind, ?k) ?mdecl ?idecl ?cd |- _ =>
      destruct (template_view_constructor _ _ view ind k mdecl idecl cd d)
        as [rmd [rid [[block one] found]]] end.
    match goal with d : declared_constructor _ (?ind, _) ?mdecl ?idecl _ |- _ =>
      pose proof (node := ComputationalSoundness.annotated_ind_declared_relevance wfΣ (proj1 d) eq_refl sorted0) end.
    rewrite found, (template_translated_relevance _ _ _ _ _ _ one). f_equal.
    destruct node as [s1 [hs [hrel]]].
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 hs). cbn; symmetry; exact hrel.
  - (* cases: the case's own mark *)
    cbn [trans Untyped.template_relevance]. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 typed3).
    destruct c0 as [e1 e2 e3 e4 e5 e6 hrel e7 e8 e9 e10 e11].
    cbn; symmetry; exact hrel.
  - (* projections: the declared relevance *)
    cbn [trans Untyped.template_relevance].
    match goal with d : declared_projection _ ?p ?mdecl ?idecl _ _ |- _ =>
      pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 (proj1 (proj1 d))));
      destruct (template_view_constructor _ _ view p.(proj_ind) 0 mdecl idecl _
        (declared_projection_constructor' d))
        as [rmd [rid [[block one] found]]] end.
    rewrite found.
    unfold trans_one_ind_body in one. destruct (ind_kelim _); [|discriminate one].
    injection one as <-. cbn [Ast.Env.ind_projs]. rewrite nth_error_map.
    match goal with d : declared_projection _ _ _ _ _ _ |- _ => rewrite (proj1 (proj2 d)) end.
    cbn [option_map trans_projection_body Ast.Env.proj_relevance]. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 typed2).
    match goal with h : eq_sort _ _ _ |- _ =>
      rewrite <- (compare_sort_relevance _ _ h), relevance_subst_eq
    end.
    symmetry. exact (projection_sort_relevance wfΣ d typed1 e c1).
  - (* fixpoints: the definition's binder *)
    cbn [trans Untyped.template_relevance]. rewrite nth_error_map.
    match goal with e : nth_error mfix n = Some decl, a : All_def_type_c _ _ mfix |- _ =>
      rewrite e; destruct (nth_error_all e (All_def_type_of_c a)) as [_ (s1 & hs & [[e1 hrel]])] end.
    cbn in hs, e1, hrel. cbn [option_map]. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 hs). cbn; symmetry; exact hrel.
  - (* cofixpoints *)
    cbn [trans Untyped.template_relevance]. rewrite nth_error_map.
    match goal with e : nth_error mfix n = Some decl, a : All_def_type_c _ _ mfix |- _ =>
      rewrite e; destruct (nth_error_all e (All_def_type_of_c a)) as [_ (s1 & hs & [[e1 hrel]])] end.
    cbn in hs, e1, hrel. cbn [option_map]. f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 hs). cbn; symmetry; exact hrel.
  - (* primitive values: their types are positive, hence relevant *)
    match goal with hd : declared_constant _ _ _, hinv : primitive_invariants _ _,
      hyps : primitive_typing_hyps typing _ _ _ |- _ =>
      pose proof (positive := prim_type_positive wfΣ (typing_wf_local sorted0) hd hinv hyps) end.
    destruct (positive_type_relevant wfΣ positive sorted0) as [s' [hs' [rel']]].
    destruct p as [? []]; cbn; rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 hs'), rel'; reflexivity.
  - (* conversion of the type *)
    match goal with c : convSpec0 _ _ _  A B (tSort s), IH : forall s, typing _ _ A (tSort s) -> _ |- _ =>
      destruct (conv_typing wfΣ _  _ _ _ c) as [sortedA sortedB];
      rewrite (IH s sortedA) end.
    f_equal. symmetry. exact (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 sortedB).
  - (* lifts of a type: a type is relevant, at any sort *)
    cbn [trans].
    pose proof (hS := type_Sort _ _ _ (typing_wf_local typed) (typing_wf_sort wfΣ typed)).
    rewrite (IHtyped _ hS). f_equal.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 (type_Sort _ _ _ (typing_wf_local sorted0) w)).
    rewrite !relevance_of_sort_eq, !is_sprop_super. reflexivity.
  - (* raising: the relevance of the type's sort, preserved by the lift *)
    match goal with hA : typing _ _ ?A (tSort ?s1), hw : wf_sort _ ?s2, hl : leq_sort _ ?s1 ?s2,
      IH : forall s3 : sort, typing _ _ ?A (tSort s3) -> _ |- _ =>
      rewrite (IH _ hA), (leq_relevance_eq hl);
      pose proof (hup := type_Up _ _ _ _ _ hA hw hl) end.
    f_equal. exact (sort_agree wfΣ hInj hNorm _ _ _ _ hup sorted0).
  - (* lowering: likewise *)
    match goal with hA : typing _ _ ?A (tSort ?s1), hw : wf_sort _ ?s2, hl : leq_sort _ ?s1 ?s2,
      IH : forall s3 : sort, typing _ _ (tUp _ _ ?A) (tSort s3) -> _ |- _ =>
      rewrite (IH _ (type_Up _ _ _ _ _ hA hw hl)), <- (leq_relevance_eq hl);
      f_equal; exact (sort_agree wfΣ hInj hNorm _ _ _ _ hA sorted0) end.
  - (* arity lifts: the function below; both arities have a relevant sort *)
    cbn [trans].
    match goal with hT : typing _ _ (tProd _ _ _ _ _) (tSort _), hc : arity_concl _ = Some _,
      IH : forall s3 : sort, typing _ _ (tProd _ _ _ _ _) (tSort s3) ->
        Untyped.template_relevance _ _ (trans _) = _ |- _ =>
      rewrite (IH _ hT); f_equal;
      rewrite (arity_sort_relevant wfΣ hInj hNorm (tProd _ _ _ _ _) _ _ _ hc hT) end.
    symmetry. exact (arity_sort_relevant wfΣ hInj hNorm _ _ _ _ (arity_up_concl _ _) sorted0).
  - (* Compact naturals inhabit their checked, relevant Nat family. *)
    cbn [trans Untyped.template_relevance]. f_equal.
    match goal with
    | nv : literal_nat_rule_view ?key ?md,
      loc : All_local_env_c _ ?G,
      found : lookup_env _ ?key = Some (InductiveDecl ?md) |- _ =>
      pose proof (literal_rule_type_typing G key md nv (wf_local_of_wf_local_c loc) found)
        as literal_sort
    end.
    rewrite (sort_agree wfΣ hInj hNorm _ _ _ _ sorted0 literal_sort). reflexivity.
  - (* string literals: the relevance of the expansion *)
    cbn [trans Untyped.template_relevance]. exact (IHtyped _ sorted0).
Qed.

Theorem relevance_typed {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  Γ t A (typed : Σ ⨾ Γ ⊢ t : A) :
  forall s, Σ ⨾ Γ ⊢ A : tSort s ->
  Untyped.template_relevance declarations (trans_local Γ) (trans t) = Some (relevance_of_sort s).
Proof.
  exact (relevance_typed_view wfΣ hInj hNorm
    (template_completed_environment_view wfΣ declarations translated) Γ t A typed).
Qed.

(** ** The proof check *)

(** The proof check answers with the sort of the operand's type. *)
Lemma is_proof_typed_view {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (view : template_environment_view Σ declarations)
  Γ t A s (typed : Σ ⨾ Γ ⊢ t : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  Untyped.is_proof declarations (trans_local Γ) (trans t) = Untyped.pure (Some (Sort.is_sprop s)).
Proof.
  unfold Untyped.is_proof. rewrite (relevance_typed_view wfΣ hInj hNorm view Γ t A typed s sorted).
  rewrite relevance_of_sort_eq. destruct (Sort.is_sprop s); reflexivity.
Qed.

Lemma is_proof_typed {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  Γ t A s (typed : Σ ⨾ Γ ⊢ t : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  Untyped.is_proof declarations (trans_local Γ) (trans t) = Untyped.pure (Some (Sort.is_sprop s)).
Proof.
  unfold Untyped.is_proof. rewrite (relevance_typed wfΣ hInj hNorm translated Γ t A typed s sorted).
  rewrite relevance_of_sort_eq. destruct (Sort.is_sprop s); reflexivity.
Qed.
