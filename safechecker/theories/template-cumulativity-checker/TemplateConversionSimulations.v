(* Distributed under the terms of the MIT license. *)
(** Telescopes, projections, spines, syntactic comparison and the simulation of evaluation.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTelescope] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICSubstitution PCUICClosedTyp PCUICConversionBoundary PCUICTelescopeWf PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound PCUICChainCollapse PCUICNormalCertificate PCUICNormalSound PCUICNormalComparisonSteps.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations.
From Stdlib Require ssreflect ssrbool Lia.
From Equations.Prop Require DepElim.
Module TemplateConversionTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Interpreting declared telescopes in the direct reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICSubstitution PCUICClosedTyp PCUICConversionBoundary PCUICTelescopeWf.
Import PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Proof-side result of reading a telescope, outermost declaration first.
    A reader with no remaining arguments retains any trailing let-bindings. *)
Fixpoint template_source_telescope (tel : context) (s : sort) (T : term)
  (σ args : list term) : option term :=
  match args with
  | [] => Some (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
  | a :: rest => match tel with
    | [] => None
    | d :: tel => match d.(decl_body) with
      | Some body => template_source_telescope tel s T (subst0 σ body :: σ) args
      | None => template_source_telescope tel s T (a :: σ) rest
      end
    end
  end.

Lemma template_source_telescope_total tel : forall s T σ args τ,
  make_context_subst tel args σ = Some τ ->
  {C : term & template_source_telescope tel s T σ args = Some C}.
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args τ complete.
  - destruct args; [eexists; reflexivity|discriminate].
  - destruct args as [|a args]; [eexists; reflexivity|].
    exact (ih s T (subst0 σ body :: σ) (a :: args) τ complete).
  - destruct args as [|a args]; [eexists; reflexivity|].
    exact (ih s T (a :: σ) args τ complete).
Qed.

Lemma template_telescope_product_cons d tel s T :
  it_mkProd_or_LetIn (List.rev (d :: tel)) s T =
    mkProd_or_LetIn d (it_sort_of_prod (List.rev tel) s)
      (it_mkProd_or_LetIn (List.rev tel) s T).
Proof. cbn [List.rev]. rw it_mkProd_or_LetIn_app. reflexivity. Qed.

Lemma template_telescope_empty_sort tel : forall s σ τ,
  make_context_subst tel [] σ = Some τ -> it_sort_of_prod (List.rev tel) s = s.
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s σ τ complete.
  - reflexivity.
  - cbn [List.rev]. rw it_sort_of_prod_app. cbn.
    exact (ih s (subst0 σ body :: σ) τ complete).
  - discriminate.
Qed.

Section TelescopeTyping.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_telescope_empty_conversion tel : forall s T σ τ Γ,
  make_context_subst tel [] σ = Some τ ->
  typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) (tSort s) ->
  convSpec0 typing Σ Γ
    (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) (subst0 τ T) (tSort s).
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ τ Γ complete sorted.
  - cbn in complete. injection complete as <-. now apply conv_Refl.
  - rw template_telescope_product_cons in sorted |- *.
    cbn [mkProd_or_LetIn subst] in sorted |- *.
    pose proof (step := ComputationalSoundness.let_step_comparison_sound wfΣ sorted).
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in step.
    pose proof (rest := ih s T (subst0 σ body :: σ) τ Γ complete
      (conv_typing wfΣ _  _ _ _ step).2).
    eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) sorted)|exact step|exact rest].
  - discriminate.
Qed.

Theorem template_source_telescope_conversion tel : forall s T σ args τ C Γ,
  ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
  make_context_subst tel args σ = Some τ ->
  template_source_telescope tel s T σ args = Some C ->
  typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
    (tSort (it_sort_of_prod (List.rev tel) s)) ->
  convSpec0 typing Σ Γ  C (subst0 τ T) (tSort s).
Proof.
  induction tel as [|[na [body|] A sd] tel ih]; intros s T σ args τ C Γ instances complete computed sorted;
    destruct args as [|a args].
  all: try solve [
    cbn [template_source_telescope] in computed; injection computed as <-;
    rw (template_telescope_empty_sort _ _ _ _ complete) in sorted;
    exact (template_telescope_empty_conversion _ _ _ _ _ _ complete sorted)].
  all: try discriminate complete.
  - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
    rw template_telescope_product_cons in sorted. cbn [mkProd_or_LetIn subst] in sorted.
    destruct (annotated_let_body sorted) as [judge body_sorted].
    pose proof (residual := substitution_let body_sorted).
    rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in residual.
    rw -(subst_app_telescope [subst0 σ body] σ 0 tel) in instances.
    exact (ih s T (subst0 σ body :: σ) (a :: args) τ C Γ instances complete computed residual).
  - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
    rw template_telescope_product_cons in sorted. cbn [mkProd_or_LetIn subst] in sorted.
    pose proof (residual := substitution0 (inversion_Prod_codom sorted) t0).
    rw /subst1 -(subst_app_simpl [a] σ 0) in residual.
    rw -(subst_app_telescope [a] σ 0 tel) in instances.
    exact (ih s T (a :: σ) args τ C Γ instances complete computed residual).
Qed.
End TelescopeTyping.

(** A typed telescope instance computes its result type, convertible to the
    substituted conclusion. *)
Theorem template_source_telescope_typed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  Γ tel s T args (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
  (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) :
  {C : term & convSpec0 typing Σ Γ  C (subst0 (ctx_inst_sub arguments) T) (tSort s) *
    (template_source_telescope (List.rev tel) s T [] args = Some C)}.
Proof.
  pose proof (made := ctx_inst_sub_spec arguments).
  destruct (template_source_telescope_total (List.rev tel) s T [] args _ made) as [C computed].
  exists C. split; [|exact computed].
  apply (template_source_telescope_conversion wfΣ (List.rev tel) s T [] args _ C Γ).
  - now rw subst_telescope_empty.
  - exact made.
  - exact computed.
  - now rw rev_involutive subst_empty.
Qed.

End TemplateConversionTelescope.

(** * [TemplateConversionGlobalSoundness] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAnnotatedTypingUnique PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
Module TemplateConversionGlobalSoundness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Sound and complete type reading for saturated global heads. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnvTyp.
Import PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionBlock TemplateConversionTelescope TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section GlobalReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_inductive_arity {ind md id inst}
  (declared : declared_inductive Σ ind md id) :
  subst_instance inst id.(ind_type) =
    it_mkProd_or_LetIn (ind_telescope md id inst) (Sort.super (subst_instance inst id.(ind_sort)))
      (tSort (subst_instance inst id.(ind_sort))).
Proof.
  destruct (on_declared_inductive (wfΣ := wfΣ) declared) as [block body].
  rw (ind_arity_eq body) -(it_mkProd_or_LetIn_app id.(ind_indices) md.(ind_params)
    (Sort.super id.(ind_sort)) (tSort id.(ind_sort))) subst_instance_it_mkProd_or_LetIn.
  f_equal. apply subst_instance_univ_super.
Qed.

Lemma template_constructor_arity {ind k md id cd inst}
  (declared : declared_constructor Σ (ind,k) md id cd) :
  subst_instance inst cd.(cstr_type) =
    it_mkProd_or_LetIn (cstr_telescope ind md cd inst) (subst_instance inst id.(ind_sort))
      (subst_instance inst (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)).
Proof.
  destruct (on_declared_constructor (wfΣ := wfΣ) declared) as [[block body] [sorts [shape constructor]]].
  rw (cstr_eq constructor) -(it_mkProd_or_LetIn_app cd.(cstr_args) md.(ind_params)
    id.(ind_sort) (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))
    subst_instance_it_mkProd_or_LetIn.
  unfold cstr_telescope, app_context. f_equal. apply map_app.
Qed.

End GlobalReaders.
End TemplateConversionGlobalSoundness.

(** * [TemplateConversionProjection] *)
From MetaRocq.PCUIC Require PCUICCases PCUICEquality PCUICGlobalEnv PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.Template Require AstUtils.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness TemplateAnnotationSearch.
Module TemplateConversionProjection.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Projection type reading from translated declaration metadata. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases PCUICEquality PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICCtxInst PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedProjection PCUICConversionChain.
Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICUnivSubstitutionConv.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateCheckCompleteness TemplateAnnotationSearch.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_translated_projections kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_projs) = map trans_projection_body id.(ind_projs).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  intros computed. inversion computed. reflexivity.
Qed.

Section SourceTyping.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).

(** The inferred instance and parameters may differ from the node's caches.
    Projection congruence transports the original subject to the read type. *)
Lemma template_projection_retyping {Γ p u pars s c T md id cd pd v args}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (declared : declared_projection Σ p md id cd pd)
  (exposed : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  (#|args| = md.(ind_npars)) *
  typing Σ Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]).
Proof.
  destruct (annotated_projection_inversion typed)
    as [md' [id' [cd' [pd' [declared' [cu [old [count [walk [sorted [sorts rest]]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [sold old_head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) exposed) as [snew new_head].
  pose proof (heads := ComputationalSoundness.typing_ind_types_comparison wfΣ hNorm hInj
    old exposed old_head).
  destruct (type_ctor_inj_ind_injective hInj _ _ _ _ _ _ _ _ _ old_head new_head heads)
    as [md0 [id0 [declared0 [old_instance [new_instance [instances arguments]]]]]].
  assert (same : md0 = md' /\ id0 = id').
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared')))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  pose proof (sizes := All2_length (conv_ctx_inst_All2 arguments)).
  assert (count' : #|args| = md'.(ind_npars)) by lia.
  pose proof (new_walk := TemplateAnnotationSearch.typed_inductive_arguments wfΣ
    (proj1 (proj1 declared')) new_head).
  rw (projection_parameter_telescope wfΣ declared' v) in new_walk.
  rw (projection_parameter_telescope wfΣ declared' u) in arguments.
  pose proof (new_sorted := declared_projection_sorting (wfΣ := wfΣ) declared' exposed count' new_walk).
  assert (sorts' : compare_sort Σ Conv s pd'.(proj_sort)@[v]).
  { eapply compare_sort_trans; [symmetry; exact sorts|].
    apply (eq_sort_SubstUnivPreserving _ ). exact instances. }
  assert (compared : convSpec0 typing Σ Γ
    (tProj p u pars s c) (tProj p v args pd'.(proj_sort)@[v] c)
    (subst0 (c :: List.rev pars) pd'.(proj_type)@[u])).
  { eapply conv_Proj; try eassumption.
    - exact (typing_wf_sort wfΣ new_sorted).
    - exact (conv_Refl typing Σ Γ  c _ old). }
  pose proof (right_old := (conv_typing wfΣ _  _ _ _ compared).2).
  pose proof (right_new := declared_projection_typing (wfΣ := wfΣ) declared' exposed count' new_walk).
  split; [exact count'|].
  eapply typing_along_conv_path.
  - exact (typing_unique_path wfΣ _ _ _ _ right_old right_new).
  - eapply template_source_head_typing; [exact wfΣ|exact typed|].
    now econstructor.
Qed.
End SourceTyping.

End TemplateConversionProjection.

(** * [TemplateConversionReduction] *)
From MetaRocq.PCUIC Require PCUICInduction.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module TemplateConversionReduction.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Reduction simulation for the direct Template checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICInduction PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICClosedTyp.
Import PCUICComputationalNormalSound PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_flat_application (t : Ast.term) : Prop :=
  match t with
  | Ast.tApp h args => Ast.isApp h = false /\ args <> []
  | _ => True
  end.

Lemma template_flat_mkApps f args :
  template_flat_application f -> template_flat_application (Ast.mkApps f args).
Proof.
  intros flat. destruct args as [|a args]; [exact flat|].
  destruct f; cbn [Ast.mkApps template_flat_application Ast.isApp];
    try (split; [reflexivity|discriminate]).
  destruct flat as [head prefix]. split; [exact head|].
  intros empty. apply app_eq_nil in empty as [_ empty]. discriminate.
Qed.

Lemma template_flat_trans t : template_flat_application (trans t).
Proof.
  induction t using term_forall_list_ind; cbn [trans]; try exact I;
    try (apply template_flat_mkApps; exact I).
  - apply template_flat_mkApps. exact IHt3.
  - destruct p as [tag value]. destruct value; exact I.
  - assumption.
  - assumption.
Qed.

Lemma template_surface_append f a :
  template_flat_application f -> Ast.isLambda f = false ->
  template_surface_step (Ast.mkApps f [a]) =
    option_map (fun f' => Ast.mkApps f' [a]) (template_surface_step f).
Proof.
  intros flat not_lambda. destruct f; try reflexivity; try discriminate not_lambda.
  destruct flat as [flat nonempty]. destruct args as [|b args]; [contradiction|].
  change (template_surface_step (Ast.tApp f ((b :: args) ++ [a])) =
    option_map (fun f' => Ast.mkApps f' [a]) (template_surface_step (Ast.tApp f (b :: args)))).
  destruct f; try reflexivity; try discriminate flat.
  all: cbn [template_surface_step option_map app];
    f_equal; symmetry; apply AstUtils.mkApps_app.
Qed.

(** Erasure drops lifts, so the source step looks through them: a lift
    steps inside, and an application head is a redex when its lift core
    is a lambda. The core of a term is the term below every lift erasure
    drops: the type lifts and the arity lifts. A type is never an arity
    lift, so on types the core is [strip_up]; an arity lift, unlike a type
    lift, may sit on a lambda in a typed term. *)
Fixpoint source_surface_core (t : term) : term :=
  match t with
  | tUp _ _ A => source_surface_core A
  | tUpA _ _ f => source_surface_core f
  | _ => t
  end.

(** The contraction of an application whose head is a lambda below lifts.
    An arity lift on the head moves to the result, as the conversion rule
    [conv_upA_beta] moves it: the reduct has the lifted type. *)
Fixpoint source_beta (f a : term) : option term :=
  match f with
  | tLambda _ _ _ _ _ body => Some (subst0 [a] body)
  | tUp _ _ g => source_beta g a
  | tUpA T s' g =>
    match T with
    | tProd _ _ _ _ B0 => option_map (up_at (B0 {0 := a}) s') (source_beta g a)
    | _ => source_beta g a
    end
  | _ => None
  end.

Fixpoint template_source_surface_step (t : term) : option term :=
  match t with
  | tLetIn _ _ b _ body _ => Some (subst0 [b] body)
  | tApp na sa sb A B f a =>
    match source_beta f a with
    | Some u => Some u
    | None => option_map (fun f' => tApp na sa sb A B f' a) (template_source_surface_step f)
    end
  | tUp s s' A => option_map (tUp s s') (template_source_surface_step A)
  | tUpA T s' f => option_map (tUpA T s') (template_source_surface_step f)
  | _ => None
  end.

Lemma trans_up_at T s' g : trans (up_at T s' g) = trans g.
Proof. destruct T; reflexivity. Qed.

Lemma source_surface_core_trans t : trans (source_surface_core t) = trans t.
Proof. induction t; try reflexivity; cbn [source_surface_core trans]; assumption. Qed.

Lemma source_beta_core f a :
  match source_surface_core f return Type with
  | tLambda _ _ _ _ _ body =>
      {u : term & (source_beta f a = Some u) * (trans u = trans (subst0 [a] body))}
  | _ => source_beta f a = None
  end.
Proof.
  induction f; cbn [source_surface_core source_beta]; try reflexivity.
  - exact IHf.
  - eexists. split; reflexivity.
  - destruct (source_surface_core f2); try (destruct f1; cbn [option_map]; now rw IHf2).
    destruct IHf2 as [u [e eu]]. rw e.
    destruct f1; cbn [option_map]; eexists; (split; [reflexivity|]); rw ?trans_up_at; exact eu.
Qed.

Lemma template_source_surface_step_app na sa sb A B f a : isLambda (source_surface_core f) = false ->
  template_source_surface_step (tApp na sa sb A B f a) =
    option_map (fun f' => tApp na sa sb A B f' a) (template_source_surface_step f).
Proof.
  intros head. cbn [template_source_surface_step]. pose proof (source_beta_core f a) as core.
  destruct (source_surface_core f); try discriminate head; now rw core.
Qed.

Lemma template_trans_isLambda t : Ast.isLambda (trans t) = isLambda (source_surface_core t).
Proof.
  induction t; cbn [trans source_surface_core]; try assumption; try reflexivity.
  all: try (destruct args; reflexivity).
  all: try (match goal with |- context [Ast.mkApps (trans ?f) _] =>
    destruct (trans f); reflexivity end).
  all: match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; reflexivity end.
Qed.

Lemma template_surface_step_trans t :
  template_surface_step (trans t) = option_map trans (template_source_surface_step t).
Proof.
  induction t using term_forall_list_ind; try reflexivity.
  - cbn [trans template_surface_step template_source_surface_step option_map]. now rw trans_subst.
  - destruct (isLambda (source_surface_core t3)) eqn:head.
    + change (template_surface_step (Ast.mkApps (trans t3) [trans t4]) =
        option_map trans (template_source_surface_step (tApp n sA sB t1 t2 t3 t4))).
      cbn [template_source_surface_step]. rw -(source_surface_core_trans t3).
      pose proof (source_beta_core t3 t4) as core.
      destruct (source_surface_core t3); try discriminate head.
      destruct core as [u [e eu]]. rw e. cbn [option_map]. rw eu.
      cbn [trans template_surface_step Ast.mkApps option_map]. now rw trans_subst.
    + change (template_surface_step (Ast.mkApps (trans t3) [trans t4]) =
        option_map trans (template_source_surface_step (tApp n sA sB t1 t2 t3 t4))).
      assert (raw_head : Ast.isLambda (trans t3) = false) by now rw template_trans_isLambda.
      rw (template_surface_append _ _ (template_flat_trans t3) raw_head).
      rw IHt3 (template_source_surface_step_app _ _ _ _ _ _ _ head).
      destruct (template_source_surface_step t3); reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; reflexivity end.
  - cbn [trans template_source_surface_step]. rw IHt.
    destruct (template_source_surface_step t); reflexivity.
  - cbn [trans template_source_surface_step]. rw IHt2.
    destruct (template_source_surface_step t2); reflexivity.
Qed.

Section SurfaceSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).

(** A lambda has no sort as a type: its product type and the sort would be
    related by a chain. *)
Lemma surface_lambda_not_sorted {Γ na sA sB A B body s} :
  typing Σ Γ (tLambda na sA sB A B body) (tSort s) -> False.
Proof.
  intros typed.
  pose proof (principal := ComputationalSoundness.annotated_lambda_principal_typing typed).
  destruct (ComputationalSoundness.annotated_lambda_parts typed) as [judge [codomain _]].
  pose proof (product := type_Prod Σ Γ na A B sA sB judge codomain).
  pose proof (chain := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ principal typed).
  pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj product
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_sort) chain) as la.
  inversion la; cbn in *; discriminate.
Qed.

(** An arity lift is a function, never a type. *)
Lemma arity_lift_not_sorted {Γ T s' f s} : typing Σ Γ (tUpA T s' f) (tSort s) -> False.
Proof.
  intros typed.
  destruct (ComputationalSoundness.inversion_tUpA_parts typed)
    as (na & sA & sB & A & B & s1 & sT & sU & -> & hf & hT & hc & hws & hle & hU).
  pose proof (principal := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf hT hc (PCUICTyping.typing_tUpA_relevant typed) hws hle hU).
  pose proof (chain := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ principal typed).
  cbn [arity_up] in chain, hU.
  pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hU
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_sort) chain) as la.
  inversion la; cbn in *; discriminate.
Qed.

Lemma surface_core_lambda_not_sorted {Γ f s} :
  typing Σ Γ f (tSort s) -> isLambda (source_surface_core f) = true -> False.
Proof.
  revert s. induction f; intros s0 typed head; try discriminate head.
  all: try exact (surface_lambda_not_sorted typed).
  all: try exact (arity_lift_not_sorted typed).
  all: destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner _]; exact (IHf _ inner head).
Qed.

(** On a type the core removes type lifts only. *)
Lemma source_surface_core_sorted_strip_up {Γ A s} :
  typing Σ Γ A (tSort s) -> source_surface_core A = PCUICCumulativitySpec.strip_up A.
Proof.
  revert s. induction A; intros s0 typed; try reflexivity.
  - destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner _]. exact (IHA _ inner).
  - exfalso. exact (arity_lift_not_sorted typed).
Qed.

(** A lift of a type is not a function. *)
Lemma surface_up_not_function {Γ s s' g na sA sB A B sP} :
  typing Σ Γ (tUp s s' g) (tProd na sA sB A B) ->
  typing Σ Γ (tProd na sA sB A B) (tSort sP) -> False.
Proof.
  intros typed product.
  destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [ws' l]].
  pose proof (principal := type_Up _ _ _ _ _ inner ws' l).
  pose proof (chain := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed principal).
  pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj product
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_sort) chain) as la.
  inversion la; cbn in *; discriminate.
Qed.

(** A step below the lift [up_at] places is a step of the lifted term. *)
Lemma up_at_step_comparison_sound {Γ X s' t t' T} :
  typing Σ Γ (up_at X s' t) T ->
  (forall U, typing Σ Γ t U -> convSpec0 typing Σ Γ t t' U) ->
  convSpec0 typing Σ Γ (up_at X s' t) (up_at X s' t') T.
Proof.
  intros typed ih. destruct X;
    try exact (ComputationalSoundness.upA_step_comparison_sound wfΣ typed ih).
  cbn [up_at] in *.
  destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [ws' l]].
  pose proof (ws := PCUICWfUniverses.typing_wf_sort wfΣ inner).
  exact (PCUICNormalSound.conversion_retype wfΣ (conv_Up typing Σ Γ t t' _ s' _ s' ws ws' ws ws'
    (Universes.compare_sort_refl _ Conv _) (Universes.compare_sort_refl _ Conv _) l l
    (ih _ inner)) typed).
Qed.

(** The contraction below lifts is a conversion: [conv_upA_beta] at each
    arity lift, then the contraction of the application it leaves. *)
Lemma source_beta_sound f :
  forall Γ na sa sb A B a T u,
  typing Σ Γ (tApp na sa sb A B f a) T -> source_beta f a = Some u ->
  convSpec0 typing Σ Γ (tApp na sa sb A B f a) u T.
Proof.
  induction f; intros Γ na0 sa0 sb0 A0 B0 arg T red typed computed;
    try (cbn [source_beta] in computed; discriminate).
  - exfalso. destruct (PCUICNormalSound.inversion_App_parts typed) as [hj [hB [hf _]]].
    exact (surface_up_not_function hf (type_Prod _ _ _ _ _ _ _ hj hB)).
  - cbn [source_beta] in computed. injection computed as <-.
    exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hNorm hInj typed).
  - destruct (PCUICNormalSound.inversion_App_parts typed) as [hj [hB [hf _]]].
    destruct (ComputationalSoundness.inversion_tUpA_parts hf)
      as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & e & hg & hT & hc1 & hws & hle & hU).
    subst f1. cbn [source_beta] in computed.
    destruct (source_beta f2 arg) as [u0|] eqn:inner; [|discriminate].
    cbn [option_map] in computed. injection computed as <-.
    pose proof (ComputationalSoundness.upA_beta_step_comparison_sound wfΣ hNorm hInj hc1 typed) as first.
    eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact first|].
    apply (up_at_step_comparison_sound (conv_typing wfΣ _ _ _ _ first).2).
    intros U typedU. exact (IHf2 _ _ _ _ _ _ _ _ _ typedU inner).
Qed.

Theorem template_source_surface_step_sound t :
  forall Γ A (typed : typing Σ Γ t A) u,
  template_source_surface_step t = Some u -> convSpec0 typing Σ Γ  t u A.
Proof.
  induction t using term_forall_list_ind; intros Γ T typed u0 computed;
    try (cbn [template_source_surface_step] in computed; discriminate).
  - cbn [template_source_surface_step] in computed. injection computed as <-.
    exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
  - cbn [template_source_surface_step] in computed.
    destruct (source_beta t3 t4) as [u1|] eqn:head.
    + injection computed as <-. exact (source_beta_sound _ _ _ _ _ _ _ _ _ _ typed head).
    + destruct (template_source_surface_step t3) as [f'|] eqn:stepped; [|discriminate].
      injection computed as <-.
      apply (ComputationalSoundness.app_head_comparison_sound wfΣ typed).
      exact (IHt3 Γ _ (annotated_app_head typed) f' eq_refl).
  - cbn [template_source_surface_step] in computed.
    destruct (template_source_surface_step t) as [u|] eqn:stepped; [|discriminate].
    injection computed as <-.
    destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [ws' l]].
    pose proof (ws := PCUICWfUniverses.typing_wf_sort wfΣ inner).
    exact (PCUICNormalSound.conversion_retype wfΣ (conv_Up typing Σ Γ  t u s s' s s' ws ws' ws ws'
      (Universes.eq_sort_refl _) (Universes.eq_sort_refl _) l l
      (IHt Γ _ inner u eq_refl)) typed).
  - cbn [template_source_surface_step] in computed.
    destruct (template_source_surface_step t2) as [u|] eqn:stepped; [|discriminate].
    injection computed as <-.
    exact (ComputationalSoundness.upA_step_comparison_sound wfΣ typed
      (fun U typedU => IHt2 Γ U typedU u eq_refl)).
Qed.

(** Every successful raw surface step from an erased typed term has a
    source witness, including contractions inside flattened applications. *)
Theorem template_surface_step_sound {Γ t A raw}
  (typed : typing Σ Γ t A) (computed : template_surface_step (trans t) = Some raw) :
  {u : term & (trans u = raw) * convSpec0 typing Σ Γ  t u A}.
Proof.
  rw template_surface_step_trans in computed.
  destruct (template_source_surface_step t) as [u|] eqn:stepped; [|discriminate].
  cbn in computed. injection computed as <-. exists u. split; [reflexivity|].
  exact (template_source_surface_step_sound t Γ A typed u stepped).
Qed.
End SurfaceSoundness.

End TemplateConversionReduction.

(** * [TemplateConversionSpine] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICDeepNormal PCUICNormalCertificate.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
From Equations Require Equations.
Module TemplateConversionSpine.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed origins and conversion of erased application spines. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst PCUICAlphaAdmissible PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICConversionChain PCUICCumulativitySpec PCUICEquality.
Import PCUICNormalInjectivity PCUICNormalSound PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalSound.
Import PCUICClosedTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionReduction.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Saturated inductive and constructor nodes contribute their own
    arguments to the flattened Template spine. Its bare raw head therefore
    need not itself be the erasure of a well-typed PCUIC term. *)
(** Erasure drops lifts, so below a lift the raw head and its prefix are
    read through the applications of the lifted term. *)
Fixpoint template_origin_parts (t : term) : Ast.term * list term :=
  match t with
  | tInd ind inst args => (Ast.tInd ind inst, args)
  | tConstruct ind k inst args => (Ast.tConstruct ind k inst, args)
  | tUp _ _ A => template_origin_parts A
  | tUpA _ _ f => template_origin_parts f
  | tApp _ _ _ _ _ f a =>
    let (h, pre) := template_origin_parts f in (h, pre ++ [a])
  | _ => (trans t, [])
  end.

Lemma template_origin_parts_spec t :
  (Ast.isApp (fst (template_origin_parts t)) = false) /\
  (trans t = Ast.mkApps (fst (template_origin_parts t)) (map trans (snd (template_origin_parts t)))).
Proof.
  induction t; cbn [template_origin_parts]; try (split; reflexivity).
  all: try (destruct prim as [tag value]; destruct value; split; reflexivity).
  all: try exact IHt.
  2: exact IHt2.
  lazymatch goal with |- context [template_origin_parts ?f] =>
    lazymatch goal with IH : context [template_origin_parts f] |- _ =>
      destruct (template_origin_parts f) as [h pre]; destruct IH as [head IH3] end end.
  split; [exact head|]. cbn [fst snd trans] in *. rw IH3 map_app AstUtils.mkApps_app.
  reflexivity.
Qed.

Definition template_origin_head (h : term) : Ast.term :=
  match h with
  | tInd ind inst _ => Ast.tInd ind inst
  | tConstruct ind k inst _ => Ast.tConstruct ind k inst
  | tUp _ _ A => fst (template_origin_parts A)
  | tUpA _ _ f => fst (template_origin_parts f)
  | _ => trans h
  end.

Definition template_origin_prefix (h : term) : list term :=
  match h with
  | tInd _ _ args | tConstruct _ _ _ args => args
  | tUp _ _ A => snd (template_origin_parts A)
  | tUpA _ _ f => snd (template_origin_parts f)
  | _ => []
  end.

Lemma template_origin_head_not_app h : isApp h = false ->
  Ast.isApp (template_origin_head h) = false.
Proof.
  destruct h; try reflexivity; try discriminate.
  all: try (match goal with primitive : P.prim_val |- _ => destruct primitive as [tag value]; destruct value; reflexivity end).
  all: intros _; cbn [template_origin_head]; match goal with |- context [template_origin_parts ?A] =>
    exact (proj1 (template_origin_parts_spec A)) end.
Qed.

Lemma template_origin_trans h : isApp h = false ->
  trans h = Ast.mkApps (template_origin_head h) (map trans (template_origin_prefix h)).
Proof.
  destruct h; try reflexivity; try discriminate.
  all: intros _; cbn [template_origin_head template_origin_prefix trans]; match goal with |- context [template_origin_parts ?A] =>
    exact (proj2 (template_origin_parts_spec A)) end.
Qed.

Theorem template_decompose_trans {t h args}
  (decomposed : decompose_app t = (h, args)) :
  AstUtils.decompose_app (trans t) =
    (template_origin_head h,
      map trans (template_origin_prefix h) ++ map (fun a => trans a.(aa_arg)) args).
Proof.
  pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
  pose proof (rebuilt := decompose_app_inv decomposed).
  rw rebuilt trans_mkApps (template_origin_trans h not_app) AstUtils.mkApps_app.
  apply AstUtils.decompose_app_mkApps. now rw (template_origin_head_not_app h not_app).
Qed.

Lemma template_trans_application_spine f args
  (not_app : isApp f = false) (no_prefix : template_origin_prefix f = [])
  (nonempty : args <> []) :
  trans (mkApps f args) = Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args).
Proof.
  assert (raw_not_app : Ast.isApp (trans f) = false).
  { rw (template_origin_trans f not_app) no_prefix /=.
    exact (template_origin_head_not_app f not_app). }
  rw trans_mkApps. destruct args as [|a args]; [contradiction|].
  cbn [map]. unfold Ast.mkApps.
  destruct (trans f); try reflexivity; discriminate raw_not_app.
Qed.

Section TypedOrigins.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_context_arguments_typed {Γ args tel}
  (walk : ctx_inst (typing Σ) Γ args tel) :
  All (fun a => ∑ A, typing Σ Γ a A) args.
Proof.
  induction walk; [constructor| |assumption].
  constructor; [eexists; eassumption|assumption].
Qed.

Lemma template_mkApps_components_typed {Γ f args T}
  (typed : typing Σ Γ (mkApps f args) T) :
  (∑ F, typing Σ Γ f F) * All (fun a => ∑ A, typing Σ Γ a.(aa_arg) A) args.
Proof.
  induction args as [|a args ih] in f, T, typed |- *.
  - split; [now exists T|constructor].
  - destruct (ih _ _ typed) as [[F prefix] tail].
    split.
    + eexists. exact (annotated_app_head prefix).
    + constructor; [eexists; exact (annotated_app_argument prefix)|exact tail].
Qed.

Lemma template_origin_parts_typed {Γ t T} (typed : typing Σ Γ t T) :
  All (fun a => ∑ A, typing Σ Γ a A) (snd (template_origin_parts t)).
Proof.
  revert T typed. induction t; intros T typed; cbn [template_origin_parts]; try constructor.
  all: try (destruct (inversion_tInd typed) as [md [id [local [declared [instance walk]]]]];
    exact (template_context_arguments_typed walk)).
  all: try (destruct (inversion_tConstruct (wfΣ := wfΣ) typed) as [md [id [cd [local [declared [instance walk]]]]]];
    exact (template_context_arguments_typed walk)).
  all: try exact (IHt _ (fst (PCUICConversionBoundary.inversion_tUp typed))).
  2: { destruct (ComputationalSoundness.inversion_tUpA_parts typed) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    exact (IHt2 _ hf). }
  lazymatch goal with |- context [template_origin_parts ?f] =>
    lazymatch goal with IH : context [template_origin_parts f] |- _ =>
      pose proof (IH _ (annotated_app_head typed)) as prefix;
      destruct (template_origin_parts f) as [h pre] end end.
  cbn [snd] in *. apply All_app_inv; [exact prefix|].
  constructor; [eexists; exact (annotated_app_argument typed)|constructor].
Qed.

Lemma template_origin_prefix_typed {Γ h T} (typed : typing Σ Γ h T) :
  All (fun a => ∑ A, typing Σ Γ a A) (template_origin_prefix h).
Proof.
  destruct h; try constructor.
  all: try exact (template_origin_parts_typed (fst (PCUICConversionBoundary.inversion_tUp typed))).
  - destruct (inversion_tInd typed) as [md [id [local [declared [instance walk]]]]].
    exact (template_context_arguments_typed walk).
  - destruct (inversion_tConstruct (wfΣ := wfΣ) typed) as [md [id [cd [local [declared [instance walk]]]]]].
    exact (template_context_arguments_typed walk).
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    exact (template_origin_parts_typed hf).
Qed.

End TypedOrigins.

(** The two subjects may initially have different assigned types. This is
    the invariant needed when annotations and intermediate types are erased. *)
Definition template_heterogeneous_conversion {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
  Γ t u : Prop :=
  forall A B, typing Σ Γ t A -> typing Σ Γ u B ->
    ∥ convSpec0 typing Σ Γ  t u A ∥.

Section SpineCongruence.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** A genuine application cannot have a saturated inductive or constructor
    as its source head: its canonical result would have to be a product. *)
Lemma template_product_head_not_saturated {Γ f na sA sB A B}
  (typed : typing Σ Γ f (tProd na sA sB A B)) :
  match f with tInd _ _ _ | tConstruct _ _ _ _ | tUp _ _ _ => False | _ => True end.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s product].
  destruct f; try exact I.
  all: try (destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [ws' l]];
    pose proof (lifted := type_Up _ _ _ _ _ inner ws' l);
    pose proof (chain := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ lifted typed);
    pose proof (sorted := type_Sort _ _ _ (typing_wf_local typed) ws');
    pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sorted
      ltac:(apply TypingCertificates.dn_whnf_sort)
      ltac:(apply TypingCertificates.dn_whnf_prod) chain) as la;
    inversion la; cbn in *; discriminate).
  all: destruct (typing_head_chain typed) as [C [canonical _]].
  all: pose proof (canonical_typed := template_source_head_typing wfΣ typed canonical).
  all: depelim canonical.
  all: pose proof (chain := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typed canonical_typed); try unfold cstr_node_type in chain.
  all: first [exact (PCUICChainCollapse.chain_prod_ind_absurd wfΣ hNorm hInj product chain)
    |pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj product
      ltac:(apply TypingCertificates.dn_whnf_prod)
      ltac:(apply TypingCertificates.dn_whnf_sort) chain) as la;
     inversion la; cbn in *; discriminate].
Qed.

(** An arity lift is a function, so, unlike the other erased nodes, it may
    head an application: the prefix read below it is then not empty. *)
Lemma template_product_head_no_prefix {Γ f na sA sB A B}
  (typed : typing Σ Γ f (tProd na sA sB A B))
  (plain : match f with tUpA _ _ _ => False | _ => True end) :
  template_origin_prefix f = [].
Proof.
  pose proof (not_saturated := template_product_head_not_saturated typed).
  destruct f; try reflexivity; contradiction.
Qed.

Lemma template_application_spine_no_prefix {Γ f args T}
  (nonempty : args <> []) (typed : typing Σ Γ (mkApps f args) T)
  (plain : match f with tUpA _ _ _ => False | _ => True end) :
  template_origin_prefix f = [].
Proof.
  destruct args as [|a args]; [contradiction|].
  change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
  destruct (template_mkApps_components_typed typed) as [[F head] tail].
  exact (template_product_head_no_prefix (annotated_app_head head) plain).
Qed.

Lemma template_application_heterogeneous_conversion {Γ f g a b}
  (heads : template_heterogeneous_conversion Σ Γ f g)
  (arguments : template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) :
  template_heterogeneous_conversion Σ Γ
    (mkApp a f) (mkApp b g).
Proof.
  intros T U left right.
  destruct (heads _ _ (annotated_app_head left) (annotated_app_head right)) as [head_conversion].
  destruct (arguments _ _ (annotated_app_argument left) (annotated_app_argument right)) as [argument_conversion].
  pose proof (converted := reconstructed_application_conversion wfΣ hInj hNorm
    head_conversion argument_conversion (annotated_app_head right)).
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_mkApps_heterogeneous_conversion {Γ f g args args'}
  (heads : template_heterogeneous_conversion Σ Γ f g)
  (arguments : All2 (fun a b =>
    template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) args args') :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  induction arguments in f, g, heads |- *; [exact heads|].
  apply IHarguments. exact (template_application_heterogeneous_conversion heads r).
Qed.
End SpineCongruence.

Section GlobalCongruence.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Each argument is compared at the type obtained from the left telescope.
    The right-hand typing supplies an independent type for the recursive
    premise; its original dependent telescope need not be identical. *)
Lemma template_heterogeneous_telescope {Γ args args' tel}
  (walk : ctx_inst (typing Σ) Γ args tel)
  (right_arguments : All (fun b => ∑ B, typing Σ Γ b B) args')
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  ∥ conv_ctx_inst (fun Δ a b A => convSpec0 typing Σ Δ  a b A)
    Γ args args' tel ∥.
Proof.
  induction walk as [|na sd t a args tel typed walk ih|na sd b t args tel walk ih]
    in args', right_arguments, pairs |- *.
  - depelim pairs. apply sq. constructor.
  - depelim pairs. depelim right_arguments.
    match goal with witness : ∑ B, typing Σ Γ _ B |- _ =>
      destruct witness as [B right] end.
    destruct (t0 _ _ typed right) as [converted].
    destruct (ih _ right_arguments pairs) as [tail].
    apply sq. econstructor; eassumption.
  - destruct (ih _ right_arguments pairs) as [tail].
    apply sq. now constructor.
Qed.

Theorem template_inductive_heterogeneous_conversion {Γ ind inst args args'}
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  template_heterogeneous_conversion Σ Γ
    (tInd ind inst args) (tInd ind inst args').
Proof.
  intros A B left right.
  pose proof (right_arguments := template_origin_prefix_typed wfΣ right).
  destruct (inversion_tInd left)
    as [md [id [local [declared [instance walk]]]]].
  destruct (template_heterogeneous_telescope walk right_arguments pairs) as [arguments].
  assert (converted : convSpec0 typing Σ Γ
    (tInd ind inst args) (tInd ind inst args') (tSort (subst_instance inst id.(ind_sort)))).
  { eapply conv_Ind; try eassumption.
    apply PCUICEquality.cmp_universe_instance_refl. intro z. reflexivity. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_constructor_heterogeneous_conversion {Γ ind k inst args args'}
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  template_heterogeneous_conversion Σ Γ
    (tConstruct ind k inst args) (tConstruct ind k inst args').
Proof.
  intros A B left right.
  pose proof (right_arguments := template_origin_prefix_typed wfΣ right).
  destruct (inversion_tConstruct (wfΣ := wfΣ) left)
    as [md [id [cd [local [declared [instance walk]]]]]].
  destruct (template_heterogeneous_telescope walk right_arguments pairs) as [arguments].
  assert (converted : convSpec0 typing Σ Γ
    (tConstruct ind k inst args) (tConstruct ind k inst args')
    (cstr_node_type ind md cd inst args)).
  { eapply conv_Construct; try eassumption.
    apply PCUICEquality.cmp_universe_instance_refl. intro z. reflexivity. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.
End GlobalCongruence.

(** Only bare symbols are used here. Their saturation arguments are handled
    separately and are the only recursive comparisons on these heads. *)
Definition template_global_head (h : Ast.term) : bool :=
  match h with
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
  | _ => false
  end.
End TemplateConversionSpine.

(** * [TemplateConversionJoin] *)
From MetaRocq.PCUIC.Conversion Require PCUICErasureSimulation.
Module TemplateConversionJoin.
(** The recursive comparisons of the Template shortcut relate terms whose
    types need not be related: a lift erased on one side may move a domain to
    a larger sort.  The invariant is therefore a join: each side converts, at
    its own type and in its own context, to a term with the same erasure. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalSound PCUICErasureSimulation.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_erased_join {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
  Γ Γ' t u : Prop :=
  forall A B, typing Σ Γ t A -> typing Σ Γ' u B ->
    ∥ ∑ t' u', convSpec0 typing Σ Γ  t t' A × convSpec0 typing Σ Γ'  u u' B ×
      (ea t' = ea u') ∥.

Section OneSided.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Ltac join_side_close :=
  first [eassumption | reflexivity
        | exact (Universes.eq_sort_refl _)
        | match goal with
          | h : context [j_vass_s _ _ ?s] |- wf_sort _ ?s =>
              exact (typing_wf_sort wfΣ (conv_boundary_vass_typ h))
          | h : context [j_vass_s _ ?X _] |- convSpec0 _ _ _  ?X ?X _ =>
              exact (conv_Refl typing Σ _  _ _ (conv_boundary_vass_typ h))
          | h : typing _ _ ?X (tSort ?s) |- convSpec0 _ _ _  ?X ?X _ =>
              exact (conv_Refl typing Σ _  _ _ h)
          | h : typing _ _ _ (tSort ?s) |- wf_sort _ ?s => exact (typing_wf_sort wfΣ h)
          | h : convSpec0 _ _ _  _ _ (tSort ?s) |- wf_sort _ ?s =>
              exact (typing_wf_sort wfΣ (conv_typing wfΣ _  _ _ _ h).1)
          end].

Lemma join_product_side {Γ na na0 sa sb A A0 B B0 T}
  (annots : eq_binder_annot na na0)
  (typed : typing Σ Γ (tProd na sa sb A B) T)
  (domain : convSpec0 typing Σ Γ  A A0 (tSort sa))
  (codomain : convSpec0 typing Σ (Γ ,, vass na sa A)  B B0 (tSort sb)) :
  convSpec0 typing Σ Γ  (tProd na sa sb A B) (tProd na0 sa sb A0 B0) T.
Proof.
  destruct (inversion_tProd typed) as [judge codom].
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply conv_Prod. all: join_side_close.
Qed.

Lemma join_lambda_side {Γ na na0 sa sb A A0 B b b0 T}
  (annots : eq_binder_annot na na0)
  (typed : typing Σ Γ (tLambda na sa sb A B b) T)
  (domain : convSpec0 typing Σ Γ  A A0 (tSort sa))
  (body : convSpec0 typing Σ (Γ ,, vass na sa A)  b b0 B) :
  convSpec0 typing Σ Γ  (tLambda na sa sb A B b) (tLambda na0 sa sb A0 B b0) T.
Proof.
  destruct (inversion_tLambda (wfΣ := wfΣ) typed) as [judge [codom typed_body]].
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply conv_Lambda. all: join_side_close.
Qed.

Lemma join_letin_side {Γ na na0 sb b b0 B B0 t t0 T U}
  (annots : eq_binder_annot na na0)
  (typed : typing Σ Γ (tLetIn na sb b B t T) U)
  (definitions : convSpec0 typing Σ Γ  b b0 B)
  (types : convSpec0 typing Σ Γ  B B0 (tSort sb))
  (bodies : convSpec0 typing Σ (Γ ,, vdef na sb b B)  t t0 T) :
  convSpec0 typing Σ Γ  (tLetIn na sb b B t T) (tLetIn na0 sb b0 B0 t0 T) U.
Proof.
  destruct (inversion_tLetIn typed) as [sT [judge [codom body]]].
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply conv_LetIn. all: join_side_close.
Qed.

Lemma join_application_side {Γ na sA sB A B f f0 a a0 T}
  (typed : typing Σ Γ (tApp na sA sB A B f a) T)
  (heads : convSpec0 typing Σ Γ  f f0 (tProd na sA sB A B))
  (arguments : convSpec0 typing Σ Γ  a a0 A) :
  convSpec0 typing Σ Γ  (tApp na sA sB A B f a) (tApp na sA sB A B f0 a0) T.
Proof.
  destruct (inversion_tApp (wfΣ := wfΣ) typed) as [judge [codom [head argument]]].
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply conv_App. all: join_side_close.
Qed.

(** A conversion to a fixed witness that holds at every type of the source.
    Collecting witnesses for argument lists needs this form, since the
    telescope fixes the type each argument is compared at. *)
Definition join_retypable Γ t t' : Type :=
  forall A, typing Σ Γ t A -> convSpec0 typing Σ Γ  t t' A.

Lemma join_retypable_refl Γ t : join_retypable Γ t t.
Proof. intros A h. exact (conv_Refl typing Σ Γ  t A h). Qed.

Lemma join_witness {Γ Γ' t u A B}
  (j : template_erased_join Σ Γ Γ' t u)
  (ht : typing Σ Γ t A) (hu : typing Σ Γ' u B) :
  ∥ ∑ t' u', join_retypable Γ t t' × join_retypable Γ' u u' × (ea t' = ea u') ∥.
Proof.
  destruct (j _ _ ht hu) as [(t' & u' & ct & cu & e)].
  apply sq. exists t', u'. split; [|split].
  - intros A' h. exact (conversion_retype wfΣ ct h).
  - intros B' h. exact (conversion_retype wfΣ cu h).
  - exact e.
Qed.

Lemma join_list_witness {Γ Γ' xs ys}
  (pairs : All2 (template_erased_join Σ Γ Γ') xs ys)
  (left : All (fun a => ∑ A, typing Σ Γ a A) xs)
  (right : All (fun b => ∑ B, typing Σ Γ' b B) ys) :
  ∥ ∑ xs' ys', All2 (join_retypable Γ) xs xs' × All2 (join_retypable Γ') ys ys' ×
    (map ea xs' = map ea ys') ∥.
Proof.
  induction pairs as [|x y xs ys hxy rest IH] in left, right |- *.
  - apply sq. exists [], []. split; [constructor|split; [constructor|reflexivity]].
  - depelim left. depelim right.
    match goal with
    | hl : ∑ A, typing Σ Γ x A, hr : ∑ B, typing Σ Γ' y B |- _ =>
        destruct hl as [A ha]; destruct hr as [B hb]
    end.
    destruct (join_witness hxy ha hb) as [(x' & y' & cx & cy & e)].
    match goal with
    | hl : All _ xs, hr : All _ ys |- _ =>
        destruct (IH hl hr) as [(xs' & ys' & cxs & cys & es)]
    end.
    apply sq. exists (x' :: xs'), (y' :: ys'). split; [|split].
    + constructor; assumption.
    + constructor; assumption.
    + cbn [map]. rewrite e es. reflexivity.
Qed.

Lemma join_ctx_inst_typed {Γ args tel} (walk : ctx_inst (typing Σ) Γ args tel) :
  All (fun a => ∑ A, typing Σ Γ a A) args.
Proof.
  induction walk; [constructor| |assumption].
  constructor; [eexists; eassumption|assumption].
Qed.

Lemma join_telescope {Γ args args1 tel}
  (walk : ctx_inst (typing Σ) Γ args tel)
  (conv : All2 (join_retypable Γ) args args1) :
  conv_ctx_inst (fun Δ a b A => convSpec0 typing Σ Δ  a b A) Γ args args1 tel.
Proof.
  induction walk as [|na sd t a args tel typed walk ih|na sd b t args tel walk ih]
    in args1, conv |- *.
  - depelim conv. constructor.
  - depelim conv. econstructor.
    + match goal with h : join_retypable _ a _ |- _ => exact (h _ typed) end.
    + apply ih. assumption.
  - constructor. apply ih. exact conv.
Qed.

Lemma join_inductive_side {Γ ind u args args1 T}
  (typed : typing Σ Γ (tInd ind u args) T)
  (conv : All2 (join_retypable Γ) args args1) :
  convSpec0 typing Σ Γ  (tInd ind u args) (tInd ind u args1) T.
Proof.
  destruct (inversion_tInd typed) as [md [id [local [declared [instance walk]]]]].
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply conv_Ind; try eassumption.
  - apply PCUICEquality.cmp_universe_instance_refl. intro z. reflexivity.
  - exact (join_telescope walk conv).
Qed.

Lemma join_constructor_side {Γ ind k u args args1 T}
  (typed : typing Σ Γ (tConstruct ind k u args) T)
  (conv : All2 (join_retypable Γ) args args1) :
  convSpec0 typing Σ Γ  (tConstruct ind k u args) (tConstruct ind k u args1) T.
Proof.
  destruct (inversion_tConstruct (wfΣ := wfΣ) typed)
    as [md [id [cd [local [declared [instance walk]]]]]].
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply conv_Construct; try eassumption.
  - apply PCUICEquality.cmp_universe_instance_refl. intro z. reflexivity.
  - exact (join_telescope walk conv).
Qed.

Theorem join_inductive {Γ Γ' ind u args args'}
  (pairs : All2 (template_erased_join Σ Γ Γ') args args') :
  template_erased_join Σ Γ Γ' (tInd ind u args) (tInd ind u args').
Proof.
  intros A B left right.
  destruct (inversion_tInd left) as [md [id [_ [_ [_ walk]]]]].
  destruct (inversion_tInd right) as [md' [id' [_ [_ [_ walk']]]]].
  destruct (join_list_witness pairs (join_ctx_inst_typed walk) (join_ctx_inst_typed walk'))
    as [(xs & ys & cx & cy & e)].
  apply sq. exists (tInd ind u xs), (tInd ind u ys). split; [|split].
  - exact (join_inductive_side left cx).
  - exact (join_inductive_side right cy).
  - cbn [erase_annotations]. rewrite e. reflexivity.
Qed.

Theorem join_constructor {Γ Γ' ind k u args args'}
  (pairs : All2 (template_erased_join Σ Γ Γ') args args') :
  template_erased_join Σ Γ Γ' (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros A B left right.
  destruct (inversion_tConstruct (wfΣ := wfΣ) left) as [md [id [cd [_ [_ [_ walk]]]]]].
  destruct (inversion_tConstruct (wfΣ := wfΣ) right) as [md' [id' [cd' [_ [_ [_ walk']]]]]].
  destruct (join_list_witness pairs (join_ctx_inst_typed walk) (join_ctx_inst_typed walk'))
    as [(xs & ys & cx & cy & e)].
  apply sq. exists (tConstruct ind k u xs), (tConstruct ind k u ys). split; [|split].
  - exact (join_constructor_side left cx).
  - exact (join_constructor_side right cy).
  - cbn [erase_annotations]. rewrite e. reflexivity.
Qed.

(** The parameters of a projection are kept: erasure drops them. *)
Lemma join_projection_side {Γ p u pars s c c1 T}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (conv : join_retypable Γ c c1) :
  convSpec0 typing Σ Γ  (tProj p u pars s c) (tProj p u pars s c1) T.
Proof.
  destruct (PCUICAnnotatedProjection.annotated_projection_inversion typed)
    as [md [id [cd [pd [declared [cu [hc [count [walk [sorted [compat retarget]]]]]]]]]]].
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply conv_Proj; try eassumption.
  - exact (Universes.eq_sort_refl _).
  - exact (typing_wf_sort wfΣ sorted).
  - apply PCUICEquality.cmp_universe_instance_refl. intro z. reflexivity.
  - apply (join_telescope walk). apply All2_refl. intro x. apply join_retypable_refl.
  - exact (conv _ hc).
Qed.

Theorem join_projection {Γ Γ' p u u' pars pars' s s' c c'}
  (scrutinees : template_erased_join Σ Γ Γ' c c') :
  template_erased_join Σ Γ Γ' (tProj p u pars s c) (tProj p u' pars' s' c').
Proof.
  intros A B left right.
  destruct (PCUICAnnotatedProjection.annotated_projection_inversion left)
    as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  destruct (PCUICAnnotatedProjection.annotated_projection_inversion right)
    as [md' [id' [cd' [pd' [_ [_ [hc' _]]]]]]].
  destruct (join_witness scrutinees hc hc') as [(c1 & c1' & cx & cy & e)].
  apply sq. exists (tProj p u pars s c1), (tProj p u' pars' s' c1'). split; [|split].
  - exact (join_projection_side left cx).
  - exact (join_projection_side right cy).
  - cbn [erase_annotations]. rewrite e. reflexivity.
Qed.

Lemma join_array_side {Γ a ty def vals T}
  (typed : typing Σ Γ (tPrim (primArray; primArrayModel a)) T)
  (types : join_retypable Γ a.(array_type) ty)
  (defaults : join_retypable Γ a.(array_default) def)
  (values : All2 (join_retypable Γ) a.(array_value) vals) :
  convSpec0 typing Σ Γ  (tPrim (primArray; primArrayModel a))
    (tPrim (primArray; primArrayModel {| array_universe := a.(array_universe);
      array_type := ty; array_default := def; array_value := vals |})) T.
Proof.
  destruct (inversion_tPrim typed) as (c & cd & wfΓ & hc & hd & hinv & hyps).
  pose proof (hyps0 := hyps). depelim hyps0.
  pose proof (cT := types _ hty). pose proof (cD := defaults _ hdef).
  assert (cV : All2 (fun x y => convSpec0 typing Σ Γ  x y a.(array_type))
    a.(array_value) vals).
  { clear -values hvalue. induction values; [constructor|].
    depelim hvalue. constructor; [|auto].
    match goal with h : join_retypable _ ?x _, t : typing _ _ ?x _ |- _ => exact (h _ t) end. }
  pose proof (hty' := (conv_typing wfΣ _  _ _ _ cT).2).
  assert (hyps' : primitive_typing_hyps typing Σ Γ
    (primArray; primArrayModel {| array_universe := a.(array_universe);
      array_type := ty; array_default := def; array_value := vals |})).
  { constructor; cbn.
    - exact wfl.
    - exact hty'.
    - exact (type_Conv _ _ _ _ _ _ (conv_typing wfΣ _  _ _ _ cD).2 hty' cT).
    - clear -wfΣ gcc pst cV hty' cT. induction cV; constructor; [|exact IHcV].
      exact (type_Conv _ _ _ _ _ _ (conv_typing wfΣ _  _ _ _ r).2 hty' cT). }
  eapply conversion_retype; [exact wfΣ| |exact typed].
  eapply (conv_Prim typing Σ Γ  _ _ c cd wfΓ hc hd hinv hyps hyps').
  constructor; cbn.
  - first [reflexivity|apply eq_universe_refl].
  - exact cT.
  - exact cD.
  - exact cV.
Qed.

Theorem join_array {Γ Γ' a a'}
  (universes : a.(array_universe) = a'.(array_universe))
  (types : template_erased_join Σ Γ Γ' a.(array_type) a'.(array_type))
  (defaults : template_erased_join Σ Γ Γ' a.(array_default) a'.(array_default))
  (values : All2 (template_erased_join Σ Γ Γ') a.(array_value) a'.(array_value)) :
  template_erased_join Σ Γ Γ' (tPrim (primArray; primArrayModel a))
    (tPrim (primArray; primArrayModel a')).
Proof.
  intros A B left right.
  pose proof (inversion_tPrim left) as (? & ? & _ & _ & _ & _ & hyps).
  pose proof (inversion_tPrim right) as (? & ? & _ & _ & _ & _ & hyps').
  depelim hyps. depelim hyps'.
  destruct (join_witness types hty hty0) as [(T1 & T1' & cT & cT' & eT)].
  destruct (join_witness defaults hdef hdef0) as [(D1 & D1' & cD & cD' & eD)].
  destruct (join_list_witness values (All_impl hvalue (fun x h => @existT _ (fun A => typing Σ Γ x A) _ h))
    (All_impl hvalue0 (fun x h => @existT _ (fun B => typing Σ Γ' x B) _ h))) as [(V1 & V1' & cV & cV' & eV)].
  apply sq. eexists _, _. split; [|split].
  - exact (join_array_side left cT cD cV).
  - exact (join_array_side right cT' cD' cV').
  - cbn. unfold map_array_model; cbn. rewrite universes eT eD eV. reflexivity.
Qed.
(** Composite joins for the binder and application nodes.  Each side keeps
    its own annotations; binder names are taken from the left node, which
    the relevance comparison allows on the right. *)
Theorem join_product {Γ Γ' na na' sa sa' sb sb' A A' B B'}
  (annots : eq_binder_annot na na')
  (domains : template_erased_join Σ Γ Γ' A A')
  (codomains : template_erased_join Σ (Γ ,, vass na sa A) (Γ' ,, vass na' sa' A') B B') :
  template_erased_join Σ Γ Γ' (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  intros T U left right.
  destruct (inversion_tProd left) as [judge codom].
  destruct (inversion_tProd right) as [judge' codom'].
  destruct (domains _ _ (conv_boundary_vass_typ judge) (conv_boundary_vass_typ judge'))
    as [(A1 & A1' & cA & cA' & eA)].
  destruct (codomains _ _ codom codom') as [(B1 & B1' & cB & cB' & eB)].
  apply sq. exists (tProd na sa sb A1 B1), (tProd na sa' sb' A1' B1'). split; [|split].
  - exact (join_product_side ltac:(reflexivity) left cA cB).
  - exact (join_product_side (Logic.eq_sym annots) right cA' cB').
  - cbn [erase_annotations]. rewrite eA eB. reflexivity.
Qed.

Theorem join_lambda {Γ Γ' na na' sa sa' sb sb' A A' B B' b b'}
  (annots : eq_binder_annot na na')
  (domains : template_erased_join Σ Γ Γ' A A')
  (bodies : template_erased_join Σ (Γ ,, vass na sa A) (Γ' ,, vass na' sa' A') b b') :
  template_erased_join Σ Γ Γ' (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  intros T U left right.
  destruct (inversion_tLambda (wfΣ := wfΣ) left) as [judge [codom body]].
  destruct (inversion_tLambda (wfΣ := wfΣ) right) as [judge' [codom' body']].
  destruct (domains _ _ (conv_boundary_vass_typ judge) (conv_boundary_vass_typ judge'))
    as [(A1 & A1' & cA & cA' & eA)].
  destruct (bodies _ _ body body') as [(b1 & b1' & cb & cb' & eb)].
  apply sq. exists (tLambda na sa sb A1 B b1), (tLambda na sa' sb' A1' B' b1'). split; [|split].
  - exact (join_lambda_side ltac:(reflexivity) left cA cb).
  - exact (join_lambda_side (Logic.eq_sym annots) right cA' cb').
  - cbn [erase_annotations]. rewrite eA eb. reflexivity.
Qed.

Theorem join_letin {Γ Γ' na na' s s' b b' B B' t t' T T'}
  (annots : eq_binder_annot na na')
  (values : template_erased_join Σ Γ Γ' b b')
  (types : template_erased_join Σ Γ Γ' B B')
  (bodies : template_erased_join Σ (Γ ,, vdef na s b B) (Γ' ,, vdef na' s' b' B') t t') :
  template_erased_join Σ Γ Γ' (tLetIn na s b B t T) (tLetIn na' s' b' B' t' T').
Proof.
  intros U V left right.
  destruct (inversion_tLetIn left) as [sT [judge [codom body]]].
  destruct (inversion_tLetIn right) as [sT' [judge' [codom' body']]].
  destruct (types _ _ (judge_type_sorting judge) (judge_type_sorting judge'))
    as [(B1 & B1' & cB & cB' & eB)].
  destruct (values _ _ (unlift_TermTyp judge) (unlift_TermTyp judge'))
    as [(b1 & b1' & cv & cv' & ev)].
  destruct (bodies _ _ body body') as [(t1 & t1' & ct & ct' & et)].
  apply sq. exists (tLetIn na s b1 B1 t1 T), (tLetIn na s' b1' B1' t1' T'). split; [|split].
  - exact (join_letin_side ltac:(reflexivity) left cv cB ct).
  - exact (join_letin_side (Logic.eq_sym annots) right cv' cB' ct').
  - cbn [erase_annotations]. rewrite eB ev et. reflexivity.
Qed.

Theorem join_application {Γ Γ' na na' sA sA' sB sB' A A' B B' f f' a a'}
  (heads : template_erased_join Σ Γ Γ' f f')
  (arguments : template_erased_join Σ Γ Γ' a a') :
  template_erased_join Σ Γ Γ' (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a').
Proof.
  intros T U left right.
  destruct (inversion_tApp (wfΣ := wfΣ) left) as [_ [_ [head argument]]].
  destruct (inversion_tApp (wfΣ := wfΣ) right) as [_ [_ [head' argument']]].
  destruct (heads _ _ head head') as [(f1 & f1' & cfx & cfx' & ef)].
  destruct (arguments _ _ argument argument') as [(a1 & a1' & ca & ca' & ea')].
  apply sq. exists (tApp na sA sB A B f1 a1), (tApp na' sA' sB' A' B' f1' a1'). split; [|split].
  - exact (join_application_side left cfx ca).
  - exact (join_application_side right cfx' ca').
  - cbn [erase_annotations]. rewrite ef ea'. reflexivity.
Qed.

(** Reflexive joins: the same node in two contexts. *)
Lemma join_refl {Γ Γ' t} : template_erased_join Σ Γ Γ' t t.
Proof.
  intros A B left right. apply sq. exists t, t. split; [|split].
  - now apply conv_Refl.
  - now apply conv_Refl.
  - reflexivity.
Qed.
End OneSided.
End TemplateConversionJoin.

(** * [TemplateConversionBinders] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
Module TemplateConversionBinders.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Soundness of the syntactic shortcut under dependent binders. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSpine TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality PCUICConversionCongruence.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section BinderCongruence.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Domain acceptance transports the right codomain into the left context
    before the heterogeneous recursive comparison is used. *)
Theorem template_product_heterogeneous_conversion {Γ na na' sa sa' sb sb' A A' B B'}
  (annots : eq_binder_annot na na')
  (domains : template_heterogeneous_conversion Σ Γ A A')
  (codomains : template_heterogeneous_conversion Σ (Γ ,, vass na sa A) B B') :
  template_heterogeneous_conversion Σ Γ
    (tProd na sa sb A B) (tProd na' sa' sb' A' B').
Proof.
  intros T U left right.
  pose proof (inv_left := inversion_tProd left).
  pose proof (inv_right := inversion_tProd right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  destruct (domains _ _ domain_left domain_right) as [converted_domains].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (conv_typing wfΣ _  _ _ _ converted_domains).2 domain_right).
  destruct (carry_binder (sq wfΣ) annots sorts (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2)) as [right_codom].
  destruct (codomains _ _ inv_left.2 right_codom) as [converted_codomains].
  apply (template_products_conversion_of_parts wfΣ hInj hNorm left right).
  exact (conj annots (conj (sq converted_domains) (sq converted_codomains))).
Qed.

(** The lambda's erased codomain cache is recovered from the two typings of
    the right body, after comparing that body at the left codomain. *)
Theorem template_lambda_heterogeneous_conversion {Γ na na' sa sa' sb sb' A A' B B' b b'}
  (annots : eq_binder_annot na na')
  (domains : template_heterogeneous_conversion Σ Γ A A')
  (bodies : template_heterogeneous_conversion Σ (Γ ,, vass na sa A) b b') :
  template_heterogeneous_conversion Σ Γ
    (tLambda na sa sb A B b) (tLambda na' sa' sb' A' B' b').
Proof.
  intros T U left right.
  pose proof (inv_left := inversion_tLambda (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tLambda (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  destruct (domains _ _ domain_left domain_right) as [converted_domains].
  pose proof (sortsA := sort_of_type_unique wfΣ hNorm hInj
    (conv_typing wfΣ _  _ _ _ converted_domains).2 domain_right).
  destruct (carry_binder (sq wfΣ) annots sortsA (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2.1)) as [right_codom].
  destruct (carry_binder (sq wfΣ) annots sortsA (sq inv_left.1) (sq inv_right.1)
    (sq converted_domains) (sq inv_right.2.2)) as [right_body].
  destruct (bodies _ _ inv_left.2.2 right_body) as [converted_bodies].
  (* The codomain caches need not convert (a lift may separate them), so
     the left lambda is compared by eta with the right body under the left
     binder, and that lambda with the right lambda by congruence. *)
  pose proof (left_P := ComputationalSoundness.annotated_lambda_principal_typing left).
  pose proof (body_B := (conv_typing wfΣ _  _ _ _ converted_bodies).2).
  pose proof (judge := inv_left.1).
  pose proof (mid_typed := type_Lambda Σ Γ na A b' B' sa sb' judge right_codom right_body).
  pose proof (codomain_chain := typing_unique wfΣ _ _ _ _ right_body body_B).
  pose proof (product_chain := TemplateConversionFoundations.TemplateConversionInferenceSoundness.product_codomain_chain
    wfΣ hInj hNorm judge domain_left codomain_chain sb' sb right_codom inv_left.2.1).
  pose proof (mid_P := PCUICConversionChain.type_chain_with_sortings product_chain
    (PCUICAnnotatedTypingUnique.chain_target_sortings_of wfΣ product_chain) _ mid_typed).
  assert (eta_left : forall na0 sb0 B0 b0,
    typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
    typing Σ Γ (tLambda na0 sa sb0 A B0 b0) (tProd na sa sb A B) ->
    convSpec0 typing Σ (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 (tLambda na0 sa sb0 A B0 b0)) (tRel 0))
      b0 B).
  { intros na0 sb0 B0 b0 hB hf.
    pose proof (app := (conv_typing wfΣ _  _ _ _
      (PCUICNormalComparisonSteps.eta_application_head_conversion wfΣ hB
        (conv_Refl typing Σ Γ  _ _ hf))).1).
    pose proof (step := ComputationalSoundness.beta_step_comparison_injective wfΣ hNorm hInj app).
    cbn [lift] in step |- *. rw ComputationalSoundness.beta_subst_rel0_lift_id in step. exact step. }
  pose proof (closedΓ' := PCUICClosedTyp.typing_closed_context (wfΣ := wfΣ) inv_left.2.1).
  assert (apps : convSpec0 typing Σ (Γ ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 (tLambda na sa sb A B b)) (tRel 0))
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 (tLambda na sa sb' A B' b')) (tRel 0)) B).
  { eapply conv_Trans; [exact closedΓ'|exact (eta_left _ _ _ _ inv_left.2.1 left_P)|].
    eapply conv_Trans; [exact closedΓ'|exact converted_bodies|].
    exact (conv_Sym typing Σ _  _ _ _ (eta_left _ _ _ _ inv_left.2.1 mid_P)). }
  pose proof (eta := conv_η_fun typing Σ Γ  na _ _ A B sa sb judge inv_left.2.1 left_P mid_P apps).
  assert (congruent : convSpec0 typing Σ Γ
    (tLambda na sa sb' A B' b') (tLambda na' sa' sb' A' B' b') (tProd na sa sb' A B')).
  { eapply conv_Lambda; try eassumption.
    all: first [exact (typing_wf_sort wfΣ domain_right)
               |exact (typing_wf_sort wfΣ inv_right.2.1)
               |exact (conv_Refl typing Σ _  _ _ right_codom)
               |exact (conv_Refl typing Σ _  _ _ right_body)
               |exact (Universes.eq_sort_refl _)
               ]. }
  pose proof (congruent_P := conversion_retype wfΣ congruent mid_P).
  pose proof (converted := conv_Trans typing Σ Γ  _ _ _ _
    (PCUICClosedTyp.typing_closed_context (wfΣ := wfΣ) left) eta congruent_P).
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.
End BinderCongruence.
End TemplateConversionBinders.

(** * [TemplateConversionCoherence] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require  TemplateCheckCompleteness PCUICSafeConversionComplete.
Module TemplateConversionCoherence.
End TemplateConversionCoherence.

(** * [TemplateConversionSyntactic] *)
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require TemplateBidirectional.
Module TemplateConversionSyntactic.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Soundness of the direct Template syntactic shortcut. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICAnnotatedSpine PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICCases PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICConversionBoundary PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICCtxInst PCUICEquality PCUICWfUniverses.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalSound PCUICNormalComplete PCUICUnivSubstitutionConv PCUICAlphaCase PCUICComputationalNormalSound PCUICNormalComparisonInduction.
Import PCUICContextConversionTyp PCUICClosedTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSpine TemplateConversionBinders TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateSyntaxEquality PCUICConversionCongruence TemplateConversionReduction TemplateConversionCoherence TemplateBidirectional PCUICSafeConversionComplete TemplateCheckCompleteness.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ProjectionSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Type uniqueness recovers the erased universe instances and parameter
    comparisons from the scrutinees, including dependent parameter lets. *)
Theorem template_projection_heterogeneous_conversion {Γ p u u' pars pars' s s' c c'}
  (scrutinees : template_heterogeneous_conversion Σ Γ c c') :
  template_heterogeneous_conversion Σ Γ
    (tProj p u pars s c) (tProj p u' pars' s' c').
Proof.
  intros T U left right.
  destruct (annotated_projection_inversion left)
    as [md [id [cd [pd [declared [cu [hc [count [walk [sorted [compat retarget]]]]]]]]]]].
  destruct (annotated_projection_inversion right)
    as [md' [id' [cd' [pd' [declared' [cu' [hc' [count' [walk' [sorted' [compat' retarget']]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (scrutinees _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  destruct (reconstructed_inductive_conversion wfΣ hInj hNorm converted_scrutinees hc') as [[q compared_types]|lifted];
    [|exfalso; exact (PCUICChainCollapse.var_nodes_projection_absurd wfΣ declared' lifted)].
  destruct (type_ctor_inj_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [[md0 [id0 [declared0 [instance [instance' [instances arguments]]]]]]
       |[md0 [id0 [v0 [declared0 [variance [_ [_ [instances arguments]]]]]]]]].
  2:{ exfalso. eapply (PCUICChainCollapse.var_nodes_projection_absurd wfΣ declared').
      eexists _, _, _, _, _, md0, id0, v0.
      exact (eq_refl, (eq_refl, (declared0, (variance, (instances, arguments))))). }
  assert (same : md0 = md' /\ id0 = id').
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared')))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  rw (projection_parameter_telescope wfΣ declared' u) in arguments.
  assert (sorts : compare_sort Σ Conv s s').
  { eapply compare_sort_trans; [symmetry; exact compat|].
    eapply compare_sort_trans; [|exact compat'].
    apply (eq_sort_SubstUnivPreserving _ ). exact instances. }
  assert (converted : convSpec0 typing Σ Γ
    (tProj p u pars s c) (tProj p u' pars' s' c')
    (subst0 (c :: List.rev pars) pd'.(proj_type)@[u])).
  { eapply conv_Proj; try eassumption.
    exact (typing_wf_sort wfΣ sorted'). }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.
End ProjectionSoundness.

Section CaseSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_case_branch_heterogeneous {Γ ci md id p p' c c' brs brs' T U k cd br br'}
  (left : typing Σ Γ (tCase ci p c brs) T)
  (right : typing Σ Γ (tCase ci p' c' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (arguments : conv_ctx_inst (typed_conv (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))
  (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
  (judge_left : branch_judgement (Σ := Σ) Γ ci md id p p.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd br)
  (judge_right : branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd br')
  (bodies : forall Δ, template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) :
  ∥ conv_branch (fun Δ a b A => convSpec0 typing Σ Δ  a b A) Γ p br br'
    (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 ∥.
Proof.
  destruct (case_branch_ctx_conv (sq wfΣ) instances declared
    (sq judge_left.1) (sq judge_right.1) (sq judge_left.2.1) (sq judge_right.2.1)
    (sq left) (sq right) (sq arguments)) as [contexts].
  pose proof (moved := context_conversion_typing (wfΣ := wfΣ)
    contexts judge_left.2.1 judge_right.2.2.1).
  pose proof (compared := bodies _ _ _ judge_left.2.2.1 moved).
  exact (branch_comparison_alpha compared (sq judge_left.1) (sq judge_right.1)).
Qed.

Lemma template_case_branches_heterogeneous {Γ ci md id p p' c c' brs brs' T U}
  (left : typing Σ Γ (tCase ci p c brs) T)
  (right : typing Σ Γ (tCase ci p' c' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (arguments : conv_ctx_inst (typed_conv (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (bodies : All2 (fun br br' => forall Δ,
    template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) brs brs') :
  ∥ ∑ typs, conv_branches (fun Δ a b A => convSpec0 typing Σ Δ  a b A)
    Γ p brs brs' typs ∥.
Proof.
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
  destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
  destruct (case_branches_judgements (sq branches')) as [judges'].
  assert (walk : forall n ctors bs bs',
    All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) n ctors bs ->
    All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) n ctors bs' ->
    All2 (fun br br' => forall Δ,
      template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) bs bs' ->
    ∥ ∑ typs, conv_branches (fun Δ a b A => convSpec0 typing Σ Δ  a b A)
      Γ p bs bs' typs ∥).
  { intros n ctors bs bs' jl.
    induction jl as [|n cd br ctors bs judge tail ih] in bs' |- *; intros jr pairs.
    - depelim jr. apply sq. exists []. constructor.
    - depelim jr. depelim pairs.
      destruct judge as [hd jleft].
      destruct (template_case_branch_heterogeneous left right instances arguments
        hd jleft b t) as [compared].
      destruct (ih _ jr pairs) as [[typs compared_tail]].
      apply sq. exists ((case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n cd).2 :: typs).
      constructor; assumption. }
  exact (walk _ _ _ _ judges judges' bodies).
Qed.

Theorem template_case_heterogeneous_conversion {Γ ci p p' c c' brs brs'}
  (scrutinees : template_heterogeneous_conversion Σ Γ c c')
  (returns : forall Δ, template_heterogeneous_conversion Σ Δ p.(preturn) p'.(preturn))
  (branches : All2 (fun br br' => forall Δ,
    template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) brs brs') :
  template_heterogeneous_conversion Σ Γ (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
  intros T U left right.
  destruct (inversion_tCase (wfΣ := wfΣ) left)
    as [md [id [indices [ps [declared rest]]]]].
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
  destruct (scrutinees _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  pose proof (compared_types := ComputationalSoundness.typing_ind_types_comparison wfΣ hNorm hInj
    (conv_typing wfΣ _  _ _ _ converted_scrutinees).2 hc' head).
  destruct (type_ctor_inj_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [md0 [id0 [declared0 [instance [instance' [instances arguments]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  assert (typed_arguments : conv_ctx_inst (typed_conv (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply conv_ctx_inst_impl; [exact arguments|]. intros a b A compared.
    exact (compared, conv_typing wfΣ _  _ _ _ compared). }
  destruct (case_predicate_ctx_conv (sq wfΣ) instances declared
    (sq left) (sq right) (sq typed_arguments)) as [contexts].
  pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
    contexts (typing_wf_local hret) hret').
  destruct (returns _ _ _ hret right_return) as [converted_returns].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (conv_typing wfΣ _  _ _ _ converted_returns).2 right_return).
  pose proof (converted_branches := template_case_branches_heterogeneous
    left right instances typed_arguments declared branches).
  exact (case_frame_conversion (sq wfΣ) instances sorts declared (sq left) (sq right)
    (sq typed_arguments) (sq converted_scrutinees) (sq converted_returns) converted_branches).
Qed.
End CaseSoundness.

Section RecursiveSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Definition template_recursive_components Γ (d e : def sort term) : Prop :=
  d.(rarg) = e.(rarg) /\ eq_binder_annot d.(dname) e.(dname) /\
  template_heterogeneous_conversion Σ Γ d.(dtype) e.(dtype) /\
  forall Δ, template_heterogeneous_conversion Σ Δ d.(dbody) e.(dbody).

Lemma template_recursive_block_heterogeneous {Γ ds es}
  (left_context : wf_local Σ (Γ ,,, fix_context ds))
  (left_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
  (right_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) es)
  (left_bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
  (right_bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es)
  (components : All2 (template_recursive_components Γ) ds es) :
  ∥ conv_mfixpoint (fun Δ a b A => convSpec0 typing Σ Δ  a b A)
    (compare_sort Σ Conv) Γ ds es ∥.
Proof.
  assert (type_relations : ∥ All2 (fun d e =>
    convSpec0 typing Σ Γ  d.(dtype) e.(dtype) (tSort d.(dsort)) *
    (typing Σ Γ e.(dtype) (tSort d.(dsort)) *
    (eq_binder_annot d.(dname) e.(dname) * compare_sort Σ Conv d.(dsort) e.(dsort)))) ds es ∥).
  { apply All2_sq.
    eapply All2_impl; [exact (All2_All_mix_right right_types (All2_All_mix_left left_types components))|].
    intros d e [[typed_left [rarg [annots [types bodies]]]] typed_right].
    destruct (def_type_typing (sq typed_left)) as [tl].
    destruct (def_type_typing (sq typed_right)) as [tr].
    destruct (types _ _ tl tr) as [compared].
    pose proof (right_at_left := (conv_typing wfΣ _  _ _ _ compared).2).
    apply sq. exact (compared, (right_at_left, (annots,
      sort_of_type_unique wfΣ hNorm hInj right_at_left tr))). }
  destruct type_relations as [type_relations].
  destruct (recursive_contexts_conv (sq wfΣ) (sq left_context) (sq type_relations)) as [contexts].
  apply All2_sq.
  eapply All2_impl; [exact (All2_All_mix_right right_bodies
    (All2_All_mix_left left_bodies (All2_prod _ _ _ _ type_relations components)))|].
  intros d e [[typed_left [types [rarg [annots [heads bodies]]]]] typed_right].
  destruct (def_body_typing (sq typed_left)) as [bl].
  destruct (def_body_typing (sq typed_right)) as [br].
  pose proof (moved := context_conversion_typing (wfΣ := wfΣ) contexts left_context br).
  destruct (bodies _ _ _ bl moved) as [compared].
  apply sq. exact (types.1, (compared, (box rarg, (box annots, box types.2.2.2)))).
Qed.

Theorem template_recursive_heterogeneous_conversion {Γ ds es k} is_cofix
  (components : All2 (template_recursive_components Γ) ds es) :
  template_heterogeneous_conversion Σ Γ
    (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es k).
Proof.
  intros T U left right.
  assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
  { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|
      exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
  assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|
      exact (fix_block_data (sq wfΣ) (sq left))]. }
  assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|
      exact (fix_block_data (sq wfΣ) (sq right))]. }
  destruct left_context as [left_context], left_data as [[lt lb]], right_data as [[rt rb]].
  destruct (template_recursive_block_heterogeneous left_context lt rt lb rb components) as [block].
  apply sq. destruct is_cofix.
  - destruct (inversion_tCoFix (wfΣ := wfΣ) left)
      as [decl [local [guard [selected [types [bodies wf_block]]]]]].
    destruct (inversion_tCoFix (wfΣ := wfΣ) right)
      as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
    eapply conversion_retype; [exact wfΣ| |exact left].
    eapply conv_CoFix; eassumption.
  - destruct (inversion_tFix (wfΣ := wfΣ) left)
      as [decl [local [guard [selected [types [bodies [wf_block obs]]]]]]].
    destruct (inversion_tFix (wfΣ := wfΣ) right)
      as [decl' [local' [guard' [selected' [types' [bodies' [wf_block' obs']]]]]]].
    eapply conversion_retype; [exact wfΣ| |exact left].
    eapply conv_Fix; eassumption.
Qed.
End RecursiveSoundness.

(** Stopped comparisons preserve the outer constructor. Flattened global
    spines need the finer distinction below between ordinary and global apps. *)
Definition template_syntactic_tag (t : Ast.term) : nat :=
  match t with
  | Ast.tRel _ => 0 | Ast.tVar _ => 1 | Ast.tEvar _ _ => 2 | Ast.tSort _ => 3
  | Ast.tCast _ _ _ => 4 | Ast.tProd _ _ _ => 5 | Ast.tLambda _ _ _ => 6
  | Ast.tLetIn _ _ _ _ => 7 | Ast.tApp _ _ => 8 | Ast.tConst _ _ => 9
  | Ast.tInd _ _ => 10 | Ast.tConstruct _ _ _ => 11 | Ast.tCase _ _ _ _ => 12
  | Ast.tProj _ _ => 13 | Ast.tFix _ _ => 14 | Ast.tCoFix _ _ => 15
  | Ast.tInt _ => 16 | Ast.tFloat _ => 17 | Ast.tString _ => 18 | Ast.tArray _ _ _ _ => 19
  end.

Definition template_ordinary_application (t : Ast.term) : bool :=
  match t with Ast.tApp h _ => negb (template_global_head h) | _ => false end.

Section SourceShape.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).

Lemma template_product_head_not_raw_global {Γ f na sa sb A B}
  (typed : typing Σ Γ f (tProd na sa sb A B)) :
  template_global_head (trans f) = false.
Proof.
  revert na sa sb A B typed. induction f; intros na0 sa0 sb0 A0 B0 typed.
  all: pose proof (not_saturated := template_product_head_not_saturated wfΣ hInj hNorm typed).
  all: try reflexivity; try contradiction.
  - cbn [trans Ast.mkApps]. destruct (trans f3); reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (? & ? & ? & ? & ? & ? & ? & ? & -> & hf & _).
    exact (IHf2 _ _ _ _ _ hf).
Qed.

(** The raw head read below the lifts of a function is not a saturated
    global node either. *)
Lemma template_product_origin_not_global {Γ f na sa sb A B}
  (typed : typing Σ Γ f (tProd na sa sb A B)) :
  template_global_head (fst (template_origin_parts f)) = false.
Proof.
  revert na sa sb A B typed. induction f; intros na0 sa0 sb0 A0 B0 typed.
  all: pose proof (not_saturated := template_product_head_not_saturated wfΣ hInj hNorm typed).
  all: try reflexivity; try contradiction.
  - cbn [template_origin_parts].
    pose proof (IHf3 _ _ _ _ _ (annotated_app_head typed)) as head.
    destruct (template_origin_parts f3). exact head.
  - destruct prim as [tag value]. destruct value; reflexivity.
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (? & ? & ? & ? & ? & ? & ? & ? & -> & hf & _).
    exact (IHf2 _ _ _ _ _ hf).
Qed.

(** Typing rules out applying a saturated global node. Consequently the
    raw ordinary-application test recovers the source application shape,
    read below the lifts that erasure drops. *)
Lemma template_source_application_origin_unlifted {Γ t T} (typed : typing Σ Γ t T)
  (unlifted : match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end) :
  template_ordinary_application (trans t) = isApp t.
Proof.
  destruct t; try reflexivity; try contradiction.
  - pose proof (head := template_product_origin_not_global (annotated_app_head typed)).
    destruct (template_origin_parts_spec t3) as [atom rebuilt].
    cbn [trans isApp]. rw rebuilt.
    rw AstUtils.mkApps_app.
    destruct (template_origin_parts t3) as [h pre]. cbn [fst snd] in *.
    destruct (map trans pre ++ [trans t4]) as [|x xs] eqn:arguments.
    { apply app_eq_nil in arguments as [_ absurd]. discriminate absurd. }
    destruct h; try discriminate atom; cbn [Ast.mkApps template_ordinary_application];
      now rw ?head.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.

Lemma template_source_application_origin {Γ t T} (typed : typing Σ Γ t T) :
  template_ordinary_application (trans t) = isApp (source_surface_core t).
Proof.
  revert T typed. induction t; intros T typed; cbn [source_surface_core trans];
    try exact (template_source_application_origin_unlifted typed I).
  - exact (IHt _ (fst (PCUICConversionBoundary.inversion_tUp typed))).
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    exact (IHt2 _ hf).
Qed.
End SourceShape.

Section StoppedSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_source_supported {Γ t T} (typed : typing Σ Γ t T) :
  match t with tVar _ | tEvar _ _ => False | _ => True end.
Proof.
  destruct (typing_head_chain typed) as [C [canonical chain]].
  destruct t; try exact I. 1-2: depelim canonical.
Qed.

(** Two literals convert when their components do; scalars are compared by
    their values. *)
Lemma template_prim_array_heterogeneous_conversion Γ a a'
 (universes : a.(array_universe) = a'.(array_universe))
 (types : template_heterogeneous_conversion Σ Γ a.(array_type) a'.(array_type))
 (defaults : template_heterogeneous_conversion Σ Γ a.(array_default) a'.(array_default))
 (values : All2 (template_heterogeneous_conversion Σ Γ) a.(array_value) a'.(array_value)) :
 template_heterogeneous_conversion Σ Γ (tPrim (primArray; primArrayModel a)) (tPrim (primArray; primArrayModel a')).
Proof.
 intros A B left right.
 destruct (inversion_tPrim left) as (c & cd & wfΓ & hc & hd & hinv & hyps).
 destruct (inversion_tPrim right) as (c' & cd' & _ & hc' & _ & _ & hyps').
 pose proof (hyps0 := hyps). pose proof (hyps0' := hyps').
 depelim hyps0. depelim hyps0'.
 destruct (types _ _ hty hty0) as [convT].
 destruct (defaults _ _ hdef hdef0) as [convD].
 assert (convV : ∥ All2 (fun x y => convSpec0 typing Σ Γ  x y a.(array_type)) a.(array_value) a'.(array_value) ∥).
 { clear -values hvalue hvalue0. revert hvalue hvalue0.
   induction values as [|x y xs ys hxy rest IH]; intros hvalue hvalue0; [exact (sq All2_nil)|].
   inversion hvalue as [|? ? tx hxs]; subst. inversion hvalue0 as [|? ? ty hys]; subst.
   destruct (hxy _ _ tx ty) as [c0]. destruct (IH hxs hys) as [cs]. exact (sq (All2_cons c0 cs)). }
 destruct convV as [convV].
 apply sq. eapply (conversion_retype wfΣ); [|exact left].
 eapply (conv_Prim typing Σ Γ  _ _ c cd wfΓ hc hd hinv hyps hyps').
 constructor; [rw universes; first [reflexivity|apply eq_universe_refl]|exact convT|exact convD|exact convV].
Qed.
End StoppedSoundness.
End TemplateConversionSyntactic.

(** * [TemplateConversionSimulation] *)
From MetaRocq.Template Require TemplateBasicAst.
Module TemplateConversionSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed origins for the mutually recursive Template evaluator and reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionProjection TemplateConversionSpine TemplateConversionSyntactic TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import PCUICConversionChain.
Import TemplateConversionReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Erasure drops lifts: the inversions below read the source term below
    its lifts. *)
Lemma template_trans_source_surface_core t : trans (source_surface_core t) = trans t.
Proof. induction t; try reflexivity; [exact IHt|exact IHt2]. Qed.

Lemma source_surface_core_not_lift t :
  match source_surface_core t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.
Proof. induction t; try exact I; [exact IHt|exact IHt2]. Qed.

Lemma template_trans_sort_inv t s : trans t = Ast.tSort s -> source_surface_core t = tSort s.
Proof.
  induction t; cbn [trans source_surface_core]; try discriminate; try exact IHt; try exact IHt2.
  all: try (now intros [= ->]).
  all: try (destruct args; discriminate).
  all: try (match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; discriminate end).
  all: try (match goal with |- ?m (trans ?f) [_] = _ -> _ =>
      destruct (trans f); discriminate end).
Qed.

Lemma template_trans_product_inv t na A B : trans t = Ast.tProd na A B ->
  ∑ sa sb C D, (source_surface_core t = tProd na sa sb C D) * (trans C = A) * (trans D = B).
Proof.
  induction t; cbn [trans source_surface_core]; try discriminate; try exact IHt; try exact IHt2.
  all: try (intros [= <- <- <-]; eexists _, _, _, _; split; [split|]; reflexivity).
  all: try (destruct args; discriminate).
  all: try (match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; discriminate end).
  all: try (match goal with |- ?m (trans ?f) [_] = _ -> _ =>
      destruct (trans f); discriminate end).
Qed.

Lemma template_decomposed_global_not_ordinary raw head args
  (decomposed : AstUtils.decompose_app raw = (head, args))
  (global : template_global_head head = true) :
  template_ordinary_application raw = false.
Proof.
  destruct raw; try reflexivity.
  cbn [AstUtils.decompose_app] in decomposed. injection decomposed as <- <-.
  cbn [template_ordinary_application]. now rw global.
Qed.

Section GlobalOrigins.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The term below the lifts of a lift is a type. *)
Lemma source_surface_core_sorted {Γ s s' A T} (typed : typing Σ Γ (tUp s s' A) T) :
  ∑ s0, typing Σ Γ (source_surface_core A) (tSort s0).
Proof.
  revert s s' T typed. induction A; intros s0 s1 T typed;
    destruct (PCUICConversionBoundary.inversion_tUp typed) as [sorted _];
    try (exists s0; exact sorted).
  - exact (IHA _ _ _ sorted).
  - exfalso. exact (arity_lift_not_sorted wfΣ hInj hNorm sorted).
Qed.

(** A term of a lifted type has the type below the lifts. *)
Lemma typing_source_surface_core {Γ t X S} :
  typing Σ Γ t X -> typing Σ Γ X S -> typing Σ Γ t (source_surface_core X).
Proof.
  revert t S. induction X; intros t S typed sorted; try exact typed.
  - destruct (PCUICConversionBoundary.inversion_tUp sorted) as [inner [w l]].
    match goal with IH : forall _ _, typing _ _ _ _ -> _ |- _ =>
      exact (IH _ _ (type_Lower _ _ _ _ _ _ typed inner w l) inner) end.
  - exfalso. destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s0 hs].
    exact (arity_lift_not_sorted wfΣ hInj hNorm hs).
Qed.

(** A sort is related by no chain to an inductive type or a product. *)
Lemma chain_sort_inductive_absurd {Γ s i u args} :
  wf_local Σ Γ -> wf_sort Σ s -> Chain Σ Γ (tSort s) (tInd i u args) -> False.
Proof.
  intros wfΓ ws ch.
  pose proof (type_Sort _ _ _ wfΓ ws) as h.
  pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj h
    ltac:(apply TypingCertificates.dn_whnf_sort) ltac:(apply TypingCertificates.dn_whnf_ind) ch) as la.
  depelim la. cbn in c.
  pose proof (conv_typing wfΣ Γ  _ _ _ c) as [t0 t1].
  pose proof (hInj Γ _ _ r r r ltac:(apply TypingCertificates.dn_whnf_sort) ltac:(apply TypingCertificates.dn_whnf_ind) t0 t1 c)
    as ag.
  depelim ag.
  all: exfalso; eapply PCUICChainCollapse.certified_whne_not_sort; eassumption.
Qed.

Lemma chain_sort_product_absurd {Γ s na sa sb A B} :
  wf_local Σ Γ -> wf_sort Σ s -> Chain Σ Γ (tSort s) (tProd na sa sb A B) -> False.
Proof.
  intros wfΓ ws ch.
  pose proof (type_Sort _ _ _ wfΓ ws) as h.
  pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj h
    ltac:(apply TypingCertificates.dn_whnf_sort) ltac:(apply TypingCertificates.dn_whnf_prod) ch) as la.
  depelim la. discriminate.
Qed.

(** A lift is a type, so it neither inhabits an inductive type nor is applied. *)
Lemma typed_lift_not_inductive {Γ s s' A T i u args} :
  typing Σ Γ (tUp s s' A) T -> Chain Σ Γ T (tInd i u args) -> False.
Proof.
  intros typed ch.
  destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [w l]].
  pose proof (type_Up _ _ _ _ _ inner w l) as up.
  exact (chain_sort_inductive_absurd (typing_wf_local typed) w
    (chain_trans (typing_unique wfΣ _ _ _ _ up typed) ch)).
Qed.

Lemma typed_lift_not_product {Γ s s' A na sa sb B C} :
  typing Σ Γ (tUp s s' A) (tProd na sa sb B C) -> False.
Proof.
  intros typed.
  destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner [w l]].
  pose proof (type_Up _ _ _ _ _ inner w l) as up.
  exact (chain_sort_product_absurd (typing_wf_local typed) w
    (typing_unique wfΣ _ _ _ _ up typed)).
Qed.

Lemma typed_spine_head_not_lift {Γ h args T} :
  typing Σ Γ (mkApps h args) T -> args <> [] ->
  match h with tUp _ _ _ => False | _ => True end.
Proof.
  intros typed nonempty. destruct h; try exact I.
  destruct args as [|a args]; [contradiction|].
  destruct (annotated_mkApps_head (args := args) typed) as [U head].
  exact (typed_lift_not_product (annotated_app_head head)).
Qed.

(** The term below the lifts of a function is a function. *)
Lemma product_typed_core {Γ f na sA sB A B} : typing Σ Γ f (tProd na sA sB A B) ->
  ∑ na' sA' sB' A' B', typing Σ Γ (source_surface_core f) (tProd na' sA' sB' A' B').
Proof.
  revert na sA sB A B. induction f; intros na0 sA0 sB0 A0 B0 typed;
    try (eexists _, _, _, _, _; exact typed).
  - exfalso. exact (typed_lift_not_product typed).
  - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (? & ? & ? & ? & ? & ? & ? & ? & -> & hf & _).
    exact (IHf2 _ _ _ _ _ hf).
Qed.

Lemma arity_concl_arity_up T s' : arity_concl (arity_up T s') = Some s'.
Proof. induction T; cbn; auto. Qed.

(** A spine over a function whose type is an arity has an arity as a type. *)
Lemma arity_spine_type {Γ} args : forall g X sX s T,
  typing Σ Γ g X -> typing Σ Γ X (tSort sX) -> arity_concl X = Some s ->
  typing Σ Γ (mkApps g args) T ->
  ∑ Y sY s2, typing Σ Γ Y (tSort sY) × (arity_concl Y = Some s2) × Chain Σ Γ Y T.
Proof.
  induction args as [|a args ih]; intros g X sX s T hg hX hc typed.
  - exists X, sX, s. split; [exact hX|split; [exact hc|]].
    exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hg typed).
  - cbn [mkApps] in typed.
    destruct (annotated_mkApps_head typed) as [U head].
    destruct (PCUICNormalSound.inversion_App_parts head) as [hj [hB [hf ha]]].
    pose proof (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hf hg) as ch.
    destruct X; try discriminate hc.
    + exfalso.
      pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hX
        ltac:(apply TypingCertificates.dn_whnf_sort) ltac:(apply TypingCertificates.dn_whnf_prod)
        (chain_sym ch)) as la.
      depelim la. discriminate.
    + cbn [arity_concl] in hc.
      destruct (PCUICChainCollapse.chain_product_collapse wfΣ hNorm hInj
        (type_Prod _ _ _ _ _ _ _ hj hB) ch) as [chA hcod].
      pose proof (type_chain_with_sortings chA (chain_target_sortings_of wfΣ _) _ ha) as ha'.
      pose proof (substitution0 (wfΣ := wfΣ) (inversion_Prod_codom hX) ha') as hBa. cbn in hBa.
      refine (ih _ _ _ _ _ _ hBa (PCUICSigmaCalculus.subst_arity_concl [_] 0 _ _ hc) typed).
      exact (PCUICChainCollapse.chain_retype wfΣ (hcod _ ha) (type_App _ _ _ _ _ _ _ _ _ hj hB hf ha)).
Qed.

Lemma arity_not_inductive {Γ Y sY s i u args} :
  typing Σ Γ Y (tSort sY) -> arity_concl Y = Some s -> Chain Σ Γ Y (tInd i u args) -> False.
Proof.
  intros hY hc ch. destruct Y; try discriminate hc.
  - pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hY
      ltac:(apply TypingCertificates.dn_whnf_sort) ltac:(apply TypingCertificates.dn_whnf_ind) ch) as la.
    depelim la. cbn in c.
    pose proof (conv_typing wfΣ Γ _ _ _ c) as [t0 t1].
    pose proof (hInj Γ _ _ r r r ltac:(apply TypingCertificates.dn_whnf_sort) ltac:(apply TypingCertificates.dn_whnf_ind) t0 t1 c)
      as ag.
    depelim ag.
    all: exfalso; eapply PCUICChainCollapse.certified_whne_not_sort; eassumption.
  - pose proof (PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hY
      ltac:(apply TypingCertificates.dn_whnf_prod) ltac:(apply TypingCertificates.dn_whnf_ind) ch) as la.
    depelim la. discriminate.
Qed.

(** A spine over an arity lift never inhabits an inductive type. *)
Lemma typed_arity_lift_spine_not_inductive {Γ T0 s' f args T i u iargs} :
  typing Σ Γ (mkApps (tUpA T0 s' f) args) T -> Chain Σ Γ T (tInd i u iargs) -> False.
Proof.
  intros typed ch.
  destruct (annotated_mkApps_head typed) as [U head].
  destruct (ComputationalSoundness.inversion_tUpA_parts head)
    as (na & sA & sB & A & B & s1 & sT & sU & -> & hf & hT & hc & hws & hle & hU).
  pose proof (principal := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf hT hc (PCUICTyping.typing_tUpA_relevant head) hws hle hU).
  destruct (arity_spine_type _ _ _ _ _ _ principal hU (arity_concl_arity_up _ _) typed)
    as (Y & sY & s2 & hY & hcY & chY).
  exact (arity_not_inductive hY hcY (chain_trans chY ch)).
Qed.

(** A constructor is not a type. *)
Lemma typed_constructor_not_sort {Γ ind k u args s} :
  typing Σ Γ (tConstruct ind k u args) (tSort s) -> False.
Proof.
  intro typed.
  destruct (typing_head_chain typed) as [A [head ch]].
  depelim head.
  exact (chain_sort_inductive_absurd (typing_wf_local typed) (typing_wf_sort wfΣ typed)
    (chain_sym ch)).
Qed.

(** Saturated raw global spines have saturated typed source nodes. Typing
    excludes a source application whose function is such a global node. *)
Lemma template_trans_inductive_inv {Γ t T ind inst rawargs}
  (typed : typing Σ Γ t T)
  (decomposed : AstUtils.decompose_app (trans t) = (Ast.tInd ind inst, rawargs)) :
  ∑ args, (source_surface_core t = tInd ind inst args) * (map trans args = rawargs).
Proof.
  revert T typed decomposed. induction t; intros T typed decomposed;
    cbn [trans source_surface_core] in decomposed |- *; try discriminate.
  all: try exact (IHt _ (fst (PCUICConversionBoundary.inversion_tUp typed)) decomposed).
  all: try (destruct (ComputationalSoundness.inversion_tUpA_parts typed)
    as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _); exact (IHt2 _ hf decomposed)).
  - pose proof (ordinary := template_source_application_origin wfΣ hInj hNorm typed).
    pose proof (global := template_decomposed_global_not_ordinary _ _ _ decomposed eq_refl).
    rw global in ordinary. discriminate.
  - destruct args; cbn [Ast.mkApps map AstUtils.decompose_app] in decomposed;
      injection decomposed as <- <- <-; eexists; split; reflexivity.
  - destruct args; discriminate.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma source_surface_core_typing_sort {Γ H s} : typing Σ Γ H (tSort s) ->
  ∑ s', typing Σ Γ (source_surface_core H) (tSort s').
Proof.
  destruct H; intros h; try (exists s; exact h).
  - exact (source_surface_core_sorted h).
  - exfalso. exact (arity_lift_not_sorted wfΣ hInj hNorm h).
Qed.

(** A term whose sorted type reads back as an inductive has that inductive as
    a type, the lifts of its type being erased. *)
Lemma template_trans_inductive_typed {Γ t T s ind inst rawargs}
  (typed : typing Σ Γ t T) (sorted : typing Σ Γ T (tSort s))
  (decomposed : AstUtils.decompose_app (trans T) = (Ast.tInd ind inst, rawargs)) :
  ∑ args s', (map trans args = rawargs) * typing Σ Γ t (tInd ind inst args) *
    typing Σ Γ (tInd ind inst args) (tSort s').
Proof.
  destruct (template_trans_inductive_inv sorted decomposed) as [args [shape erased]].
  destruct (source_surface_core_typing_sort sorted) as [s' sorted'].
  rewrite shape in sorted'. exists args, s'. split; [split|]; try assumption.
  rewrite -shape. exact (typing_source_surface_core typed sorted).
Qed.

Lemma template_trans_constructor_inv_unlifted {Γ t T ind k inst rawargs}
  (typed : typing Σ Γ t T)
  (decomposed : AstUtils.decompose_app (trans t) = (Ast.tConstruct ind k inst, rawargs))
  (unlifted : match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end) :
  ∑ args, (t = tConstruct ind k inst args) * (map trans args = rawargs).
Proof.
  destruct t; cbn [trans] in decomposed; try discriminate; try contradiction.
  - pose proof (ordinary := template_source_application_origin wfΣ hInj hNorm typed).
    pose proof (global := template_decomposed_global_not_ordinary _ _ _ decomposed eq_refl).
    rw global in ordinary. discriminate.
  - destruct args; discriminate.
  - destruct args; cbn [Ast.mkApps map AstUtils.decompose_app] in decomposed;
      injection decomposed as <- <- <- <-; eexists; split; reflexivity.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

(** A constructor below a lift would be a type. *)
Lemma template_trans_constructor_inv {Γ t T ind k inst rawargs}
  (typed : typing Σ Γ t T)
  (decomposed : AstUtils.decompose_app (trans t) = (Ast.tConstruct ind k inst, rawargs)) :
  ∑ args, (t = tConstruct ind k inst args) * (map trans args = rawargs).
Proof.
  destruct t; try exact (template_trans_constructor_inv_unlifted typed decomposed I).
  - exfalso. lazymatch type of typed with typing _ _ (tUp _ _ ?A) _ =>
      destruct (source_surface_core_sorted typed) as [s0 sorted];
      cbn [trans] in decomposed; rw -(template_trans_source_surface_core A) in decomposed;
      destruct (template_trans_constructor_inv_unlifted sorted decomposed
        (source_surface_core_not_lift A)) as [args [shape _]] end.
    rw shape in sorted. exact (typed_constructor_not_sort sorted).
  - (* an arity lift is over a function, and a constructor is not one *)
    exfalso.
    destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (? & ? & ? & ? & ? & ? & ? & ? & -> & hf & _).
    destruct (product_typed_core hf) as (? & ? & ? & ? & ? & core).
    lazymatch type of hf with typing _ _ ?g _ =>
      cbn [trans] in decomposed; rw -(template_trans_source_surface_core g) in decomposed;
      destruct (template_trans_constructor_inv_unlifted core decomposed
        (source_surface_core_not_lift g)) as [args [shape _]] end.
    rw shape in core.
    exact (template_product_head_not_saturated wfΣ hInj hNorm core).
Qed.

(** A cofixpoint spine inhabiting an inductive type has no lift at its head. *)
Lemma template_trans_cofix_spine_inv {Γ t T i u indargs rawds idx rawargs}
 (typed : typing Σ Γ t T) (inductive : Chain Σ Γ T (tInd i u indargs))
 (decomposed : AstUtils.decompose_app (trans t) = (Ast.tCoFix rawds idx, rawargs)) :
 ∑ ds args, (t = mkApps (tCoFix ds idx) args) *
   (map template_erased_definition ds = rawds) *
   (map (fun a => trans a.(aa_arg)) args = rawargs).
Proof.
 destruct (decompose_app t) as [h args] eqn:source.
 pose proof (not_app := decompose_app_notApp _ _ _ source).
 pose proof (rebuilt := decompose_app_inv source).
 assert (unlifted : match h with tUp _ _ _ | tUpA _ _ _ => False | _ => True end).
 { destruct h; try exact I.
   - destruct args as [|a rest].
     + subst t. exact (typed_lift_not_inductive typed inductive).
     + subst t. exact (typed_spine_head_not_lift typed ltac:(discriminate)).
   - subst t. exact (typed_arity_lift_spine_not_inductive typed inductive). }
 rw (template_decompose_trans source) in decomposed.
 injection decomposed as heads arguments.
 destruct h; cbn [template_origin_head] in heads; try discriminate; try discriminate not_app;
   try contradiction.
 - injection heads as definitions index.
   subst idx. exists mfix, args. split; [split|].
   + exact rebuilt.
   + exact definitions.
   + exact arguments.
 - destruct prim as [tag value]. destruct value; discriminate heads.
Qed.
End GlobalOrigins.

End TemplateConversionSimulation.

(** * [TemplateConversionApplication] *)
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
Module TemplateConversionApplication.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Simulation of direct Template application evaluation, including guarded fix unfolding. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionProjection TemplateConversionSpine TemplateConversionSyntactic TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction PCUICFixArgumentRelevance.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulation.

Definition template_replace_argument (a : app_annot) (value : term) :=
 mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) value.

Lemma template_spine_selected_split {X} (args : list X) n a (selected : nth_error args n = Some a) :
 args = firstn n args ++ a :: skipn (S n) args.
Proof.
 transitivity (firstn n args ++ skipn n args).
 - symmetry. apply firstn_skipn.
 - now rw (annotated_skipn_nth args n a selected).
Qed.

End TemplateConversionApplication.

(** * [TemplateConversionReadiness] *)
Module TemplateConversionReadiness.

End TemplateConversionReadiness.

Export TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionProjection TemplateConversionReduction TemplateConversionSpine TemplateConversionJoin TemplateConversionBinders TemplateConversionCoherence TemplateConversionSyntactic TemplateConversionSimulation TemplateConversionApplication TemplateConversionReadiness.
