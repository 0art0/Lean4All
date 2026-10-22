(* Distributed under the terms of the MIT license. *)
(** Ranked progress of readers, sorts, singletons, applications and comparisons.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionQueryResidual] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool Lia.
Module TemplateConversionQueryResidual.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Remove a retained head step without selecting another normalization witness. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Import TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
Import Equations.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section ResidualQueries.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Definition template_query_step_conversion {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s) (step : C.whred1 Σ Γ A B) :
 cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
 pose proof (source := template_query_source_typing query).
 pose proof (computed := certified_head_derivation_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ step _ source).
 exact (ComputationalCertification.computation_step_sound wfΣ hInj computed source).2.
Defined.

Definition template_query_after_step {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s)
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B (query_head query))
 (stopped : C.whnf Σ Γ (query_head query)) :
 template_type_query (Σ := Σ) Γ B s.
Proof.
 pose proof (converted := template_query_step_conversion query step).
 refine {| query_head := query_head query; query_form := query_form query;
   query_normal := query_normal query;
   query_reduction := C.dn_red_type Σ Γ B (query_head query) s
     (cumul_typing wfΣ _ Conv _ _ _ converted).2 tail stopped _ |}.
 eapply cumul_Trans.
 - exact (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local (template_query_source_typing query))).
 - exact (cumul_Sym typing Σ Γ Conv _ _ _ converted).
 - exact (template_query_conversion query).
Defined.

Lemma template_query_after_step_form {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s)
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B (query_head query))
 (stopped : C.whnf Σ Γ (query_head query)) :
 query_form (template_query_after_step query step tail stopped) = query_form query.
Proof. reflexivity. Qed.

(** The residual is smaller when the removed step is the first step of the
    source certificate, rather than merely another path to the same head. *)
Lemma template_query_after_first_step_lt Γ A B H s n
 (sorted : typing Σ Γ A (tSort s))
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B H) (stopped : C.whnf Σ Γ H)
 (converted : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (normal : C.deep_type_whnf Σ Γ H n s) :
 let source : template_type_query (Σ := Σ) Γ A s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ A H s sorted
        (C.dn_red_step Σ Γ A B H step tail) stopped converted;
      query_normal := normal |} in
 template_query_lt (template_pack_query (template_query_after_step source step tail stopped))
   (template_pack_query source).
Proof.
 intro source. apply template_query_retained_decreases; [reflexivity|].
 unfold template_query_after_step.
 apply template_query_residual_decreases.
Qed.

(** Expose the first step and retain the exact reduction tail and endpoint
    certificate. The returned decrease is independent of certificate padding. *)
Definition template_query_first_step {Γ A s} (source : template_type_query (Σ := Σ) Γ A s) :
 option ({B : term & {target : template_type_query (Σ := Σ) Γ B s &
   C.whred1 Σ Γ A B *
   (query_head target = query_head source) *
   template_query_lt (template_pack_query target) (template_pack_query source)}}).
Proof.
 destruct source as [H n reduction normal].
 unfold C.deep_red_type in reduction. depelim reduction.
 rename reduction2 into stopped. rename reduction1 into prefix. depelim prefix.
 - exact None.
 - let parent := constr:({| query_head := H; query_form := n;
       query_reduction := C.dn_red_type Σ Γ A H s t
         (C.dn_red_step Σ Γ A u H prefix1 prefix2) stopped c;
       query_normal := normal |}) in
   refine (Some (u; template_query_after_step parent prefix1 prefix2 stopped; _)).
   split; [split; [exact prefix1|reflexivity]|].
   apply template_query_after_first_step_lt.
Defined.
End ResidualQueries.
End TemplateConversionQueryResidual.

(** * [TemplateConversionSortProgress] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateMetadataCompleteness.
From Equations.Prop Require DepElim.
Module TemplateConversionSortProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Sort-headed comparisons need weak-head bounds, without recursive comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICAlphaAdmissible PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICNormalRenaming PCUICComputationalNormalSound PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder TemplateConversionFoundations.TemplateConversionCorrectness TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section QueryComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** The query's head is determined by sort injectivity. Its certificate may
    have been obtained independently of the conversion to the sort. *)
Lemma template_query_sort_head {Γ A r s}
 (query : template_type_query (Σ := Σ) Γ A r)
 (converted : cumulSpec0 typing Σ Γ Conv A (tSort s) (tSort r)) :
 {sr : sort & query_head query = tSort sr}.
Proof.
 assert (at_head : cumulSpec0 typing Σ Γ Conv (tSort s) (query_head query) (tSort r)).
 { eapply cumul_Trans.
   - exact (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local (cumul_typing wfΣ _ Conv _ _ _ converted).1)).
   - exact (cumul_Sym typing Σ Γ Conv _ _ _ converted).
   - exact (template_query_conversion query). }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj
   (template_query_head_normal query) at_head) as [sr [form related]].
 now exists sr.
Qed.

End QueryComparison.
End TemplateConversionSortProgress.

(** * [TemplateConversionSingletonProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICConversionChain PCUICCases PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal.
From MetaRocq.SafeChecker Require TemplateConversionAgreements TemplateConversionVerdicts TemplateFixpointCompleteness PCUICNormalizationCompleteness.
Module TemplateConversionSingletonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Reader dependencies and guard progress for singleton elimination. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICCases PCUICWfUniverses PCUICAnnotatedSpine PCUICClosedTyp.
Import PCUICContextConversionTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalRenaming PCUICComputationalNormalSound PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder TemplateMetadataCompleteness TemplateConversionHeadRanks.TemplateConversionCongruenceProgress.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Import TemplateFixpointCompleteness PCUICNormalizationCompleteness TemplateConversionFoundations.TemplateConversionCorrectness PCUICCertifiedHeadComputation.

Section GuardProgress.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma template_type_forms_verdict Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 template_verdict Σ Γ (tSort s) A B (normal_form_eqb Σ n m).
Proof.
 split.
 - intro equal. sq.
   exact (normal_derivation_comparison_sound wfΣ _ left Γ Γ A B m s r
     (normal_ctx_bridge_refl (typing_wf_local (C.deep_type_has_type Σ Γ A n s left)))
     left right equal).
 - intros [converted].
   exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison Γ A B
     (chain_cons (existT _ s converted) (chain_nil Σ Γ B)) n m s r left right).
Qed.

End GuardProgress.

Import TemplateConversionSortProgress TemplateConversionQueryResidual.
Import Equations.

End TemplateConversionSingletonProgress.

(** * [TemplateConversionRankProgress] *)
From MetaRocq.PCUIC Require PCUICAstUtils PCUICAnnotatedProjection.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder PCUICFixArgumentRelevance TemplateConversionSimulations.
Module TemplateConversionRankProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_retained_red_typing_statement j : Type :=
  match j with
  | C.nj_red Γ t u => forall A, typing Σ Γ t A -> typing Σ Γ u A
  | _ => unit
  end.

Lemma template_retained_red_typing j (red : C.certified_derivation Σ j) :
  template_retained_red_typing_statement j.
Proof.
  induction red; cbn [template_retained_red_typing_statement] in *; try exact tt.
  - intros A typed. exact typed.
  - intros A typed. apply IHred2.
    exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed red1).
Qed.

End Progress.
End TemplateConversionRankProgress.

(** * [TemplateConversionApplicationProgress] *)
From MetaRocq.PCUIC Require PCUICGlobalEnv.
Module TemplateConversionApplicationProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Application progress from the inferred product retained by the neutral
    certificate. Declaration heads have an exact reader and a retained trace
    from that declaration's type to the product used for its argument. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionPositive TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionFoundations.TemplateConversionInference PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_declared_head (t : term) : Prop :=
  match t with tRel _ | tConst _ _ => True | _ => False end.

(** These are precisely the neutral spines whose reader starts at a local
    variable or a declared constant and only exposes product types. *)
Fixpoint template_declared_spine (t : term) : Prop :=
  match t with
  | tRel _ | tConst _ _ => True
  | tApp _ _ _ _ _ f _ => template_declared_spine f
  | _ => False
  end.

Definition template_declared_application_head (n : normal_form) : option term :=
  match n with
  | nfApp _ _ _ (nfRel i) _ _ _ => Some (tRel i)
  | nfApp _ _ _ (nfConst kn inst) _ _ _ => option_map (tConst kn) (read_normal_instance inst)
  | _ => None
  end.

Lemma template_declared_application_neutral n i :
  template_declared_application_head n = Some i -> neutral_nf n = true.
Proof.
  destruct n; cbn [template_declared_application_head neutral_nf]; intro found; try discriminate.
  destruct n1; try discriminate found; reflexivity.
Qed.

Definition template_declared_application_pair n m :
  option (sigT (fun index : term => (template_declared_application_head n = Some index) *
    (template_declared_application_head m = Some index))).
Proof.
  destruct (template_declared_application_head n) as [i|] eqn:left; [|exact None].
  destruct (template_declared_application_head m) as [j|] eqn:right; [|exact None].
  destruct (eq_dec i j) as [same|different]; [subst j|exact None].
  exact (Some (existT _ i (eq_refl, eq_refl))).
Defined.

Record template_declared_application (index : term) (t : term) : Type := {
  application_name : aname;
  application_domain_sort : sort;
  application_codomain_sort : sort;
  application_domain : term;
  application_codomain : term;
  application_argument : term;
  application_equation : t = tApp application_name application_domain_sort
    application_codomain_sort application_domain application_codomain
    index application_argument
}.

Lemma template_declared_head_application f na sa sb dom cod a : template_declared_head f ->
  trans (tApp na sa sb dom cod f a) = Ast.tApp (trans f) [trans a].
Proof. destruct f; cbn [template_declared_head]; intro atomic; try contradiction; reflexivity. Qed.

Section RetainedInference.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Inductive template_declared_head_type (Γ : context) : term -> term -> Type :=
| declared_head_rel i d : nth_error Γ i = Some d ->
    template_declared_head_type Γ (tRel i) (lift0 (S i) d.(decl_type))
| declared_head_const kn inst cb : declared_constant Σ kn cb ->
    template_declared_head_type Γ (tConst kn inst) cb.(cst_type)@[inst].
Derive Signature for template_declared_head_type.

Definition template_compose_red_size_statement j (first : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun first => forall v (second : C.whred Σ Γ u v),
      ∑ combined : C.whred Σ Γ t v, csize combined + 1 <= csize first + csize second
  | _ => fun _ => unit
  end first.

Lemma template_compose_red_size j (first : C.certified_derivation Σ j) :
  template_compose_red_size_statement j first.
Proof.
  induction first; cbn [template_compose_red_size_statement] in *; try exact tt.
  - intros v second. exists second. change (csize second + 1 <= 1 + csize second). lia.
  - intros w second. destruct (IHfirst2 w second) as [tail smaller].
    exists (C.dn_red_step Σ Γ t u w first1 tail).
    change (S (csize first1 + csize tail) + 1 <= S (csize first1 + csize first2) + csize second). lia.
Qed.

Lemma template_declared_head_not_fix_spine ds idx args :
  template_declared_head (mkApps (tFix ds idx) args) -> False.
Proof.
  intro atomic. destruct (mkApps_shape (tFix ds idx) args) as [at_head|app].
  - rw at_head in atomic. exact atomic.
  - destruct (mkApps (tFix ds idx) args); cbn [template_declared_head] in atomic;
      try contradiction; discriminate app.
Qed.

Definition template_declared_head_trace_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ f _ A s => fun cert => template_declared_head f ->
      ∑ T, ∑ red : C.whred Σ Γ T A,
        (template_declared_head_type Γ f T * typing Σ Γ T (tSort s)) * (csize red < csize cert)
  | _ => fun _ => unit
  end cert.

Lemma template_declared_head_trace j (cert : C.certified_derivation Σ j) :
  template_declared_head_trace_statement j cert.
Proof.
  induction cert; cbn [template_declared_head_trace_statement] in *; try exact tt.
  all: intro atomic; cbn [template_declared_head] in atomic; try contradiction.
  - exists (lift0 (S i) decl.(decl_type)), (C.dn_red_refl Σ Γ _).
    split; [split; [now constructor|exact t]|].
    change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
  - exists decl.(cst_type)@[u], (C.dn_red_refl Σ Γ _).
    split; [split; [now constructor|exact t0]|].
    change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
  - exfalso. exact (template_declared_head_not_fix_spine _ _ _ atomic).
  - destruct (IHcert1 atomic) as [T [prefix [[declared sorted] smaller]]].
    unfold C.deep_red_type in cert2. depelim cert2.
    destruct (template_compose_red_size _ prefix _ cert2_1) as [combined bounded].
    exists T, combined. split; [exact (declared, sorted)|].
    change (csize combined < S (csize cert1 + S (csize cert2_1 + csize cert2_2))). lia.
Qed.

Record template_application_certificates Γ f a : Type := {
  app_certificate_name : aname;
  app_certificate_domain_sort : sort;
  app_certificate_codomain_sort : sort;
  app_certificate_domain : term;
  app_certificate_codomain : term;
  app_certificate_head_sort : sort;
  app_certificate_head_form : normal_form;
  app_certificate_argument_form : normal_form;
  app_certificate_domain_form : normal_form;
  app_certificate_product_form : normal_form;
  app_certificate_head : C.deep_neutral Σ Γ f app_certificate_head_form
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_head_sort;
  app_certificate_argument : C.deep_normal Σ Γ a app_certificate_argument_form
    app_certificate_domain app_certificate_domain_form app_certificate_domain_sort;
  app_certificate_product : C.deep_type Σ Γ
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_product_form app_certificate_head_sort
}.
Arguments app_certificate_head {Γ f a} _.
Arguments app_certificate_argument {Γ f a} _.
Arguments app_certificate_product {Γ f a} _.

Definition template_retained_declared_application_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall na sa sb dom cod f a,
      t = tApp na sa sb dom cod f a -> template_declared_head f ->
      ∑ view : template_application_certificates Γ f a,
        csize view.(app_certificate_head) + csize view.(app_certificate_argument) < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_declared_application j (cert : C.certified_derivation Σ j) :
  template_retained_declared_application_statement j cert.
Proof.
  induction cert; cbn [template_retained_declared_application_statement] in *; try exact tt.
  all: intros na0 sa0 sb0 dom cod f0 arg0 same atomic; try discriminate same.
  - noconf same.
    pose (view := ({| app_certificate_head := cert2;
      app_certificate_argument := cert7; app_certificate_product := cert6 |} :
      template_application_certificates Γ f a)).
    exists view. change (csize cert2 + csize cert7 <
      Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. pose proof (f_equal head same) as heads.
    change (head (mkApps (tFix mfix idx) args) =
      head (mkApp (mk_app_annot na0 sa0 sb0 dom cod arg0) f0)) in heads.
    rw head_mkApps head_tapp in heads.
    destruct f0; cbn [template_declared_head] in atomic; try contradiction; discriminate heads.
  - destruct (IHcert1 na0 sa0 sb0 dom cod f0 arg0 same atomic) as [view smaller].
    exists view. change (csize view.(app_certificate_head) + csize view.(app_certificate_argument) <
      S (csize cert1 + csize cert2)). lia.
Qed.

Definition template_neutral_rel_source_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall i, n = nfRel i -> t = tRel i
  | _ => unit
  end.

Lemma template_neutral_rel_source j (cert : C.certified_derivation Σ j) :
  template_neutral_rel_source_statement j.
Proof.
  induction cert; cbn [template_neutral_rel_source_statement] in *; try exact tt.
  all: intros index shape; try discriminate shape.
  - injection shape as <-. reflexivity.
  - exact (IHcert1 index shape).
Qed.

Definition template_neutral_declared_source_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall f, normal_atom n = Some f ->
      template_declared_head f -> t = f
  | _ => unit
  end.

Lemma template_neutral_declared_source j (cert : C.certified_derivation Σ j) :
  template_neutral_declared_source_statement j.
Proof.
  induction cert; cbn [template_neutral_declared_source_statement] in *; try exact tt.
  all: intros atom_head found atomic; cbn [normal_atom] in found; try discriminate found.
  - injection found as <-. reflexivity.
  - rw read_normal_instance_encode in found. injection found as <-. reflexivity.
  - exact (IHcert1 atom_head found atomic).
Qed.

Definition template_neutral_declared_application_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall f,
      template_declared_application_head n = Some f ->
      (template_declared_head f * template_declared_application f t)
  | _ => unit
  end.

Lemma template_neutral_declared_application j (cert : C.certified_derivation Σ j) :
  template_neutral_declared_application_statement j.
Proof.
  induction cert; cbn [template_neutral_declared_application_statement] in *; try exact tt.
  all: intros index shape; try discriminate shape.
  - destruct nf; cbn [template_declared_application_head] in shape; try discriminate shape.
    + injection shape as <-.
      pose proof (source := template_neutral_rel_source _ cert2 _ eq_refl).
      subst f. exact (I, {| application_equation := eq_refl |}).
    + destruct (read_normal_instance nf) as [inst|] eqn:decoded; try discriminate shape.
      injection shape as <-.
      assert (source : f = tConst name inst).
      { eapply (template_neutral_declared_source _ cert2); [|exact I].
        cbn [normal_atom]. now rw decoded. }
      subst f. exact (I, {| application_equation := eq_refl |}).
  - exact (IHcert1 index shape).
Qed.

Definition template_retained_neutral_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_type_whnf Γ t n _ | C.nj_normal_whnf Γ t n _ _ _ => fun cert => neutral_nf n = true ->
      ∑ T s, ∑ inner : C.deep_neutral Σ Γ t n T s, csize inner < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_neutral j (cert : C.certified_derivation Σ j) :
  template_retained_neutral_statement j cert.
Proof.
  induction cert; cbn [template_retained_neutral_statement] in *; try exact tt.
  all: intro neutral; cbn [neutral_nf] in neutral; try discriminate neutral.
  - exists (tSort s'), S, cert2. change (csize cert2 < Datatypes.S (csize cert1 + csize cert2)). lia.
  - exists A', s', cert2. change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3)). lia.
Qed.

End RetainedInference.

Arguments app_certificate_head {cf gc Σ Γ f a} _.
Arguments app_certificate_argument {cf gc Σ Γ f a} _.
Arguments app_certificate_product {cf gc Σ Γ f a} _.

Section ExactReader.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_head_type_unique Γ f T U
  (left : template_declared_head_type (Σ := Σ) Γ f T)
  (right : template_declared_head_type (Σ := Σ) Γ f U) : T = U.
Proof.
  destruct left; depelim right.
  - rw e in e0. injection e0 as <-. reflexivity.
  - pose proof (same := declared_constant_inj _ _
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
    now subst cb0.
Qed.

End ExactReader.

End TemplateConversionApplicationProgress.

(** * [TemplateConversionCertificateRenameSize] *)
From MetaRocq.PCUIC Require PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificateRename.
Module TemplateConversionCertificateRenameSize.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Renaming preserves the size of retained normalization certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus.
Import PCUICNormalCertificate PCUICNormalRenaming PCUICNormalCertificateRename.
Import PCUICCertifiedComparisonOrder.
Import ssreflect ssrbool.
Import DepElim.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Section Size.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
(** Branch certificates need the same well-formedness metadata as renaming. *)
Definition rename_size_goal Δ f j (source : certified_derivation Σ j)
 (renamed : nj_rename_goal (Σ := Σ) Δ f j) : Prop :=
 match j as j' return certified_derivation Σ j' -> nj_rename_goal (Σ := Σ) Δ f j' -> Prop with
 | nj_branches _ ci md id p k ctors brs n => fun source renamed =>
     forall wfp declared branches,
     certified_derivation_size _ (renamed wfp declared branches) = certified_derivation_size _ source
 | _ => fun source renamed => certified_derivation_size _ renamed = certified_derivation_size _ source
 end source renamed.

(** Reindexing a certificate changes no constructors. *)
Lemma certificate_size_reindex {I : Type} (J : I -> normalization_judgment) x y (same : x = y)
 (cert : certified_derivation Σ (J x)) :
 certified_derivation_size _ (eq_rect x (fun z => certified_derivation Σ (J z)) cert y same) =
 certified_derivation_size _ cert.
Proof. destruct same. reflexivity. Qed.

Lemma reindex_application {I : Type} (F G : I -> Type) x y (same : x = y)
 (f : F x -> G x) (arg : F y) :
 (eq_rect x (fun z => F z -> G z) f y same) arg =
 eq_rect x G (f (eq_rect y F arg x (eq_sym same))) y same.
Proof. destruct same. reflexivity. Qed.

Local Ltac push_size_casts :=
 repeat multimatch goal with
 | |- context [(@eq_rect ?I ?x ?P ?fn ?y ?same) ?arg] =>
   let F := constr:(fun z : I => ltac:(let T := eval cbv beta in (P z) in
     lazymatch T with ?A -> ?B => exact A end)) in
   let G := constr:(fun z : I => ltac:(let T := eval cbv beta in (P z) in
     lazymatch T with ?A -> ?B => exact B end)) in
   rw (reindex_application F G x y same fn arg)
 end.

Local Ltac erase_size_casts :=
 repeat multimatch goal with
 | |- context [@eq_rect ?I ?x ?P ?cert ?y ?same] =>
   let J := constr:(fun z : I => ltac:(
     let T := eval cbv beta in (P z) in
     lazymatch T with certified_derivation _ ?index => exact index end)) in
   let preserved := fresh "preserved" in
   pose proof (certificate_size_reindex J x y same cert) as preserved;
   first [rw preserved | unfold certified_derivation_size in preserved; rw preserved];
   clear preserved
 end.

Local Ltac refold_renamed_children :=
 repeat multimatch goal with
 | child : certified_derivation Σ ?j |- context[?F ?j ?c ?D ?g ?r] =>
   constr_eq child c;
   let old := constr:(@F j child D g r) in
   let new := constr:(@certified_derivation_rename cf gc gcc Σ wfΣ j child D g r) in
   tryif constr_eq old new then fail else change old with new
 end.

Local Ltac variable_spine_absurd :=
 match goal with
 | same : ?t = mkApps ?head ?args |- _ =>
   destruct (mkApps_nisApp (eq_sym same) eq_refl) as [impossible _]; discriminate impossible
 | same : mkApps ?head ?args = ?t |- _ =>
   destruct (mkApps_nisApp same eq_refl) as [impossible _]; discriminate impossible
 end.

Section VariableRules.
Context {Γ Δ : context} {f : nat -> nat}.
Lemma any_rel_step_size i u (step : whred1 Σ Γ (tRel i) u) :
 certified_derivation_size _ step = 1.
Proof. unfold whred1 in step. depelim step; try variable_spine_absurd. reflexivity. Qed.

Lemma any_rel_stop_size i (stop : whne Σ Γ (tRel i)) :
 certified_derivation_size _ stop = 1.
Proof. unfold whne in stop. depelim stop; try variable_spine_absurd. reflexivity. Qed.
Lemma neutral_rel_rename_size (hr : nren (Σ := Σ) Γ Δ f) i decl s
 (found : nth_error Γ i = Some decl)
 (hne : certified_derivation Σ (nj_whne Δ (rename f (tRel i))))
 (typed : typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s))
 (sorted : normal_sort_eqb Σ s decl.(decl_sort) = true) :
 certified_derivation_size _ (ren_neutral_rel hr found hne typed sorted) =
 S (certified_derivation_size _ hne).
Proof.
 destruct hr as [[wfD preserves] [injective [assumptions sorts]]].
 unfold ren_neutral_rel. cbn [fst snd].
 match goal with
 | |- context [preserves ?k ?decl ?ok ?located] =>
   destruct (preserves k decl ok located) as [decl' [found' [names [types bodies]]]]
 end.
 unfold eq_rect_r. push_size_casts. erase_size_casts.
 cbn [certified_derivation_size certified_derivation_rec].
 unfold eq_rect_r. push_size_casts. erase_size_casts.
 reflexivity.
Qed.
End VariableRules.

End Size.
End TemplateConversionCertificateRenameSize.

(** * [TemplateConversionNeutralProgress] *)
Module TemplateConversionNeutralProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Neutral comparisons that follow projections make only structural
    recursive calls. Their progress does not require a type reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSimulations.TemplateConversionSpine TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionCorrectness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Fixpoint template_projection_chain (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => True
  | Ast.tProj _ c => template_projection_chain c
  | _ => False
  end.

(** The neutral fallback also receives sorts and products. Only the
    scrutinees of projections are inspected before a head mismatch returns. *)
Fixpoint template_neutral_comparison_shape (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tApp _ _
  | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _
  | Ast.tCase _ _ _ _ | Ast.tFix _ _ | Ast.tCoFix _ _ => True
  | Ast.tProj _ c => template_neutral_comparison_shape c
  | _ => False
  end.

Lemma template_trans_not_product t :
  (match t with tProd _ _ _ _ _ => False | _ => True end) ->
  match trans t with Ast.tProd _ _ _ => False | _ => True end.
Proof.
  destruct t; intro other; cbn [trans]; try exact I; try contradiction.
  - destruct (trans t3); exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Definition template_certified_neutral_shape_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_whne _ t | C.nj_type_whnf _ t _ _ | C.nj_neutral _ t _ _ _ =>
      template_neutral_comparison_shape (trans t)
  | _ => unit
  end.

Lemma template_neutral_shape_mkApps h args :
  template_neutral_comparison_shape h ->
  template_neutral_comparison_shape (Ast.mkApps h args).
Proof.
  intro shape. destruct args as [|a args]; [exact shape|].
  destruct h; exact I.
Qed.

Lemma template_certified_neutral_shape {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_neutral_shape_statement j.
Proof.
  induction cert; cbn [template_certified_neutral_shape_statement] in *; try exact tt.
  all: try exact I.
  all: try (cbn [trans]; apply template_neutral_shape_mkApps; first [exact IHcert | exact I]).
  all: try (rw trans_mkApps; apply template_neutral_shape_mkApps; exact I).
  all: first [exact IHcert | exact IHcert1 | exact IHcert4].
Qed.

Fixpoint template_projection_form (n : normal_form) : Prop :=
  match n with
  | nfRel _ | nfSort _ | nfConst _ _ => True
  | nfProj _ _ _ _ c => template_projection_form c
  | _ => False
  end.

Lemma template_projection_form_dec n : {template_projection_form n} + {~ template_projection_form n}.
Proof.
  revert n. fix decide 1. intro n. destruct n; cbn [template_projection_form];
    try (left; exact I); try (right; tauto).
  apply decide.
Defined.

Definition template_certified_projection_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type_whnf _ t n _ | C.nj_neutral _ t n _ _ | C.nj_normal_whnf _ t n _ _ _ =>
      template_projection_form n -> template_projection_chain (trans t)
  | _ => unit
  end.

Lemma template_certified_projection {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_projection_statement j.
Proof.
  induction cert; cbn [template_certified_projection_statement] in *; try exact tt.
  all: intro chain; cbn [template_projection_form] in chain; try contradiction.
  all: first [exact I | apply IHcert1; exact chain | apply IHcert2; exact chain |
    apply IHcert4; exact chain].
Qed.

Definition template_type_without_eta {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (A : term) : Prop :=
  (match A with tProd _ _ _ _ _ => False | _ => True end) /\
  (forall i u args md id, A = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false).

Definition template_projection_value_type_statement {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf Γ _ n A nA s => template_projection_form n ->
      (C.deep_type_whnf Σ Γ A nA s * template_type_without_eta Σ A)%type
  | _ => unit
  end.

Lemma template_projection_value_type {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_projection_value_type_statement Σ j.
Proof.
  induction cert; cbn [template_projection_value_type_statement] in *; try exact tt.
  all: intro chain; cbn [template_projection_form] in chain; try contradiction.
  - split; [exact cert|]. split; [exact I|]. intros i u args md id impossible. discriminate impossible.
  - split; [exact cert1|]. split; assumption.
Qed.

Definition template_neutral_value_type_statement {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf Γ _ n A nA s => neutral_nf n = true ->
      (C.deep_type_whnf Σ Γ A nA s * template_type_without_eta Σ A)%type
  | _ => unit
  end.

Lemma template_neutral_value_type {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_neutral_value_type_statement Σ j.
Proof.
  induction cert; cbn [template_neutral_value_type_statement] in *; try exact tt.
  all: intro neutral; cbn [neutral_nf] in neutral; try discriminate neutral.
  split; [exact cert1|]. split; assumption.
Qed.

Definition template_certified_value_shape_statement {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf _ t _ A _ _ =>
      template_type_without_eta Σ A -> template_neutral_comparison_shape (trans t)
  | _ => unit
  end.

Lemma template_certified_value_shape {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_value_shape_statement Σ j.
Proof.
  induction cert; cbn [template_certified_value_shape_statement] in *; try exact tt.
  all: intros [nonproduct nonrecord]; try exact I; try contradiction.
  all: try (cbn [trans]; apply template_neutral_shape_mkApps; exact I).
  all: try (rw trans_mkApps; apply template_neutral_shape_mkApps; exact I).
  - exfalso. pose proof (nonrecord ind u params mdecl idecl eq_refl (proj1 d)). congruence.
  - exact (template_certified_neutral_shape _ cert2).
Qed.

Definition template_neutral_type_head (t : Ast.term) : Prop :=
  match (AstUtils.decompose_app t).1 with
  | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

Definition template_source_neutral_type_head (t : term) : Prop :=
  match head t with
  | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
  | _ => False
  end.

Lemma template_neutral_type_head_trans t :
  template_source_neutral_type_head t -> template_neutral_type_head (trans t).
Proof.
  unfold template_source_neutral_type_head, template_neutral_type_head, head.
  destruct (decompose_app t) as [h args] eqn:spine.
  rw (template_decompose_trans spine). cbn [fst].
  destruct h; cbn [template_origin_head] in *; tauto.
Qed.

Lemma template_certified_neutral_type_head_only {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ t :
  C.whne Σ Γ t -> template_neutral_type_head (trans t).
Proof.
  intro neutral. apply template_neutral_type_head_trans.
  change (match C.nj_whne Γ t with
    | C.nj_whne _ t => template_source_neutral_type_head t | _ => True end).
  induction neutral; cbn; try exact I.
  - change (template_source_neutral_type_head (mkApps f [mk_app_annot na sA sB A B a])).
    unfold template_source_neutral_type_head in *. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
Qed.

Lemma template_neutral_type_head_not_former t : template_neutral_type_head t ->
  match t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end.
Proof. destruct t; cbn [template_neutral_type_head AstUtils.decompose_app]; intro shape; exact shape || exact I. Qed.

End TemplateConversionNeutralProgress.

(** * [TemplateConversionComparisonProgress] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionComparisonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparison branches of the joint progress induction. Recursive calls
    use certificates retained by the comparison's operands. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionSortProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionNeutralProgress TemplateConversionApplicationProgress TemplateConversionFoundations.TemplateConversionComparison TemplateConversionAgreements.TemplateConversionPositive TemplateConversionVerdicts.TemplateConversionWorkerPositive TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateSyntaxEquality PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_atomic_type_view (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ => True
  | _ => False
  end.

Definition template_atomic_type_form (n : normal_form) : Prop :=
  match n with nfSort _ | nfRel _ | nfConst _ _ => True | _ => False end.

Definition template_certified_atomic_view_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type_whnf _ t n _ | C.nj_neutral _ t n _ _ =>
      template_atomic_type_form n -> template_atomic_type_view (trans t)
  | _ => unit
  end.

Section RetainedComponents.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_projection_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall p u params field_sort c,
      t = tProj p u params field_sort c ->
      ∑ nc Tc sc, ∑ child : C.deep_neutral Σ Γ c nc Tc sc, csize child < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_projection j (cert : C.certified_derivation Σ j) :
  template_retained_projection_statement j cert.
Proof.
  induction cert; cbn [template_retained_projection_statement] in *; try exact tt.
  all: intros pr inst pars field_sort0 scrutinee same; try discriminate same.
  - noconf same. exists nc, _, src, cert4.
    change (csize cert4 < S (csize cert1 + csize cert2 + csize cert3 +
      csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. destruct (mkApps_shape (tFix mfix idx) args) as [head|app].
    + rw head in same. discriminate same.
    + rw same in app. discriminate app.
  - destruct (IHcert1 pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert1 + csize cert2)). lia.
Qed.

End RetainedComponents.

Section RankedComparisons.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Definition template_neutral_recursive_head (t : term) : Prop :=
  match trans t with
  | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

End RankedComparisons.
End TemplateConversionComparisonProgress.

Export TemplateConversionQueryResidual TemplateConversionSortProgress TemplateConversionSingletonProgress TemplateConversionRankProgress TemplateConversionApplicationProgress TemplateConversionCertificateRenameSize TemplateConversionNeutralProgress TemplateConversionComparisonProgress.
