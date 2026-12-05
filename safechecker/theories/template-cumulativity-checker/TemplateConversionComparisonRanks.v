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
End TemplateConversionQueryResidual.

(** * [TemplateConversionSortProgress] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming PCUICComputationalNormalSound PCUICNormalSound PCUICNormalSoundVariance PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateCheckCompleteness.
From Equations.Prop Require DepElim.
Module TemplateConversionSortProgress.
End TemplateConversionSortProgress.

(** * [TemplateConversionSingletonProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICConversionChain PCUICCases PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal.
From MetaRocq.SafeChecker Require TemplateConversionAgreements TemplateConversionVerdicts TemplateCheckCompleteness PCUICNormalizationCompleteness.
Module TemplateConversionSingletonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Reader dependencies and guard progress for singleton elimination. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICCases PCUICWfUniverses PCUICAnnotatedSpine PCUICClosedTyp.
Import PCUICContextConversionTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound PCUICNormalSoundVariance PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalRenaming PCUICComputationalNormalSound PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder TemplateCheckCompleteness TemplateConversionHeadRanks.TemplateConversionCongruenceProgress.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Import TemplateCheckCompleteness PCUICNormalizationCompleteness TemplateConversionFoundations.TemplateConversionCorrectness PCUICCertifiedHeadComputation.

Section GuardProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_type_forms_verdict Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 template_verdict Σ Γ (tSort s) A B (normal_form_eqb Σ n m).
Proof.
 split.
 - intro equal. sq.
   exact ((normal_derivation_comparison_sound wfΣ hNorm hInj _ left).1 Γ Γ A B m s r
     (normal_ctx_bridge_refl (typing_wf_local (C.deep_type_has_type Σ Γ A n s left)))
     left right equal).
 - intros [converted].
   exact (PCUICNormalComplete.type_comparison_complete_of_conversion wfΣ hNorm hInj
     (joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison) converted _ _ _ _ left right).
Qed.

End GuardProgress.

Import TemplateConversionSortProgress TemplateConversionQueryResidual.
Import Equations.

End TemplateConversionSingletonProgress.

(** * [TemplateConversionRankProgress] *)
From MetaRocq.PCUIC Require PCUICAstUtils PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder TemplateConversionSimulations.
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_red_typing_statement j : Type :=
  match j with
  | C.nj_red Γ t u => forall A, Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : A
  | _ => unit
  end.

Lemma template_retained_red_typing j (red : C.certified_derivation Σ j) :
  template_retained_red_typing_statement j.
Proof.
  induction red; cbn [template_retained_red_typing_statement] in *; try exact tt.
  - intros A typed. exact typed.
  - intros A typed. apply IHred2.
    exact (template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed red1).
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
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionPositive TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionFoundations.TemplateConversionInference PCUICCertifiedComparisonOrder TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RetainedInference.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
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

End RetainedInference.

Arguments app_certificate_head {cf gc Σ Γ f a} _.
Arguments app_certificate_argument {cf gc Σ Γ f a} _.
Arguments app_certificate_product {cf gc Σ Γ f a} _.

Section ExactReader.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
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
From Equations.Prop Require DepElim.
Module TemplateConversionCertificateRenameSize.
Import utils config BasicAst Universes PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus PCUICNormalCertificate.
Import PCUICNormalRenaming PCUICNormalCertificateRename PCUICCertifiedComparisonOrder.
Import TypingCertificates ssreflect ssrbool DepElim.
Set Default Goal Selector "!".

Section Size.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {wfΣ : wf Σ}.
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
 | child : certified_derivation Σ ?j |- context goal_type [?F ?j ?c ?D ?g ?r] =>
   constr_eq child c;
   let old := constr:(@F j child D g r) in
   let new := constr:(@certified_derivation_rename pc cf gc gcc Σ wfΣ j child D g r) in
   tryif constr_eq old new then fail else
     (* Reuse the matched occurrence to avoid searching the expanded recursor again. *)
     let folded := context goal_type [new] in
     change folded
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

Theorem certified_derivation_rename_size j (h : certified_derivation Σ j) :
 forall Δ f (hr : nren (Σ := Σ) (nj_ctx j) Δ f),
 rename_size_goal Δ f j h (certified_derivation_rename h Δ f hr).
Proof.
 induction h; intros Θ ff hr; cbn [rename_size_goal] in *.
 all: intros.
 all: (lazy beta iota zeta delta [certified_derivation_rename certified_derivation_rect certified_derivation_rec];
 refold_renamed_children;
 lazy beta iota zeta delta [ren_delta ren_rel ren_cofix_proj ren_whne_case ren_whne_case_empty
   ren_whne_fix_short ren_whne_fix_stuck ren_whne_fix_irrel ren_type_ind ren_type_indV ren_normal_ind ren_normal_indV ren_normal_constructV
   ren_normal_construct ren_neutral_proj ren_type_prod ren_normal_prod ren_context_assum
   ren_context_def ren_normal_prim_int ren_normal_prim_float ren_normal_prim_string ren_normal_prim_array ren_prims_cons ren_args_ass ren_args_def ren_mfix_cons ren_neutral_rel ren_neutral_const
   ren_whne_case_irrel ren_iota_irrel ren_fix ren_fix_arg ren_type_neutral ren_normal_fun
   ren_normal_record ren_neutral_red ren_iota ren_proj ren_spine_cons ren_neutral_app ren_whne_rel
   ren_whne_app ren_quot_lift ren_quot_lift_arg ren_quot_ind ren_quot_ind_arg
   ren_whne_quot_lift_stuck ren_whne_quot_lift_irrel ren_whne_quot_ind_stuck
   ren_whne_quot_ind_irrel ren_whne_fix_undef ren_branches_cons ren_neutral_fix ren_normal_cofix ren_conj_of
   ren_neutral_case ren_neutral_case_empty ren_neutral_case_irrel ren_normal_neutral];
 unfold eq_rect_r;
 push_size_casts; erase_size_casts;
 cbn [certified_derivation_size certified_derivation_rec];
 push_size_casts; erase_size_casts;
 cbn [certified_derivation_size certified_derivation_rec];
 push_size_casts; erase_size_casts;
 repeat match goal with IH : context[certified_derivation_size] |- _ =>
   unfold certified_derivation_size in IH end;
 repeat multimatch goal with IH : context[certified_derivation_rename] |- _ =>
   progress rw IH end;
 try reflexivity).
 - apply any_rel_step_size.
 - apply any_rel_stop_size.
 - change (certified_derivation_size _
     (ren_neutral_rel hr e
       (certified_derivation_rename h Θ ff hr) t e0) =
     S (certified_derivation_size _ h)).
   rw neutral_rel_rename_size. apply f_equal. exact (IHh Θ ff hr).
 - lazymatch goal with
    | |- certified_derivation_size _ ?certificate = _ =>
      lazymatch certificate with
      | match ?w with conj _ _ => _ end => destruct w
      end
  end.
  unfold eq_rect_r.
  push_size_casts. erase_size_casts.
  cbn [certified_derivation_size certified_derivation_rec].
  push_size_casts. erase_size_casts.
  repeat multimatch goal with IH : context[certified_derivation_rename] |- _ =>
    progress rw IH end.
   reflexivity.
Qed.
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
Import TemplateConversion TemplateConversionSimulations.TemplateConversionSpine TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionCorrectness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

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

Lemma template_certified_neutral_type_head_only {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t :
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
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module TemplateConversionComparisonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparison branches of the joint progress induction. Recursive calls
    use certificates retained by the comparison's operands. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionSortProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionNeutralProgress TemplateConversionApplicationProgress TemplateConversionFoundations.TemplateConversionComparison TemplateConversionAgreements.TemplateConversionPositive TemplateConversionVerdicts.TemplateConversionWorkerPositive TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateSyntaxEquality PCUICCertifiedComparisonOrder TemplateCheckCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RetainedComponents.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).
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
  - destruct (IHcert pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert)). lia.
  - destruct (IHcert1 pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert1 + csize cert2)). lia.
Qed.

End RetainedComponents.

Section RankedComparisons.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).

End RankedComparisons.
End TemplateConversionComparisonProgress.

Export TemplateConversionQueryResidual TemplateConversionSortProgress TemplateConversionSingletonProgress TemplateConversionRankProgress TemplateConversionApplicationProgress TemplateConversionCertificateRenameSize TemplateConversionNeutralProgress TemplateConversionComparisonProgress.
