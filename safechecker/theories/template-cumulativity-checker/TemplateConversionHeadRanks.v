From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse.
(* Distributed under the terms of the MIT license. *)
(** The certificate rank, head orders and reader plans.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTypeHeadShape] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversionSimulations PCUICSafeConversionHeadComparison TemplateConversion TemplateConversionFoundations TemplateConversionVerdicts TemplateCheckCompleteness.
From Stdlib Require ssreflect ssrbool.
From Equations Require Equations.
Module TemplateConversionTypeHeadShape.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Every certified weak-head type has a head supported by comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversionSimulations.TemplateConversionSpine PCUICSafeConversionHeadComparison.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Definition template_supported_type_head (t : Ast.term) : Prop :=
 match (AstUtils.decompose_app t).1 with
 | Ast.tSort _ | Ast.tInd _ _
 | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
 | _ => False
 end.

Definition template_supported_source_type_head (t : term) : Prop :=
 match head t with
 | tSort _ | tInd _ _ _
 | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
 | _ => False
 end.

Lemma template_supported_type_head_trans t :
 template_supported_source_type_head t -> template_supported_type_head (trans t).
Proof.
 unfold template_supported_source_type_head, template_supported_type_head, head.
 destruct (decompose_app t) as [h args] eqn:spine.
 rw (template_decompose_trans spine). cbn [fst].
 destruct h; cbn [template_origin_head trans AstUtils.decompose_app]; tauto.
Qed.

Lemma template_certified_neutral_type_head {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t :
 C.whne Σ Γ t -> template_supported_type_head (trans t).
Proof.
 intro neutral. apply template_supported_type_head_trans.
 change (match C.nj_whne Γ t with
   | C.nj_whne _ t => template_supported_source_type_head t | _ => True end).
 induction neutral; cbn; try exact I.
 - change (template_supported_source_type_head (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_supported_source_type_head in *. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
Qed.

Import PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICComputationalNormalCertification.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionVerdicts.TemplateConversionWhnfSimulation TemplateCheckCompleteness.

End TemplateConversionTypeHeadShape.

(** * [TemplateConversionHeadProgress] *)
From MetaRocq.PCUIC Require PCUICCases PCUICLiftSubst PCUICAlphaAdmissible PCUICSubstitution PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
From Stdlib Require Lia.
Module TemplateConversionHeadProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Forward weak-head evaluation with bounds on the actual recursive calls. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICSubstitution.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionSpine TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionTypeHeadShape TemplateCheckCompleteness TemplateConversionSimulations.TemplateConversionApplication TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionFoundations.TemplateConversionInference TemplateConversionSimulations.TemplateConversionTelescope.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Import PCUICCumulativitySpec.


Section TypedRecursiveHeads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations} (universes : template_universe_comparison).

(** For a typed application the declared relevance is the relevance of the
    recursive argument's type. No type of the argument is inferred. *)
Lemma template_typed_fix_relevance {Γ ds idx args T narg body a Targ r}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a) (argument : typing Σ Γ a.(aa_arg) Targ)
 (sorted : ∑ s, typing Σ Γ Targ (tSort s) × Box (isSortRel s r)) :
 template_fix_relevance (map template_erased_definition ds) idx = Some r.
Proof.
 destruct sorted as [s [sorted [relevance]]].
 rw (template_fix_relevance_typed wfΣ hInj hNorm typed unfolded selected argument sorted).
 now rw relevance.
Qed.

End TypedRecursiveHeads.

End TemplateConversionHeadProgress.

(** * [TemplateConversionLiteralReader] *)
From MetaRocq.Template Require TemplateBasicAst.
Module TemplateConversionLiteralReader.
End TemplateConversionLiteralReader.

(** * [TemplateConversionReaderPlan] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp PCUICInduction PCUICSize.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICNormalStructuralComplete.
From MetaRocq.SafeChecker Require PCUICNormalizationCompleteness PCUICCertifiedComparisonOrder.
Module TemplateConversionReaderPlan.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Finite normalization queries for the direct Template type reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionHeadProgress.
Import TemplateConversionLiteralReader TemplateConversionTypeHeadShape.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import PCUICInduction PCUICSize.
Module C := TypingCertificates.

Import PCUICNormalizationCompleteness.
Import PCUICNormalStructuralComplete.

Section Plans.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Record template_type_query (Γ : context) (A : term) (s : sort) : Type := {
 query_head : term;
 query_form : normal_form;
 query_reduction : C.deep_red_type Σ Γ A query_head s;
 query_normal : C.deep_type_whnf Σ Γ query_head query_form s
}.
Arguments query_head {Γ A s} _.
Arguments query_form {Γ A s} _.
Arguments query_reduction {Γ A s} _.
Arguments query_normal {Γ A s} _.
Lemma template_query_conversion {Γ A s} (q : template_type_query Γ A s) :
 convSpec0 typing Σ Γ  A q.(query_head) (tSort s).
Proof. destruct q as [H n reduction normal]. unfold C.deep_red_type in reduction. depelim reduction. assumption. Qed.

Lemma template_query_steps {Γ A s} (q : template_type_query Γ A s) :
 C.whred Σ Γ A q.(query_head).
Proof. destruct q as [H n reduction normal]. unfold C.deep_red_type in reduction. depelim reduction. assumption. Qed.

Lemma template_query_head_normal {Γ A s} (q : template_type_query Γ A s) :
 C.whnf Σ Γ q.(query_head).
Proof. exact (deep_type_red_whnf q.(query_reduction)). Qed.

Context (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).
Lemma template_query_of_typing Γ A s (typed : typing Σ Γ A (tSort s)) : template_type_query Γ A s.
Proof.
 destruct (certified_type_normalization wfΣ hNorm Γ A s typed) as [n cert].
 unfold C.deep_type in cert. depelim cert.
 exact {| query_head := A'; query_form := _; query_reduction := cert1; query_normal := cert2 |}.
Qed.

Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

End Plans.
Arguments query_head {cf gc Σ Γ A s} _.
Arguments query_form {cf gc Σ Γ A s} _.
Arguments query_reduction {cf gc Σ Γ A s} _.
Arguments query_normal {cf gc Σ Γ A s} _.

Import PCUICCertifiedComparisonOrder.
End TemplateConversionReaderPlan.

(** * [TemplateConversionHeadOrder] *)
From Stdlib Require Arith.Wf_nat.
From MetaRocq.SafeChecker Require PCUICSafeConversionView PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
Module TemplateConversionHeadOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** A reduction-height order for weak-head evaluation and forced subterms. *)
Import utils.
Import config.
Import PCUICAst PCUICSize PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICNormalComparisonInduction.
Import ssreflect ssrbool Lia Arith.Wf_nat.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Lengths.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Definition template_reduction_length_statement (j : C.normalization_judgment) : Type :=
 match j with C.nj_red _ _ _ => nat | _ => unit end.

Definition template_reduction_length j (cert : C.certified_derivation Σ j) :
 template_reduction_length_statement j.
Proof.
 induction cert; cbn [template_reduction_length_statement] in *; try exact tt.
 - exact 0.
 - exact (S IHcert2).
Defined.

Definition template_red_length {Γ t u} (red : C.whred Σ Γ t u) : nat :=
 template_reduction_length _ red.

Definition template_head_height_bound Γ t bound : Prop :=
 forall u (red : C.whred Σ Γ t u), template_red_length red <= bound.

Definition template_mapped_red_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => forall F : term -> term,
   (forall x y, C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) ->
   {mapped : C.whred Σ Γ (F t) (F u) & template_red_length mapped = template_red_length red}
 | _ => fun _ => unit
 end cert.

Lemma template_map_head_reduction j (cert : C.certified_derivation Σ j) :
 template_mapped_red_statement j cert.
Proof.
 induction cert; cbn [template_mapped_red_statement] in *; try exact tt.
 - intros F lift_step. exists (C.dn_red_refl Σ Γ (F t)). reflexivity.
 - intros F lift_step. destruct (IHcert2 F lift_step) as [tail length].
   exists (C.dn_red_step Σ Γ (F t) (F u) (F v) (lift_step _ _ cert1) tail).
   change (S (template_red_length tail) = S (template_red_length cert2)). now rw length.
Qed.

Lemma template_head_step_mkApps Γ f g args (step : C.whred1 Σ Γ f g) :
 C.whred1 Σ Γ (mkApps f args) (mkApps g args).
Proof.
 induction args as [|a args ih] in f, g, step |- *; [exact step|].
 cbn [mkApps]. apply ih. destruct a. now apply C.dn_step_app.
Qed.

Definition template_invariant_mapped_red_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => forall (P : term -> Type) (F : term -> term),
   P t ->
   (forall x y, P x -> C.whred1 Σ Γ x y -> P y) ->
   (forall x y, P x -> C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) ->
   {mapped : C.whred Σ Γ (F t) (F u) & template_red_length mapped = template_red_length red}
 | _ => fun _ => unit
 end cert.

Lemma template_map_invariant_head_reduction j (cert : C.certified_derivation Σ j) :
 template_invariant_mapped_red_statement j cert.
Proof.
 induction cert; cbn [template_invariant_mapped_red_statement] in *; try exact tt.
 - intros P F invariant preserve lift_step. exists (C.dn_red_refl Σ Γ (F t)). reflexivity.
 - intros P F invariant preserve lift_step.
   destruct (IHcert2 P F (preserve _ _ invariant cert1) preserve lift_step) as [tail length].
   exists (C.dn_red_step Σ Γ (F t) (F u) (F v) (lift_step _ _ invariant cert1) tail).
   change (S (template_red_length tail) = S (template_red_length cert2)). now rw length.
Qed.

Context (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).

Definition template_normal_trace_bound_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => C.whnf Σ Γ u ->
   template_head_height_bound Γ t (template_red_length red)
 | _ => fun _ => unit
 end cert.

Theorem template_normal_trace_bounds_reductions j (cert : C.certified_derivation Σ j) :
 template_normal_trace_bound_statement j cert.
Proof.
 induction cert; cbn [template_normal_trace_bound_statement] in *; try exact tt.
 - intros stopped u red. depelim red.
   + change (0 <= 0). lia.
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped red1).
 - intros stopped w red. depelim red.
   + change (0 <= S (template_red_length cert2)). lia.
   + pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ cert1 red1) as same.
     subst u0.
     pose proof (IHcert2 stopped _ red2) as smaller.
     change (S (template_red_length red2) <= S (template_red_length cert2)). lia.
Qed.
End Lengths.

Import PCUICSafeConversionView.


Import PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
Import PCUICComputationalNormalCertification.

Section TypedCalls.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_head_step_preserves_typing {Γ t u A}
 (typed : typing Σ Γ t A) (step : C.whred1 Σ Γ t u) : typing Σ Γ u A.
Proof.
 pose proof (computed := certified_head_derivation_computation wfΣ hNorm hInj hHeads
   (certified_type_computation wfΣ hNorm hInj hHeads hComparison)
   (certified_args_computation wfΣ hNorm hInj hHeads hComparison) _ step A typed).
 exact (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads computed typed).1.
Qed.

End TypedCalls.

Import TemplateConversionReaderPlan.
End TemplateConversionHeadOrder.

(** * [TemplateConversionRank] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalForms.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
Module TemplateConversionRank.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** * One rank for the direct checker's recursive calls

    A call is ranked by the normalization certificates it follows: a head
    evaluation by a certified reduction of its term and a certificate of the
    weak-head normal form it reaches, and type and value comparisons by
    their operands' deep certificates. Every call head evaluation makes is
    then ranked by a piece of its caller's certificates. A reduct keeps the rest of the
    reduction, a guard keeps the two type certificates its step or its stuck
    form carries, and a forced subterm keeps the steps its frame lifts.

    A forced subterm's certificate can be as large as its frame's (a
    fixpoint head under its spine is as stuck as the spine), so the rank is
    lexicographic: certificate size first, then the size of the syntax. *)
Import utils.
Import config.
Import PCUICAst PCUICAstUtils PCUICSize PCUICTyping PCUICGlobalEnv.
Import PCUICNormalForms PCUICNormalCertificate PCUICNormalSound.
Import PCUICCumulativitySpec PCUICAnnotatedCumulTyping.
Import PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
Import PCUICCertifiedComparisonOrder PCUICFixArgumentRelevance TemplateConversionHeadOrder.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** A spine is its head or an application, so it is no other node. *)
Lemma mkApps_shape f args : (mkApps f args = f) + (isApp (mkApps f args) = true).
Proof.
  induction args as [|a args ih] in f |- *; [now left|right].
  cbn [mkApps]. destruct (ih (mkApp a f)) as [same|app]; [now rw same|exact app].
Qed.

Ltac spine_absurd :=
  match goal with
  | h : ?t = mkApps ?f ?args |- _ =>
    let copy := fresh in pose proof h as copy;
    destruct (mkApps_shape f args) as [same|app];
    [rw same in copy; discriminate copy|rw -copy in app; cbn in app; discriminate app]
  | h : mkApps ?f ?args = ?t |- _ =>
    let copy := fresh in pose proof h as copy;
    destruct (mkApps_shape f args) as [same|app];
    [rw same in copy; discriminate copy|rw copy in app; cbn in app; discriminate app]
  end.

Section Rank.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma certified_derivation_size_positive j (cert : C.certified_derivation Σ j) :
  0 < certified_derivation_size j cert.
Proof. destruct cert; apply Nat.lt_0_succ. Qed.

Lemma size_red_refl Γ t : csize (C.dn_red_refl Σ Γ t) = 1.
Proof. reflexivity. Qed.
Lemma size_red_step Γ t u v (step : C.whred1 Σ Γ t u) (rest : C.whred Σ Γ u v) :
  csize (C.dn_red_step Σ Γ t u v step rest) = S (csize step + csize rest).
Proof. reflexivity. Qed.
Lemma size_whnf_ne Γ t (neutral : C.whne Σ Γ t) : csize (C.dn_whnf_ne Σ Γ t neutral) = S (csize neutral).
Proof. reflexivity. Qed.
Lemma size_step_case Γ ci p c c' brs T md id declared relevant typed (inner : C.whred1 Σ Γ c c') :
  csize (C.dn_step_case Σ Γ ci p c c' brs T md id declared relevant typed inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_case Γ ci p c brs T md id declared relevant typed (inner : C.whne Σ Γ c) :
  csize (C.dn_whne_case Σ Γ ci p c brs T md id declared relevant typed inner) = S (csize inner).
Proof. reflexivity. Qed.

(** A head evaluation: a certified reduction of [t] to a certified weak-head
    normal form. *)
Record template_head_task Γ t : Type := {
  head_task_end : term;
  head_task_red : C.whred Σ Γ t head_task_end;
  head_task_stop : C.whnf Σ Γ head_task_end }.
Arguments head_task_end {Γ t} _.
Arguments head_task_red {Γ t} _.
Arguments head_task_stop {Γ t} _.

Definition template_head_task_size {Γ t} (h : template_head_task Γ t) : nat :=
  csize h.(head_task_red) + csize h.(head_task_stop).

(** A comparison of two types at one sort, by their deep certificates. *)
Record template_type_task Γ A B s : Type := {
  type_task_left_form : normal_form;
  type_task_right_form : normal_form;
  type_task_left : C.deep_type Σ Γ A type_task_left_form s;
  type_task_right : C.deep_type Σ Γ B type_task_right_form s }.
Arguments type_task_left_form {Γ A B s} _.
Arguments type_task_right_form {Γ A B s} _.
Arguments type_task_left {Γ A B s} _.
Arguments type_task_right {Γ A B s} _.

Definition template_type_task_size {Γ A B s} (h : template_type_task Γ A B s) : nat :=
  csize h.(type_task_left) + csize h.(type_task_right).

(** Value comparison retains the normalizations of both subjects. Their
    type forms need not be syntactically the same: the comparison rules
    transport typing after accepting the preceding dependent components. *)
Record template_value_task Γ t u A s : Type := {
  value_task_left_form : normal_form;
  value_task_right_form : normal_form;
  value_task_left_type_form : normal_form;
  value_task_right_type_form : normal_form;
  value_task_left : C.deep_normal Σ Γ t value_task_left_form A value_task_left_type_form s;
  value_task_right : C.deep_normal Σ Γ u value_task_right_form A value_task_right_type_form s }.
Arguments value_task_left {Γ t u A s} _.
Arguments value_task_right {Γ t u A s} _.

Definition template_value_task_size {Γ t u A s} (h : template_value_task Γ t u A s) : nat :=
  csize h.(value_task_left) + csize h.(value_task_right).

Inductive template_task : Type :=
| task_head Γ t (h : template_head_task Γ t)
| task_types Γ A B s (h : template_type_task Γ A B s)
| task_values Γ t u A s (h : template_value_task Γ t u A s).

Definition template_task_certificate (x : template_task) : nat :=
  match x with
  | task_head _ _ h => template_head_task_size h
  | task_types _ _ _ _ h => template_type_task_size h
  | task_values _ _ _ _ _ h => template_value_task_size h
  end.

Definition template_task_syntax (x : template_task) : nat :=
  match x with
  | task_head _ t _ => size t
  | task_types _ A B _ _ => size A + size B
  | task_values _ t u A _ _ => size A + size t + size u
  end.

Definition template_task_lt (child parent : template_task) : Prop :=
  template_task_certificate child < template_task_certificate parent \/
  (template_task_certificate child = template_task_certificate parent /\
   template_task_syntax child < template_task_syntax parent).

(** Evaluation continues with the reduct, ranked by the rest of the
    reduction. *)
Lemma template_head_reduct_smaller Γ t u w (step : C.whred1 Σ Γ t u)
  (rest : C.whred Σ Γ u w) (stop : C.whnf Σ Γ w) :
  template_task_lt
    (task_head Γ u {| head_task_end := w; head_task_red := rest; head_task_stop := stop |})
    (task_head Γ t {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w step rest; head_task_stop := stop |}).
Proof.
  left. unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw size_red_step.
  pose proof (certified_derivation_size_positive _ step). lia.
Qed.

(** ** Head queries made by type comparison

    Type comparison first exposes its operands. Keep the head trace already
    stored by [dn_type_red]; asking normalization for a new trace would lose
    the size bound needed by the joint induction. *)
Definition template_retained_type_head_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red_type Γ A _ _ => fun cert =>
      ∑ head : template_head_task Γ A, template_head_task_size head < csize cert
  | C.nj_type Γ A _ _ => fun cert =>
      ∑ head : template_head_task Γ A, template_head_task_size head < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_type_head j (cert : C.certified_derivation Σ j) :
  template_retained_type_head_statement j cert.
Proof.
  induction cert; cbn [template_retained_type_head_statement] in *; try exact tt.
  - exists {| head_task_end := A'; head_task_red := cert1; head_task_stop := cert2 |}.
    unfold template_head_task_size. cbn [head_task_red head_task_stop].
    change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2)). lia.
  - destruct IHcert1 as [head smaller]. exists head.
    change (template_head_task_size head < S (csize cert1 + csize cert2)). lia.
Qed.

(** A relevant value normalization stores two head traces: one for its
    type, one for its subject. Both are retained, so neither call needs a
    fresh normalization witness. Proof values are accepted before head
    evaluation and do not require either trace. *)
Definition template_retained_value_heads_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red_term Γ t _ _ _ => fun cert =>
      ∑ head : template_head_task Γ t, template_head_task_size head < csize cert
  | C.nj_normal Γ t _ A _ s => fun cert => Sort.is_sprop s = false ->
      (∑ head : template_head_task Γ A, template_head_task_size head < csize cert) *
      (∑ head : template_head_task Γ t, template_head_task_size head < csize cert)
  | _ => fun _ => unit
  end cert.

Lemma template_retained_value_heads j (cert : C.certified_derivation Σ j) :
  template_retained_value_heads_statement j cert.
Proof.
  induction cert; cbn [template_retained_value_heads_statement] in *; try exact tt.
  - exists {| head_task_end := t'; head_task_red := cert1; head_task_stop := cert2 |}.
    unfold template_head_task_size. cbn [head_task_red head_task_stop].
    change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2)). lia.
  - intros nonproof.
    destruct (template_retained_type_head _ cert1) as [type_head type_smaller].
    destruct IHcert2 as [term_head term_smaller].
    split; [exists type_head|exists term_head].
    + change (template_head_task_size type_head < S (csize cert1 + csize cert2 + csize cert3)). lia.
    + change (template_head_task_size term_head < S (csize cert1 + csize cert2 + csize cert3)). lia.
  - intros nonproof. discriminate nonproof.
Qed.

(** ** Forced subterms

    A frame forces its hole when each of its steps is a step of the hole, or
    happens once the hole is in weak-head normal form, and when its stuck
    forms are stuck because the hole is. *)
(** A step under a frame either happens in the hole or finds the hole already
    stuck; the stuck certificate is then ranked by the step that consumed it. *)
Definition template_frame_steps Γ (F : term -> term) (P : term -> Type) : Type :=
  forall x y, P x -> forall step : C.whred1 Σ Γ (F x) y,
    (∑ x' (inner : C.whred1 Σ Γ x x'), (y = F x') * P x' * (csize inner <= csize step)) +
    (∑ stop : C.whnf Σ Γ x, csize stop <= S (csize step)).

Definition template_frame_stops Γ (F : term -> term) (P : term -> Type) : Type :=
  forall x, P x -> forall stop : C.whnf Σ Γ (F x), ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop.

Definition template_forced_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t w => fun red => forall F P, template_frame_steps Γ F P -> template_frame_stops Γ F P ->
      forall x, P x -> t = F x -> forall stop : C.whnf Σ Γ w,
      ∑ inner : template_head_task Γ x, template_head_task_size inner <= csize red + csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_forced_reduction j (cert : C.certified_derivation Σ j) :
  template_forced_statement j cert.
Proof.
  induction cert; cbn [template_forced_statement] in *; try exact tt.
  - intros F P steps stops x invariant -> stop.
    destruct (stops x invariant stop) as [inner smaller].
    exists {| head_task_end := x; head_task_red := C.dn_red_refl Σ Γ x; head_task_stop := inner |}.
    unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw !size_red_refl. lia.
  - intros F P steps stops x invariant -> stop.
    destruct (steps x u invariant cert1) as [[x' [inner [[-> invariant'] smaller]]]|[inner small]].
    + destruct (IHcert2 F P steps stops x' invariant' eq_refl stop) as [rest bounded].
      exists {| head_task_end := rest.(head_task_end);
        head_task_red := C.dn_red_step Σ Γ x x' _ inner rest.(head_task_red);
        head_task_stop := rest.(head_task_stop) |}.
      unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size in *; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right] in *. rw !size_red_step. lia.
    + exists {| head_task_end := x; head_task_red := C.dn_red_refl Σ Γ x; head_task_stop := inner |}.
      unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw !size_red_refl !size_red_step.
      pose proof (certified_derivation_size_positive _ cert1).
      pose proof (certified_derivation_size_positive _ cert2).
      pose proof (certified_derivation_size_positive _ stop). lia.
Qed.

Theorem template_forced_subterm_smaller Γ F P x (steps : template_frame_steps Γ F P)
  (stops : template_frame_stops Γ F P) (invariant : P x) (syntax : size x < size (F x))
  (parent : template_head_task Γ (F x)) :
  ∑ inner : template_head_task Γ x, template_task_lt (task_head Γ x inner) (task_head Γ (F x) parent).
Proof.
  destruct parent as [w red stop].
  destruct (template_forced_reduction _ red F P steps stops x invariant eq_refl stop) as [inner bounded].
  exists inner.
  destruct (Nat.lt_ge_cases (template_head_task_size inner) (csize red + csize stop)) as [less|more].
  - left. exact less.
  - right. split; [|exact syntax].
    change (template_head_task_size inner = csize red + csize stop)%nat. lia.
Qed.

(** *** The scrutinee of a relevant match *)

Lemma template_same_inductive (wfΣ : wf Σ) {ind md id md' id'}
  (declared : declared_inductive Σ ind md id) (declared' : declared_inductive Σ ind md' id') :
  id' = id.
Proof.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as first.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared') as second.
  now destruct (declared_inductive_inj first second).
Qed.

Lemma template_irrelevant_case_relevant (wfΣ : wf Σ) {Γ ci p c brs md id}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
  (d : C.irrelevant_case_data Σ Γ ci p c brs) : False.
Proof.
  pose proof (template_same_inductive wfΣ declared d.(C.ic_declared)) as same.
  pose proof d.(C.ic_relevance) as irrelevant. rw same relevant in irrelevant. discriminate.
Qed.

Section CaseFrame.
Context (wfΣ : wf Σ) {Γ : context} {ci : case_info} {p : predicate term} {brs : list (branch term)}
  {md : mutual_inductive_body} {id : one_inductive_body}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant).

Lemma template_case_frame_steps : template_frame_steps Γ (fun c => tCase ci p c brs) (fun _ => True).
Proof.
  intros x y _ step. depelim step.
  all: try solve [exfalso; spine_absurd].
  - right. exists (C.dn_whnf_construct Σ Γ _ k u args). change (1 <= 2)%nat. lia.
  - exfalso. exact (template_irrelevant_case_relevant wfΣ declared relevant d).
  - left. match goal with inner : C.certified_derivation Σ (C.nj_step _ _ ?x') |- _ =>
      exists x', inner end.
    split; [split; [reflexivity|exact I]|]. rw size_step_case. lia.
Qed.

Lemma template_case_frame_stops : template_frame_stops Γ (fun c => tCase ci p c brs) (fun _ => True).
Proof.
  intros x _ stop. depelim stop.
  all: try solve [exfalso; spine_absurd].
  depelim stop.
  all: try solve [exfalso; spine_absurd].
  - exists (C.dn_whnf_ne Σ Γ x stop). rw !size_whnf_ne size_whne_case. lia.
  - exfalso. exact (template_irrelevant_case_relevant wfΣ declared relevant d).
  - exfalso. pose proof (template_same_inductive wfΣ declared d) as same. subst. congruence.
Qed.
End CaseFrame.

Corollary template_case_scrutinee_smaller (wfΣ : wf Σ) {Γ ci p c brs md id}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
  (parent : template_head_task Γ (tCase ci p c brs)) :
  ∑ inner : template_head_task Γ c,
    template_task_lt (task_head Γ c inner) (task_head Γ (tCase ci p c brs) parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => tCase ci p c brs) (fun _ => True) c
    (template_case_frame_steps wfΣ declared relevant) (template_case_frame_stops wfΣ declared relevant) I).
  cbn. lia.
Qed.

(** *** The scrutinee of a projection *)

Lemma size_step_proj Γ p u pars s c c' (inner : C.whred1 Σ Γ c c') :
  csize (C.dn_step_proj Σ Γ p u pars s c c' inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_proj Γ p u pars s c (inner : C.whne Σ Γ c) :
  csize (C.dn_whne_proj Σ Γ p u pars s c inner) = S (csize inner).
Proof. reflexivity. Qed.

Lemma template_projection_frame_steps Γ p u pars s :
  template_frame_steps Γ (fun c => tProj p u pars s c) (fun _ => True).
Proof.
  intros x y _ step. depelim step.
  all: try solve [exfalso; spine_absurd].
  - right. exists (C.dn_whnf_cofix_app Σ Γ mfix idx args). change (1 <= 2)%nat. lia.
  - right. exists (C.dn_whnf_construct Σ Γ _ 0 u' args). change (1 <= 2)%nat. lia.
  - left. match goal with inner : C.certified_derivation Σ (C.nj_step _ _ ?x') |- _ =>
      exists x', inner end.
    split; [split; [reflexivity|exact I]|]. rw size_step_proj. lia.
Qed.

Lemma template_projection_frame_stops Γ p u pars s :
  template_frame_stops Γ (fun c => tProj p u pars s c) (fun _ => True).
Proof.
  intros x _ stop. depelim stop.
  all: try solve [exfalso; spine_absurd].
  depelim stop.
  all: try solve [exfalso; spine_absurd].
  exists (C.dn_whnf_ne Σ Γ x stop). rw !size_whnf_ne size_whne_proj. lia.
Qed.

Corollary template_projection_scrutinee_smaller {Γ p u pars s c}
  (parent : template_head_task Γ (tProj p u pars s c)) :
  ∑ inner : template_head_task Γ c,
    template_task_lt (task_head Γ c inner) (task_head Γ (tProj p u pars s c) parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => tProj p u pars s c) (fun _ => True) c
    (template_projection_frame_steps Γ p u pars s) (template_projection_frame_stops Γ p u pars s) I).
  cbn. lia.
Qed.

(** *** The function under an arity lift *)

(** The only step of an arity lift is a step of the lifted function, and the
    lift is a weak head normal form exactly when that function is one. *)
Lemma template_lift_frame_steps Γ T s' :
  template_frame_steps Γ (fun f => tUpA T s' f) (fun _ => True).
Proof.
  intros x y _ step. depelim step.
  all: try solve [exfalso; spine_absurd].
  left. match goal with inner : C.certified_derivation Σ (C.nj_step _ _ ?x') |- _ =>
    exists x', inner end.
  split; [split; [reflexivity|exact I]|].
  match goal with |- (csize ?inner <= _)%nat => change (csize inner <= S (csize inner))%nat end. lia.
Qed.

Lemma template_lift_frame_stops Γ T s' :
  template_frame_stops Γ (fun f => tUpA T s' f) (fun _ => True).
Proof.
  intros x _ stop. depelim stop.
  all: try solve [exfalso; spine_absurd].
  all: try solve [match goal with ne : C.certified_derivation _ (C.nj_whne _ _) |- _ =>
    exfalso; depelim ne; spine_absurd end].
  match goal with inner : C.certified_derivation Σ (C.nj_whnf _ x) |- _ => exists inner;
    match goal with |- (csize inner <= _)%nat => change (csize inner <= S (csize inner))%nat end end. lia.
Qed.

Lemma spine_snoc_inv h args na sA sB A B x a (napp : isApp h = false)
  (same : mkApps h args = tApp na sA sB A B x a) :
  ∑ args', (args = args' ++ [mk_app_annot na sA sB A B a]) × (x = mkApps h args').
Proof.
  destruct args as [|b args _] using rev_ind.
  - cbn in same. subst h. discriminate napp.
  - rw mkApps_app in same. cbn in same. unfold mkApp in same. noconf same.
    exists args. split; [|reflexivity]. destruct b; cbn in *; now subst.
Qed.

Lemma template_short_fix_whnf Γ mfix idx args narg fn
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (short : #|args| <= narg) :
  ∑ stop : C.whnf Σ Γ (mkApps (tFix mfix idx) args), csize stop <= 2.
Proof.
  unshelve eexists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_short Σ Γ mfix idx args narg fn unfolded _)).
  - apply nth_error_None. rw length_map. exact short.
  - change (2 <= 2)%nat. lia.
Qed.

(** A quotient constant applied to fewer nodes than its reductions match on
    is neutral, with one constructor per node: the function of an eliminator
    stuck on its matched node is ranked below the rule consuming it. *)
Lemma template_eliminator_spine_whne (wfΣ : wf Σ) Γ c u decl k args
  (d : declared_constant Σ c decl) (hk : decl.(cst_quot) = Some k)
  (short : match k with QuotLift => #|args| <= 5 | QuotInd => #|args| <= 4 | _ => True end) :
  ∑ stuck : C.whne Σ Γ (mkApps (tConst c u) args), csize stuck <= S #|args|.
Proof.
  induction args as [|x args IH] using rev_ind.
  - exists (C.dn_whne_const Σ Γ c u decl d (PCUICNormalComplete.quot_constant_body wfΣ d hk)).
    change (1 <= 1)%nat. lia.
  - destruct IH as [inner small].
    { destruct k; cbn in *; rw ?length_app in short; cbn in short; lia. }
    assert (nonfix : PCUICNormalSyntax.isFixApp (mkApps (tConst c u) args) = false).
    { unfold PCUICNormalSyntax.isFixApp. rw head_mkApps. reflexivity. }
    assert (plain : PCUICNormalSyntax.quot_eliminator_headb Σ (mkApps (tConst c u) args) = false).
    { unfold PCUICNormalSyntax.quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
      rw (PCUICNormalComplete.quot_kind_of_declared wfΣ d) hk.
      destruct k; [reflexivity|reflexivity| |]; rw length_app in short; cbn in short;
        apply Nat.eqb_neq; lia. }
    rw mkApps_app. cbn. unfold mkApp.
    exists (C.dn_whne_app Σ Γ _ _ _ _ _ _ _ inner nonfix plain).
    change (S (csize inner) <= S #|args ++ [x]|)%nat. rw length_app. cbn. lia.
Qed.

Lemma template_eliminator_spine_whnf (wfΣ : wf Σ) Γ c u decl k args
  (d : declared_constant Σ c decl) (hk : decl.(cst_quot) = Some k)
  (short : match k with QuotLift => #|args| <= 5 | QuotInd => #|args| <= 4 | _ => True end) :
  ∑ stop : C.whnf Σ Γ (mkApps (tConst c u) args), csize stop <= S (S #|args|).
Proof.
  destruct (template_eliminator_spine_whne wfΣ Γ c u decl k args d hk short) as [stuck small].
  exists (C.dn_whnf_ne Σ Γ _ stuck). rw size_whnf_ne. lia.
Qed.

Definition template_application_step_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t y => fun step => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      (∑ x' (inner : C.whred1 Σ Γ x x'), (y = tApp na sA sB A B x' a) * (csize inner <= csize step)) +
      (∑ stop : C.whnf Σ Γ x, csize stop <= S (csize step))
  | _ => fun _ => unit
  end cert.

Lemma template_application_step (wfΣ : wf Σ) j (cert : C.certified_derivation Σ j) :
  template_application_step_statement j cert.
Proof.
  destruct cert; cbn [template_application_step_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - noconf same. right. exists (C.dn_whnf_lambda Σ Γ na' sA' sB' A' B' b). change (1 <= 2)%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + left. exists (mkApps fn args').
      pose proof t as typed. rw mkApps_app in typed. cbn [mkApps mkApp] in typed.
      destruct (inversion_App_parts typed) as [_ [_ [function _]]].
      unshelve eexists (C.dn_fix Σ Γ mfix idx args' narg fn a Targ _ function e _ _ t0 i).
      * unfold is_constructor in *. rw map_app nth_error_app1 in e0; [now rw length_map|exact e0].
      * rw nth_error_app1 in e1; [exact inside|exact e1].
      * split; [now rw mkApps_app|]. change (1 <= 1)%nat. lia.
    + right. destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small].
      { apply nth_error_Some_length in e1. rw length_app in e1. cbn in e1. lia. }
      exists inner. change (csize inner <= 2)%nat. exact small.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [shape ->]].
    destruct suffix as [|b suffix _] using rev_ind.
    + apply app_inj_tail in shape as [<- _].
      right. destruct (template_short_fix_whnf Γ mfix idx pre narg fn e ltac:(lia)) as [inner small].
      exists inner. change (csize inner <= S (S (csize cert)))%nat. lia.
    + rw app_comm_cons app_assoc in shape. apply app_inj_tail in shape as [<- ->].
      left. eexists _, (C.dn_fix_arg Σ Γ mfix idx pre a suffix a' narg fn Targ e e0 t i cert).
      split; [|change (S (csize cert) <= S (csize cert))%nat; lia].
      now rw app_comm_cons app_assoc mkApps_app.
  - cbn in same. try unfold mkApp in same. noconf same. right.
    destruct (template_eliminator_spine_whnf wfΣ Γ lift u decl QuotLift [n1; n2; n3; n4; n5]
      ltac:(eassumption) ltac:(eassumption) (le_n 5)) as [stop small].
    exists stop. change (csize stop <= S 8)%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
  - cbn in same. try unfold mkApp in same. noconf same. right.
    destruct (template_eliminator_spine_whnf wfΣ Γ lift u decl QuotLift [n1; n2; n3; n4; n5]
      ltac:(eassumption) ltac:(eassumption) (le_n 5)) as [stop small].
    exists stop. change (csize stop <= S (S (7 + csize cert)))%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
  - cbn in same. try unfold mkApp in same. noconf same. right.
    destruct (template_eliminator_spine_whnf wfΣ Γ ind u decl QuotInd [n1; n2; n3; n4]
      ltac:(eassumption) ltac:(eassumption) (le_n 4)) as [stop small].
    exists stop. change (csize stop <= S 7)%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
  - cbn in same. try unfold mkApp in same. noconf same. right.
    destruct (template_eliminator_spine_whnf wfΣ Γ ind u decl QuotInd [n1; n2; n3; n4]
      ltac:(eassumption) ltac:(eassumption) (le_n 4)) as [stop small].
    exists stop. change (csize stop <= S (S (6 + csize cert)))%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
  - noconf same. left. exists f', cert. split; [reflexivity|]. change (csize cert <= S (csize cert))%nat. lia.
  - (* The lazy push of an applied arity lift (TO_REVIEW note 94): its
       premise certifies the lifted function, hence the lift. *)
    noconf same. right. exists (C.dn_whnf_upA Σ Γ _ s' f cert).
    change (S (csize cert) <= S (S (csize cert)))%nat. lia.
Qed.

Lemma template_application_frame_steps (wfΣ : wf Σ) Γ na sA sB A B a :
  template_frame_steps Γ (fun f => tApp na sA sB A B f a) (fun _ => True).
Proof.
  intros x y _ step.
  destruct (template_application_step wfΣ _ step na sA sB A B x a eq_refl) as [[x' [inner [same small]]]|done].
  - left. exists x', inner. exact (same, I, small).
  - now right.
Qed.

Definition template_application_stop_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Γ t => fun stuck => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= S (csize stuck)
  | _ => fun _ => unit
  end cert.

Lemma template_application_stuck (wfΣ : wf Σ) j (cert : C.certified_derivation Σ j) :
  template_application_stop_statement j cert.
Proof.
  destruct cert; cbn [template_application_stop_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - noconf same. exists (C.dn_whnf_ne Σ Γ f cert).
    change (S (csize cert) <= S (S (csize cert)))%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small].
    + pose proof e0 as none. apply nth_error_None in none. rw length_map length_app in none. cbn in none. lia.
    + exists inner. change (csize inner <= 2)%nat. exact small.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + pose proof e0 as found. rw map_app nth_error_app1 in found; [now rw length_map|].
      exists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_stuck Σ Γ mfix idx args' narg fn a e found cert)).
      change (S (S (csize cert)) <= S (S (csize cert)))%nat. lia.
    + destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small]; [lia|].
      exists inner. pose proof (certified_derivation_size_positive _ cert).
      change (csize inner <= S (S (csize cert)))%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + pose proof e0 as found. rw nth_error_app1 in found; [exact inside|].
      exists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_irrel Σ Γ mfix idx args' narg fn a Targ e found t i)).
      change (2 <= 2)%nat. lia.
    + destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small]; [lia|].
      exists inner. change (csize inner <= 2)%nat. exact small.
  - cbn in same. try unfold mkApp in same. noconf same.
    destruct (template_eliminator_spine_whnf wfΣ Γ lift u decl QuotLift [n1; n2; n3; n4; n5]
      ltac:(eassumption) ltac:(eassumption) (le_n 5)) as [inner small].
    exists inner. change (csize inner <= S (S (7 + csize cert)))%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
  - cbn in same. try unfold mkApp in same. noconf same.
    destruct (template_eliminator_spine_whnf wfΣ Γ lift u decl QuotLift [n1; n2; n3; n4; n5]
      ltac:(eassumption) ltac:(eassumption) (le_n 5)) as [inner small].
    exists inner. change (csize inner <= S 8)%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
  - cbn in same. try unfold mkApp in same. noconf same.
    destruct (template_eliminator_spine_whnf wfΣ Γ ind u decl QuotInd [n1; n2; n3; n4]
      ltac:(eassumption) ltac:(eassumption) (le_n 4)) as [inner small].
    exists inner. change (csize inner <= S (S (6 + csize cert)))%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
  - cbn in same. try unfold mkApp in same. noconf same.
    destruct (template_eliminator_spine_whnf wfΣ Γ ind u decl QuotInd [n1; n2; n3; n4]
      ltac:(eassumption) ltac:(eassumption) (le_n 4)) as [inner small].
    exists inner. change (csize inner <= S 7)%nat. cbn in small. refine (Nat.le_trans _ _ _ small _). lia.
Qed.

Definition template_application_whnf_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whnf Γ t => fun stop => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_application_whnf (wfΣ : wf Σ) j (cert : C.certified_derivation Σ j) :
  template_application_whnf_statement j cert.
Proof.
  destruct cert; cbn [template_application_whnf_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - subst t. destruct (template_application_stuck wfΣ _ cert na0 sA0 sB0 A0 B0 x a0 eq_refl) as [inner small].
    exists inner. rw size_whnf_ne. exact small.
  - destruct (spine_snoc_inv (tCoFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    exists (C.dn_whnf_cofix_app Σ Γ mfix idx args'). change (1 <= 1)%nat. lia.
Qed.

Lemma template_application_frame_stops (wfΣ : wf Σ) Γ na sA sB A B a :
  template_frame_stops Γ (fun f => tApp na sA sB A B f a) (fun _ => True).
Proof. intros x _ stop. exact (template_application_whnf wfΣ _ stop na sA sB A B x a eq_refl). Qed.

Lemma size_transport_red Γ t t' w (same : t = t') (red : C.whred Σ Γ t w) :
  csize (eq_rect t (fun t => C.whred Σ Γ t w) red t' same) = csize red.
Proof. now destruct same. Qed.

(** The function of an application, and by iteration the head of a spine,
    is ranked by its caller's certificates. *)
Lemma template_spine_head_bound (wfΣ : wf Σ) Γ h args (parent : template_head_task Γ (mkApps h args)) :
  ∑ inner : template_head_task Γ h, template_head_task_size inner <= template_head_task_size parent.
Proof.
  revert parent. induction args as [|b args ih] using rev_ind; intro parent.
  - exists parent. apply le_n.
  - destruct parent as [w red stop].
    pose (red' := eq_rect _ (fun t => C.whred Σ Γ t w) red _ (mkApps_app h args [b])).
    destruct (template_forced_reduction _ red' _ (fun _ => True)
      (template_application_frame_steps wfΣ Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (template_application_frame_stops wfΣ Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (mkApps h args) I eq_refl stop) as [shorter bounded].
    destruct (ih shorter) as [inner smaller].
    exists inner. unfold template_head_task_size in *. cbn [head_task_red head_task_stop head_task_end] in *.
    pose proof (size_transport_red Γ _ _ w (mkApps_app h args [b]) red) as same.
    fold red' in same. lia.
Qed.

Corollary template_spine_head_smaller (wfΣ : wf Σ) Γ h args (nonempty : args <> [])
  (parent : template_head_task Γ (mkApps h args)) :
  ∑ inner : template_head_task Γ h,
    template_task_lt (task_head Γ h inner) (task_head Γ (mkApps h args) parent).
Proof.
  destruct (template_spine_head_bound wfΣ Γ h args parent) as [inner bounded].
  exists inner.
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax]. rw size_mkApps. destruct args; [contradiction|]. cbn. lia.
Qed.
End Rank.

(** *** The recursive argument of a fixpoint

    A relevant recursive argument stays relevant along its reduction, which
    is what keeps the spine from being stuck on an irrelevant argument
    instead. *)
Section FixArgument.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_relevant_argument Γ x : Type :=
  ∑ T, typing Σ Γ x T * is_relevant typing Σ Γ T.

Lemma template_relevant_not_irrelevant {Γ x T} (relevant : template_relevant_argument Γ x)
  (typed : typing Σ Γ x T) (irrelevant : is_irrelevant typing Σ Γ T) : False.
Proof.
  destruct relevant as [U [typedU [s [sortedU [relevantU]]]]].
  destruct irrelevant as [s' [sortedT [irrelevantT]]].
  pose proof (PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj
    (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typedU typed) sortedU sortedT) as same.
  cbn in *. congruence.
Qed.

Lemma template_relevant_argument_step {Γ x x'} (relevant : template_relevant_argument Γ x)
  (step : C.whred1 Σ Γ x x') : template_relevant_argument Γ x'.
Proof.
  destruct relevant as [T [typed rel]]. exists T. split; [|exact rel].
  exact (template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step).
Qed.

Context {Γ : context} {mfix : mfixpoint} {idx narg : nat} {fn : term} {pre : list app_annot}
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (length_pre : #|pre| = narg).

Lemma template_short_spine_whnf : C.whnf Σ Γ (mkApps (tFix mfix idx) pre).
Proof.
  apply C.dn_whnf_ne. apply (C.dn_whne_fix_short Σ Γ mfix idx pre narg fn unfolded).
  apply nth_error_None. rw length_map. lia.
Qed.

Lemma template_fix_spine_inv mfix' idx' args na sA sB A B x
  (same : mkApps (tFix mfix' idx') args = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x) :
  (mfix' = mfix) * (idx' = idx) * (args = pre ++ [mk_app_annot na sA sB A B x]).
Proof.
  destruct (spine_snoc_inv (tFix mfix' idx') _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> heads]].
  destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head ->]. noconf head. now split.
Qed.

Definition template_fix_argument_step_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Δ t y => fun step => Δ = Γ -> forall na sA sB A B x,
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      (∑ x' (inner : C.whred1 Σ Γ x x'),
        (y = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x') * (csize inner <= csize step)) +
      (∑ stop : C.whnf Σ Γ x, csize stop <= S (csize step))
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_step j (cert : C.certified_derivation Σ j) :
  template_fix_argument_step_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_step_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x same; try discriminate same.
  all: try match type of same with mkApps (tConst _ _) _ = _ =>
    exfalso; apply (f_equal head) in same; cbn in same;
    rw (head_tapp (mk_app_annot na0 sA0 sB0 A0 B0 x) (mkApps (tFix mfix idx) pre)) head_mkApps in same;
    cbn in same; discriminate same end.
  - noconf same. exfalso. symmetry in H. spine_absurd.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. unfold is_constructor in found.
    rw map_app nth_error_app2 in found; [rw length_map; lia|].
    rw length_map -length_pre Nat.sub_diag in found. cbn in found.
    revert found. destruct x; cbn; try discriminate; intros _.
    right. exists (C.dn_whnf_construct Σ Γ _ _ _ _). change (1 <= 2)%nat. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof (f_equal (@length _) shape) as sizes. rw !length_app in sizes. cbn in sizes.
    destruct suffix; [|cbn in sizes; lia].
    apply app_inj_tail in shape as [-> ->].
    left. exists a', cert. split; [now rw mkApps_app|]. change (csize cert <= S (csize cert))%nat. lia.
  - noconf same. exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj template_short_spine_whnf cert).
  - noconf same. exfalso. symmetry in H. spine_absurd.
Qed.
Definition template_fix_argument_stuck_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Δ t => fun stuck => Δ = Γ -> forall na sA sB A B x, template_relevant_argument Γ x ->
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= S (csize stuck)
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_stuck j (cert : C.certified_derivation Σ j) :
  template_fix_argument_stuck_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_stuck_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  all: try match type of same with mkApps (tConst _ _) _ = _ =>
    exfalso; apply (f_equal head) in same; cbn in same;
    rw (head_tapp (mk_app_annot na0 sA0 sB0 A0 B0 x) (mkApps (tFix mfix idx) pre)) head_mkApps in same;
    cbn in same; discriminate same end.
  - noconf same. exfalso. unfold PCUICNormalSyntax.isFixApp in e. rw head_mkApps in e. discriminate e.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    exfalso. pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as none. apply nth_error_None in none. rw length_map length_app in none. cbn in none. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. rw map_app nth_error_app2 in found; [rw length_map; lia|].
    rw length_map -length_pre Nat.sub_diag in found. cbn in found. noconf found.
    exists (C.dn_whnf_ne Σ Γ _ cert). change (S (csize cert) <= S (S (csize cert)))%nat. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    exfalso. pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. rw nth_error_app2 in found; [lia|].
    rw -length_pre Nat.sub_diag in found. cbn in found. noconf found.
    exact (template_relevant_not_irrelevant relevant t i).
Qed.

Definition template_fix_argument_whnf_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whnf Δ t => fun stop => Δ = Γ -> forall na sA sB A B x, template_relevant_argument Γ x ->
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_whnf j (cert : C.certified_derivation Σ j) :
  template_fix_argument_whnf_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_whnf_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  - subst t. destruct (template_fix_argument_stuck _ cert eq_refl na0 sA0 sB0 A0 B0 x relevant eq_refl)
      as [inner small]. exists inner. rw size_whnf_ne. exact small.
  - exfalso. destruct (spine_snoc_inv (tCoFix mfix0 idx0) _ _ _ _ _ _ _ _ eq_refl same) as [args' [_ heads]].
    destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head _]. discriminate head.
Qed.

Lemma template_fix_argument_frame_steps na sA sB A B :
  template_frame_steps (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tFix mfix idx) pre) x)
    (template_relevant_argument Γ).
Proof.
  intros x y relevant step.
  destruct (template_fix_argument_step _ step eq_refl na sA sB A B x eq_refl)
    as [[x' [inner [same small]]]|done].
  - left. exists x', inner. exact (same, template_relevant_argument_step relevant inner, small).
  - now right.
Qed.

Lemma template_fix_argument_frame_stops na sA sB A B :
  template_frame_stops (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tFix mfix idx) pre) x)
    (template_relevant_argument Γ).
Proof.
  intros x relevant stop. exact (template_fix_argument_whnf _ stop eq_refl na sA sB A B x relevant eq_refl).
Qed.
End FixArgument.

(** * The matched node of a quotient eliminator

    The Template step reduces the matched node of [Quot.lift] (sixth) and
    [Quot.ind] (fifth) before testing it for a [Quot.mk] spine, exactly as
    it reduces the recursive argument of a fixpoint, so the same frame
    lemmas are needed for the five (four) node spine. *)
Section QuotArgument.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Context {Γ : context} {c : kername} {u : Instance.t} {decl : constant_body} {k : quot_kind}
  {pre : list app_annot}
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (length_pre : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end).

Lemma template_quot_short_spine_whnf : C.whnf Σ Γ (mkApps (tConst c u) pre).
Proof.
  apply C.dn_whnf_ne. apply (PCUICNormalComplete.quot_spine_whne wfΣ Γ c u decl k pre declared kind).
  destruct k; try contradiction; lia.
Qed.

Lemma template_quot_eliminator_head : quot_eliminator_headb Σ (mkApps (tConst c u) pre) = true.
Proof.
  unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
  rw (PCUICNormalComplete.quot_kind_of_declared wfΣ declared) kind.
  destruct k; try contradiction; rw length_pre; reflexivity.
Qed.

Lemma template_quot_spine_inv c' u' args na sA sB A B x
  (same : mkApps (tConst c' u') args = tApp na sA sB A B (mkApps (tConst c u) pre) x) :
  (c' = c) * (u' = u) * (args = pre ++ [mk_app_annot na sA sB A B x]).
Proof.
  destruct (spine_snoc_inv (tConst c' u') _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> heads]].
  destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head ->]. noconf head. now split.
Qed.

(** A fixpoint spine never equals an eliminator application. *)
Local Ltac quot_fix_clash na0 sA0 sB0 A0 B0 x same :=
  exfalso; apply (f_equal head) in same; rw head_mkApps in same;
  rw (head_tapp (mk_app_annot na0 sA0 sB0 A0 B0 x) (mkApps (tConst c u) pre)) head_mkApps in same;
  cbn in same; discriminate same.

(** The eliminator's own spine fixes the prefix: the certificate's nodes are
    the prefix followed by the matched node. *)
Local Ltac quot_spine_split shape :=
  let len := fresh "len" in
  pose proof (f_equal (@length _) shape) as len; rw length_app in len; cbn in len;
  destruct k; try contradiction; try (exfalso; lia); [];
  let prefix := fresh "prefix" in let node := fresh "node" in
  lazymatch type of shape with
  | [?n1; ?n2; ?n3; ?n4; ?n5; ?n6] = _ =>
    change [n1; n2; n3; n4; n5; n6] with ([n1; n2; n3; n4; n5] ++ [n6]) in shape;
    apply app_inj_tail in shape as [prefix node]; subst n6
  | [?n1; ?n2; ?n3; ?n4; ?n5] = _ =>
    change [n1; n2; n3; n4; n5] with ([n1; n2; n3; n4] ++ [n5]) in shape;
    apply app_inj_tail in shape as [prefix node]; subst n5
  end.

Definition template_quot_argument_step_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Δ t y => fun step => Δ = Γ -> forall na sA sB A B x,
      t = tApp na sA sB A B (mkApps (tConst c u) pre) x ->
      (∑ x' (inner : C.whred1 Σ Γ x x'),
        (y = tApp na sA sB A B (mkApps (tConst c u) pre) x') * (csize inner <= csize step)) +
      (∑ stop : C.whnf Σ Γ x, csize stop <= S (csize step))
  | _ => fun _ => unit
  end cert.

Lemma template_quot_argument_step j (cert : C.certified_derivation Σ j) :
  template_quot_argument_step_statement j cert.
Proof.
  destruct cert; cbn [template_quot_argument_step_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x same; try discriminate same.
  all: try match type of same with mkApps (tFix _ _) _ = _ => quot_fix_clash na0 sA0 sB0 A0 B0 x same end.
  - noconf same. exfalso. symmetry in H. spine_absurd.
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    right. lazymatch goal with
      E : aa_arg _ = mkApps (tConst ?mk ?u') [?m1; ?m2; ?m3], D : declared_constant _ ?mk ?decl',
      K : cst_quot ?decl' = Some QuotMk |- _ =>
      cbn [aa_arg] in E; subst x;
      destruct (template_eliminator_spine_whnf wfΣ Γ mk u' decl' QuotMk [m1; m2; m3] D K I) as [stop small];
      exists stop; cbn in small; refine (Nat.le_trans _ _ _ small _)
    end. cbn. lia.
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    left. exists q', cert. split; [rw -prefix; reflexivity|].
    first [change (csize cert <= S (7 + csize cert))%nat | change (csize cert <= S (6 + csize cert))%nat]. lia.
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    right. lazymatch goal with
      E : aa_arg _ = mkApps (tConst ?mk ?u') [?m1; ?m2; ?m3], D : declared_constant _ ?mk ?decl',
      K : cst_quot ?decl' = Some QuotMk |- _ =>
      cbn [aa_arg] in E; subst x;
      destruct (template_eliminator_spine_whnf wfΣ Γ mk u' decl' QuotMk [m1; m2; m3] D K I) as [stop small];
      exists stop; cbn in small; refine (Nat.le_trans _ _ _ small _)
    end. cbn. lia.
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    left. exists q', cert. split; [rw -prefix; reflexivity|].
    first [change (csize cert <= S (7 + csize cert))%nat | change (csize cert <= S (6 + csize cert))%nat]. lia.
  - noconf same. exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj template_quot_short_spine_whnf cert).
  - noconf same. exfalso. symmetry in H. spine_absurd.
Qed.

Definition template_quot_argument_stuck_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Δ t => fun stuck => Δ = Γ -> forall na sA sB A B x, template_relevant_argument (Σ := Σ) Γ x ->
      t = tApp na sA sB A B (mkApps (tConst c u) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= S (csize stuck)
  | _ => fun _ => unit
  end cert.

Lemma template_quot_argument_stuck j (cert : C.certified_derivation Σ j) :
  template_quot_argument_stuck_statement j cert.
Proof.
  destruct cert; cbn [template_quot_argument_stuck_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  all: try match type of same with mkApps (tFix _ _) _ = _ => quot_fix_clash na0 sA0 sB0 A0 B0 x same end.
  - noconf same. exfalso. rw template_quot_eliminator_head in e0. discriminate e0.
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    exists (C.dn_whnf_ne Σ Γ _ cert).
    first [change (S (csize cert) <= S (S (7 + csize cert)))%nat | change (S (csize cert) <= S (S (6 + csize cert)))%nat]. lia.
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    exfalso. exact (template_relevant_not_irrelevant wfΣ hInj hNorm relevant t i).
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    exists (C.dn_whnf_ne Σ Γ _ cert).
    first [change (S (csize cert) <= S (S (7 + csize cert)))%nat | change (S (csize cert) <= S (S (6 + csize cert)))%nat]. lia.
  - destruct (template_quot_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape]. quot_spine_split shape.
    exfalso. exact (template_relevant_not_irrelevant wfΣ hInj hNorm relevant t i).
Qed.

Definition template_quot_argument_whnf_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whnf Δ t => fun stop => Δ = Γ -> forall na sA sB A B x, template_relevant_argument (Σ := Σ) Γ x ->
      t = tApp na sA sB A B (mkApps (tConst c u) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_quot_argument_whnf j (cert : C.certified_derivation Σ j) :
  template_quot_argument_whnf_statement j cert.
Proof.
  destruct cert; cbn [template_quot_argument_whnf_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  - subst t. destruct (template_quot_argument_stuck _ cert eq_refl na0 sA0 sB0 A0 B0 x relevant eq_refl)
      as [inner small]. exists inner. rw size_whnf_ne. exact small.
  - exfalso. destruct (spine_snoc_inv (tCoFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [_ heads]].
    destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head _]. discriminate head.
Qed.

Lemma template_quot_argument_frame_steps na sA sB A B :
  template_frame_steps (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tConst c u) pre) x)
    (template_relevant_argument (Σ := Σ) Γ).
Proof.
  intros x y relevant step.
  destruct (template_quot_argument_step _ step eq_refl na sA sB A B x eq_refl)
    as [[x' [inner [same small]]]|done].
  - left. exists x', inner. exact (same, template_relevant_argument_step wfΣ hInj hHeads hNorm hComparison relevant inner, small).
  - now right.
Qed.

Lemma template_quot_argument_frame_stops na sA sB A B :
  template_frame_stops (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tConst c u) pre) x)
    (template_relevant_argument (Σ := Σ) Γ).
Proof.
  intros x relevant stop. exact (template_quot_argument_whnf _ stop eq_refl na sA sB A B x relevant eq_refl).
Qed.
End QuotArgument.

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

Definition template_head_task_transport {Γ t t'} (same : t = t') (task : template_head_task (Σ := Σ) Γ t) :
  template_head_task (Σ := Σ) Γ t' :=
  eq_rect t (template_head_task Γ) task t' same.

Lemma template_head_task_transport_size {Γ t t'} (same : t = t') task :
  template_head_task_size (template_head_task_transport (Γ := Γ) same task) = template_head_task_size task.
Proof. now destruct same. Qed.
End Transport.

(** The evaluator reduces the recursive argument of a fixpoint spine once it
    knows the argument is relevant. *)
Corollary template_fix_argument_smaller {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {Γ mfix idx narg fn pre suffix} (b : app_annot)
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (length_pre : #|pre| = narg)
  (relevant : template_relevant_argument (Σ := Σ) Γ b.(aa_arg))
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix mfix idx) (pre ++ b :: suffix))) :
  ∑ inner : template_head_task Γ b.(aa_arg),
    template_task_lt (task_head Γ b.(aa_arg) inner) (task_head Γ _ parent).
Proof.
  pose (whole := template_head_task_transport
    (eq_trans (f_equal (mkApps (tFix mfix idx)) (app_assoc pre [b] suffix))
      (mkApps_app (tFix mfix idx) (pre ++ [b]) suffix)) parent).
  destruct (template_spine_head_bound wfΣ Γ _ suffix whole) as [spine bounded].
  pose (spine' := template_head_task_transport (mkApps_app (tFix mfix idx) pre [b]) spine).
  destruct spine' as [w red stop] eqn:spine_shape.
  destruct (template_forced_reduction _ red _ _
    (template_fix_argument_frame_steps wfΣ hInj hHeads hNorm hComparison unfolded length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    (template_fix_argument_frame_stops wfΣ hInj hNorm unfolded length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    b.(aa_arg) relevant eq_refl stop) as [inner smaller].
  exists inner.
  assert (chain : template_head_task_size inner <= template_head_task_size parent).
  { pose proof (template_head_task_transport_size (Γ := Γ) (mkApps_app (tFix mfix idx) pre [b]) spine) as same1.
    fold spine' in same1.
    pose proof (template_head_task_transport_size (Γ := Γ)
      (eq_trans (f_equal (mkApps (tFix mfix idx)) (app_assoc pre [b] suffix))
        (mkApps_app (tFix mfix idx) (pre ++ [b]) suffix)) parent) as same2.
    fold whole in same2.
    assert (shape : template_head_task_size spine' = (certified_derivation_size _ red + certified_derivation_size _ stop)%nat) by (rw spine_shape; reflexivity).
    change (pre ++ [b] ++ suffix) with (pre ++ b :: suffix) in same2. lia. }
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax]. rw size_mkApps list_size_app. cbn.
    destruct b; unfold annot_size; cbn. lia.
Qed.

(** The matched node of an eliminator is a smaller head task, as the
    recursive argument of a fixpoint is. *)
Corollary template_quot_argument_smaller {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {Γ c u decl k pre suffix} (b : app_annot)
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (length_pre : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
  (relevant : template_relevant_argument (Σ := Σ) Γ b.(aa_arg))
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tConst c u) (pre ++ b :: suffix))) :
  ∑ inner : template_head_task Γ b.(aa_arg),
    template_task_lt (task_head Γ b.(aa_arg) inner) (task_head Γ _ parent).
Proof.
  pose (whole := template_head_task_transport
    (eq_trans (f_equal (mkApps (tConst c u)) (app_assoc pre [b] suffix))
      (mkApps_app (tConst c u) (pre ++ [b]) suffix)) parent).
  destruct (template_spine_head_bound wfΣ Γ _ suffix whole) as [spine bounded].
  pose (spine' := template_head_task_transport (mkApps_app (tConst c u) pre [b]) spine).
  destruct spine' as [w red stop] eqn:spine_shape.
  destruct (template_forced_reduction _ red _ _
    (template_quot_argument_frame_steps wfΣ hInj hHeads hNorm hComparison declared kind length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    (template_quot_argument_frame_stops wfΣ hInj hNorm declared kind length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    b.(aa_arg) relevant eq_refl stop) as [inner smaller].
  exists inner.
  assert (chain : template_head_task_size inner <= template_head_task_size parent).
  { pose proof (template_head_task_transport_size (Γ := Γ) (mkApps_app (tConst c u) pre [b]) spine) as same1.
    fold spine' in same1.
    pose proof (template_head_task_transport_size (Γ := Γ)
      (eq_trans (f_equal (mkApps (tConst c u)) (app_assoc pre [b] suffix))
        (mkApps_app (tConst c u) (pre ++ [b]) suffix)) parent) as same2.
    fold whole in same2.
    assert (shape : template_head_task_size spine' = (certified_derivation_size _ red + certified_derivation_size _ stop)%nat) by (rw spine_shape; reflexivity).
    change (pre ++ [b] ++ suffix) with (pre ++ b :: suffix) in same2. lia. }
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax]. rw size_mkApps list_size_app. cbn.
    destruct b; unfold annot_size; cbn. lia.
Qed.

(** *** Tasks under a stuck lift

    A lift [tUp s s' X] whose sorts differ steps only inside [X] while [X]
    is not itself a lift or a product, and is stuck exactly when [X] is
    neutral. A frame whose hole is never a lift, a product, an inductive or
    a sort therefore stays forced under such a lift. *)
Section Wrapped.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_wrap (w : option (sort * sort)) (t : term) : term :=
  match w with None => t | Some (s, s') => tUp s s' t end.

Definition template_not_up (t : term) : Prop :=
  match t with tUp _ _ _ => False | _ => True end.

Definition template_wrap_ready (w : option (sort * sort)) (t : term) : Prop :=
  match w with
  | None => True
  | Some (s, s') => normal_sort_eqb Σ s s' = false /\ template_not_up t
  end.

Lemma template_wrap_ready_other w t t' :
  template_not_up t' -> template_wrap_ready w t -> template_wrap_ready w t'.
Proof. destruct w as [[s s']|]; cbn; tauto. Qed.

Lemma template_wrap_size w t : size t <= size (template_wrap w t).
Proof. destruct w as [[s s']|]; cbn; lia. Qed.

Lemma template_wrap_step Γ w x y (ready : template_wrap_ready w x) (step : C.whred1 Σ Γ x y) :
  C.whred1 Σ Γ (template_wrap w x) (template_wrap w y).
Proof.
  destruct w as [[s s']|]; cbn in *; [|exact step].
  destruct ready as [diff nu]. exact (C.dn_step_up Σ Γ s s' x y diff nu step).
Qed.

Lemma template_wrap_frame_steps Γ w G P (steps : template_frame_steps (Σ := Σ) Γ G P)
  (shape : forall x, P x -> template_wrap_ready w (G x) /\
    match G x with tProd _ _ _ _ _ => False | _ => True end) :
  template_frame_steps (Σ := Σ) Γ (fun x => template_wrap w (G x)) P.
Proof.
  destruct w as [[s s']|]; [|exact steps].
  intros x y px step. cbn in step.
  destruct (shape x px) as [[diff nu] np].
  remember (G x) as gx eqn:hgx.
  depelim step.
  all: try solve [exfalso; first [spine_absurd | congruence | (cbn in nu; exact nu) | (cbn in np; exact np)]].
  subst gx.
  match goal with inner : C.certified_derivation _ (C.nj_step _ _ ?A') |- _ =>
    destruct (steps x A' px inner) as [[x' [inner' [[same px'] small]]]|[stop small]];
    [ left; exists x', inner'; split; [split; [rw same; reflexivity|exact px']|];
      change (csize inner' <= S (csize inner))%nat; lia
    | right; exists stop; change (csize stop <= S (S (csize inner)))%nat; lia ] end.
Qed.

Lemma template_wrap_frame_stops Γ w G P (stops : template_frame_stops (Σ := Σ) Γ G P)
  (shape : forall x, P x -> match G x with tInd _ _ _ | tSort _ => False | _ => True end) :
  template_frame_stops (Σ := Σ) Γ (fun x => template_wrap w (G x)) P.
Proof.
  destruct w as [[s s']|]; [|exact stops].
  intros x px stop. cbn in stop. pose proof (shape x px) as sh.
  remember (G x) as gx eqn:hgx. depelim stop.
  all: try solve [exfalso; first [spine_absurd | (eapply PCUICNormalComplete.whne_not_up; eassumption) | (cbn in sh; exact sh)]].
  subst gx.
  match goal with ne : C.certified_derivation _ (C.nj_whne _ _) |- _ =>
    destruct (stops x px (C.dn_whnf_ne Σ Γ _ ne)) as [inner small];
    exists inner; refine (Nat.le_trans _ _ _ small _);
    change (S (csize ne) <= S (csize ne))%nat; lia end.
Qed.

Lemma template_task_lt_widen child Γ y (mid : template_head_task (Σ := Σ) Γ y) z (parent : template_head_task (Σ := Σ) Γ z)
  (lower : template_task_lt (Σ := Σ) child (task_head Γ y mid))
  (le_size : template_head_task_size mid <= template_head_task_size parent)
  (le_syntax : size y <= size z) :
  template_task_lt (Σ := Σ) child (task_head Γ z parent).
Proof.
  unfold template_task_lt in *. cbn [template_task_certificate template_task_syntax] in *.
  destruct (Compare_dec.lt_dec (template_head_task_size mid) (template_head_task_size parent)); lia.
Qed.

Corollary template_wrap_case_scrutinee_smaller (wfΣ : wf Σ) {Γ ci p c brs md id} w
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
  (ready : template_wrap_ready w (tCase ci p c brs))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tCase ci p c brs))) :
  ∑ inner : template_head_task (Σ := Σ) Γ c,
    template_task_lt (Σ := Σ) (task_head Γ c inner) (task_head Γ _ parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => template_wrap w (tCase ci p c brs)) (fun _ => True) c
    (template_wrap_frame_steps Γ w _ _ (template_case_frame_steps wfΣ declared relevant)
      (fun x _ => conj (template_wrap_ready_other w _ (tCase ci p x brs) I ready) I))
    (template_wrap_frame_stops Γ w _ _ (template_case_frame_stops wfΣ declared relevant) (fun _ _ => I)) I).
  pose proof (template_wrap_size w (tCase ci p c brs)). cbn [size] in *. lia.
Qed.

Corollary template_wrap_projection_scrutinee_smaller {Γ p u pars s c} w
  (ready : template_wrap_ready w (tProj p u pars s c))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tProj p u pars s c))) :
  ∑ inner : template_head_task (Σ := Σ) Γ c,
    template_task_lt (Σ := Σ) (task_head Γ c inner) (task_head Γ _ parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => template_wrap w (tProj p u pars s c)) (fun _ => True) c
    (template_wrap_frame_steps Γ w _ _ (template_projection_frame_steps Γ p u pars s)
      (fun x _ => conj (template_wrap_ready_other w _ (tProj p u pars s x) I ready) I))
    (template_wrap_frame_stops Γ w _ _ (template_projection_frame_stops Γ p u pars s) (fun _ _ => I)) I).
  pose proof (template_wrap_size w (tProj p u pars s c)). cbn [size] in *. lia.
Qed.

(** Peeling the last argument of a lifted spine leaves an unlifted task. *)
Lemma template_wrap_application_bound (wfΣ : wf Σ) Γ w h args b
  (ready : template_wrap_ready w (mkApps h (args ++ [b])))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps h (args ++ [b])))) :
  ∑ inner : template_head_task (Σ := Σ) Γ (mkApps h args),
    template_head_task_size inner <= template_head_task_size parent.
Proof.
  destruct parent as [e red stop].
  pose (same := f_equal (template_wrap w) (mkApps_app h args [b])).
  pose (red' := eq_rect _ (fun t => C.whred Σ Γ t e) red _ same).
  destruct (template_forced_reduction _ red' _ (fun _ => True)
    (template_wrap_frame_steps Γ w _ _
      (template_application_frame_steps wfΣ Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (fun x _ => conj (template_wrap_ready_other w _ (tApp b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) x b.(aa_arg)) I ready) I))
    (template_wrap_frame_stops Γ w _ _
      (template_application_frame_stops wfΣ Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (fun _ _ => I))
    (mkApps h args) I eq_refl stop) as [shorter bounded].
  exists shorter. unfold template_head_task_size in *. cbn [head_task_red head_task_stop head_task_end] in *.
  pose proof (size_transport_red Γ _ _ e same red) as same_size.
  fold red' in same_size. lia.
Qed.

Lemma template_spine_syntax h args b : size (mkApps h args) < size (mkApps h (args ++ [b])).
Proof. rw !size_mkApps list_size_app. cbn. destruct b; unfold annot_size; cbn. lia. Qed.

Lemma template_wrap_spine_head_bound (wfΣ : wf Σ) Γ w h args (nonempty : args <> [])
  (ready : template_wrap_ready w (mkApps h args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps h args))) :
  ∑ inner : template_head_task (Σ := Σ) Γ h,
    template_head_task_size inner <= template_head_task_size parent.
Proof.
  destruct args as [|b args _] using rev_ind; [contradiction|].
  destruct (template_wrap_application_bound wfΣ Γ w h args b ready parent) as [shorter b1].
  destruct (template_spine_head_bound wfΣ Γ h args shorter) as [inner b2].
  exists inner. lia.
Qed.

Corollary template_wrap_spine_head_smaller (wfΣ : wf Σ) Γ w h args (nonempty : args <> [])
  (ready : template_wrap_ready w (mkApps h args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps h args))) :
  ∑ inner : template_head_task (Σ := Σ) Γ h,
    template_task_lt (Σ := Σ) (task_head Γ h inner) (task_head Γ _ parent).
Proof.
  destruct args as [|b args _] using rev_ind; [contradiction|].
  destruct (template_wrap_application_bound wfΣ Γ w h args b ready parent) as [shorter b1].
  destruct (template_spine_head_bound wfΣ Γ h args shorter) as [inner b2].
  exists inner.
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax].
    pose proof (template_wrap_size w (mkApps h (args ++ [b]))).
    pose proof (template_spine_syntax h args b).
    pose proof (size_mkApps h args). lia.
Qed.

(** The function under an arity lift, at the head of a lifted spine. *)
Corollary template_wrap_lift_smaller (wfΣ : wf Σ) Γ w T s' f args
  (ready : template_wrap_ready w (mkApps (tUpA T s' f) args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tUpA T s' f) args))) :
  ∑ inner : template_head_task (Σ := Σ) Γ f,
    template_task_lt (Σ := Σ) (task_head Γ f inner) (task_head Γ _ parent).
Proof.
  destruct args as [|b args].
  - apply (template_forced_subterm_smaller Γ (fun x => template_wrap w (tUpA T s' x)) (fun _ => True) f
      (template_wrap_frame_steps Γ w _ _ (template_lift_frame_steps Γ T s')
        (fun x _ => conj (template_wrap_ready_other w _ (tUpA T s' x) I ready) I))
      (template_wrap_frame_stops Γ w _ _ (template_lift_frame_stops Γ T s') (fun _ _ => I)) I).
    pose proof (template_wrap_size w (tUpA T s' f)). cbn [size] in *. lia.
  - destruct (template_wrap_spine_head_smaller wfΣ Γ w (tUpA T s' f) (b :: args) ltac:(discriminate)
      ready parent) as [mid lower].
    assert (syntax : size f < size (tUpA T s' f)) by (cbn [size]; lia).
    destruct (template_forced_subterm_smaller Γ (fun x => tUpA T s' x) (fun _ => True) f
      (template_lift_frame_steps Γ T s') (template_lift_frame_stops Γ T s') I syntax mid)
      as [inner lower'].
    exists inner. unfold template_task_lt in *.
    cbn [template_task_certificate template_task_syntax] in *. lia.
Qed.
End Wrapped.

Corollary template_wrap_fix_argument_smaller {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {Γ mfix idx narg fn pre suffix} w (b : app_annot)
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (length_pre : #|pre| = narg)
  (relevant : template_relevant_argument (Σ := Σ) Γ b.(aa_arg))
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix mfix idx) (pre ++ b :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tFix mfix idx) (pre ++ b :: suffix)))) :
  ∑ inner : template_head_task Γ b.(aa_arg),
    template_task_lt (task_head Γ b.(aa_arg) inner) (task_head Γ _ parent).
Proof.
  destruct suffix as [|c suffix _] using rev_ind.
  - pose (same := f_equal (template_wrap w) (mkApps_app (tFix mfix idx) pre [b])).
    pose (whole := template_head_task_transport same parent).
    destruct whole as [e red stop] eqn:whole_shape.
    destruct (template_forced_reduction _ red _ _
      (template_wrap_frame_steps Γ w _ _
        (template_fix_argument_frame_steps wfΣ hInj hHeads hNorm hComparison unfolded length_pre
          b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
        (fun x _ => conj (template_wrap_ready_other w _ (tApp b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) (mkApps (tFix mfix idx) pre) x) I ready) I))
      (template_wrap_frame_stops Γ w _ _
        (template_fix_argument_frame_stops wfΣ hInj hNorm unfolded length_pre
          b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
        (fun _ _ => I))
      b.(aa_arg) relevant eq_refl stop) as [inner smaller].
    exists inner.
    assert (chain : template_head_task_size inner <= template_head_task_size parent).
    { pose proof (template_head_task_transport_size (Γ := Γ) same parent) as same1.
      fold whole in same1.
      assert (shape : template_head_task_size whole = (certified_derivation_size _ red + certified_derivation_size _ stop)%nat) by (rw whole_shape; reflexivity).
      lia. }
    destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
      as [less|more].
    + now left.
    + right. split; [cbn [template_task_certificate]; lia|].
      cbn [template_task_syntax].
      pose proof (template_wrap_size w (mkApps (tFix mfix idx) (pre ++ [b]))).
      rw size_mkApps list_size_app in H. cbn in H.
      destruct b; unfold annot_size in *; cbn in *. lia.
  - assert (assoc : pre ++ b :: (suffix ++ [c]) = (pre ++ b :: suffix) ++ [c]) by (now rw -app_assoc).
    pose (same := f_equal (fun l => template_wrap w (mkApps (tFix mfix idx) l)) assoc).
    pose (whole := template_head_task_transport same parent).
    assert (ready' : template_wrap_ready (Σ := Σ) w (mkApps (tFix mfix idx) ((pre ++ b :: suffix) ++ [c])))
      by (rw -assoc; exact ready).
    destruct (template_wrap_application_bound wfΣ Γ w _ _ c ready' whole) as [shorter bounded].
    destruct (template_fix_argument_smaller wfΣ hInj hHeads hNorm hComparison b unfolded length_pre
      relevant shorter) as [inner smaller].
    exists inner.
    apply (template_task_lt_widen _ Γ _ shorter _ parent smaller).
    + pose proof (template_head_task_transport_size (Γ := Γ) same parent). fold whole in H. lia.
    + pose proof (template_wrap_size w (mkApps (tFix mfix idx) (pre ++ b :: suffix ++ [c]))).
      rewrite assoc in H |- *. pose proof (template_spine_syntax (tFix mfix idx) (pre ++ b :: suffix) c). lia.
Qed.

Corollary template_wrap_quot_argument_smaller {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {Γ c u decl k pre suffix} w (b : app_annot)
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (length_pre : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
  (relevant : template_relevant_argument (Σ := Σ) Γ b.(aa_arg))
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) (pre ++ b :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tConst c u) (pre ++ b :: suffix)))) :
  ∑ inner : template_head_task Γ b.(aa_arg),
    template_task_lt (task_head Γ b.(aa_arg) inner) (task_head Γ _ parent).
Proof.
  destruct suffix as [|d suffix _] using rev_ind.
  - pose (same := f_equal (template_wrap w) (mkApps_app (tConst c u) pre [b])).
    pose (whole := template_head_task_transport same parent).
    destruct whole as [e red stop] eqn:whole_shape.
    destruct (template_forced_reduction _ red _ _
      (template_wrap_frame_steps Γ w _ _
        (template_quot_argument_frame_steps wfΣ hInj hHeads hNorm hComparison declared kind length_pre
          b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
        (fun x _ => conj (template_wrap_ready_other w _ (tApp b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) (mkApps (tConst c u) pre) x) I ready) I))
      (template_wrap_frame_stops Γ w _ _
        (template_quot_argument_frame_stops wfΣ hInj hNorm declared kind length_pre
          b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
        (fun _ _ => I))
      b.(aa_arg) relevant eq_refl stop) as [inner smaller].
    exists inner.
    assert (chain : template_head_task_size inner <= template_head_task_size parent).
    { pose proof (template_head_task_transport_size (Γ := Γ) same parent) as same1.
      fold whole in same1.
      assert (shape : template_head_task_size whole = (certified_derivation_size _ red + certified_derivation_size _ stop)%nat) by (rw whole_shape; reflexivity).
      lia. }
    destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
      as [less|more].
    + now left.
    + right. split; [cbn [template_task_certificate]; lia|].
      cbn [template_task_syntax].
      pose proof (template_wrap_size w (mkApps (tConst c u) (pre ++ [b]))).
      rw size_mkApps list_size_app in H. cbn in H.
      destruct b; unfold annot_size in *; cbn in *. lia.
  - assert (assoc : pre ++ b :: (suffix ++ [d]) = (pre ++ b :: suffix) ++ [d]) by (now rw -app_assoc).
    pose (same := f_equal (fun l => template_wrap w (mkApps (tConst c u) l)) assoc).
    pose (whole := template_head_task_transport same parent).
    assert (ready' : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ((pre ++ b :: suffix) ++ [d])))
      by (rw -assoc; exact ready).
    destruct (template_wrap_application_bound wfΣ Γ w _ _ d ready' whole) as [shorter bounded].
    destruct (template_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison b declared kind length_pre
      relevant shorter) as [inner smaller].
    exists inner.
    apply (template_task_lt_widen _ Γ _ shorter _ parent smaller).
    + pose proof (template_head_task_transport_size (Γ := Γ) same parent). fold whole in H. lia.
    + pose proof (template_wrap_size w (mkApps (tConst c u) (pre ++ b :: suffix ++ [d]))).
      rewrite assoc in H |- *. pose proof (template_spine_syntax (tConst c u) (pre ++ b :: suffix) d). lia.
Qed.

Arguments head_task_end {cf gc Σ Γ t} _.
Arguments head_task_red {cf gc Σ Γ t} _.
Arguments head_task_stop {cf gc Σ Γ t} _.
Arguments type_task_left_form {cf gc Σ Γ A B s} _.
Arguments type_task_right_form {cf gc Σ Γ A B s} _.
Arguments type_task_left {cf gc Σ Γ A B s} _.
Arguments type_task_right {cf gc Σ Γ A B s} _.
Arguments value_task_left {cf gc Σ Γ t u A s} _.
Arguments value_task_right {cf gc Σ Γ t u A s} _.

(** Removing a forced reduction prefix retains the caller's actual tail.
    In particular it does not select a fresh normalization certificate for
    the partially evaluated application or fixpoint spine. *)
Section Prefixes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_head_prefix_statement j (prefix : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun prefix => forall parent : template_head_task (Σ := Σ) Γ t,
      ∑ residual : template_head_task (Σ := Σ) Γ u,
        (residual.(head_task_end) = parent.(head_task_end)) *
        (template_head_task_size residual <= template_head_task_size parent) *
        (0 < template_red_length prefix ->
          template_head_task_size residual < template_head_task_size parent)
  | _ => fun _ => unit
  end prefix.

Lemma template_head_after_prefix j (prefix : C.certified_derivation Σ j) :
  template_head_prefix_statement j prefix.
Proof.
  induction prefix; cbn [template_head_prefix_statement] in *; try exact tt.
  - intro parent. exists parent. split; [split; [reflexivity|lia]|].
    intro positive. change (0 < 0) in positive. lia.
  - intros [w red stopped]. unfold C.whred in red. depelim red.
    + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped prefix1).
    + pose proof (same := PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ prefix1 red1).
      subst u0.
      destruct (IHprefix2 {| head_task_end := w; head_task_red := red2;
        head_task_stop := stopped |}) as [residual [[endpoint bounded] strict]].
      assert (smaller : template_head_task_size residual <
        template_head_task_size {| head_task_end := w;
          head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stopped |}).
      { change (template_head_task_size residual <= csize red2 + csize stopped) in bounded.
        change (template_head_task_size residual < S (csize red1 + csize red2) + csize stopped).
        lia. }
      exists residual. split; [split; [exact endpoint|lia]|]. intros positive. exact smaller.
Qed.

Corollary template_head_after_nonempty_prefix Γ t u (prefix : C.whred Σ Γ t u)
  (nonempty : 0 < template_red_length prefix) (parent : template_head_task (Σ := Σ) Γ t) :
  ∑ residual : template_head_task (Σ := Σ) Γ u,
    (residual.(head_task_end) = parent.(head_task_end)) *
    template_task_lt (task_head Γ u residual) (task_head Γ t parent).
Proof.
  destruct (template_head_after_prefix _ prefix parent) as [residual [[endpoint bounded] smaller]].
  exists residual. split; [exact endpoint|]. left. exact (smaller nonempty).
Qed.
End Prefixes.

Section EndpointOrder.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

(** Rechecking the endpoint of a smaller head task is smaller too. A
    nonempty reduction strictly decreases the certificate component; a
    reflexive reduction leaves the original task unchanged. *)
Lemma template_head_endpoint_smaller Γ t (inner : template_head_task (Σ := Σ) Γ t)
  (parent : template_task (Σ := Σ))
  (smaller : template_task_lt (task_head Γ t inner) parent) :
  template_task_lt
    (task_head Γ inner.(head_task_end)
      {| head_task_end := inner.(head_task_end);
         head_task_red := C.dn_red_refl Σ Γ inner.(head_task_end);
         head_task_stop := inner.(head_task_stop) |}) parent.
Proof.
  destruct inner as [w red stop]. unfold C.whred in red. depelim red; [exact smaller|].
  destruct smaller as [less|[same syntax]]; left.
  - change (1 + csize stop < template_task_certificate parent).
    change (S (csize red1 + csize red2) + csize stop < template_task_certificate parent) in less.
    pose proof (certified_derivation_size_positive _ red1).
    pose proof (certified_derivation_size_positive _ red2). lia.
  - change (1 + csize stop < template_task_certificate parent).
    change ((S (csize red1 + csize red2) + csize stop)%nat = template_task_certificate parent) in same.
    pose proof (certified_derivation_size_positive _ red1).
    pose proof (certified_derivation_size_positive _ red2). lia.
Qed.
End EndpointOrder.

Section NonemptyHeads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Lemma template_head_task_reduces Γ t u (step : C.whred1 Σ Γ t u)
  (task : template_head_task (Σ := Σ) Γ t) :
  0 < template_red_length task.(head_task_red).
Proof.
  destruct task as [w red stop]. unfold C.whred in red. depelim red.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stop step).
  - change (0 < S (template_red_length red2)). lia.
Qed.
End NonemptyHeads.
End TemplateConversionRank.

(** * [TemplateConversionCongruenceProgress] *)
Module TemplateConversionCongruenceProgress.

End TemplateConversionCongruenceProgress.

(** * [TemplateConversionFixProgress] *)
Module TemplateConversionFixProgress.

End TemplateConversionFixProgress.

(** * [TemplateConversionReaderOrder] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalFormEquality PCUICNormalRenaming.
From MetaRocq.SafeChecker Require PCUICNormalizationCertificateTypes.
Module TemplateConversionReaderOrder.
End TemplateConversionReaderOrder.

Export TemplateConversionTypeHeadShape TemplateConversionHeadProgress TemplateConversionLiteralReader TemplateConversionReaderPlan TemplateConversionHeadOrder TemplateConversionRank TemplateConversionCongruenceProgress TemplateConversionFixProgress TemplateConversionReaderOrder.
