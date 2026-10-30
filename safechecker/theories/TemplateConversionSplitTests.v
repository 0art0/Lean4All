(* Distributed under the terms of the MIT license. *)
(** Tests of the two-context checker.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionContextTransportTests] *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICCumulativitySpec PCUICWfUniverses PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionDirectTests TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionTestFixtures TemplateConversionHeadRanks TemplateConversionPrincipalReaders PCUICCertifiedComparisonOrder PartialFixpointGraph.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From Partial Require Partial PFix.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
Module TemplateConversionContextTransportTests.
Arguments existT {A P}.
(** Context conversion preserves typing, but cannot preserve a bound on
    the head normalization of the type returned by the bare type reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICCumulativitySpec PCUICWfUniverses PCUICAnnotatedCumulTyping.
Import PCUICContextConversionTyp PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionDirectTests.TemplateConversionTypedTests TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress TemplateConversionTestFixtures.TemplateConversionObservation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionContextOrder PCUICCertifiedComparisonOrder PartialFixpointGraph.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope nat_scope.
Module C := TypingCertificates.

Fixpoint transport_reader_type n : term :=
 match n with
 | 0 => typed_test_arrow
 | S n => tLetIn typed_test_name (Sort.super typed_test_arrow_sort)
     (transport_reader_type n) (tSort typed_test_arrow_sort)
     (tRel 0) (tSort typed_test_arrow_sort)
 end.
Definition transport_reader_decl n := vass typed_test_name typed_test_arrow_sort (transport_reader_type n).
Definition transport_reader_context n := transport_reader_decl n :: typed_test_context.

Lemma transport_reader_type_lift n k depth :
 lift n k (transport_reader_type depth) = transport_reader_type depth.
Proof. induction depth; cbn [transport_reader_type lift]; now try rw IHdepth. Qed.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma transport_reader_sort Γ (wfΓ : wf_local Σ Γ) :
 typing Σ Γ (tSort typed_test_arrow_sort) (tSort (Sort.super typed_test_arrow_sort)).
Proof.
 apply type_Sort; [exact wfΓ|]. apply wf_sort_product; apply wf_sort_super, wf_sort_type0.
Qed.

Lemma transport_reader_definition Γ (wfΓ : wf_local Σ Γ) b
 (typed : typing Σ Γ b (tSort typed_test_arrow_sort)) :
 lift_typing typing Σ Γ
   (Judge (Some b) (tSort typed_test_arrow_sort)
     (Some (Sort.super typed_test_arrow_sort)) (Some Relevant)).
Proof.
 split; [exact typed|]. exists (Sort.super typed_test_arrow_sort).
 split; [exact (transport_reader_sort Γ wfΓ)|]. constructor; split; reflexivity.
Qed.

Lemma transport_reader_type_sorted depth Γ (wfΓ : wf_local Σ Γ) :
 typing Σ Γ (transport_reader_type depth) (tSort typed_test_arrow_sort).
Proof.
 induction depth as [|depth ih]; [exact (typed_test_arrow_sorted Γ wfΓ)|].
 pose proof (declaration := transport_reader_definition Γ wfΓ _ ih).
 pose proof (extended := localenv_cons_def (na := typed_test_name) wfΓ declaration).
 change (typing Σ Γ
   (tLetIn typed_test_name (Sort.super typed_test_arrow_sort)
     (transport_reader_type depth) (tSort typed_test_arrow_sort)
     (tRel 0) (tSort typed_test_arrow_sort))
   ((tSort typed_test_arrow_sort){0 := transport_reader_type depth})).
 eapply type_LetIn.
 - exact declaration.
 - exact (transport_reader_sort _ extended).
 - exact (type_Rel Σ _ 0 _ extended eq_refl).
Qed.

Lemma transport_reader_type_conversion depth Γ (wfΓ : wf_local Σ Γ) :
 cumulSpec0 typing Σ Γ Conv (transport_reader_type depth) typed_test_arrow
   (tSort typed_test_arrow_sort).
Proof.
 induction depth as [|depth ih].
 - apply cumul_Refl. exact (typed_test_arrow_sorted Γ wfΓ).
 - pose proof (declaration := transport_reader_definition Γ wfΓ _
     (transport_reader_type_sorted depth Γ wfΓ)).
   pose proof (extended := localenv_cons_def (na := typed_test_name) wfΓ declaration).
   eapply cumul_Trans.
   + exact (wf_local_closed_context (wfΣ := wfΣ) wfΓ).
   + exact (cumul_zeta typing Σ Γ Conv typed_test_name (tSort typed_test_arrow_sort)
       (tRel 0) (transport_reader_type depth) (tSort typed_test_arrow_sort)
       (Sort.super typed_test_arrow_sort) (Sort.super typed_test_arrow_sort)
       declaration (type_Rel Σ _ 0 _ extended eq_refl) (transport_reader_sort _ extended)).
   + change (cumulSpec0 typing Σ Γ Conv (PCUICAst.lift 0 0 (transport_reader_type depth))
       typed_test_arrow (tSort typed_test_arrow_sort)).
     rw transport_reader_type_lift. exact ih.
Qed.

Lemma transport_reader_context_wf depth : wf_local Σ (transport_reader_context depth).
Proof.
 constructor; [exact typed_test_context_wf|]. split; [exact tt|].
 exists typed_test_arrow_sort. split.
 - exact (transport_reader_type_sorted depth _ typed_test_context_wf).
 - constructor; split; reflexivity.
Qed.

Lemma transport_reader_contexts depth :
 conv_ctx Σ (transport_reader_context 0) (transport_reader_context depth).
Proof.
 constructor; [apply cumul_ctx_pb_refl; exact typed_test_context_wf|].
 apply all_decls_alpha_vass; [reflexivity|reflexivity|]. split.
 - apply cumul_Sym. exact (transport_reader_type_conversion depth _ typed_test_context_wf).
 - exact (transport_reader_type_sorted depth _ typed_test_context_wf).
Qed.

Lemma transport_reader_function_typed depth :
 typing Σ (transport_reader_context depth) (tRel 0) (transport_reader_type depth).
Proof.
 pose proof (typed := type_Rel Σ (transport_reader_context depth) 0
   (transport_reader_decl depth) (transport_reader_context_wf depth) eq_refl).
 change (typing Σ (transport_reader_context depth) (tRel 0)
   (lift 1 0 (transport_reader_type depth))) in typed.
 now rw transport_reader_type_lift in typed.
Qed.
End Typed.

Definition transport_reader_application index :=
 tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
   (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel (S index)).

Section Applications.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma transport_reader_application_typed depth index (inside : index < 2) :
 typing Σ (transport_reader_context depth) (transport_reader_application index) (tSort Sort.type0).
Proof.
 pose proof (wfΓ := transport_reader_context_wf (Σ := Σ) depth).
 assert (function : typing Σ (transport_reader_context depth) (tRel 0) typed_test_arrow).
 { eapply type_Cumul.
   - exact (transport_reader_function_typed depth).
   - exact (typed_test_arrow_sorted _ wfΓ).
   - exact (transport_reader_type_conversion wfΣ depth _ wfΓ). }
 assert (selected : nth_error (transport_reader_context depth) (S index) = Some typed_test_decl).
 { destruct index as [|[|index]]; try reflexivity; lia. }
 pose proof (argument := type_Rel Σ _ (S index) typed_test_decl wfΓ selected).
 exact (type_App Σ _ (tRel 0) typed_test_name (tSort Sort.type0) (tSort Sort.type0)
   (Sort.super Sort.type0) (Sort.super Sort.type0) (tRel (S index))
   (typed_test_domain _ wfΓ)
   (type_Sort Σ _ Sort.type0 (typed_test_extend _ wfΓ) (wf_sort_type0 Σ)) function argument).
Qed.
End Applications.

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition transport_reader_step Γ depth :
 C.whred1 Σ Γ (transport_reader_type (S depth)) (transport_reader_type depth).
Proof.
 pose proof (step := C.dn_zeta Σ Γ typed_test_name (Sort.super typed_test_arrow_sort)
   (transport_reader_type depth) (tSort typed_test_arrow_sort) (tRel 0) (tSort typed_test_arrow_sort)).
 change (C.whred1 Σ Γ (transport_reader_type (S depth))
   (lift 0 0 (transport_reader_type depth))) in step.
 now rw transport_reader_type_lift in step.
Defined.

Local Lemma transport_step_size_reindex Γ t u v (same : u = v)
 (step : C.whred1 Σ Γ t v) :
 csize (eq_rect u (fun target => C.whred1 Σ Γ t target -> C.whred1 Σ Γ t u)
   (fun red => red) v same step) = csize step.
Proof. destruct same. reflexivity. Qed.

Lemma transport_reader_step_size Γ depth : csize (transport_reader_step Γ depth) = 1.
Proof.
 unfold transport_reader_step. cbv beta zeta delta [eq_rect_r].
 rw transport_step_size_reindex. reflexivity.
Qed.

Fixpoint transport_reader_trace Γ depth :
 C.whred Σ Γ (transport_reader_type depth) typed_test_arrow :=
 match depth as n return C.whred Σ Γ (transport_reader_type n) typed_test_arrow with
 | 0 => C.dn_red_refl Σ Γ typed_test_arrow
 | S n => C.dn_red_step Σ Γ (transport_reader_type (S n)) (transport_reader_type n)
     typed_test_arrow
     (transport_reader_step Γ n)
     (transport_reader_trace Γ n)
 end.

Lemma transport_reader_trace_length Γ depth :
 template_red_length (transport_reader_trace Γ depth) = depth.
Proof.
 induction depth; [reflexivity|].
 change (S (template_red_length (transport_reader_trace Γ depth)) = S depth).
 now rw IHdepth.
Qed.

Definition transport_reader_head depth : template_head_task (Σ := Σ)
 (transport_reader_context depth) (transport_reader_type depth) :=
 {| head_task_end := typed_test_arrow;
    head_task_red := transport_reader_trace (transport_reader_context depth) depth;
    head_task_stop := C.dn_whnf_prod Σ (transport_reader_context depth) typed_test_name
      (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0) |}.

Lemma transport_reader_head_size depth :
 template_head_task_size (transport_reader_head depth) = 2 * depth + 2.
Proof.
 assert (size_trace : forall Γ, csize (transport_reader_trace Γ depth) = 2 * depth + 1).
 { induction depth; intro Γ; [reflexivity|].
   change (S (csize (transport_reader_step Γ depth) +
     csize (transport_reader_trace Γ depth)) = 2 * S depth + 1).
   rw transport_reader_step_size IHdepth. lia. }
 change (csize (transport_reader_trace (transport_reader_context depth) depth) + 1 = 2 * depth + 2).
 rw size_trace. lia.
Qed.

Lemma transport_reader_head_zero_size :
 template_head_task_size (transport_reader_head 0) = 2.
Proof. reflexivity. Qed.

Definition transport_trace_size_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j' return C.certified_derivation Σ j' -> Type with
 | C.nj_red Γ t u => fun red => 2 * template_red_length red + 1 <= csize red
 | _ => fun _ => unit
 end cert.

Lemma transport_trace_size j (cert : C.certified_derivation Σ j) :
 transport_trace_size_statement j cert.
Proof.
 induction cert; cbn [transport_trace_size_statement] in *; try exact tt.
 - change (2 * 0 + 1 <= 1). lia.
 - pose proof (certified_derivation_size_positive _ cert1).
   change (2 * S (template_red_length cert2) + 1 <= S (csize cert1 + csize cert2)). lia.
Qed.

Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).

(** The bound concerns every target certificate, not just the particular
    trace constructed above. The contexts contain only assumptions. *)
Theorem transport_reader_every_head_lower_bound Γ depth
 (head : template_head_task (Σ := Σ) Γ (transport_reader_type depth)) :
 2 * depth + 2 <= template_head_task_size head.
Proof.
 pose proof (length_bound := template_normal_trace_bounds_reductions wfΣ hInj hNorm
   _ head.(head_task_red) head.(head_task_stop) _
   (transport_reader_trace Γ depth)).
 rw transport_reader_trace_length in length_bound.
 pose proof (size_bound := transport_trace_size _ head.(head_task_red)).
 pose proof (stop_positive := certified_derivation_size_positive _ head.(head_task_stop)).
 change (2 * template_red_length head.(head_task_red) + 1 <= csize head.(head_task_red)) in size_bound.
 unfold template_head_task_size. lia.
Qed.

(** The target declaration's own retained normalization pays for the new
    reader query, even though the source query alone cannot bound it. *)
Lemma transport_reader_target_certificate_pays Γ depth n
 (target : C.deep_type Σ Γ (transport_reader_type depth) n typed_test_arrow_sort) :
 template_head_task_size (transport_reader_head depth) < csize target.
Proof.
 destruct (template_retained_type_head _ target) as [head smaller].
 pose proof (lower := transport_reader_every_head_lower_bound Γ depth head).
 rw transport_reader_head_size. lia.
Qed.

Lemma transport_reader_retained_target_lower Γ depth n
 (target : C.deep_type Σ Γ (transport_reader_type depth) n typed_test_arrow_sort)
 (evidence : template_partial_evidence (Σ := Σ))
 (retained : csize target <= comparison_forest_size evidence.1) :
 template_partial_evidence_lt
   (template_task_forest (task_head _ _ (transport_reader_head depth)),
    template_task_syntax (task_head _ _ (transport_reader_head depth))) evidence.
Proof.
 left. cbv beta iota zeta delta [fst]. rw template_task_forest_size.
 pose proof (smaller := transport_reader_target_certificate_pays Γ depth n target).
 eapply Nat.lt_le_trans; [exact smaller|exact retained].
Qed.

Lemma transport_reader_context_certificate_pays depth nΓ
 (context : C.deep_context Σ [] (transport_reader_context depth) nΓ) :
 template_head_task_size (transport_reader_head depth) < csize context.
Proof.
 destruct (template_context_entry _ context 0 (transport_reader_decl depth) eq_refl)
   as [n [entry smaller]].
 pose proof (paid := transport_reader_target_certificate_pays _ depth n entry).
 exact (Nat.lt_trans _ _ _ paid smaller).
Qed.

Corollary transport_reader_no_uniform_bound (bound : nat) :
 exists depth, ∥ conv_ctx Σ (transport_reader_context 0) (transport_reader_context depth) ∥ /\
   forall head : template_head_task (Σ := Σ) (transport_reader_context depth) (transport_reader_type depth),
     bound < template_head_task_size head.
Proof.
 exists bound. split; [exact (sq (transport_reader_contexts wfΣ bound))|].
 intro head. pose proof (transport_reader_every_head_lower_bound _ bound head). lia.
Qed.
End Certificates.

End TemplateConversionContextTransportTests.

(** * [TemplateConversionTwoContextsTotalTests] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateConversionTwoContexts TemplateConversionSplitTotality.
From Partial Require Util.
Module TemplateConversionTwoContextsTotalTests.
Arguments existT {A P}.
(** The public termination witnesses can be used to evaluate the partial
    checker. Input typings are constructed by the imported fixtures. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitTotality.TemplateConversionTwoContextsTotal TemplateConversionDirectTests.TemplateConversionTypedTests TemplateConversionTestFixtures.TemplateConversionTransportFixtures.
Import Util Partial.
Import ssreflect.
Set Default Goal Selector "!".

Section Tests.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

Example split_total_beta_computes :
 value (isconv_template_split declarations universes (trans_local typed_test_context)
   (trans (tSort Sort.type0)) (Sort.super Sort.type0) (trans typed_test_two_beta) (trans (tRel 0)))
   (isconv_template_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq (typed_test_two_beta_typed wfΣ)) (sq typed_test_left) (sq typed_test_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.

Example split_total_distinct_variables_compute :
 value (isconv_template_split declarations universes (trans_local typed_test_context)
   (trans (tSort Sort.type0)) (Sort.super Sort.type0) (trans (tRel 0)) (trans (tRel 1)))
   (isconv_template_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)) = Some false.
Proof. lazy. reflexivity. Qed.

Definition split_total_delayed_application :=
 tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
   transport_dependent_delayed_argument.

Lemma split_total_application_sorted :
 typing Σ transport_dependent_context (tRel 2) (tSort Sort.type0).
Proof.
 exact (type_Rel Σ _ 2 typed_test_decl (transport_dependent_context_wf wfΣ) eq_refl).
Qed.

Example split_total_dependent_application_computes :
 value (isconv_template_split declarations universes (trans_local transport_dependent_context)
   (trans (tRel 2)) Sort.type0 (trans transport_dependent_application) (trans split_total_delayed_application))
   (isconv_template_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq (transport_dependent_application_typed wfΣ))
     (sq (transport_dependent_delayed_application_typed wfΣ)) (sq split_total_application_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.
End Tests.
End TemplateConversionTwoContextsTotalTests.

(** * [TemplateConversionTwoContextsInferredTests] *)
Module TemplateConversionTwoContextsInferredTests.
Arguments existT {A P}.
(** Evaluate the inferred interface using its public termination witness.
    The source typings are constructed, including function eta. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitTotality.TemplateConversionTwoContextsInferredTotal TemplateConversionTwoContextsTotalTests TemplateConversionDirectTests.TemplateConversionTypedTests TemplateConversionTestFixtures.TemplateConversionTransportFixtures.
Import Util Partial.
Import ssreflect.
Set Default Goal Selector "!".

Section Tests.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

Example inferred_total_beta_computes :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_context)
   (trans typed_test_two_beta) (trans (tRel 0)))
   (infer_template_conversion_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq (typed_test_two_beta_typed wfΣ)) (sq typed_test_left) (sq typed_test_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.

Example inferred_total_distinct_variables_compute :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_context)
   (trans (tRel 0)) (trans (tRel 1)))
   (infer_template_conversion_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)) = Some false.
Proof. lazy. reflexivity. Qed.

Example inferred_total_dependent_application_computes :
 value (infer_template_conversion_split declarations universes (trans_local transport_dependent_context)
   (trans transport_dependent_application) (trans split_total_delayed_application))
   (infer_template_conversion_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq (transport_dependent_application_typed wfΣ))
     (sq (transport_dependent_delayed_application_typed wfΣ)) (sq (split_total_application_sorted wfΣ))) = Some true.
Proof. lazy. reflexivity. Qed.

Definition inferred_total_eta :=
 tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
   (tSort Sort.type0) (tSort Sort.type0) (typed_test_eta_body 0).
Lemma inferred_total_eta_typed : typing Σ typed_test_function_context inferred_total_eta typed_test_arrow.
Proof.
 exact (type_Lambda Σ typed_test_function_context typed_test_name (tSort Sort.type0)
   (typed_test_eta_body 0) (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
   (typed_test_domain _ typed_test_function_context_wf) typed_test_eta_codomain
   (typed_test_eta_body_left wfΣ)).
Qed.

Example inferred_total_function_eta_computes :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_function_context)
   (trans (tRel 0)) (trans inferred_total_eta))
   (infer_template_conversion_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq typed_test_function_left) (sq inferred_total_eta_typed) (sq typed_test_function_sorted)) = Some true.
Proof. lazy. reflexivity. Qed.

(** The input typings are independent. The inferred types are a function
    type and a sort, so rejection happens before value comparison. *)
Example inferred_total_incompatible_types_compute :
 value (infer_template_conversion_split declarations universes (trans_local typed_test_function_context)
   (trans (tRel 0)) (trans (tSort Sort.type0)))
   (infer_template_conversion_split_defined wfΣ hInj hHeads hNorm hComparison translated
     (sq typed_test_function_left)
     (sq (type_Sort Σ typed_test_function_context Sort.type0 typed_test_function_context_wf (wf_sort_type0 Σ)))
     (sq typed_test_function_sorted)) = Some false.
Proof. lazy. reflexivity. Qed.
End Tests.
End TemplateConversionTwoContextsInferredTests.

(** * [TemplateConversionTwoContextsTests] *)
From MetaRocq.SafeChecker Require TemplateConversionOrigins.
Module TemplateConversionTwoContextsTests.
Arguments existT {A P}.
(** Execution tests for the two-context checker. These are raw syntax
    fixtures; general soundness and totality are not asserted by these tests. *)
Import utils.
Import BasicAst Universes.
Import Ast.
Import TemplateConversion TemplateConversionDirectTests.TemplateConversionTests TemplateConversionPartial TemplateConversionTestFixtures.TemplateConversionObservation TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph.
Import Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".

Definition split_function_type := direct_arrow direct_B direct_B.
Definition split_type_alias A := Ast.tLetIn direct_name A (Ast.tSort Sort.type0) (Ast.tRel 0).
Definition split_record_context A := [Ast.Env.vass direct_name (direct_parameterized_type A)].
Definition split_projected_function := Ast.tProj direct_parameterized_projection (Ast.tRel 0).
Definition split_body := TemplateSplit.step direct_parameterized_env template_exact_universes.

Ltac split_graph := TemplateConversionTestFixtures.solve_partial_graph.

(** The two inferred field types differ syntactically and are obtained from
    different contexts. Their product exposures agree after zeta reduction. *)
Example split_left_projection_type :
 graph split_body (split_local (request_infer (split_record_context split_function_type)
   split_projected_function)) (Some split_function_type).
Proof. split_graph. Qed.
Example split_right_projection_type :
 graph split_body (split_local (request_infer (split_record_context (split_type_alias split_function_type))
   split_projected_function)) (Some (split_type_alias split_function_type)).
Proof. split_graph. Qed.
Example split_right_projection_product :
 graph split_body (split_local (request_whnf
   (split_record_context (split_type_alias split_function_type)) (split_type_alias split_function_type)))
   (Some split_function_type).
Proof. split_graph. Qed.

Definition split_domain_alias_type := direct_arrow (split_type_alias direct_B) direct_B.
Example split_right_projection_domain :
 graph split_body (split_local (request_infer (split_record_context split_domain_alias_type)
   split_projected_function)) (Some split_domain_alias_type).
Proof. split_graph. Qed.
Example split_right_product_keeps_domain :
 graph split_body (split_local (request_whnf (split_record_context split_domain_alias_type)
   split_domain_alias_type)) (Some split_domain_alias_type).
Proof. split_graph. Qed.

Definition split_projection_application_request rhs :=
 split_compare (split_record_context split_function_type) direct_B Sort.type0
   (split_record_context split_domain_alias_type) direct_B Sort.type0
   (Ast.mkApps split_projected_function [direct_true])
   (Ast.mkApps split_projected_function [rhs]).

Example split_projected_application_accepts :
 graph split_body (split_projection_application_request (Ast.tConst direct_alias_kn [])) (Some true).
Proof. split_graph. Qed.
Example split_projected_application_rejects :
 graph split_body (split_projection_application_request direct_false) (Some false).
Proof. split_graph. Qed.

Definition split_long_function_type := direct_arrow direct_B split_function_type.
Definition split_long_application_request :=
 split_compare (split_record_context split_long_function_type) direct_B Sort.type0
   (split_record_context (split_type_alias split_long_function_type)) direct_B Sort.type0
   (Ast.mkApps split_projected_function [direct_true;direct_false])
   (Ast.mkApps split_projected_function [Ast.tConst direct_alias_kn [];direct_false]).
Example split_projected_spine_accepts : graph split_body split_long_application_request (Some true).
Proof. split_graph. Qed.

(** The second argument's domain uses each side's own first argument. *)
Definition split_dependent_function_type := Ast.tProd direct_name (Ast.tSort Sort.type0)
  (direct_arrow (Ast.tRel 0) (Ast.tRel 1)).
Definition split_dependent_context := [Ast.Env.vass direct_name split_dependent_function_type].
Definition split_dependent_request :=
 split_compare split_dependent_context direct_B Sort.type0 split_dependent_context
   (split_type_alias direct_B) Sort.type0
   (Ast.mkApps (Ast.tRel 0) [direct_B;direct_true])
   (Ast.mkApps (Ast.tRel 0) [split_type_alias direct_B;Ast.tConst direct_alias_kn []]).
Example split_dependent_spine_accepts : graph split_body split_dependent_request (Some true).
Proof. split_graph. Qed.

(** Exercise the partial fixed point itself using an opaque graph witness. *)
Example split_projected_spine_computes :
 value (template_split_run direct_parameterized_env template_exact_universes split_long_application_request)
   (ex_intro _ _ split_projected_spine_accepts) = Some true.
Proof. lazy. reflexivity. Qed.

(** Different convertible binder domains force inference in the two extended
    contexts. Two aliases prevent the one-step syntax shortcut from settling it. *)
Definition split_double_alias A := split_type_alias (split_type_alias A).
Definition split_type_family := direct_arrow direct_B (Ast.tSort Sort.type0).
Definition split_type_family' := direct_arrow (split_double_alias direct_B) (Ast.tSort Sort.type0).
Definition split_product_left := Ast.tProd direct_name split_type_family
 (Ast.mkApps (Ast.tRel 0) [direct_true]).
Definition split_product_right := Ast.tProd direct_name split_type_family'
 (Ast.mkApps (Ast.tRel 0) [Ast.tConst direct_alias_kn []]).

Example split_products_need_recursive_comparison :
 template_partial_shortcut split_product_left split_product_right = false.
Proof. reflexivity. Qed.
Example split_product_right_binder_type :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_local (request_infer [Ast.Env.vass direct_name split_type_family'] (Ast.tRel 0)))
   (Some split_type_family').
Proof. split_graph. Qed.
Example split_products_preserve_both_binders :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_compare [] (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     [] (Ast.tSort Sort.type0) (Sort.super Sort.type0) split_product_left split_product_right) (Some true).
Proof. split_graph. Qed.

Definition split_record_left := direct_parameterized_type direct_B.
Definition split_record_right := direct_parameterized_type (split_double_alias direct_B).
Example split_record_eta_uses_both_parameters :
 graph split_body (split_compare [Ast.Env.vass direct_name split_record_left] split_record_left Sort.type0
   [Ast.Env.vass direct_name split_record_right] split_record_right Sort.type0
   (Ast.tRel 0) (direct_parameterized_box (split_double_alias direct_B)
     (Ast.tProj direct_parameterized_projection (Ast.tRel 0)))) (Some true).
Proof. split_graph. Qed.
Example split_record_fields_reject :
 graph split_body (split_compare [] split_record_left Sort.type0 [] split_record_right Sort.type0
   (direct_parameterized_box direct_B direct_true)
   (direct_parameterized_box (split_double_alias direct_B) direct_false)) (Some false).
Proof. split_graph. Qed.

Definition split_case_predicate A indices : Ast.predicate Ast.term :=
 {| Ast.puinst := []; Ast.pparams := [A]; Ast.pcontext := [direct_name];
    Ast.preturn := A; Ast.pinvert := indices |}.
Definition split_identity_let A t := Ast.tLetIn direct_name t A (Ast.tRel 0).
Definition split_case_term A indices term :=
 Ast.tCase direct_parameterized_case_info (split_case_predicate A indices) (Ast.tRel 0)
   [direct_field_branch term].
Definition split_case_context A := [Ast.Env.vass direct_name (direct_parameterized_variant_type A)].
Definition split_case_request indices indices' :=
 split_compare (split_case_context direct_B) direct_B Sort.type0
   (split_case_context (split_double_alias direct_B)) (split_double_alias direct_B) Sort.type0
   (split_case_term direct_B indices (Ast.tRel 0))
   (split_case_term (split_double_alias direct_B) indices'
     (split_identity_let (split_double_alias direct_B)
       (split_identity_let (split_double_alias direct_B) (Ast.tRel 0)))).

Example split_case_branch_right_context :
 (match template_inductive direct_parameterized_case_env direct_parameterized_variant with
  | Some (md,id) =>
    match nth_error id.(Ast.Env.ind_ctors) 0 with
    | Some cd => template_fields_context direct_parameterized_variant [] md cd
        [split_double_alias direct_B] [direct_name]
    | None => None
    end
  | None => None end) =
 Some [Ast.Env.vass direct_name (split_double_alias direct_B)].
Proof. reflexivity. Qed.
Example split_cases_preserve_both_branch_contexts :
 graph (TemplateSplit.step direct_parameterized_case_env template_exact_universes)
   (split_case_request (Some []) (Some [])) (Some true).
Proof. split_graph. Qed.
Example split_cases_without_stored_indices :
 graph (TemplateSplit.step direct_parameterized_case_env template_exact_universes)
   (split_case_request None None) (Some true).
Proof. split_graph. Qed.
Example split_cases_with_one_stored_index_vector :
 graph (TemplateSplit.step direct_parameterized_case_env template_exact_universes)
   (split_case_request (Some []) None) (Some true).
Proof. split_graph. Qed.

Definition split_fix_block A body : TemplateBasicAst.mfixpoint Ast.term :=
 [{| TemplateBasicAst.dname := direct_name; TemplateBasicAst.dtype := direct_arrow A A;
     TemplateBasicAst.dbody := Ast.tLambda direct_name A body; TemplateBasicAst.rarg := 0 |}].
Definition split_fix_request body :=
 split_compare direct_value_context direct_B Sort.type0
   [Ast.Env.vass direct_name (split_double_alias direct_B)] (split_double_alias direct_B) Sort.type0
   (Ast.mkApps (Ast.tFix (split_fix_block direct_B direct_true) 0) [Ast.tRel 0])
   (Ast.mkApps (Ast.tFix (split_fix_block (split_double_alias direct_B) body) 0) [Ast.tRel 0]).
Example split_fix_blocks_keep_declared_types :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_fix_request (Ast.tConst direct_alias_kn [])) (Some true).
Proof. split_graph. Qed.
Example split_fix_blocks_reject_body_difference :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_fix_request direct_false) (Some false).
Proof. split_graph. Qed.

Definition split_cofix_block A body : TemplateBasicAst.mfixpoint Ast.term :=
 [{| TemplateBasicAst.dname := direct_name; TemplateBasicAst.dtype := A;
     TemplateBasicAst.dbody := Ast.mkApps (Ast.tConstruct direct_coind 0 []) [body];
     TemplateBasicAst.rarg := 0 |}].
Example split_cofix_blocks_keep_declared_types :
 graph (TemplateSplit.step direct_env template_exact_universes)
   (split_compare [] direct_C Sort.type0 [] (split_double_alias direct_C) Sort.type0
     (Ast.tCoFix (split_cofix_block direct_C direct_true) 0)
     (Ast.tCoFix (split_cofix_block (split_double_alias direct_C) (Ast.tConst direct_alias_kn [])) 0)) (Some true).
Proof. split_graph. Qed.

Example split_inferred_entry_accepts :
 infer_template_conversion_split direct_env template_exact_universes []
   (Ast.mkApps direct_id [direct_true]) direct_true ↦ Some true.
Proof.
 eapply template_split_infer_entry with (A := direct_B) (B := direct_B)
   (s := subst_instance_sort [] Sort.type0) (r := subst_instance_sort [] Sort.type0) (agreement := true).
 all: try solve [split_graph].
 apply template_split_graph_value. split_graph.
Qed.

Example split_inferred_entry_checks_types_before_values :
 infer_template_conversion_split direct_env template_exact_universes []
   direct_true (Ast.tSort Sort.type0) ↦ Some false.
Proof.
 eapply template_split_infer_entry with (A := direct_B) (B := Ast.tSort (Sort.super Sort.type0))
   (s := subst_instance_sort [] Sort.type0) (r := Sort.super (Sort.super Sort.type0)) (agreement := false).
 all: try solve [split_graph].
 apply hasdef_ret.
Qed.
End TemplateConversionTwoContextsTests.

(** * [TemplateConversionTwoContextsParityTests] *)
From MetaRocq.Common Require UnivConstraintType uGraph.
From MetaRocq.PCUIC Require PCUICReflect.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests PCUICSafeConversionAttemptTests.
Module TemplateConversionTwoContextsParityTests.
Arguments existT {A P}.
(** The two-context partial checker on the same certified fixtures. Each proof constructs
    its finite recursive call graph without an execution budget.
    Supplied typing witnesses are retained to share fixtures; the raw checker
    does not inspect them. One annotation-erasure collision is asserted as an
    explicit difference, rather than excluded from the suite. *)
Import utils.
Import config BasicAst Universes UnivConstraintType uGraph.
Import PCUICAst PCUICTyping PCUICReflect.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionTestFixtures.TemplateConversionObservation TemplateConversionTwoContexts TemplateConversionTwoContextsTests PCUICSafeConversionAttemptTests.
Import Partial PFix.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

Definition split_family_answer {Σ : global_env_ext} {Γ t u A s}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
  match trans_global Σ with
  | Some (env,_) => isconv_template_split env.(Ast.Env.declarations)
      (template_universes Σ)
      (trans_local Γ) (trans A) s (trans t) (trans u)
  | None => p_ret None end.

Example split_projection_parameter_annotations_have_identical_erasure :
  trans (view_par_proj [tInd view_record_ind [] []] (tRel 0)) =
  trans (view_par_proj [view_boxed_record] (tRel 0)).
Proof. reflexivity. Qed.

Section FamilyTests0.

#[local] Instance component_env_primitive_free_1 : PrimitiveFree component_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).

Example split_attempt_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_total_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_complete_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_later_case_branch_refutation
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_parameterized_later_branch_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_true) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (component_param_case component_zeta_B component_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_relevant_iota_left_skips_normalization
    (ht : ∥ typing component_env []
      (component_value_case component_true component_true) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_relevant_iota_right_skips_normalization
    (ht : ∥ typing component_env [] component_false component_B ∥)
    (hu : ∥ typing component_env []
      (component_value_case component_false component_true) component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_parameterized_iota_substitutes_field
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_total_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_complete_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_neutral_against_constructor
    (ht : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hu : ∥ typing component_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests0.

Section FamilyTests1.

#[local] Instance component_recursive_env_primitive_free_2 : PrimitiveFree component_recursive_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).

Example split_attempt_retained_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_total_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_complete_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_fast_fix_constructor_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_fast_fix_beta_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_fast_fix_nested_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false) component_fix_argument_beta)) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_true component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_fast_fix_later_recursive_argument
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_binary_apply component_fix_later_block (tRel 0) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests1.

Section FamilyTests2.

#[local] Instance component_observed_env_primitive_free_3 : PrimitiveFree component_observed_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥).

Example split_attempt_fast_cofix_projection_left
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_fast_cofix_projection_right
    (ht : ∥ typing component_observed_env [] component_true component_B ∥)
    (hu : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests2.

Section FamilyTests3.

#[local] Instance component_singleton_env_primitive_free_4 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_singleton_reflexive_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_singleton_right_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_singleton_dependent_guard_uses_proof_irrelevance
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_singleton_dependent_guard_on_right
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_singleton_guard_in_application_head
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_singleton_function_application component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_singleton_guard_in_relevant_case_scrutinee
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_value_case (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_singleton_assigned_type_exposes_eta
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_guarded_fix_later_recursive_argument
    (ht : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_true component_B ∥)
    (hs : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_nested_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true))) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests3.

Section FamilyTests4.

#[local] Instance view_record_env_primitive_free_5 : PrimitiveFree view_record_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf view_record_env ∥) (hInj : ∥ Property1 view_record_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity view_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_record_env ∥).

Example split_attempt_record_eta_skips_normalization
    (ht : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context
      view_record_value view_record_type ∥)
    (hAs : ∥ typing view_record_env view_record_context
      view_record_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_inductive_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [view_beta]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tRel 0]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_inductive_argument_handles_growth
    (ht : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_name]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_other_name]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_inductive_arguments_rejected_without_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_record_ind [] []]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_box_ind [] [tInd view_record_ind [] []]])
      (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ (tSort Sort.type1)
      (tSort (Sort.super Sort.type1)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_constructor_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [view_beta]) view_record_type ∥)
    (hu : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [tRel 0]) view_record_type ∥)
    (hAs : ∥ typing view_record_env Γ
      view_record_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_case_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee view_beta) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (tRel 0)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_projection_handles_growing_argument
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_name 1))) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_other_name 1))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_projection_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee view_beta)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee (tRel 0))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_dependent_arguments_skip_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [view_beta; tRel 1]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [tRel 0; tRel 1]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_branch_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_indices_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

(** The two raw inputs are identical: rejecting their erased annotation
    difference would contradict reflexivity. This synthetic certified fixture
    supplies typing assumptions rather than constructing their witnesses. *)
Example split_attempt_projection_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_par_proj [tInd view_record_ind [] []] (tRel 0))
      view_boxed_record ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
    (hAs : ∥ typing view_record_env view_app_context view_boxed_record
      (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_case_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tInd view_record_ind [] []))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info
        (view_cell_pred (tInd view_box_ind [] [tInd view_record_ind [] []]))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_dependent_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tInd view_cell_ind [] [tRel 0]) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_frame_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_return_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate view_beta)
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate (tRel 0))
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hAs : ∥ typing view_record_env view_app_context
      view_beta (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_case_scrutinee_handles_growth
    (ht : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_name 1)) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_other_name 1)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_function_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_case_parameter_handles_growth
    (ht : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_other_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_parameter_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_case_branch_handles_growth
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_case_return_handles_growth
    (ht : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hu : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_other_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hAs : ∥ typing view_record_env view_case_return_context
      view_case_function_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_fix_body_handles_growth
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_name) 0) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_other_name) 0) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_fix_spine_argument_handles_growth
    (ht : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_name) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_other_name) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_fix_argument_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_mutual_fix_second_body_skips_normalization
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_name) 1) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_other_name) 1) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_retained_case_parameter_and_branch_reduce_together
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests4.

Section FamilyTests5.

#[local] Instance view_dependent_record_env_primitive_free_6 : PrimitiveFree view_dependent_record_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf view_dependent_record_env ∥) (hInj : ∥ Property1 view_dependent_record_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity view_dependent_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_dependent_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_dependent_record_env ∥).

Example split_attempt_dependent_record_eta_skips_normalization
    (ht : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      (tRel 0) view_dependent_record_type ∥)
    (hu : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_value view_dependent_record_type ∥)
    (hAs : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests5.

Section FamilyTests6.

#[local] Instance view_empty_record_env_primitive_free_7 : PrimitiveFree view_empty_record_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf view_empty_record_env ∥) (hInj : ∥ Property1 view_empty_record_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity view_empty_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_empty_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_empty_record_env ∥).

Example split_attempt_empty_record_stuck_values_skip_normalization
    (ht : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 0) view_empty_record_type ∥)
    (hu : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 1) view_empty_record_type ∥)
    (hAs : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      view_empty_record_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests6.

Section FamilyTests7.

#[local] Instance component_singleton_extra_env_primitive_free_8 : PrimitiveFree component_singleton_extra_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥).

Example split_attempt_stuck_singleton_branch_congruence
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_stuck_case_zeta (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_context
      (component_I component_true) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_stuck_singleton_branch_refutation
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 1)) (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 2)) (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_I component_true) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End FamilyTests7.

Section ConstantInstances.
#[local] Instance view_const_env_primitive_free_9 : PrimitiveFree view_const_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf view_const_env ∥) (hInj : ∥ Property1 view_const_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity view_const_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_const_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_const_env ∥).

Example split_attempt_constant_instances_under_constraints {Γ}
    (ht : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing view_const_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End ConstantInstances.

Section DistinctInstances.
#[local] Instance attempt_distinct_instance_env_primitive_free_10 : PrimitiveFree attempt_distinct_instance_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_distinct_instance_env ∥)
  (hInj : ∥ Property1 attempt_distinct_instance_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_distinct_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_distinct_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_distinct_instance_env ∥).

Example split_attempt_constant_distinct_instances {Γ}
    (ht : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_distinct_instance_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End DistinctInstances.

Section RecursiveFrames.
#[local] Instance component_recursive_env_primitive_free_11 : PrimitiveFree component_recursive_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).

Example split_attempt_fix_different_recursive_arguments
    (ht : ∥ typing component_recursive_env []
      (tFix (component_fix_two_block component_false) 0) component_fix_two_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix attempt_fix_other_rarg 0) component_fix_two_type ∥)
    (hs : ∥ typing component_recursive_env [] component_fix_two_type (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End RecursiveFrames.

Section RecursiveMetadata.
#[local] Instance attempt_metadata_env_primitive_free_12 : PrimitiveFree attempt_metadata_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).

Example split_attempt_fix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [component_fix_def component_false] (tRel 0)) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [attempt_change_sort attempt_metadata_sort
        (component_fix_def component_zeta_false)] (tRel 0)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_cofix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_zeta_false)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_cofix_convertible_sorts_still_refutes_bodies
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_true)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End RecursiveMetadata.

Section InstantiatedTelescopes.
#[local] Instance attempt_poly_env_primitive_free_13 : PrimitiveFree attempt_poly_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).

Example split_attempt_ind_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_b] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_context
      (tSort (sType view_univ_a)) (tSort (Sort.super (sType view_univ_a))) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_constructor_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_a] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_b] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_value_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) (tSort (sType view_univ_a)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End InstantiatedTelescopes.

Section ProjectionInstances.
#[local] Instance view_instance_env_primitive_free_14 : PrimitiveFree view_instance_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf view_instance_env ∥) (hInj : ∥ Property1 view_instance_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity view_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_instance_env ∥).

Example split_attempt_projection_convertible_instances
    (ht : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tProj (mkProjection view_record_ind 0 0) [view_univ_a] [] Sort.type1 (tRel 0))
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tProj (mkProjection view_record_ind 0 0) [view_univ_b] [] Sort.type1 (tRel 0))
      (tSort Sort.type0) ∥)
    (hs : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End ProjectionInstances.

Section BranchNames.
#[local] Instance component_env_primitive_free_15 : PrimitiveFree component_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).

Example split_attempt_branch_names_do_not_block_acceptance
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_B component_zeta_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_branch_names_do_not_block_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_zeta_B component_true) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End BranchNames.

Section RecursiveIndices.
#[local] Instance component_recursive_env_primitive_free_16 : PrimitiveFree component_recursive_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).

Example split_attempt_distinct_opaque_cofix_indices
    (ht : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 1) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End RecursiveIndices.

Section PairedGuards.
#[local] Instance component_singleton_env_primitive_free_17 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_distinct_dependent_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_nested_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 3 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 2 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_preserve_refutations
    (ht : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_chain false 2 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_chain true 3 (tRel 2)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuards.

Section PairedGuardComponents.
#[local] Instance component_singleton_env_primitive_free_18 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_distinct_guards_in_application_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_under_product_binders
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_under_function_eta
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function false) attempt_guard_function_type ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function true) attempt_guard_function_type ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      attempt_guard_function_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_constructor_arguments
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor false 2 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor true 3 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_P (component_ByProof (tRel 0))) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_constructor_guards_preserve_refutations
    (ht : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_constructor false 2 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hu : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_constructor true 3 (tRel 2)) (component_P (component_ByProof (tRel 0))) ∥)
    (hs : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (component_P (component_ByProof (tRel 0))) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_inductive_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application false)) (tSort Sort.type1) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application true)) (tSort Sort.type1) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardComponents.

Section CaseSortMetadata.
#[local] Instance attempt_metadata_env_primitive_free_19 : PrimitiveFree attempt_metadata_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).

Example split_attempt_case_convertible_predicate_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_true)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_case_convertible_sorts_with_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_false) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_case_convertible_sorts_refute_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End CaseSortMetadata.

Section CaseInstanceMetadata.
#[local] Instance attempt_poly_env_primitive_free_20 : PrimitiveFree attempt_poly_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).

Example split_attempt_case_convertible_instances_and_sorts
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_case_convertible_instances_with_changed_branch
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case_zeta_branch [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End CaseInstanceMetadata.

Section PairedGuardRecord.
#[local] Instance attempt_guard_record_env_primitive_free_21 : PrimitiveFree attempt_guard_record_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).

Example split_attempt_distinct_guards_under_record_eta
    (ht : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record false) view_record_type ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record true) view_record_type ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_family_context
      view_record_type (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardRecord.

Section PairedGuardCases.
#[local] Instance component_singleton_env_primitive_free_22 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_distinct_guards_in_case_branches
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_later_case_branch_refute
    (ht : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) (attempt_guard_family_application false)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) attempt_guard_other_argument) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_converted_branch_contexts
    (ht : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_B false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_zeta_B true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_param_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardCases.

Section PairedGuardCaseMetadata.
#[local] Instance attempt_guard_case_metadata_env_primitive_free_23 : PrimitiveFree attempt_guard_case_metadata_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_guard_case_metadata_env ∥) (hInj : ∥ Property1 attempt_guard_case_metadata_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_guard_case_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_case_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_case_metadata_env ∥).

Example split_attempt_distinct_guards_in_cases_with_convertible_sorts
    (ht : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_case_metadata [] (Sort.super attempt_metadata_sort)
        (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp))) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardCaseMetadata.

Section PairedGuardProjections.
#[local] Instance attempt_guard_record_env_primitive_free_24 : PrimitiveFree attempt_guard_record_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).

Example split_attempt_distinct_guards_in_projection_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection false) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection true) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (lift0 1 (attempt_guard_family_application false)) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_projection_scrutinees
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 1)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_projection_scrutinees_refute
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 3)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardProjections.

Section PairedGuardNestedCase.
#[local] Instance component_singleton_env_primitive_free_25 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_distinct_guards_in_nested_case_scrutinees
    (ht : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardNestedCase.

Section PairedGuardFixpoints.
#[local] Instance component_singleton_env_primitive_free_26 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_distinct_guards_in_nonrecursive_fix_argument
    (ht : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_fix_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_fix_bodies
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_fix_arguments_refute
    (ht : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_fix_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
        (tApp component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner
          (tFix attempt_guard_fix_block 0) (tRel 2))
        (attempt_guard_chain true 2 (tRel 3))) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardFixpoints.

Section PairedGuardCofixpoints.
#[local] Instance attempt_guard_cofix_env_primitive_free_27 : PrimitiveFree attempt_guard_cofix_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_guard_cofix_env ∥) (hInj : ∥ Property1 attempt_guard_cofix_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_guard_cofix_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_cofix_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_cofix_env ∥).

Example split_attempt_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_total_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_complete_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_cofix_bodies
    (ht : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block false) 0) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block true) 0) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_distinct_guards_in_cofix_arguments_refute
    (ht : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application true (tRel 2)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)]) component_C (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardCofixpoints.

Section PairedGuardFunctionAnnotations.
#[local] Instance component_singleton_env_primitive_free_28 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_total_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_complete_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_function_eta_with_convertible_products_refutes_bodies
    (ht : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type1 Sort.type1
        (attempt_guard_function_domain (component_ByProof (tRel 0))) (tSort Sort.type0) (tRel 3)
        (tLambda component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
          (lift0 1 attempt_guard_other_argument))) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardFunctionAnnotations.

Section PairedGuardRecordAnnotations.
#[local] Instance attempt_guard_record_env_primitive_free_29 : PrimitiveFree attempt_guard_record_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).

Example split_attempt_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_total_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_complete_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

Example split_attempt_record_eta_with_convertible_parameters_refutes_fields
    (ht : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type1 Sort.type1
        (attempt_guard_parameterized_record (component_ByProof (tRel 0))) (tSort Sort.type0) (tRel 3)
        (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0))
          (attempt_guard_parameterized_record (component_ByProof (tRel 1))) (tRel 2)
          (attempt_guard_chain true 2 (tRel 4)))) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardRecordAnnotations.

Section PairedGuardRecursiveMetadata.
#[local] Instance component_singleton_env_primitive_free_30 : PrimitiveFree component_singleton_env.
Proof. reflexivity. Qed.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example split_attempt_recursive_metadata_refutation_after_paired_codomain_guards
    (ht : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application false 0) (attempt_guard_recursive_result false) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application true 1) (attempt_guard_recursive_result false) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result false) (tSort Sort.type0) ∥) :
  split_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hHeads hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_split_graph_value; split_graph | reflexivity]. Qed.

End PairedGuardRecursiveMetadata.
End GuardParameters.
End TemplateConversionTwoContextsParityTests.

Export TemplateConversionContextTransportTests TemplateConversionTwoContextsTotalTests TemplateConversionTwoContextsInferredTests TemplateConversionTwoContextsTests TemplateConversionTwoContextsParityTests.
