(* Distributed under the terms of the MIT license. *)
(** Context conversion preserves typing, but cannot preserve a bound on
    the head normalization of the type returned by the bare type reader. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst
 PCUICCumulativitySpec PCUICWfUniverses PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionTranslation TemplateConversionTypedTests TemplateConversionPartial
 TemplateConversionPartialGraph TemplateConversionPartialReaderProgress
 TemplateConversionPartialTests TemplateConversionRank TemplateConversionHeadOrder
 TemplateConversionPartialOrder TemplateConversionContextOrder
 PCUICCertifiedComparisonOrder PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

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
 split; [exact (transport_reader_sort Γ wfΓ)|]. split; reflexivity.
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
 - split; reflexivity.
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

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
Context {cf : checker_flags} {Σ : global_env_ext}.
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

Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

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

Section RawReaders.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma transport_reader_infers depth :
 graph (TemplatePartial.step declarations universes)
   (request_infer (trans_local (transport_reader_context depth)) (Ast.tRel 0))
   (Some (trans (transport_reader_type depth))).
Proof.
 eapply template_partial_immediate_inference with (fuel := 1); [exact I|].
 change (Some (Ast.lift 1 0 (trans (transport_reader_type depth))) = Some (trans (transport_reader_type depth))).
 rw -trans_lift transport_reader_type_lift. reflexivity.
Qed.
End RawReaders.

(** Both comparisons have constructed source typings above. The additional
    reductions belong to the inferred function type, not to the subjects. *)
Example transport_reader_application_plain :
 graph (TemplatePartial.step [] template_exact_universes)
   (request_neutral (trans_local (transport_reader_context 0))
     (trans (transport_reader_application 0)) (trans (transport_reader_application 1))) (Some false).
Proof. unfold graph. template_graph. Qed.

Example transport_reader_application_wrapped :
 graph (TemplatePartial.step [] template_exact_universes)
   (request_neutral (trans_local (transport_reader_context 3))
     (trans (transport_reader_application 0)) (trans (transport_reader_application 1))) (Some false).
Proof. unfold graph. template_graph. Qed.

Example transport_reader_application_computes :
 value (template_partial_run [] template_exact_universes
   (request_neutral (trans_local (transport_reader_context 3))
     (trans (transport_reader_application 0)) (trans (transport_reader_application 1))))
   (ex_intro _ _ transport_reader_application_wrapped) = Some false.
Proof. vm_compute. reflexivity. Qed.
