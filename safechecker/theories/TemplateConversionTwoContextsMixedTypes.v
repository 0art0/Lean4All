(* Distributed under the terms of the MIT license. *)
(** Sorted canonical heads and neutral types cannot be convertible. The
    operational proof retains both original weak-head queries. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionRank
 TemplateConversionNeutralProgress TemplateConversionEnvironment TemplateConversionRecordTelescope
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutral
 TemplateConversionTwoContextsFunctions TemplateConversionTwoContextsProgress TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralValues
 TemplateConversionTwoContextsTypeValues
 TemplateConversionTranslation TemplateConversionSpine TemplateSyntaxEquality
 TemplateConversionTwoContextsProgress PCUICSafeConversionAttemptProperties PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_canonical_type (t : term) : bool :=
 match t with tSort _ | tProd _ _ _ _ _ | tInd _ _ _ => true | _ => false end.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_compare_different_type_heads Γ Δ t u
 (shortcut : template_partial_shortcut t u = false)
 (different : match t,u with
   | Ast.tSort _,Ast.tSort _ | Ast.tProd _ _ _,Ast.tProd _ _ _ => False | _,_ => True end)
 (runL : graph body (split_local (request_whnf Γ t)) (Some t))
 (runR : graph body (split_local (request_whnf Δ u)) (Some u))
 (compared : graph body (split_neutral Γ Δ t u) (Some false)) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) (Some false).
Proof.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 change (orec_returns body (TemplateSplit.compare_step declarations universes Γ
   (Ast.tSort Sort.type0) (Sort.super Sort.type0) Δ
   (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) (Some false)).
 unfold TemplateSplit.compare_step. rw shortcut. cbn [Sort.is_sprop Sort.super].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head; exact runL|].
 eapply template_split_bind; [apply template_split_head; exact runR|].
 destruct t; destruct u; try contradiction different; apply template_split_neutral; exact compared.
Qed.


Lemma template_split_mixed_type_graph Γ Δ former other (former_left : bool)
 (canonical : template_split_canonical_type former = true)
 (neutral : template_source_neutral_type_head other)
 (runL : graph body (split_local (request_whnf (trans_local Γ)
   (trans (if former_left then former else other))))
   (Some (trans (if former_left then former else other))))
 (runR : graph body (split_local (request_whnf (trans_local Δ)
   (trans (if former_left then other else former))))
   (Some (trans (if former_left then other else former)))) :
 graph body (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (if former_left then former else other)) (trans (if former_left then other else former))) (Some false).
Proof.
 unfold template_source_neutral_type_head, head in neutral.
 destruct (decompose_app other) as [h args] eqn:spine.
 pose proof (decompose_app_inv spine) as source. subst other.
 destruct former_left; cbn beta iota in runL, runR |- *.
 all: rw trans_mkApps in runL, runR |- *.
 all: destruct h; try contradiction neutral.
 all: destruct former; try discriminate canonical.
 all: destruct args as [|arg args].
 all: repeat match goal with
 | |- context [trans (tInd _ _ ?params)] => is_var params; destruct params as [|param params]
 end.
 all: apply template_split_compare_different_type_heads;
   [reflexivity|exact I|exact runL|exact runR|].
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)).
 all: cbn [TemplateSplit.step TemplateSplit.neutral_step template_partial_shortcut
   eqb_template_term template_surface_step trans Ast.mkApps map].
 all: try constructor.
 all: apply template_split_and_false, template_split_neutral.
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)); constructor.
Qed.
End Graphs.

Lemma template_certified_source_neutral_head {cf : checker_flags} {Σ : global_env_ext} Γ t
 (neutral : C.whne Σ Γ t) : template_source_neutral_type_head t.
Proof.
 change (match C.nj_whne Γ t with
   | C.nj_whne _ t => template_source_neutral_type_head t | _ => True end).
 induction neutral; cbn; try exact I.
 - change (template_source_neutral_type_head (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_source_neutral_type_head in *. now rw head_mkApps.
 - unfold template_source_neutral_type_head. now rw head_mkApps.
 - unfold template_source_neutral_type_head. now rw head_mkApps.
 - unfold template_source_neutral_type_head. now rw head_mkApps.
Qed.

Lemma template_split_canonical_type_former t (canonical : template_split_canonical_type t = true) :
 value_former t = true.
Proof. destruct t; try discriminate canonical; reflexivity. Qed.

Lemma template_split_neutral_not_canonical {cf : checker_flags} {Σ : global_env_ext} Γ t
 (neutral : C.whne Σ Γ t) : template_split_canonical_type t = false.
Proof.
 pose proof (whne_not_value_former _ _ neutral) as not_former.
 destruct t; reflexivity || discriminate not_former.
Qed.

Lemma template_split_type_ctor_canonical_agreement {cf : checker_flags} {Σ : global_env_ext} Γ t u
 (agreement : deep_type_ctor_agree Σ Γ Conv t u) :
 template_split_canonical_type t = template_split_canonical_type u.
Proof.
 destruct agreement; try reflexivity.
 now rw (template_split_neutral_not_canonical _ _ w) (template_split_neutral_not_canonical _ _ w0).
Qed.

Record template_split_mixed_type_frame {cf : checker_flags} {Σ : global_env_ext}
 (p : template_type_origin (Σ := Σ)) : Type := {
 split_mixed_former_left : bool;
 split_mixed_canonical : template_split_canonical_type
   (if split_mixed_former_left then p.(types_left).(problem_left) else p.(types_right).(problem_left)) = true;
 split_mixed_neutral : ∥ C.whne Σ
   (if split_mixed_former_left then p.(types_right).(problem_context) else p.(types_left).(problem_context))
   (if split_mixed_former_left then p.(types_right).(problem_left) else p.(types_left).(problem_left)) ∥
}.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).

Theorem template_split_mixed_types_agreement (p : template_type_origin (Σ := Σ))
 (frame : template_split_mixed_type_frame p) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations p.
Proof.
 destruct frame as [former_left canonical neutral].
 assert (heads : ∥ C.whnf Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥ /\
   ∥ C.whnf Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥).
 { destruct former_left; destruct neutral as [neutral]; split.
   - exact (whnf_of_value_former _ _ (template_split_canonical_type_former _ canonical)).
   - exact (sq (C.dn_whnf_ne Σ _ _ neutral)).
   - exact (sq (C.dn_whnf_ne Σ _ _ neutral)).
   - exact (whnf_of_value_former _ _ (template_split_canonical_type_former _ canonical)). }
 destruct heads as [headL headR].
 assert (different : template_split_canonical_type p.(types_left).(problem_left) <>
   template_split_canonical_type p.(types_right).(problem_left)).
 { destruct former_left; destruct neutral as [neutral];
     rw canonical (template_split_neutral_not_canonical _ _ neutral); discriminate. }
 pose proof (template_type_origin_left p) as [typedL].
 pose proof (template_type_origin_right p) as [typedR].
 pose proof (template_type_origin_right_common wfΣ p) as [typedCommon].
 assert (common_head : ∥ C.whnf Σ p.(types_left).(problem_context) p.(types_right).(problem_left) ∥).
 { eapply (positive_whnf_context_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)).
   - exact (sq typedR).
   - exact (sq (type_Sort Σ _ _ (typing_wf_local typedR) (typing_wf_sort wfΣ typedR))).
   - exact headR.
   - apply sq. constructor.
   - destruct p.(types_right_sort); reflexivity.
   - destruct p.(types_contexts) as [contexts]. apply sq.
     exact (conv_ctx_sym (wfΣ := wfΣ) (typing_wf_local typedL) (typing_wf_local typedR) contexts).
   - exact (sq (typing_wf_local typedL)). }
 assert (refutes : template_type_origin_conversion p -> False).
 { intros [converted]. destruct headL as [headL], common_head as [common_head].
   pose proof (hInj _ Conv _ _ _ _ _ headL common_head typedL typedCommon converted) as agrees.
   exact (different (template_split_type_ctor_canonical_agreement _ _ _ agrees)). }
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (boundL : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 assert (boundR : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 pose proof (runL := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_left) left evidence p.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape)) left_rep boundL headL earlier_heads).
 pose proof (runR := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_right) right evidence p.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape)) right_rep boundR headR earlier_heads).
 unfold template_split_type_agreement.
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison p) as [yes|error no]; [contradiction|].
 destruct former_left; destruct neutral as [neutral].
 - apply (template_split_mixed_type_graph declarations (template_constraint_universes Σ) _ _
     p.(types_left).(problem_left) p.(types_right).(problem_left) true canonical); try assumption.
   change (template_source_neutral_type_head p.(types_right).(problem_left)).
   exact (template_certified_source_neutral_head _ _ neutral).
 - apply (template_split_mixed_type_graph declarations (template_constraint_universes Σ) _ _
     p.(types_right).(problem_left) p.(types_left).(problem_left) false canonical); try assumption.
   exact (template_certified_source_neutral_head _ _ neutral).
Qed.
End Agreement.

Definition template_split_mixed_type_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ)) :
 option (template_split_mixed_type_frame p).
Proof.
 destruct (Bool.bool_dec (template_split_canonical_type p.(types_left).(problem_left)) true)
   as [canonical|not_canonical].
 - destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ p.(types_right).(problem_left_typed)) as [neutral|]; [|exact None].
   exact (Some {| split_mixed_former_left := true; split_mixed_canonical := canonical;
     split_mixed_neutral := neutral |}).
 - destruct (Bool.bool_dec (template_split_canonical_type p.(types_right).(problem_left)) true)
     as [right_canonical|not_right_canonical]; [|exact None].
   destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed)) as [neutral|]; [|exact None].
   exact (Some {| split_mixed_former_left := false; split_mixed_canonical := right_canonical;
     split_mixed_neutral := neutral |}).
Defined.

Lemma template_split_guarded_neutral_total {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) Γ t T
 (typed : ∥ typing Σ Γ t T ∥) (neutral : C.whne Σ Γ t) :
 guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) t typed <> None.
Proof.
 unfold guarded_neutral_head_typed.
 eapply (guarded_neutral_head_total (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)); [|exact neutral].
 unfold neutral_guard_queries_total. intros. discriminate.
Qed.

Lemma template_split_mixed_type_view_total {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ))
 (frame : template_split_mixed_type_frame p) :
 template_split_mixed_type_view wfΣ hInj hNorm hComparison p <> None.
Proof.
 destruct frame as [former_left canonical neutral].
 destruct former_left; destruct neutral as [neutral].
 - unfold template_split_mixed_type_view.
   destruct (Bool.bool_dec (template_split_canonical_type p.(types_left).(problem_left)) true)
     as [read_canonical|impossible]; [|contradiction].
   destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ p.(types_right).(problem_left_typed)) eqn:read; [discriminate|].
   exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hNorm hComparison _ _ _
     p.(types_right).(problem_left_typed) neutral read).
 - unfold template_split_mixed_type_view.
   destruct (Bool.bool_dec (template_split_canonical_type p.(types_left).(problem_left)) true)
     as [impossible|read_neutral].
   { pose proof impossible as wrong. rw (template_split_neutral_not_canonical _ _ neutral) in wrong. discriminate. }
   destruct (Bool.bool_dec (template_split_canonical_type p.(types_right).(problem_left)) true)
     as [read_canonical|impossible]; [|contradiction].
   destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed)) eqn:read; [discriminate|].
   exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hNorm hComparison _ _ _
     p.(types_left).(problem_left_typed) neutral read).
Qed.

(** Logical normalization is used only to classify a stopped, well-typed
    type. It does not supply a new certificate to the recursive order. *)
Lemma template_split_stopped_type_shape {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) Γ t S
 (typed : typing Σ Γ t (tSort S)) (stopped : C.whnf Σ Γ t) :
 template_split_canonical_type t = true \/ ∥ C.whne Σ Γ t ∥.
Proof.
 pose proof (type_Sort Σ _ _ (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nS [n normal]].
 pose proof (deep_normal_sort_type wfΣ normal) as type_normal.
 destruct (retained_type_head (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) Γ t t S n type_normal
   (sq (C.dn_red_refl Σ Γ t)) (sq stopped)) as [endpoint smaller].
 unfold C.deep_type_whnf in endpoint. depelim endpoint; try (left; reflexivity).
 right. now apply sq.
Qed.

Lemma template_split_neutral_type_view_total {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ))
 (left : C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left))
 (right : C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left)) :
 template_split_neutral_type_view wfΣ hInj hNorm hComparison p <> None.
Proof.
 unfold template_split_neutral_type_view.
 change (match guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed) with
   | Some l => match guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
       _ p.(types_right).(problem_left_typed) with Some r => Some (l, r) | None => None end
   | None => None end <> None).
 destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed)) eqn:readL.
 - destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     _ p.(types_right).(problem_left_typed)) eqn:readR; [discriminate|].
   exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hNorm hComparison _ _ _
     p.(types_right).(problem_left_typed) right readR).
 - exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hNorm hComparison _ _ _
     p.(types_left).(problem_left_typed) left readL).
Qed.

(** The three existing type dispatches exhaust well-typed weak-head forms.
    A residual type comparison therefore requires a genuine head reduction. *)
Theorem template_split_stopped_types_covered {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ))
 (left : C.whnf Σ p.(types_left).(problem_context) p.(types_left).(problem_left))
 (right : C.whnf Σ p.(types_right).(problem_context) p.(types_right).(problem_left)) :
 template_split_exposed_type_heads p.(types_left).(problem_left) p.(types_right).(problem_left) = true \/
 template_split_neutral_type_view wfΣ hInj hNorm hComparison p <> None \/
 template_split_mixed_type_view wfΣ hInj hNorm hComparison p <> None.
Proof.
 destruct (template_type_origin_left p) as [typedL].
 destruct (template_type_origin_right p) as [typedR].
 destruct (template_split_stopped_type_shape wfΣ hInj hNorm hComparison _ _ _ typedL left)
   as [canonicalL|[neutralL]];
 destruct (template_split_stopped_type_shape wfΣ hInj hNorm hComparison _ _ _ typedR right)
   as [canonicalR|[neutralR]].
 - left. destruct p.(types_left).(problem_left); try discriminate canonicalL;
     destruct p.(types_right).(problem_left); try discriminate canonicalR; reflexivity.
 - right; right. apply template_split_mixed_type_view_total.
   exact {| split_mixed_former_left := true; split_mixed_canonical := canonicalL;
     split_mixed_neutral := sq neutralR |}.
 - right; right. apply template_split_mixed_type_view_total.
   exact {| split_mixed_former_left := false; split_mixed_canonical := canonicalR;
     split_mixed_neutral := sq neutralL |}.
 - right; left. now apply template_split_neutral_type_view_total.
Qed.
