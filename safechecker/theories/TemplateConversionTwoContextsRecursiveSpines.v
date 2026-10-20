(* Distributed under the terms of the MIT license. *)
(** Applied recursive heads retain the selected declaration and the exact
    incoming type of their original spine certificate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTranslation
 TemplateConversionRank TemplateConversionApplicationProgress TemplateConversionSpine TemplateConversionPositive TemplateSyntaxEquality
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICSafeConversionView PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsReader
 TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsSpineAgreement TemplateConversionTwoContextsNeutralAgreement
 TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsRecursiveAgreement
 TemplateConversionInference TemplateConversionComparison PCUICConversionCongruence
 TemplateConversionPartialSoundness TemplateConversionTwoContextsProgress PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Selectors.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_split_fix_spine_requests j (cert : C.certified_derivation Σ j) : Prop :=
 match j with
 | C.nj_neutral Γ t _ _ _ =>
   match decompose_app t with
   | (tFix ds idx,args) => exists decl n T (walk : C.deep_spine Σ Γ (tFix ds idx) decl.(dtype) args n T),
       nth_error ds idx = Some decl /\ ∥ typing Σ Γ (tFix ds idx) decl.(dtype) ∥ /\ csize walk < csize cert
   | _ => True end
 | _ => True end.

Lemma template_split_retained_fix_spine j (cert : C.certified_derivation Σ j) :
 template_split_fix_spine_requests j cert.
Proof.
 induction cert; cbn [template_split_fix_spine_requests] in *; try exact I.
 - destruct (decompose_app (tApp na sA sB A B f a)) as [h args] eqn:shape.
   destruct h; try exact I. exfalso.
   pose proof (f_equal fst shape) as heads.
   change (head (mkApp (mk_app_annot na sA sB A B a) f) = tFix mfix idx) in heads.
   rw head_tapp in heads. unfold C.isFixApp in e. rw heads in e. discriminate.
 - rw (decompose_app_mkApps (tFix mfix idx) args eq_refl).
   exists decl, nargs, A, cert3. split; [assumption|]. split.
   + apply sq. eapply type_Fix; try eassumption. exact (typing_wf_local t).
   + change (csize cert3 < S (csize cert1 + csize cert2 + csize cert3)). lia.
 - unfold template_split_fix_spine_requests in *.
   destruct (decompose_app t) as [h args] eqn:shape. destruct h; try exact I.
   destruct IHcert1 as [decl [normal_args [result_type [walk [selected [typed smaller]]]]]].
   exists decl, normal_args, result_type, walk. split; [exact selected|]. split; [exact typed|].
   change (csize walk < S (csize cert1 + csize cert2)). lia.
Qed.
End Selectors.

Section FixSpines.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_fix_application_agreement Γ Δ ds es idx idx' args bs
 (nonempty : args <> []) (nonempty' : bs <> []) evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ
   (mkApps (tFix ds idx) args) (mkApps (tFix es idx') bs)) evidence)
 (earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
   forall s, typing Σ Ξ T (tSort s) ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (mkApps (tFix ds idx) args) (mkApps (tFix es idx') bs).
Proof.
 intro contexts.
 destruct represented as [[n [m [A [B [s [r [left [right forest]]]]]]]] syntax].
 pose proof (blocksL := retained_neutral_fix_requests _ left).
 pose proof (blocksR := retained_neutral_fix_requests _ right).
 unfold neutral_fix_requests in blocksL, blocksR.
 rw (decompose_app_mkApps (tFix ds idx) args eq_refl) in blocksL.
 rw (decompose_app_mkApps (tFix es idx') bs eq_refl) in blocksR.
 destruct blocksL as [[nfL [blockL smallerL]] _].
 destruct blocksR as [[nfR [blockR smallerR]] _].
 pose proof (spineL := template_split_retained_fix_spine _ left).
 pose proof (spineR := template_split_retained_fix_spine _ right).
 unfold template_split_fix_spine_requests in spineL, spineR.
 rw (decompose_app_mkApps (tFix ds idx) args eq_refl) in spineL.
 rw (decompose_app_mkApps (tFix es idx') bs eq_refl) in spineR.
 destruct spineL as [decl [nargs [T [walkL [selectedL [[typedL] lowerL]]]]]].
 destruct spineR as [decl' [nbs [U [walkR [selectedR [[typedR] lowerR]]]]]].
 assert (block_bound : csize blockL + csize blockR <= comparison_forest_size evidence.1).
 { rw forest. change (csize blockL + csize blockR <= csize left + (csize right + 0)).
   change (csize blockL < csize left) in smallerL.
   change (csize blockR < csize right) in smallerR. lia. }
 assert (spine_bound : csize walkL + csize walkR <= comparison_forest_size evidence.1).
 { rw forest. change (csize walkL + csize walkR <= csize left + (csize right + 0)). lia. }
 pose proof (heads := template_split_recursive_head_agreement wfΣ hInj hNorm hComparison declarations
   Γ Δ false ds es idx idx' decl.(dtype) decl'.(dtype) nfL nfR
   typedL typedR blockL blockR evidence block_bound earlier_types earlier_values).
 apply (template_split_spine_application_agreement wfΣ hInj declarations Γ Δ contexts evidence
   earlier_heads earlier_values (tFix ds idx) decl.(dtype) args nargs T walkL
   (tFix es idx') decl'.(dtype) bs nbs U walkR spine_bound
   eq_refl eq_refl eq_refl eq_refl nonempty nonempty').
 - rw (template_trans_application_spine (tFix ds idx) args eq_refl eq_refl nonempty). reflexivity.
 - rw (template_trans_application_spine (tFix es idx') bs eq_refl eq_refl nonempty'). reflexivity.
 - exact heads.
 - apply (template_split_immediate_inference declarations (template_constraint_universes Σ)
     (trans_local Γ) (trans (tFix ds idx)) _ 1 I).
   exact (template_infer_trans_fix declarations (template_constraint_universes Σ) 0 Γ ds idx decl selectedL).
 - apply (template_split_immediate_inference declarations (template_constraint_universes Σ)
     (trans_local Δ) (trans (tFix es idx')) _ 1 I).
   exact (template_infer_trans_fix declarations (template_constraint_universes Σ) 0 Δ es idx' decl' selectedR).
 - exact contexts.
Qed.
End FixSpines.

Definition template_split_applied_fixpoints (t u : term) : bool :=
 match decompose_app t, decompose_app u with
 | (tFix _ _,_ :: _), (tFix _ _,_ :: _) => true
 | _,_ => false end.

Theorem template_split_retained_fix_spines_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations Γ Δ t u evidence
 (represented : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) evidence)
 (heads : template_split_applied_fixpoints t u = true)
 (earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
   forall s, typing Σ Ξ T (tSort s) ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 unfold template_split_applied_fixpoints in heads.
 destruct (decompose_app t) as [h args] eqn:left_shape.
 destruct (decompose_app u) as [k bs] eqn:right_shape.
 destruct h; try discriminate heads; destruct k; try discriminate heads.
 all: destruct args as [|a args]; try discriminate heads; destruct bs as [|b bs]; try discriminate heads.
 pose proof (decompose_app_inv left_shape) as left_source.
 pose proof (decompose_app_inv right_shape) as right_source.
 rw left_source right_source in represented |- *.
 exact (template_split_fix_application_agreement wfΣ hInj hNorm hComparison declarations
   Γ Δ _ _ _ _ (a :: args) (b :: bs) ltac:(discriminate) ltac:(discriminate) evidence represented
   earlier_heads earlier_types earlier_values).
Qed.
