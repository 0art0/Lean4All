(* Distributed under the terms of the MIT license. *)
(** Case components are typed independently of the two nodes' result types.
    Relevant scrutinees retain a bounded neutral head certificate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst
 PCUICEquality PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionRank
 PCUICCertifiedComparisonOrder.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialOrder TemplateConversionTypeOrigins TemplateConversionNeutralProgress
 PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsLocalModel TemplateConversionPartialSimulation
 TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralValues
 TemplateConversionTwoContextsConstructors TemplateConversionTwoContextsSpineAgreement PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Typing.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_split_case_right_parameters {Γ ci p p' c c' brs brs' md id T U}
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (left : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (right : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥) :
 ∥ ctx_inst (typing Σ) Γ (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥.
Proof.
 destruct (case_instance_consistent (sq wfΣ) declared left) as [cu].
 destruct (case_instance_consistent (sq wfΣ) declared right) as [cu'].
 destruct (case_parameters (sq wfΣ) declared right) as [walk].
 destruct left as [left]. apply sq.
 assert (reverse : cmp_universe_instance (compare_universe Σ Conv) p'.(puinst) p.(puinst)) by now symmetry.
 unfold ind_telescope in walk |- *.
 exact (ctx_inst_instances (wfΣ := wfΣ) (conv_boundary_ind_lookup declared) cu' cu
   reverse (typing_wf_local left) (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) walk).
Qed.

Lemma template_split_case_right_scrutinee {Γ ci p p' c c' brs brs' md id T U}
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (left : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (right : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
 (indices : ∥ cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥) :
 ∥ typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥.
Proof.
 destruct (case_instance_consistent (sq wfΣ) declared left) as [cu].
 destruct (case_instance_consistent (sq wfΣ) declared right) as [cu'].
 destruct (case_scrutinee (sq wfΣ) declared left) as [typedL].
 destruct (case_scrutinee (sq wfΣ) declared right) as [typedR].
 destruct (case_scrutinee_sorting (sq wfΣ) declared left) as [sorted].
 destruct indices as [walk]. apply sq. eapply type_Cumul; [exact typedR|exact sorted|].
 eapply cumul_Sym. eapply cumul_Ind;
   [exact (typing_wf_local typedL)|exact declared|exact cu|exact cu'|exact instances|exact walk].
Qed.

Lemma template_split_case_right_return {Γ ci p p' c c' brs brs' md id T U}
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (left : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (right : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
 (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥) :
 ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p'.(preturn) (tSort p.(psort)) ∥.
Proof.
 destruct (case_predicate_ctx_conv (sq wfΣ) instances declared left right indices) as [contexts].
 destruct (case_return (sq wfΣ) declared left) as [typedL].
 destruct (case_return (sq wfΣ) declared right) as [typedR].
 pose proof (moved := context_conversion_typing (wfΣ := wfΣ) contexts (typing_wf_local typedL) typedR).
 apply sq. eapply typing_sort_move;
   [exact (typing_wf_sort wfΣ moved)|exact (typing_wf_sort wfΣ typedL)
   |now apply compare_sort_sym'|exact (typing_wf_local moved)|exact moved].
Qed.
End Typing.

Section Certificates.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize cert := (certified_derivation_size _ cert).
Definition template_split_neutral_stop_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ t _ _ _ => fun cert =>
     ∑ stopped : C.whne Σ Γ t, csize stopped < csize cert
 | _ => fun _ => unit
 end cert.

Lemma template_split_retained_neutral_stop j (cert : C.certified_derivation Σ j) :
 template_split_neutral_stop_statement j cert.
Proof.
 induction cert; cbn [template_split_neutral_stop_statement] in *; try exact tt.
 all: try match goal with
 | stopped : C.certified_derivation Σ (C.nj_whne _ _) |- _ =>
   exists stopped;
   match goal with |- _ < certified_derivation_size _ ?parent =>
     apply (comparison_certificate_child_smaller (pack_comparison_certificate stopped) (pack_comparison_certificate parent))
   end;
   unfold comparison_certificate_child;
   cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children];
   cbn [List.In]; auto 12
 end.
 - exists (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr cert1 cert2 e).
   change (S (csize cert1 + csize cert2) <
     S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)).
   pose proof (certified_derivation_size_positive _ cert3). lia.
 - exists (C.dn_whne_case_empty Σ Γ ci p c [] mdecl idecl d e0 e eq_refl t0).
   change (1 < S (csize cert1 + csize cert2 + csize cert3 + csize cert4)).
   pose proof (certified_derivation_size_positive _ cert1). lia.
 - destruct IHcert1 as [stopped smaller]. exists stopped.
   change (csize stopped < S (csize cert1 + csize cert2)). lia.
Qed.
End Certificates.

Section NeutralComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize cert := (certified_derivation_size _ cert).

Theorem template_split_case_neutral_scrutinees Γ Δ t u ind inst params inst' params' md id s r n m A B
 (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Δ u m B r)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) (declared : declared_inductive Σ ind md id)
 (nonrecord : eta_record id = false)
 (typedL : typing Σ Γ t (tInd ind inst params))
 (typedR : typing Σ Δ u (tInd ind inst' params'))
 (common : typing Σ Γ u (tInd ind inst params))
 (sortedL : typing Σ Γ (tInd ind inst params) (tSort (subst_instance_sort inst id.(ind_sort))))
 (sortedR : typing Σ Δ (tInd ind inst' params') (tSort (subst_instance_sort inst' id.(ind_sort))))
 (positiveL : declarative_positive_type Σ Γ (tInd ind inst params))
 (positiveR : declarative_positive_type Σ Δ (tInd ind inst' params'))
 (nonproofL : Sort.is_sprop (subst_instance_sort inst id.(ind_sort)) = false)
 (nonproofR : Sort.is_sprop (subst_instance_sort inst' id.(ind_sort)) = false)
 evidence (bounded : csize left + csize right + 2 <= comparison_forest_size evidence.1)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, typing Σ Ξ V S ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans (tInd ind inst params)) (subst_instance_sort inst id.(ind_sort))
     (trans_local Δ) (trans (tInd ind inst' params')) (subst_instance_sort inst' id.(ind_sort))
     (trans t) (trans u)) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst params) ∥).
Proof.
 destruct (template_split_retained_neutral_stop _ left) as [stopL sizeL].
 destruct (template_split_retained_neutral_stop _ right) as [stopR sizeR].
 pose (queryL := {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
   head_task_stop := C.dn_whnf_ne Σ Γ t stopL |}).
 pose (queryR := {| head_task_end := u; head_task_red := C.dn_red_refl Σ Δ u;
   head_task_stop := C.dn_whnf_ne Σ Δ u stopR |}).
 assert (lowerL : template_partial_evidence_lt
   (template_task_forest (task_head Γ t queryL), template_task_syntax (task_head Γ t queryL)) evidence).
 { left. cbn [fst]. rw template_task_forest_size.
   change (1 + S (csize stopL) < comparison_forest_size evidence.1). lia. }
 assert (lowerR : template_partial_evidence_lt
   (template_task_forest (task_head Δ u queryR), template_task_syntax (task_head Δ u queryR)) evidence).
 { left. cbn [fst]. rw template_task_forest_size.
   change (1 + S (csize stopR) < comparison_forest_size evidence.1). lia. }
 pose proof (runL := earlier_heads Γ t queryL lowerL _ typedL).
 pose proof (runR := earlier_heads Δ u queryR lowerR _ typedR).
 assert (selected : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u)
   ([pack_comparison_certificate left;pack_comparison_certificate right],0)).
 { split; [|reflexivity]. exists n,m,A,B,s,r,left,right. reflexivity. }
 assert (lower : template_partial_evidence_lt
   ([pack_comparison_certificate left;pack_comparison_certificate right],0) evidence).
 { left. change (csize left + (csize right + 0) < comparison_forest_size evidence.1). lia. }
 destruct (earlier_neutrals Γ Δ t u _ selected lower contexts) as [answer [compared [positive negative]]].
 assert (common_stop : ∥ C.whne Σ Γ u ∥).
 { eapply (positive_neutral_context_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)).
   - exact (sq typedR).
   - exact (sq sortedR).
   - exact (sq stopR).
   - exact (sq positiveR).
   - exact nonproofR.
   - destruct contexts as [contexts]. apply sq.
     exact (conv_ctx_sym (wfΣ := wfΣ) (typing_wf_local typedL) (typing_wf_local typedR) contexts).
   - exact (sq (typing_wf_local typedL)). }
 exists answer. split.
 - eapply template_split_neutral_value_step.
   + now rw nonproofL.
   + destruct params; exact I.
   + destruct params'; exact I.
   + exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ declared nonrecord).
   + exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ declared nonrecord).
   + pose proof (template_certified_neutral_type_head_only Γ t stopL) as shape.
     pose proof (template_neutral_type_head_not_former _ shape) as not_former.
     destruct (trans t); exact I || contradiction.
   + pose proof (template_certified_neutral_type_head_only Δ u stopR) as shape.
     pose proof (template_neutral_type_head_not_former _ shape) as not_former.
     destruct (trans u); exact I || contradiction.
   + apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
   + apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
   + exact runL.
   + exact runR.
   + exact compared.
 - split.
   + intro yes. exact (positive yes _ _ typedL common).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (negative eq_refl).
     exact (neutral_conversion_agreement (sq hComparison) positiveL (sq stopL) common_stop converted).
Qed.
End NeutralComparison.
