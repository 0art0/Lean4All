(* Distributed under the terms of the MIT license. *)
(** Case branches retain their own predicate and binder contexts. Accepted
    parameter and return comparisons justify the common branch typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICCtxInst PCUICEquality PCUICAlphaAdmissible PCUICCases.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder
 TemplateSyntaxEquality TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionCase
 TemplateConversionCasePositive PCUICConversionCongruence PCUICCertifiedComparisonOrder
 PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsArgumentAgreement PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_context_relevances_names Γ Δ (names : eq_context_upto_names Γ Δ) :
 TemplateSplit.context_relevances (map decl_name Γ) (map decl_name Δ) = true.
Proof.
 induction names; [reflexivity|]. depelim r;
   cbn [map TemplateSplit.context_relevances lazy_forallb2];
   change (binder_relevance na = binder_relevance na') in e;
   rw e ReflectEq.eqb_refl; exact IHnames.
Qed.

Definition template_split_case_branches Γ Δ ci md id (p p' : Ast.predicate Ast.term) :=
 let fix branches k (brs brs' : list (Ast.branch Ast.term)) : TemplateSplit.action bool :=
 match brs,brs' with
 | [],[] => TemplateSplit.pure (Some true)
 | br::brs,br'::brs' =>
   if TemplateSplit.context_relevances br.(Ast.bcontext) br'.(Ast.bcontext) then
     TemplateSplit.bind (TemplateSplit.pure (nth_error id.(Ast.Env.ind_ctors) k)) (fun cd =>
     TemplateSplit.bind (TemplateSplit.pure (template_branch_application ci md id p cd k br.(Ast.bcontext)))
       (fun left => let '(fields,result) := left in
     TemplateSplit.bind (TemplateSplit.pure (template_branch_application ci md id p' cd k br'.(Ast.bcontext)))
       (fun right => let '(fields',result') := right in
     TemplateSplit.and_then
       (TemplateSplit.compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
         (fields' ++ Δ) result' (template_relevance_sort ci.(ci_relevance)) br.(Ast.bbody) br'.(Ast.bbody))
       (fun _ => branches (S k) brs brs'))))
   else TemplateSplit.pure (Some false)
 | _,_ => TemplateSplit.pure (Some false)
 end in branches.

Section Branches.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations)
 (Γ Δ : context) (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (ci : case_info) (md : mutual_inductive_body) (id : one_inductive_body)
 (p p' : predicate term) (c c' : term) (source source' : list (branch term)) (T U : term)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
 (typedL : ∥ typing Σ Γ (tCase ci p c source) T ∥)
 (typedR : ∥ typing Σ Γ (tCase ci p' c' source') U ∥)
 (own : ∥ typing Σ Δ (tCase ci p' c' source') U ∥)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥)
 (returns : ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
   Conv p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
 (rawmd : Ast.Env.mutual_inductive_body) (rawid : Ast.Env.one_inductive_body)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_constraint_universes Σ.
Let steps := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns steps).
Local Abbreviation csize cert := (certified_derivation_size _ cert).
Variable earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_case_branches_agreement brs : forall brs' k ctors n m
 (left : C.deep_branches Σ Γ ci md id p k ctors brs n)
 (right : C.deep_branches Σ Δ ci md id p' k ctors brs' m),
 ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
   (C.case_predicate_term ci md id p)) k ctors brs ∥ ->
 ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
   (C.case_predicate_term ci md id p')) k ctors brs' ∥ ->
 ∥ All2i (branch_judgement (Σ := Σ) Δ ci md id p' p'.(psort)
   (C.case_predicate_term ci md id p')) k ctors brs' ∥ ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
   (template_erased_predicate p) (template_erased_predicate p') k
   (map template_erased_branch brs) (map template_erased_branch brs')) (Some answer) /\
   (answer = true <-> ∥ ∑ typs, cumul_branches
     (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) Γ p brs brs' typs ∥).
Proof.
 induction brs as [|br brs ih]; intros brs' k ctors n m left right judgesL judgesR judgesOwn bounded.
 - depelim left. depelim right. exists true. split; [constructor|].
   split; [intros; apply sq; exists []; constructor|reflexivity].
 - destruct ctors as [|cd ctors]; [depelim left|].
   destruct brs' as [|br' brs']; [depelim right|].
   pose (hd := map_squash fst (all2i_head_squash judgesL).1).
   pose (judgeL := map_squash snd (all2i_head_squash judgesL).1).
   pose (judgeR := (all2i_head_squash judgesR).1).
   pose (judgeOwn := (all2i_head_squash judgesOwn).1).
   pose (cbty := case_branch_type ci.(ci_ind) md id p br (C.case_predicate_term ci md id p) k cd).
   pose (ownCbty := case_branch_type ci.(ci_ind) md id p' br' (C.case_predicate_term ci md id p') k cd).
   assert (body_contexts : ∥ conv_ctx Σ (Γ ,,, cbty.1) (Δ ,,, ownCbty.1) ∥).
   { destruct hd as [hd].
     pose proof (case_branch_ctx_conv (sq wfΣ) instances hd
       (branch_body_typing judgeL).2.2 (branch_body_typing judgeR).2.2
       (branch_context_wf judgeL) (branch_context_wf judgeR) typedL typedR indices) as [branches].
     pose proof (origin_contexts_same_extension ownCbty.1 contexts (branch_context_wf judgeR)) as [extended].
     pose proof (branch_context_wf judgeL) as [localL].
     pose proof (branch_context_wf judgeR) as [localR]. apply sq.
     exact (conv_ctx_trans (wfΣ := wfΣ) localL localR branches extended). }
   pose proof (common := branch_body_moved_dep (sq wfΣ) (sq hInj) instances sorts hd typedL typedR indices returns
     judgeL judgeR (branch_body_typing judgeR).1).
   depelim left. depelim right.
   assert (smaller : csize left3 + csize right3 < comparison_forest_size evidence.1).
   { change (S (csize left1 + csize left2 + csize left3 + csize left4) +
       S (csize right1 + csize right2 + csize right3 + csize right4) <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct (template_split_retained_argument_agreement declarations evidence earlier
     _ _ _ _ _ _ _ _ _ _ _ _ left3 right3 body_contexts common smaller)
     as [answer [compared correct]].
   assert (relevanceL : Sort.is_sprop s = Sort.is_sprop (template_relevance_sort ci.(ci_relevance))).
   { pose proof (branch_body_typing judgeL).2.1 as [sorted].
     pose proof (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ left3)) as ownSorted.
     pose proof (case_node_data (sq wfΣ) declared typedL) as [[_ [_ [side _]]]].
     rw (template_case_branch_relevance side).
     exact (sort_is_prop_unique wfΣ hNorm hInj ownSorted sorted). }
   assert (relevanceR : Sort.is_sprop s0 = Sort.is_sprop (template_relevance_sort ci.(ci_relevance))).
   { pose proof (branch_body_typing judgeOwn).2.1 as [sorted].
     pose proof (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ right3)) as ownSorted.
     pose proof (case_node_data (sq wfΣ) declared own) as [[_ [_ [side _]]]].
     rw (template_case_branch_relevance side).
     exact (sort_is_prop_unique wfΣ hNorm hInj ownSorted sorted). }
   assert (comparison : graph steps
     (split_compare (trans_local (Γ ,,, cbty.1)) (trans cbty.2)
       (template_relevance_sort ci.(ci_relevance)) (trans_local (Δ ,,, ownCbty.1)) (trans ownCbty.2)
       (template_relevance_sort ci.(ci_relevance)) (trans br.(bbody)) (trans br'.(bbody))) (Some answer)).
   { eapply template_split_compare_relevance; [exact relevanceL|exact relevanceR|exact compared]. }
   assert (names : TemplateSplit.context_relevances (map decl_name br.(bcontext)) (map decl_name br'.(bcontext)) = true).
   { destruct (branch_body_typing judgeL).2.2 as [cacheL].
     destruct (branch_body_typing judgeR).2.2 as [cacheR].
     apply template_split_context_relevances_names.
     eapply alpha_eq_trans; [exact cacheL|now apply alpha_eq_symmmetric]. }
   destruct (branch_body_typing judgeL).2.2 as [cacheL].
   destruct (branch_body_typing judgeOwn).2.2 as [cacheR].
   assert (left_context : trans_local (Γ ,,, cbty.1) = trans_local (inst_case_branch_context p br) ++ trans_local Γ).
   { change (trans_local (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ).
     rw (case_branch_context_eq cacheL). apply map_app. }
   assert (right_context : trans_local (Δ ,,, ownCbty.1) = trans_local (inst_case_branch_context p' br') ++ trans_local Δ).
   { change (trans_local (Δ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd) =
       trans_local (inst_case_branch_context p' br') ++ trans_local Δ).
     rw (case_branch_context_eq cacheR). apply map_app. }
   rw left_context right_context in comparison.
   assert (step_graph : forall result,
     exec (if answer then template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
       (template_erased_predicate p) (template_erased_predicate p') (S k)
       (map template_erased_branch brs) (map template_erased_branch brs') else TemplateSplit.pure (Some false)) result ->
     exec (template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
       (template_erased_predicate p) (template_erased_predicate p') k
       (map template_erased_branch (br::brs)) (map template_erased_branch (br'::brs'))) result).
   { intros result tail. destruct hd as [hd].
     pose proof (case_node_data (sq wfΣ) declared typedL) as [[_ [_ [sideL _]]]].
     pose proof (case_node_data (sq wfΣ) declared own) as [[_ [_ [sideR _]]]].
     cbn [map template_split_case_branches template_erased_branch Ast.bcontext]. rw names.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd).
     cbn [option_map TemplateSplit.bind TemplateSplit.pure orec_bind].
     rw (template_case_branch_application wfΣ hd sideL block body cacheL)
       (template_case_branch_application wfΣ hd sideR block body cacheR).
     cbn [option_map TemplateSplit.bind TemplateSplit.pure orec_bind].
     unfold TemplateSplit.and_then. eapply template_split_bind; [apply template_split_compare; exact comparison|exact tail]. }
   destruct answer.
   + assert (tail_bound : csize left4 + csize right4 <= comparison_forest_size evidence.1).
     { change (S (csize left1 + csize left2 + csize left3 + csize left4) +
         S (csize right1 + csize right2 + csize right3 + csize right4) <= comparison_forest_size evidence.1) in bounded. lia. }
     destruct (ih brs' (S k) ctors _ _ left4 right4
       (all2i_head_squash judgesL).2 (all2i_head_squash judgesR).2 (all2i_head_squash judgesOwn).2 tail_bound)
       as [last [continued sound]].
     exists last. split; [apply step_graph; exact continued|]. split.
     * intro accepted. destruct (branch_comparison_alpha (proj1 correct eq_refl)
         (branch_body_typing judgeL).2.2 (branch_body_typing judgeR).2.2) as [entry].
       destruct (proj1 sound accepted) as [[types tail]]. apply sq. exists (cbty.2 :: types). constructor; assumption.
     * intro converted. apply (proj2 sound). exact (branch_comparisons_cons_inverse converted).2.
   + exists false. split; [apply step_graph; constructor|]. split; [discriminate|].
     intro converted. destruct (branch_comparisons_cons_inverse converted).1 as [[ty entry]].
     pose proof (branch_body_conversion_inverse (sq wfΣ) judgeL (sq entry)) as yes.
     discriminate (proj2 correct yes).
Qed.
End Branches.
