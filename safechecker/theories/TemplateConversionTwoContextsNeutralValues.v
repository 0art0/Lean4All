(* Distributed under the terms of the MIT license. *)
(** Positive values descend to neutral comparison using their retained
    source certificates, with no change of source context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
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
 TemplateConversionTwoContextsNeutralAgreement PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_not_product (t : Ast.term) : Prop :=
 match t with Ast.tProd _ _ _ => False | _ => True end.
Definition template_split_record_head declarations h : bool :=
 match h with
 | Ast.tInd ind _ => match template_inductive declarations ind with
   | Some (_,id) => template_eta_record id | None => false end
 | _ => false end.
Definition template_split_nonrecord declarations t : Prop :=
 template_split_record_head declarations (AstUtils.decompose_app t).1 = false.

Lemma template_split_nonproduct_match {X} A B (product : aname -> Ast.term -> Ast.term -> aname -> Ast.term -> Ast.term -> X)
 (mismatch other : X) (left : template_split_not_product A) (right : template_split_not_product B) :
 (match A, B with
  | Ast.tProd na dom cod, Ast.tProd nb dom' cod' => product na dom cod nb dom' cod'
  | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _ => mismatch
  | _, _ => other end) = other.
Proof. destruct A; try contradiction; destruct B; try contradiction; reflexivity. Qed.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_neutral_value_step Γ Δ A B s r t u answer
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left_nonproduct : template_split_not_product A) (right_nonproduct : template_split_not_product B)
 (left_nonrecord : template_split_nonrecord declarations A) (right_nonrecord : template_split_nonrecord declarations B)
 (left_shape : match t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (right_shape : match u with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (type_left : graph body (split_local (request_whnf Γ A)) (Some A))
 (type_right : graph body (split_local (request_whnf Δ B)) (Some B))
 (term_left : graph body (split_local (request_whnf Γ t)) (Some t))
 (term_right : graph body (split_local (request_whnf Δ u)) (Some u))
 (neutral : graph body (split_neutral Γ Δ t u) (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 destruct (template_partial_shortcut t u) eqn:shortcut.
 - pose proof (accepted := template_split_neutral_shortcut declarations universes Γ Δ t u shortcut).
   pose proof (same := graph_functional body (split_neutral Γ Δ t u) _ _ neutral accepted).
   injection same as ->. apply template_split_compare_shortcut. exact shortcut.
 - apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
   change (orec_returns body (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
   unfold TemplateSplit.compare_step. rw shortcut nonproof.
   eapply template_split_bind; [apply template_split_head; exact type_left|].
   eapply template_split_bind; [apply template_split_head; exact type_right|].
   rw (template_split_nonproduct_match A B _ _ _ left_nonproduct right_nonproduct).
   eapply template_split_bind; [apply template_split_head; exact term_left|].
   eapply template_split_bind; [apply template_split_head; exact term_right|].
   unfold template_split_nonrecord in left_nonrecord, right_nonrecord.
   destruct (AstUtils.decompose_app A) as [h args] eqn:headA.
   destruct (AstUtils.decompose_app B) as [g args'] eqn:headB.
   cbn [fst] in left_nonrecord, right_nonrecord.
   fold (template_split_record_head declarations h) (template_split_record_head declarations g).
   rw left_nonrecord right_nonrecord. cbn.
   destruct t; try contradiction left_shape; destruct u; try contradiction right_shape;
     apply template_split_neutral; exact neutral.
Qed.
End Execution.

Section PositiveTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_split_positive_type_shape Γ A
 (positive : declarative_positive_type Σ Γ A) :
 template_split_not_product (trans A) /\ template_split_nonrecord declarations (trans A).
Proof.
 destruct positive as [s|ind inst args md id declared nonrecord relevance|A s neutral typed relevance].
 - split; [exact I|reflexivity].
 - split.
   + destruct args; exact I.
   + unfold template_split_nonrecord. cbn [trans].
     rw (AstUtils.decompose_app_mkApps (Ast.tInd _ _) _ eq_refl).
     cbn [fst template_split_record_head].
     destruct (template_declared_inductive wfΣ translated declared)
       as [rmd [rid [[block one] lookup]]].
     rw lookup (template_translated_eta_record _ _ _ _ _ _ one). exact nonrecord.
 - pose proof (shape := template_certified_neutral_type_head_only Γ A neutral).
   split.
   + pose proof (not_former := template_neutral_type_head_not_former _ shape).
     destruct (trans A); exact I || contradiction.
   + unfold template_split_nonrecord, template_neutral_type_head in *.
     destruct (AstUtils.decompose_app (trans A)) as [h args].
     destruct h; exact eq_refl || contradiction.
Qed.
End PositiveTypes.

Section Certificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_retained_stopped_type (p : view_problem (Σ := Σ)) certificate evidence
 (value : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate)
 (bounded : comparison_certificate_size certificate <= comparison_forest_size evidence.1)
 (normal : ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
 (earlier : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 graph body (split_local (request_whnf (trans_local p.(problem_context)) (trans p.(problem_type))))
   (Some (trans p.(problem_type))).
Proof.
 unfold view_problem_represents in represented. rw value in represented.
 destruct represented as [[s [n [nA [cert [relevance ->]]]]]|[S [shape [n [cert ->]]]]].
 - destruct (template_retained_value_heads _ cert (eq_trans relevance nonproof)) as [[query smaller] _].
   assert (lower : template_partial_evidence_lt
     (template_task_forest (task_head _ _ query), template_task_syntax (task_head _ _ query)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (template_head_task_size query < comparison_forest_size evidence.1).
     change (certified_derivation_size _ cert <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct p.(problem_type_sorted) as [typed].
   pose proof (computed := earlier _ _ query lower _ typed).
   destruct normal as [normal].
   pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
     (C.dn_red_refl Σ _ _) normal).
   now rw same in computed.
 - rw shape. apply template_split_whnf_sort.
Qed.

Lemma template_split_retained_neutral_pair (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (frame : origin_neutral_frame parent) :
 exists residual, template_partial_represents
   (partial_neutral_between parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 pose proof (lower := origin_neutral_problem_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   parent value (origin_frame_nonproof parent frame) supported
   ((origin_frame_positive parent frame) value) ((origin_frame_own_positive parent frame) value)
   (origin_frame_left parent frame) (origin_frame_own_right parent frame)).
 destruct (template_partial_comparison_lower _ _ (template_simulation_origin_lower _ _ lower)) as [_ select].
 destruct (select evidence represented) as [[forest syntax] [[selected syntax_zero] smaller]].
 exists (forest, syntax). split; [|exact smaller]. split; [|exact syntax_zero].
 destruct selected as [left [right [-> [left_rep right_rep]]]].
 change (exists n A s (cert : C.deep_neutral Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) n A s), left = pack_comparison_certificate cert) in left_rep.
 change (exists n A s (cert : C.deep_neutral Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) n A s), right = pack_comparison_certificate cert) in right_rep.
 destruct left_rep as [n [A [s [certL ->]]]]; destruct right_rep as [m [B [r [certR ->]]]].
 exists n, m, A, B, s, r, certL, certR. reflexivity.
Qed.
End Certificates.

Section ValueAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.

Theorem template_split_positive_neutral_value_agreement (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (frame : origin_neutral_frame parent)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_neutrals : forall Γ Δ t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_retained_neutral_pair wfΣ hInj hNorm hComparison parent evidence represented value frame)
   as [residual [selected smaller]].
 destruct (earlier_neutrals _ _ _ _ residual selected smaller parent.(request_origin).(origin_contexts))
   as [answer [computed [accepts rejects]]].
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (left_bound : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 pose proof (nonproof := origin_frame_nonproof parent frame).
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (positive := origin_frame_positive parent frame value).
 pose proof (own_positive := origin_frame_own_positive parent frame value).
 pose proof (left_type_head := proj1 (positive_type_head (sq wfΣ) positive)).
 pose proof (right_type_head := proj1 (positive_type_head (sq wfΣ) own_positive)).
 pose proof (left_head := origin_frame_left parent frame).
 pose proof (right_head := origin_frame_own_right parent frame).
 assert (left_normal : ∥ C.whnf Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) ∥).
 { destruct left_head as [head]. exact (sq (C.dn_whnf_ne Σ _ _ head)). }
 assert (right_normal : ∥ C.whnf Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) ∥).
 { destruct right_head as [head]. exact (sq (C.dn_whnf_ne Σ _ _ head)). }
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_type_head earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_type_head earlier_heads).
 pose proof (term_left := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_normal earlier_heads).
 pose proof (term_right := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_normal earlier_heads).
 exists answer. split.
 - destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonproduct nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonproduct own_nonrecord].
   destruct left_head as [left_head], right_head as [right_head].
   eapply template_split_neutral_value_step.
   + now rw nonproof.
   + exact nonproduct.
   + exact own_nonproduct.
   + exact nonrecord.
   + exact own_nonrecord.
   + exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ left_head)).
   + exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ right_head)).
   + exact type_left.
   + exact type_right.
   + exact term_left.
   + exact term_right.
   + exact computed.
 - split.
   + intro yes. destruct parent.(origin_request).(problem_left_typed) as [typed_left].
     destruct parent.(origin_request).(problem_right_typed) as [typed_right].
     exact (accepts yes _ _ typed_left typed_right).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     destruct positive as [positive].
     exact (neutral_conversion_agreement (sq hComparison) positive left_head
       (origin_frame_common_right parent frame value) converted).
Qed.
End ValueAgreement.

(** The annotated checker supplies only logical evidence about exposed heads.
    Executions below still use the raw checker and the retained forest. *)
Definition template_split_value_neutral_frame {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence) :
 option (origin_neutral_frame parent).
Proof.
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 exact (try_origin_neutral_frame (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)))
   parent supported).
Defined.

Section NeutralTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_retained_neutral_type_pair (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (left_head : ∥ C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥)
 (right_head : ∥ C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥) :
 exists residual, template_partial_represents (Σ := Σ)
   (partial_neutral_between p.(types_left).(problem_context) p.(types_right).(problem_context)
     p.(types_left).(problem_left) p.(types_right).(problem_left)) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (positiveL : ∥ declarative_positive_type Σ p.(types_left).(problem_context) p.(types_left).(problem_type) ∥).
 { rw p.(types_left_shape). apply sq. constructor. }
 assert (positiveR : ∥ declarative_positive_type Σ p.(types_right).(problem_context) p.(types_right).(problem_type) ∥).
 { rw p.(types_right_shape). apply sq. constructor. }
 assert (supportedL : view_problem_supported p.(types_left)).
 { apply sq. exists left. exact left_rep. }
 assert (supportedR : view_problem_supported p.(types_right)).
 { apply sq. exists right. exact right_rep. }
 pose proof (left_lower := neutral_problem_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   p.(types_left) p.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape))
   supportedL positiveL left_head).
 pose proof (right_lower := neutral_problem_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   p.(types_right) p.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape))
   supportedR positiveR right_head).
 destruct (proj2 left_lower left left_rep) as [left' [representedL smallerL]].
 destruct (proj2 right_lower right right_rep) as [right' [representedR smallerR]].
 change (exists n A s (cert : C.deep_neutral Σ p.(types_left).(problem_context)
   p.(types_left).(problem_left) n A s), left' = pack_comparison_certificate cert) in representedL.
 change (exists n A s (cert : C.deep_neutral Σ p.(types_right).(problem_context)
   p.(types_right).(problem_left) n A s), right' = pack_comparison_certificate cert) in representedR.
 destruct representedL as [n [A [s [certL sameL]]]].
 destruct representedR as [m [B [r [certR sameR]]]].
 exists ([left'; right'], 0). split.
 - split; [|reflexivity]. exists n, m, A, B, s, r, certL, certR. now rw sameL sameR.
 - left. cbn [fst]. rw forest. cbn [comparison_forest_size].
   unfold comparison_certificate_lt in smallerL, smallerR. lia.
Qed.

Theorem template_split_neutral_types_agreement (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (left_head : ∥ C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥)
 (right_head : ∥ C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_neutrals : forall Γ Δ t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations p.
Proof.
 destruct (template_split_retained_neutral_type_pair p evidence represented left_head right_head)
   as [residual [selected smaller]].
 destruct (earlier_neutrals _ _ _ _ residual selected smaller p.(types_contexts))
   as [answer [computed [accepts rejects]]].
 pose proof (template_type_origin_left p) as [typedL].
 pose proof (template_type_origin_right p) as [typedR].
 pose proof (template_type_origin_right_common wfΣ p) as [typedCommon].
 assert (common_head : ∥ C.whne Σ p.(types_left).(problem_context) p.(types_right).(problem_left) ∥).
 { eapply (positive_neutral_context_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)).
   - exact (sq typedR).
   - exact (sq (type_Sort Σ _ _ (typing_wf_local typedR) (typing_wf_sort wfΣ typedR))).
   - exact right_head.
   - apply sq. constructor.
   - destruct p.(types_right_sort); reflexivity.
   - destruct p.(types_contexts) as [contexts]. apply sq.
     exact (conv_ctx_sym (wfΣ := wfΣ) (typing_wf_local typedL) (typing_wf_local typedR) contexts).
   - exact (sq (typing_wf_local typedL)). }
 assert (verdict : answer = conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p)).
 { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison p) as [yes|error no].
   - destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     exact (neutral_conversion_agreement (sq hComparison) (dpt_sort Σ _ p.(types_left_sort))
       left_head common_head yes).
   - destruct answer; [|reflexivity]. exfalso. apply no. exact (accepts eq_refl _ _ typedL typedCommon). }
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (boundL : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 assert (boundR : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 destruct left_head as [left_head], right_head as [right_head].
 pose proof (runL := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_left) left evidence p.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape)) left_rep boundL
   (sq (C.dn_whnf_ne Σ _ _ left_head)) earlier_heads).
 pose proof (runR := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_right) right evidence p.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape)) right_rep boundR
   (sq (C.dn_whnf_ne Σ _ _ right_head)) earlier_heads).
 unfold template_split_type_agreement. rw -verdict.
 eapply template_split_neutral_value_step.
 - reflexivity.
 - exact I.
 - exact I.
 - reflexivity.
 - reflexivity.
 - exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ left_head)).
 - exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ right_head)).
 - apply template_split_whnf_sort.
 - apply template_split_whnf_sort.
 - exact runL.
 - exact runR.
 - exact computed.
Qed.
End NeutralTypes.

Definition template_split_neutral_type_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ)) :
 option (∥ C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥ *
   ∥ C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥).
Proof.
 pose (guards := complete_view_attempt
   (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison))).
 destruct (guarded_neutral_head_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   p.(types_left).(problem_left) p.(types_left).(problem_left_typed)) as [left|]; [|exact None].
 destruct (guarded_neutral_head_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   p.(types_right).(problem_left) p.(types_right).(problem_left_typed)) as [right|]; [|exact None].
 exact (Some (left, right)).
Defined.
