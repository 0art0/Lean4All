(* Distributed under the terms of the MIT license. *)
(** Cofixpoint application spines retain their declared incoming type and
    descend through the same order as block comparisons. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTranslation
 TemplateConversionRank TemplateConversionApplicationProgress TemplateConversionSpine TemplateConversionPositive TemplateSyntaxEquality
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICCertifiedComparisonOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsReader
 TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsSpineAgreement TemplateConversionTwoContextsNeutralAgreement
 TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsRecursiveAgreement
 TemplateConversionInference TemplateConversionComparison PCUICConversionCongruence
 TemplateConversionPartialSoundness TemplateConversionTwoContextsProgress TemplateConversionTwoContextsRecursiveSpines
 TemplateConversionTwoContextsNeutralValues TemplateConversionPartialSimulation
 TemplateConversionTwoContextsLocalModel PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Selectors.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_split_cofix_spine_requests Γ ds idx args (certificate : comparison_certificate (Σ := Σ)) : Prop :=
 exists decl n T (walk : C.deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args n T),
   nth_error ds idx = Some decl /\ ∥ typing Σ Γ (tCoFix ds idx) decl.(dtype) ∥ /\
   csize walk < comparison_certificate_size certificate.

Definition template_split_cofix_value_spine j (cert : C.certified_derivation Σ j) : Prop :=
 match j with
 | C.nj_normal_whnf Γ t _ A _ _ =>
   (match A with tProd _ _ _ _ _ => False | _ => True end) ->
   (forall i u params md id, A = tInd i u params -> declared_inductive Σ i md id -> eta_record id = false) ->
   match decompose_app t with
   | (tCoFix ds idx,args) => template_split_cofix_spine_requests Γ ds idx args (pack_comparison_certificate cert)
   | _ => True end
 | _ => True end.

Lemma template_split_retained_cofix_spine j (cert : C.certified_derivation Σ j) :
 template_split_cofix_value_spine j cert.
Proof.
 induction cert; cbn [template_split_cofix_value_spine] in *; try exact I.
 all: try solve [intros nonfunction nonrecord; exact I].
 - intros impossible nonrecord. contradiction.
 - intros nonfunction nonrecord. exfalso.
   specialize (nonrecord ind u params mdecl idecl eq_refl (declared_constructor_inductive' d)). congruence.
 - intros nonfunction nonrecord. rw (decompose_app_mkApps (tCoFix mfix idx) args eq_refl).
   exists decl, nargs, T, cert3. split; [assumption|]. split.
   + apply sq. eapply type_CoFix; try eassumption. exact (typing_wf_local t).
   + change (csize cert3 < S (csize cert1 + csize cert2 + csize cert3 + csize cert4)). lia.
 - intros nonfunction nonrecord.
   pose proof (PCUICNormalComplete.normal_derivation_neutral_whne wfΣ cert2) as neutral.
   pose proof (cofix_head_not_neutral _ _ neutral) as forbidden.
   destruct (decompose_app t) as [h args]; destruct h; try exact I. contradiction.
Qed.

Lemma template_split_cofix_spine_weaken Γ ds idx args child parent
 (bound : comparison_certificate_size child <= comparison_certificate_size parent) :
 template_split_cofix_spine_requests Γ ds idx args child ->
 template_split_cofix_spine_requests Γ ds idx args parent.
Proof.
 intros [decl [n [T [walk [selected [typed smaller]]]]]].
 exists decl, n, T, walk. split; [exact selected|]. split; [exact typed|]. lia.
Qed.
End Selectors.

Section Retained.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_split_retained_cofix_source_spine (parent : view_problem (Σ := Σ)) ds idx args
 (shape : parent.(problem_left) = mkApps (tCoFix ds idx) args)
 (value : parent.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(problem_context) parent.(problem_type) ∥)
 certificate (represented : view_problem_represents parent certificate) :
 template_split_cofix_spine_requests parent.(problem_context) ds idx args certificate.
Proof.
 destruct (positive_type_head (sq wfΣ) positive) as [type_value [nonfunction nonrecord]].
 assert (head : ∥ C.whnf Σ parent.(problem_context) (mkApps (tCoFix ds idx) args) ∥).
 { apply sq. apply C.dn_whnf_cofix_app. }
 assert (trace : ∥ C.whred Σ parent.(problem_context) parent.(problem_left) (mkApps (tCoFix ds idx) args) ∥).
 { rw shape. apply sq. constructor. }
 destruct parent as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [same [n [normal ->]]]]].
 - destruct (retained_value_head (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     Γ t (mkApps (tCoFix ds idx) args) A ns n nA normal (eq_trans relevance nonproof)
     type_value trace head) as [endpoint below].
   pose proof (template_split_retained_cofix_spine wfΣ _ endpoint nonfunction nonrecord) as requests.
   unfold template_split_cofix_value_spine in requests.
   rw (decompose_app_mkApps (tCoFix ds idx) args eq_refl) in requests.
   eapply template_split_cofix_spine_weaken; [|exact requests].
   apply Nat.lt_le_incl. exact below.
 - cbn in same. subst A.
   destruct (retained_type_head (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     Γ t (mkApps (tCoFix ds idx) args) S n normal trace head) as [endpoint below].
   pose proof (type_whnf_not_cofix _ _ _ _ endpoint) as impossible.
   rw (decompose_app_mkApps (tCoFix ds idx) args eq_refl) in impossible. contradiction.
Qed.
End Retained.

Section CofixSpines.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_cofix_application_agreement (parent : origin_view_problem (Σ := Σ)) ds es idx idx' args bs
 (nonempty : args <> []) (nonempty' : bs <> [])
 (shape : parent.(origin_request).(problem_left) = mkApps (tCoFix ds idx) args)
 (right_shape : parent.(origin_request).(problem_right) = mkApps (tCoFix es idx') bs)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥)
 (own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as [left]. rw shape in left.
 pose proof parent.(origin_request).(problem_right_typed) as [common]. rw right_shape in common.
 pose proof parent.(request_origin).(origin_right_typed) as [own]. rw right_shape in own.
 pose proof (contexts := parent.(request_origin).(origin_contexts)).
 destruct (positive_type_head (sq wfΣ) positive) as [headL [nonfunctionL nonrecordL]].
 destruct (positive_type_head (sq wfΣ) own_positive) as [headR [nonfunctionR nonrecordR]].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [representedL representedR]]]] syntax].
 assert (left_bound : comparison_certificate_size certL <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certL <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 assert (right_bound : comparison_certificate_size certR <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size certR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) certL evidence value nonproof representedL left_bound headL earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) certR evidence value own_nonproof representedR right_bound headR earlier_heads).
 destruct (template_split_retained_cofix_source_spine wfΣ hInj hNorm hComparison
   parent.(origin_request) ds idx args shape value nonproof positive certL representedL)
   as [decl [nargs [T [walkL [selectedL [[typedL] lowerL]]]]]].
 destruct (template_split_retained_cofix_source_spine wfΣ hInj hNorm hComparison
   (origin_problem parent.(request_origin)) es idx' bs right_shape value own_nonproof own_positive certR representedR)
   as [decl' [nbs [U [walkR [selectedR [[typedR] lowerR]]]]]].
 assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) (mkApps (tCoFix ds idx) args) ∥).
 { rw shape. apply sq. constructor. }
 assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) (mkApps (tCoFix es idx') bs) ∥).
 { rw right_shape. apply sq. constructor. }
 destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   parent.(origin_request) (mkApps (tCoFix ds idx) args) ds idx args
   (decompose_app_mkApps (tCoFix ds idx) args eq_refl) value nonproof traceL
   headL nonfunctionL nonrecordL certL representedL)) as [nfL [blockL smallerL]].
 destruct (proj1 (retained_cofix_walks (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (origin_problem parent.(request_origin)) (mkApps (tCoFix es idx') bs) es idx' bs
   (decompose_app_mkApps (tCoFix es idx') bs eq_refl) value own_nonproof traceR
   headR nonfunctionR nonrecordR certR representedR)) as [nfR [blockR smallerR]].
 assert (block_bound : csize blockL + csize blockR <= comparison_forest_size evidence.1).
 { rw forest. change (csize blockL + csize blockR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   change (csize blockL < comparison_certificate_size certL) in smallerL.
   change (csize blockR < comparison_certificate_size certR) in smallerR. lia. }
 assert (spine_bound : csize walkL + csize walkR <= comparison_forest_size evidence.1).
 { rw forest. change (csize walkL + csize walkR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)). lia. }
 pose proof (heads := template_split_recursive_head_agreement wfΣ hInj hNorm hComparison declarations
   _ _ true ds es idx idx' decl.(dtype) decl'.(dtype) nfL nfR
   typedL typedR blockL blockR evidence block_bound earlier_types earlier_values).
 assert (neutral : template_split_neutral_agreement (Σ := Σ) declarations
   parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
   (mkApps (tCoFix ds idx) args) (mkApps (tCoFix es idx') bs)).
 { apply (template_split_spine_application_agreement wfΣ hInj declarations _ _ contexts evidence
     (fun Ξ V query smaller v typed => earlier_heads Ξ V query smaller (tSort v) typed)
     earlier_values (tCoFix ds idx) decl.(dtype) args nargs T walkL
     (tCoFix es idx') decl'.(dtype) bs nbs U walkR spine_bound
     eq_refl eq_refl eq_refl eq_refl nonempty nonempty').
   - rw (template_trans_application_spine (tCoFix ds idx) args eq_refl eq_refl nonempty). reflexivity.
   - rw (template_trans_application_spine (tCoFix es idx') bs eq_refl eq_refl nonempty'). reflexivity.
   - exact heads.
   - apply (template_split_immediate_inference declarations (template_constraint_universes Σ)
       (trans_local parent.(origin_request).(problem_context)) (trans (tCoFix ds idx)) _ 1 I).
     exact (template_infer_trans_cofix declarations (template_constraint_universes Σ) 0 _ ds idx decl selectedL).
   - apply (template_split_immediate_inference declarations (template_constraint_universes Σ)
       (trans_local parent.(request_origin).(origin_context)) (trans (tCoFix es idx')) _ 1 I).
     exact (template_infer_trans_cofix declarations (template_constraint_universes Σ) 0 _ es idx' decl' selectedR). }
 destruct (neutral contexts) as [answer [computed [accepts rejects]]].
 exists answer. split.
 - rw shape right_shape.
   destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonprod nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonprod own_nonrecord].
   eapply template_split_neutral_value_step.
   + now rw nonproof.
   + exact nonprod.
   + exact own_nonprod.
   + exact nonrecord.
   + exact own_nonrecord.
   + rw (template_trans_application_spine (tCoFix ds idx) args eq_refl eq_refl nonempty). exact I.
   + rw (template_trans_application_spine (tCoFix es idx') bs eq_refl eq_refl nonempty'). exact I.
   + exact type_left.
   + exact type_right.
   + exact (template_partial_simulate_cofix declarations (template_constraint_universes Σ)
       (model := template_split_local_model declarations (template_constraint_universes Σ)) _ ds idx args).
   + exact (template_partial_simulate_cofix declarations (template_constraint_universes Σ)
       (model := template_split_local_model declarations (template_constraint_universes Σ)) _ es idx' bs).
   + exact computed.
 - split.
   + intro yes. rw shape right_shape. exact (accepts yes _ _ left common).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     rw shape right_shape in converted. destruct converted as [converted], positive as [positive]. apply sq.
     exact (comparison_neutral_injectivity hComparison _ _ _ _ positive
       (doh_cofix Σ _ ds idx args) (doh_cofix Σ _ es idx' bs) converted).
Qed.
End CofixSpines.

Record template_split_cofix_spines_frame {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_cofix_spines_left_block : mfixpoint;
 split_cofix_spines_right_block : mfixpoint;
 split_cofix_spines_left_index : nat;
 split_cofix_spines_right_index : nat;
 split_cofix_spines_left_arguments : list app_annot;
 split_cofix_spines_right_arguments : list app_annot;
 split_cofix_spines_left_nonempty : split_cofix_spines_left_arguments <> [];
 split_cofix_spines_right_nonempty : split_cofix_spines_right_arguments <> [];
 split_cofix_spines_left_shape : parent.(origin_request).(problem_left) =
   mkApps (tCoFix split_cofix_spines_left_block split_cofix_spines_left_index) split_cofix_spines_left_arguments;
 split_cofix_spines_right_shape : parent.(origin_request).(problem_right) =
   mkApps (tCoFix split_cofix_spines_right_block split_cofix_spines_right_index) split_cofix_spines_right_arguments;
 split_cofix_spines_positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) ∥;
 split_cofix_spines_own_positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥
}.

Definition template_split_cofix_spines_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_cofix_spines_frame parent).
Proof.
 pose (guards := complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison))).
 destruct (decompose_app parent.(origin_request).(problem_left)) as [h args] eqn:left_shape.
 destruct (decompose_app parent.(origin_request).(problem_right)) as [k bs] eqn:right_shape.
 refine (match h as h0 return decompose_app parent.(origin_request).(problem_left) = (h0,args) -> _ with
 | tCoFix ds idx => fun shape => _ | _ => fun _ => None end left_shape).
 refine (match k as k0 return decompose_app parent.(origin_request).(problem_right) = (k0,bs) -> _ with
 | tCoFix es idx' => fun right_shape' => _ | _ => fun _ => None end right_shape).
 destruct args as [|a args]; [exact None|]. destruct bs as [|b bs]; [exact None|].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
 refine (Some {| split_cofix_spines_left_shape := decompose_app_inv shape;
   split_cofix_spines_right_shape := decompose_app_inv right_shape';
   split_cofix_spines_positive := positive; split_cofix_spines_own_positive := own_positive |}); discriminate.
Defined.

Theorem template_split_cofix_spines_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (frame : template_split_cofix_spines_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct frame as [ds es idx idx' args bs nonempty nonempty' shape right_shape positive own_positive].
 exact (template_split_cofix_application_agreement wfΣ hInj hNorm hComparison translated
   parent ds es idx idx' args bs nonempty nonempty' shape right_shape positive own_positive
   value nonproof shortcut evidence represented earlier_heads earlier_types earlier_values).
Qed.
