(* Distributed under the terms of the MIT license. *)
(** Subject reduction at types without eta compares weak-head endpoints.
    Recursive comparisons use the strictly smaller retained endpoint forest. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance
 TemplateConversionTwoContextsTelescopeArguments TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsTypeReduction TemplateConversionTwoContextsNeutralValues
 TemplateConversionTwoContextsValueTypeReduction TemplateConversionTwoContextsValueEndpoints PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Execution.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_noneta_worker_of_comparison Γ Δ A B s r t u answer
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left_nonproduct : template_split_not_product A) (right_nonproduct : template_split_not_product B)
 (left_nonrecord : template_split_nonrecord declarations A) (right_nonrecord : template_split_nonrecord declarations B)
 (typeL : graph body (split_local (request_whnf Γ A)) (Some A))
 (typeR : graph body (split_local (request_whnf Δ B)) (Some B))
 (termL : graph body (split_local (request_whnf Γ t)) (Some t))
 (termR : graph body (split_local (request_whnf Δ u)) (Some u))
 (compared : graph body (split_compare Γ A s Δ B r t u) (Some answer)) :
 exec (template_split_type_worker universes Γ Δ t u) (Some answer).
Proof.
 apply orec_graph_returns in compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)) in compared.
 unfold TemplateSplit.compare_step in compared.
 destruct (template_partial_shortcut t u) eqn:shortcut.
 - pose proof (same := orec_returns_ret_inv body _ _ compared). injection same as <-.
   apply template_split_type_worker_shortcut. exact shortcut.
 - rw nonproof in compared.
   pose proof (first := template_split_known_head_inv declarations universes Γ A A _ _ typeL compared).
   pose proof (second := template_split_known_head_inv declarations universes Δ B B _ _ typeR first).
   rw (template_split_nonproduct_match A B _ _ _ left_nonproduct right_nonproduct) in second.
   pose proof (third := template_split_known_head_inv declarations universes Γ t t _ _ termL second).
   pose proof (worker := template_split_known_head_inv declarations universes Δ u u _ _ termR third).
   unfold template_split_nonrecord in left_nonrecord, right_nonrecord.
   destruct (AstUtils.decompose_app A) as [h args]. destruct (AstUtils.decompose_app B) as [k bs].
   cbn [fst] in left_nonrecord, right_nonrecord.
   fold (template_split_record_head declarations h) (template_split_record_head declarations k) in worker.
   rw left_nonrecord right_nonrecord in worker. exact worker.
Qed.

Lemma template_split_noneta_comparison_prefix Γ Δ A B s r t u t' u' answer
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left_nonproduct : template_split_not_product A) (right_nonproduct : template_split_not_product B)
 (left_nonrecord : template_split_nonrecord declarations A) (right_nonrecord : template_split_nonrecord declarations B)
 (typeL : graph body (split_local (request_whnf Γ A)) (Some A))
 (typeR : graph body (split_local (request_whnf Δ B)) (Some B))
 (termL : graph body (split_local (request_whnf Γ t)) (Some t'))
 (termR : graph body (split_local (request_whnf Δ u)) (Some u'))
 (stoppedL : graph body (split_local (request_whnf Γ t')) (Some t'))
 (stoppedR : graph body (split_local (request_whnf Δ u')) (Some u'))
 (compared : graph body (split_compare Γ A s Δ B r t' u') (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
 unfold TemplateSplit.compare_step. rw shortcut nonproof.
 eapply template_split_bind; [apply template_split_head; exact typeL|].
 eapply template_split_bind; [apply template_split_head; exact typeR|].
 rw (template_split_nonproduct_match A B _ _ _ left_nonproduct right_nonproduct).
 eapply template_split_bind; [apply template_split_head; exact termL|].
 eapply template_split_bind; [apply template_split_head; exact termR|].
 pose proof (worker := template_split_noneta_worker_of_comparison Γ Δ A B s r t' u' answer nonproof
   left_nonproduct right_nonproduct left_nonrecord right_nonrecord typeL typeR stoppedL stoppedR compared).
 unfold template_split_nonrecord in left_nonrecord, right_nonrecord.
 destruct (AstUtils.decompose_app A) as [h args]. destruct (AstUtils.decompose_app B) as [k bs].
 cbn [fst] in left_nonrecord, right_nonrecord.
 fold (template_split_record_head declarations h) (template_split_record_head declarations k).
 rw left_nonrecord right_nonrecord. exact worker.
Qed.
End Execution.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Variable earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
 template_partial_evidence_lt
   (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
 forall T, typing Σ Γ t T ->
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Lemma template_split_subject_head_graph Γ t (query : template_head_task (Σ := Σ) Γ t)
 (bound : template_head_task_size query < comparison_forest_size evidence.1)
 T (typed : typing Σ Γ t T) :
 graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))).
Proof.
 apply (earlier_heads Γ t query) with (T := T); [|exact typed].
 left. cbn [fst]. now rw template_task_forest_size.
Qed.

Lemma template_split_stopped_assigned_type_graph (p : view_problem (Σ := Σ)) certificate
 (kind : p.(problem_kind) = CompareValue) (relevant : Sort.is_sprop p.(problem_sort) = false)
 (selected : view_problem_represents p certificate)
 (bound : comparison_certificate_size certificate <= comparison_forest_size evidence.1)
 (normal : C.whnf Σ p.(problem_context) p.(problem_type)) :
 graph body (split_local (request_whnf (trans_local p.(problem_context)) (trans p.(problem_type))))
   (Some (trans p.(problem_type))).
Proof.
 destruct (template_partial_problem_type_head p certificate kind relevant selected) as [query smaller].
 destruct p.(problem_type_sorted) as [typed].
 assert (query_bound : template_head_task_size query < comparison_forest_size evidence.1) by lia.
 pose proof (computed := template_split_subject_head_graph _ _ query query_bound _ typed).
 pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
   (C.dn_red_refl Σ _ _) normal). now rw same in computed.
Qed.

Theorem template_split_reducing_noneta_values_agreement
 (typeL : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (typeR : C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (left_nonproduct : template_split_not_product (trans parent.(origin_request).(problem_type)))
 (right_nonproduct : template_split_not_product (trans parent.(request_origin).(origin_type)))
 (left_nonrecord : template_split_nonrecord declarations (trans parent.(origin_request).(problem_type)))
 (right_nonrecord : template_split_nonrecord declarations (trans parent.(request_origin).(origin_type)))
 (reduces : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ->
   C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) -> False) :
 template_split_value_agreement declarations parent.
Proof.
 pose proof represented as retained.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 assert (boundL : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (boundR : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (query_boundL : template_head_task_size queryL < comparison_forest_size evidence.1) by lia.
 assert (query_boundR : template_head_task_size queryR < comparison_forest_size evidence.1) by lia.
 destruct (template_split_retained_value_endpoints wfΣ hInj hNorm parent evidence retained value nonproof queryL queryR)
   as [typedL [typedR [convertedR endpoints]]].
 cbn zeta in endpoints. destruct endpoints as [residual [selected [bounded [strict conversion]]]].
 pose (child := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR).
 assert (lower : template_partial_evidence_lt (residual,0) evidence).
 { apply strict.
   destruct (eq_dec parent.(origin_request).(problem_left) queryL.(head_task_end)) as [sameL|differentL]; [|now left].
   destruct (eq_dec parent.(origin_request).(problem_right) queryR.(head_task_end)) as [sameR|differentR]; [|now right].
   exfalso. apply reduces; [rw sameL; exact queryL.(head_task_stop)|rw sameR; exact queryR.(head_task_stop)]. }
 destruct (earlier_values child (residual,0) eq_refl selected lower) as [answer [computed correct]].
 destruct parent.(origin_request).(problem_left_typed) as [sourceL].
 destruct parent.(request_origin).(origin_right_typed) as [sourceR].
 pose proof (runL := template_split_subject_head_graph _ _ queryL query_boundL _ sourceL).
 pose proof (runR := template_split_subject_head_graph _ _ queryR query_boundR _ sourceR).
 pose (stopL := {| head_task_end := queryL.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryL.(head_task_end); head_task_stop := queryL.(head_task_stop) |}).
 pose (stopR := {| head_task_end := queryR.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryR.(head_task_end); head_task_stop := queryR.(head_task_stop) |}).
 assert (stop_boundL : template_head_task_size stopL < comparison_forest_size evidence.1).
 { pose proof (certified_derivation_size_positive _ queryL.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopL head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryL.(head_task_stop) < comparison_forest_size evidence.1). lia. }
 assert (stop_boundR : template_head_task_size stopR < comparison_forest_size evidence.1).
 { pose proof (certified_derivation_size_positive _ queryR.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopR head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryR.(head_task_stop) < comparison_forest_size evidence.1). lia. }
 destruct typedL as [endL]. destruct typedR as [endR].
 pose proof (stoppedL := template_split_subject_head_graph _ _ stopL stop_boundL _ endL).
 pose proof (stoppedR := template_split_subject_head_graph _ _ stopR stop_boundR _ endR).
 pose proof (runTypeL := template_split_stopped_assigned_type_graph parent.(origin_request) left value nonproof repL boundL typeL).
 pose proof (runTypeR := template_split_stopped_assigned_type_graph (origin_problem parent.(request_origin)) right value own_nonproof repR boundR typeR).
 assert (flags : Sort.is_sprop parent.(origin_request).(problem_sort) &&
   Sort.is_sprop parent.(request_origin).(origin_sort) = false) by now rw nonproof.
 exists answer. split.
 - exact (template_split_noneta_comparison_prefix declarations
     (trans_local parent.(origin_request).(problem_context)) (trans_local parent.(request_origin).(origin_context))
     (trans parent.(origin_request).(problem_type)) (trans parent.(request_origin).(origin_type))
     parent.(origin_request).(problem_sort) parent.(request_origin).(origin_sort)
     (trans parent.(origin_request).(problem_left)) (trans parent.(origin_request).(problem_right))
     (trans queryL.(head_task_end)) (trans queryR.(head_task_end)) answer
     shortcut flags left_nonproduct right_nonproduct left_nonrecord right_nonrecord runTypeL runTypeR runL runR stoppedL stoppedR computed).
 - rw correct. symmetry. exact conversion.
Qed.
End Agreement.

Definition template_split_noneta_type declarations (A : Ast.term) : bool :=
 match A with Ast.tProd _ _ _ => false | _ =>
   negb (template_split_record_head declarations (AstUtils.decompose_app A).1) end.

Lemma template_split_noneta_type_spec declarations A
 (noneta : template_split_noneta_type declarations A = true) :
 template_split_not_product A /\ template_split_nonrecord declarations A.
Proof.
 unfold template_split_noneta_type in noneta. destruct A; try discriminate noneta.
 all: split; [exact I|now apply Bool.negb_true_iff in noneta].
Qed.

Definition template_split_noneta_assigned_types {cf : checker_flags} {Σ : global_env_ext}
 declarations (parent : origin_view_problem (Σ := Σ)) : bool :=
 template_split_noneta_type declarations (trans parent.(origin_request).(problem_type)) &&
 template_split_noneta_type declarations (trans parent.(request_origin).(origin_type)).

Definition template_split_subjects_ready {cf : checker_flags} {Σ : global_env_ext}
 declarations (parent : origin_view_problem (Σ := Σ)) : Prop :=
 template_split_noneta_assigned_types declarations parent = false \/
 (∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ /\
  ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥).

Theorem template_split_value_subjects_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 declarations (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 (typeL : C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (typeR : C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child)
 (exposed : template_split_subjects_ready declarations parent -> template_split_value_agreement declarations parent) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_noneta_assigned_types declarations parent) eqn:noneta.
 2: { apply exposed. now left. }
 unfold template_split_noneta_assigned_types in noneta.
 apply Bool.andb_true_iff in noneta as [leftNoneta rightNoneta].
 destruct (template_split_noneta_type_spec _ _ leftNoneta) as [leftNonproduct leftNonrecord].
 destruct (template_split_noneta_type_spec _ _ rightNoneta) as [rightNonproduct rightNonrecord].
 assert (reduction : (C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ->
   C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) -> False) ->
   template_split_value_agreement declarations parent).
 { intro reduces. exact (template_split_reducing_noneta_values_agreement wfΣ hInj hNorm declarations
     parent evidence represented value nonproof shortcut earlier_heads earlier_values
     typeL typeR leftNonproduct rightNonproduct leftNonrecord rightNonrecord reduces). }
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 destruct (eq_dec parent.(origin_request).(problem_left) queryL.(head_task_end)) as [sameL|differentL].
 - destruct (eq_dec parent.(origin_request).(problem_right) queryR.(head_task_end)) as [sameR|differentR].
   + apply exposed. right. split; apply sq; [rw sameL; exact queryL.(head_task_stop)|rw sameR; exact queryR.(head_task_stop)].
   + apply reduction. intros headL headR. apply differentR.
     exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) headR queryR.(head_task_red) queryR.(head_task_stop)).
 - apply reduction. intros headL headR. apply differentL.
   exact (whnf_reduct_unique wfΣ hNorm hInj (C.dn_red_refl Σ _ _) headL queryL.(head_task_red) queryL.(head_task_stop)).
Qed.
