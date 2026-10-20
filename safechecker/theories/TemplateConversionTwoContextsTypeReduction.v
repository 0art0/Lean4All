(* Distributed under the terms of the MIT license. *)
(** Type comparison after head reduction uses the same exposed worker, even
    when comparison of the endpoints would take the early shortcut. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICConversionBoundary PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICCertifiedComparisonOrder
 PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts
 TemplateConversionTwoContextsGraph TemplateConversionTwoContextsProgress
 TemplateConversionTwoContextsTypeValues TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsNeutral
 TemplateConversionTwoContextsMixedTypes PartialFixpointGraph TemplateSyntaxEquality.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_type_worker universes Γ Δ t u : TemplateSplit.action bool :=
 match t,u with
 | Ast.tSort x, Ast.tSort y => TemplateSplit.pure (universes.(template_sort_compare) x y)
 | Ast.tProd na A B, Ast.tProd nb D E =>
   if eqb na.(binder_relevance) nb.(binder_relevance) then
     TemplateSplit.and_then (TemplateSplit.types Γ Δ A D) (fun _ =>
       TemplateSplit.types (Ast.Env.vass na A :: Γ) (Ast.Env.vass nb D :: Δ) B E)
   else TemplateSplit.pure (Some false)
 | _,_ => TemplateSplit.neutral Γ Δ t u
 end.

Section Execution.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_type_worker_shortcut Γ Δ t u
 (shortcut : template_partial_shortcut t u = true) :
 exec (template_split_type_worker universes Γ Δ t u) (Some true).
Proof.
 destruct t; destruct u; try (apply template_split_neutral;
   apply template_split_neutral_shortcut; exact shortcut).
 - cbn [template_partial_shortcut eqb_template_term template_surface_step] in shortcut.
   destruct (eqb s s0) eqn:same; [|discriminate shortcut].
   apply ReflectEq.eqb_eq in same. subst s0.
   change (exec (TemplateSplit.pure (Some (normal_sort_eqb Σ s s))) (Some true)).
   rw normal_sort_eqb_refl. constructor.
 - destruct (template_partial_shortcut_product_components _ _ _ _ _ _ shortcut)
     as [names [domains codomains]].
   change (binder_relevance na = binder_relevance na0) in names.
   cbn [template_split_type_worker]. rw names ReflectEq.eqb_refl.
   apply template_split_and_true; apply template_split_compare;
     apply template_split_compare_shortcut; assumption.
Qed.

Lemma template_split_head_known Γ t h result
 (known : graph body (split_local (request_whnf Γ t)) (Some h))
 (computed : exec (TemplateSplit.head Γ t) result) : result = Some h.
Proof.
 exact (graph_functional body _ _ _
   (template_split_call_inv declarations universes (split_local (request_whnf Γ t)) result computed) known).
Qed.

Lemma template_split_type_worker_of_comparison Γ Δ t u result
 (left : graph body (split_local (request_whnf Γ t)) (Some t))
 (right : graph body (split_local (request_whnf Δ u)) (Some u))
 (compared : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result) :
 exec (template_split_type_worker universes Γ Δ t u) result.
Proof.
 apply orec_graph_returns in compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result) in compared.
 unfold TemplateSplit.compare_step in compared.
 destruct (template_partial_shortcut t u) eqn:shortcut.
 - pose proof (orec_returns_ret_inv body _ _ compared) as same. subst result.
   now apply template_split_type_worker_shortcut.
 - cbn [Sort.is_sprop Sort.super] in compared.
   destruct (template_split_bind_inv declarations universes _ _ _ compared)
     as [[failed _]|[A [runA rest]]].
   { discriminate (template_split_head_sort_result declarations universes Γ Sort.type0 None failed). }
   pose proof (template_split_head_sort_result declarations universes Γ Sort.type0 _ runA) as sameA.
   injection sameA as ->.
   destruct (template_split_bind_inv declarations universes _ _ _ rest)
     as [[failed _]|[B [runB tail]]].
   { discriminate (template_split_head_sort_result declarations universes Δ Sort.type0 None failed). }
   pose proof (template_split_head_sort_result declarations universes Δ Sort.type0 _ runB) as sameB.
   injection sameB as ->.
   destruct (template_split_bind_inv declarations universes _ _ _ tail)
     as [[failed _]|[t' [runt rest']]].
   { discriminate (template_split_head_known Γ t t None left failed). }
   pose proof (template_split_head_known Γ t t _ left runt) as samet. injection samet as ->.
   destruct (template_split_bind_inv declarations universes _ _ _ rest')
     as [[failed _]|[u' [runu worker]]].
   { discriminate (template_split_head_known Δ u u None right failed). }
   pose proof (template_split_head_known Δ u u _ right runu) as sameu. injection sameu as ->.
   exact worker.
Qed.

Lemma template_split_type_comparison_prefix Γ Δ t u t' u' result
 (shortcut : template_partial_shortcut t u = false)
 (left : graph body (split_local (request_whnf Γ t)) (Some t'))
 (right : graph body (split_local (request_whnf Δ u)) (Some u'))
 (stoppedL : graph body (split_local (request_whnf Γ t')) (Some t'))
 (stoppedR : graph body (split_local (request_whnf Δ u')) (Some u'))
 (compared : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t' u') result) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result.
Proof.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result).
 unfold TemplateSplit.compare_step. rw shortcut. cbn [Sort.is_sprop Sort.super].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head; exact left|].
 eapply template_split_bind; [apply template_split_head; exact right|].
 exact (template_split_type_worker_of_comparison Γ Δ t' u' result stoppedL stoppedR compared).
Qed.
End Execution.

Section Certificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_nontrivial_red_size Γ t u (red : C.whred Σ Γ t u) :
 t <> u -> 1 < csize red.
Proof.
 unfold C.whred in red. depelim red; [contradiction|].
 pose proof (certified_derivation_size_positive _ red1).
 pose proof (certified_derivation_size_positive _ red2).
 intro different. change (1 < S (csize red1 + csize red2)). lia.
Qed.

Lemma template_split_type_endpoint Γ t u S n (normal : C.deep_type Σ Γ t n S)
 (trace : C.whred Σ Γ t u) (head : C.whnf Σ Γ u) :
 exists residual : C.deep_type Σ Γ u n S,
   ∥ cumulSpec0 typing Σ Γ Conv t u (tSort S) ∥ /\
   csize residual <= csize normal /\ (t <> u -> csize residual < csize normal).
Proof.
 unfold C.deep_type in normal. depelim normal. depelim normal1.
 assert (same : A' = u).
 { exact (whnf_reduct_unique wfΣ hNorm hInj normal1_1 normal1_2 trace head). }
 subst A'.
 pose (typed := (cumul_typing wfΣ _ _ _ _ _ c).2).
 pose (residual := C.dn_type_red Σ Γ u u n S
   (C.dn_red_type Σ Γ u u S typed (C.dn_red_refl Σ Γ u) normal1_2
     (cumul_Refl typing Σ Γ Conv u (tSort S) typed)) normal2).
 exists residual. split; [exact (sq c)|].
 pose proof (positive := certified_derivation_size_positive _ normal1_1).
 split.
 - change (Datatypes.S (Datatypes.S (1 + csize normal1_2) + csize normal2) <=
     Datatypes.S (Datatypes.S (csize normal1_1 + csize normal1_2) + csize normal2)). lia.
 - intro different. pose proof (template_split_nontrivial_red_size _ _ _ normal1_1 different).
   change (Datatypes.S (Datatypes.S (1 + csize normal1_2) + csize normal2) <
     Datatypes.S (Datatypes.S (csize normal1_1 + csize normal1_2) + csize normal2)). lia.
Qed.

Lemma template_split_normal_type_endpoint Γ t u S ns n nS
 (normal : C.deep_normal Σ Γ t n (tSort S) nS ns) (nonproof : Sort.is_sprop ns = false)
 (trace : C.whred Σ Γ t u) (head : C.whnf Σ Γ u) :
 exists residual : C.deep_normal Σ Γ u n (tSort S) nS ns,
   ∥ cumulSpec0 typing Σ Γ Conv t u (tSort S) ∥ /\
   csize residual <= csize normal /\ (t <> u -> csize residual < csize normal).
Proof.
 unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
 pose proof normal1 as boundary. depelim boundary.
 pose proof (red_from_sort boundary1) as ->.
 depelim normal2.
 assert (same : t' = u).
 { exact (whnf_reduct_unique wfΣ hNorm hInj normal2_1 normal2_2 trace head). }
 subst t'.
 pose (typed := (cumul_typing wfΣ _ _ _ _ _ c).2).
 pose (residual := C.dn_normal_red Σ Γ u u (tSort S) (tSort S) n nS ns normal1
   (C.dn_red_term Σ Γ u u (tSort S) ns t0 typed (C.dn_red_refl Σ Γ u) normal2_2
     (cumul_Refl typing Σ Γ Conv u (tSort S) typed)) normal3 e).
 exists residual. split; [exact (sq c)|].
 pose proof (positive := certified_derivation_size_positive _ normal2_1).
 split.
 - change (Datatypes.S (csize normal1 + Datatypes.S (1 + csize normal2_2) + csize normal3) <=
     Datatypes.S (csize normal1 + Datatypes.S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
 - intro different. pose proof (template_split_nontrivial_red_size _ _ _ normal2_1 different).
   change (Datatypes.S (csize normal1 + Datatypes.S (1 + csize normal2_2) + csize normal3) <
     Datatypes.S (csize normal1 + Datatypes.S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
Qed.
End Certificates.

Section Representations.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_split_sorted_endpoint_represents (p : view_problem (Σ := Σ)) certificate S u
 (value : p.(problem_kind) = CompareValue) (shape : p.(problem_type) = tSort S)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate)
 (trace : C.whred Σ p.(problem_context) p.(problem_left) u)
 (head : C.whnf Σ p.(problem_context) u) :
 exists (typed : ∥ typing Σ p.(problem_context) u p.(problem_type) ∥) residual,
   view_problem_represents (view_problem_after_left_step p u typed) residual /\
   ∥ cumulSpec0 typing Σ p.(problem_context) Conv p.(problem_left) u p.(problem_type) ∥ /\
   comparison_certificate_size residual <= comparison_certificate_size certificate /\
   (p.(problem_left) <> u -> comparison_certificate_size residual < comparison_certificate_size certificate).
Proof.
 destruct p as [Γ t v A s kind ht hv sorted]. cbn in *. subst kind A.
 destruct represented as [[ns [n [nS [normal [relevance ->]]]]]|[R [same [n [normal ->]]]]].
 - destruct (template_split_normal_type_endpoint wfΣ hInj hNorm Γ t u S ns n nS normal
     (eq_trans relevance nonproof) trace head) as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_normal_soundness Σ _ _ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + left. exists ns, n, nS, residual. split; [exact relevance|reflexivity].
   + exact (conj converted (conj bounded strict)).
 - injection same as <-.
   destruct (template_split_type_endpoint wfΣ hInj hNorm Γ t u S n normal trace head)
     as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_type_has_type Σ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + right. exists S. split; [reflexivity|]. exists n, residual. reflexivity.
   + exact (conj converted (conj bounded strict)).
Qed.
End Representations.

Definition template_split_type_endpoints {cf : checker_flags} {Σ : global_env_ext}
 (p : template_type_origin (Σ := Σ)) t u
 (typedL : ∥ typing Σ p.(types_left).(problem_context) t p.(types_left).(problem_type) ∥)
 (typedR : ∥ typing Σ p.(types_right).(problem_context) u p.(types_right).(problem_type) ∥) :
 template_type_origin (Σ := Σ) :=
 {| types_left := view_problem_after_left_step p.(types_left) t typedL;
    types_right := view_problem_after_left_step p.(types_right) u typedR;
    types_left_sort := p.(types_left_sort); types_right_sort := p.(types_right_sort);
    types_left_kind := eq_refl; types_right_kind := eq_refl;
    types_left_shape := p.(types_left_shape); types_right_shape := p.(types_right_shape);
    types_contexts := p.(types_contexts) |}.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.

Lemma template_split_type_endpoints_conversion (p : template_type_origin (Σ := Σ)) t u typedL typedR
 (left : ∥ cumulSpec0 typing Σ p.(types_left).(problem_context) Conv
   p.(types_left).(problem_left) t p.(types_left).(problem_type) ∥)
 (right : ∥ cumulSpec0 typing Σ p.(types_right).(problem_context) Conv
   p.(types_right).(problem_left) u p.(types_right).(problem_type) ∥) :
 template_type_origin_conversion p <->
 template_type_origin_conversion (template_split_type_endpoints p t u typedL typedR).
Proof.
 destruct left as [left], right as [right].
 rw p.(types_left_shape) in left. rw p.(types_right_shape) in right.
 destruct (template_type_origin_left p) as [source].
 destruct p.(types_contexts) as [contexts].
 pose proof (right_common := context_conversion_cumulSpec0 (wfΣ := wfΣ)
   contexts (typing_wf_local source) right).
 pose proof (closed := typing_closed_context (wfΣ := wfΣ) source).
 split; intros [converted]; apply sq.
 - eapply cumul_Trans; [exact closed|now apply cumul_Sym|].
   eapply cumul_Trans; [exact closed|exact converted|].
   exact (conv_retarget (wfΣ := wfΣ) right_common (cumul_typing wfΣ _ _ _ _ _ converted).2).
 - eapply cumul_Trans; [exact closed|exact left|].
   eapply cumul_Trans; [exact closed|exact converted|].
   exact (conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ _ Conv _ _ _ right_common)
     (cumul_typing wfΣ _ _ _ _ _ converted).2).
Qed.

Theorem template_split_reducing_types_agreement (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (shortcut : template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left)) = false)
 (needs_reduction : C.whnf Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ->
   C.whnf Σ p.(types_right).(problem_context) p.(types_right).(problem_left) -> False)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations p.
Proof.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 pose proof (positiveL := template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape)).
 pose proof (positiveR := template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape)).
 destruct (template_partial_problem_head p.(types_left) left p.(types_left_kind) positiveL repL)
   as [queryL smallerL].
 destruct (template_partial_problem_head p.(types_right) right p.(types_right_kind) positiveR repR)
   as [queryR smallerR].
 destruct (template_split_sorted_endpoint_represents wfΣ hInj hNorm p.(types_left) left
   p.(types_left_sort) queryL.(head_task_end) p.(types_left_kind) p.(types_left_shape) positiveL repL
   queryL.(head_task_red) queryL.(head_task_stop))
   as [typedL [resL [selectedL [convertedL [boundL strictL]]]]].
 destruct (template_split_sorted_endpoint_represents wfΣ hInj hNorm p.(types_right) right
   p.(types_right_sort) queryR.(head_task_end) p.(types_right_kind) p.(types_right_shape) positiveR repR
   queryR.(head_task_red) queryR.(head_task_stop))
   as [typedR [resR [selectedR [convertedR [boundR strictR]]]]].
 pose (child := template_split_type_endpoints p queryL.(head_task_end) queryR.(head_task_end) typedL typedR).
 assert (selected : template_partial_represents (partial_comparison (simulation_types child)) ([resL;resR],0)).
 { split; [|reflexivity]. exists resL, resR. exact (conj eq_refl (conj selectedL selectedR)). }
 assert (smaller : template_partial_evidence_lt ([resL;resR],0) evidence).
 { left. rw forest.
   change (comparison_certificate_size resL + (comparison_certificate_size resR + 0) <
     comparison_certificate_size left + (comparison_certificate_size right + 0)).
   destruct (eq_dec p.(types_left).(problem_left) queryL.(head_task_end)) as [sameL|differentL].
   - destruct (eq_dec p.(types_right).(problem_left) queryR.(head_task_end)) as [sameR|differentR].
     + exfalso. apply needs_reduction.
       * rw sameL. exact queryL.(head_task_stop).
       * rw sameR. exact queryR.(head_task_stop).
     + specialize (strictR differentR). lia.
   - specialize (strictL differentL). lia. }
 pose proof (computed := earlier_types child ([resL;resR],0) selected smaller).
 assert (head_lower : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_head_task_size query < comparison_certificate_size left \/
   template_head_task_size query < comparison_certificate_size right ->
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence).
 { intros Γ t query bound. left. cbn [fst]. rw template_task_forest_size forest.
   change (template_head_task_size query <
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct p.(types_left).(problem_left_typed) as [sourceL].
 destruct p.(types_right).(problem_left_typed) as [sourceR].
 pose proof (runL := earlier_heads _ _ queryL (head_lower _ _ queryL (or_introl smallerL)) _ sourceL).
 pose proof (runR := earlier_heads _ _ queryR (head_lower _ _ queryR (or_intror smallerR)) _ sourceR).
 pose (stopL := {| head_task_end := queryL.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryL.(head_task_end); head_task_stop := queryL.(head_task_stop) |}).
 pose (stopR := {| head_task_end := queryR.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryR.(head_task_end); head_task_stop := queryR.(head_task_stop) |}).
 assert (stoppedL_lower : template_head_task_size stopL < comparison_certificate_size left).
 { pose proof (certified_derivation_size_positive _ queryL.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopL head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryL.(head_task_stop) < comparison_certificate_size left). lia. }
 assert (stoppedR_lower : template_head_task_size stopR < comparison_certificate_size right).
 { pose proof (certified_derivation_size_positive _ queryR.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopR head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryR.(head_task_stop) < comparison_certificate_size right). lia. }
 pose proof typedL as [endL]. pose proof typedR as [endR].
 pose proof (stoppedL := earlier_heads _ _ stopL (head_lower _ _ stopL (or_introl stoppedL_lower)) _ endL).
 pose proof (stoppedR := earlier_heads _ _ stopR (head_lower _ _ stopR (or_intror stoppedR_lower)) _ endR).
 pose proof (same_conversion := template_split_type_endpoints_conversion p _ _ typedL typedR convertedL convertedR).
 assert (answer : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p) =
   conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison child)).
 { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison p) as [yes|error no];
     destruct (template_type_origin_decide wfΣ hInj hNorm hComparison child) as [yes'|error' no'];
     try reflexivity; exfalso.
   - apply no', same_conversion, yes.
   - apply no, same_conversion, yes'. }
 unfold template_split_type_agreement in computed |- *. rw answer.
 exact (template_split_type_comparison_prefix declarations _ _ _ _ _ _ _ shortcut
   runL runR stoppedL stoppedR computed).
Qed.

End Agreement.
