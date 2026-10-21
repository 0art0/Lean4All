(* Distributed under the terms of the MIT license. *)
(** Weak-head endpoints retain the assigned type and the remaining deep
    certificate. A nontrivial head reduction strictly decreases its size. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
From MetaRocq.SafeChecker Require Import TemplateConversionRank TemplateConversionTypeOrigins
 TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView
 TemplateConversionTwoContextsTypeReduction.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Endpoints.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_normal_value_endpoint Γ t u n A nA s
 (normal : C.deep_normal Σ Γ t n A nA s) (nonproof : Sort.is_sprop s = false)
 (trace : C.whred Σ Γ t u) (head : C.whnf Σ Γ u) :
 exists residual : C.deep_normal Σ Γ u n A nA s,
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ /\
   csize residual <= csize normal /\ (t <> u -> csize residual < csize normal).
Proof.
 pose proof (source := C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
 depelim normal2.
 assert (same : t' = u).
 { exact (whnf_reduct_unique wfΣ hNorm hInj normal2_1 normal2_2 trace head). }
 subst t'.
 pose (typed := (cumul_typing wfΣ _ _ _ _ _ c).2).
 pose (residual := C.dn_normal_red Σ Γ u u A A' n nA s normal1
   (C.dn_red_term Σ Γ u u A' s t1 typed (C.dn_red_refl Σ Γ u) normal2_2
     (cumul_Refl typing Σ Γ Conv u A' typed)) normal3 e).
 exists residual. split.
 - apply sq. exact (conversion_retype wfΣ c source).
 - pose proof (positive := certified_derivation_size_positive _ normal2_1). split.
   + change (S (csize normal1 + S (1 + csize normal2_2) + csize normal3) <=
       S (csize normal1 + S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
   + intro different. pose proof (template_split_nontrivial_red_size _ _ _ normal2_1 different).
     change (S (csize normal1 + S (1 + csize normal2_2) + csize normal3) <
       S (csize normal1 + S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
Qed.

Theorem template_split_value_endpoint_represents (p : view_problem (Σ := Σ)) certificate u
 (value : p.(problem_kind) = CompareValue)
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
 destruct p as [Γ t v A s kind ht hv sorted]. cbn in *. subst kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [same [n [normal ->]]]]].
 - destruct (template_split_normal_value_endpoint Γ t u n A nA ns normal
     (eq_trans relevance nonproof) trace head) as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_normal_soundness Σ _ _ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + left. exists ns, n, nA, residual. split; [exact relevance|reflexivity].
   + exact (conj converted (conj bounded strict)).
 - change (A = tSort S) in same. subst A.
   destruct (template_split_type_endpoint wfΣ hInj hNorm Γ t u S n normal trace head)
     as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_type_has_type Σ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + right. exists S. split; [reflexivity|]. exists n, residual. reflexivity.
   + exact (conj converted (conj bounded strict)).
Qed.
End Endpoints.

Definition template_split_value_endpoints {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (parent : origin_view_problem (Σ := Σ)) t u
 (typedL : ∥ typing Σ parent.(origin_request).(problem_context) t parent.(origin_request).(problem_type) ∥)
 (typedR : ∥ typing Σ parent.(request_origin).(origin_context) u parent.(request_origin).(origin_type) ∥)
 (convertedR : ∥ cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv
   parent.(origin_request).(problem_right) u parent.(request_origin).(origin_type) ∥) : origin_view_problem :=
 origin_after_right_step (sq wfΣ) (origin_after_left_step parent t typedL) u typedR convertedR.

Section Origins.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_split_value_endpoints_represents (parent : origin_view_problem (Σ := Σ))
 t u typedL typedR convertedR resL resR
 (repL : view_problem_represents (view_problem_after_left_step parent.(origin_request) t typedL) resL)
 (repR : view_problem_represents (view_problem_after_left_step (origin_problem parent.(request_origin)) u typedR) resR) :
 template_partial_represents (partial_comparison
   (simulation_value (template_split_value_endpoints wfΣ parent t u typedL typedR convertedR))) ([resL;resR],0).
Proof.
 split; [|reflexivity]. exists resL,resR. split; [reflexivity|]. split.
 - eapply view_problem_represents_same_left; [reflexivity|exact repL].
 - eapply view_problem_represents_same_left; [reflexivity|exact repR].
Qed.

Lemma template_split_value_endpoints_conversion (parent : origin_view_problem (Σ := Σ))
 t u typedL typedR convertedR
 (convertedL : ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
   parent.(origin_request).(problem_left) t parent.(origin_request).(problem_type) ∥) :
 let child := template_split_value_endpoints wfΣ parent t u typedL typedR convertedR in
 ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)
   parent.(origin_request).(problem_type) ∥ <->
 ∥ cumulSpec0 typing Σ child.(origin_request).(problem_context) Conv
   child.(origin_request).(problem_left) child.(origin_request).(problem_right)
   child.(origin_request).(problem_type) ∥.
Proof.
 intro child.
 pose proof (origin_conversion_common (sq wfΣ) parent.(request_origin) u convertedR) as [right].
 destruct convertedL as [left].
 destruct parent.(origin_request).(problem_left_typed) as [source].
 pose proof (closed := typing_closed_context (wfΣ := wfΣ) source).
 split; intros [converted]; apply sq.
 - eapply cumul_Trans; [exact closed|now apply cumul_Sym|].
   eapply cumul_Trans; [exact closed|exact converted|exact right].
 - eapply cumul_Trans; [exact closed|exact left|].
   eapply cumul_Trans; [exact closed|exact converted|now apply cumul_Sym].
Qed.
End Origins.

Section RetainedOrigins.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Theorem template_split_retained_value_endpoints (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (queryL : template_head_task (Σ := Σ) parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (queryR : template_head_task (Σ := Σ) parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 exists (typedL : ∥ typing Σ parent.(origin_request).(problem_context) queryL.(head_task_end)
   parent.(origin_request).(problem_type) ∥)
 (typedR : ∥ typing Σ parent.(request_origin).(origin_context) queryR.(head_task_end)
   parent.(request_origin).(origin_type) ∥)
 (convertedR : ∥ cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv
   parent.(origin_request).(problem_right) queryR.(head_task_end) parent.(request_origin).(origin_type) ∥),
 let child := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR in
 exists residual,
   template_partial_represents (partial_comparison (simulation_value child)) (residual,0) /\
   comparison_forest_size residual <= comparison_forest_size evidence.1 /\
   ((parent.(origin_request).(problem_left) <> queryL.(head_task_end) \/
     parent.(origin_request).(problem_right) <> queryR.(head_task_end)) ->
     template_partial_evidence_lt (residual,0) evidence) /\
   (∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
      parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type) ∥ <->
    ∥ cumulSpec0 typing Σ child.(origin_request).(problem_context) Conv
      child.(origin_request).(problem_left) child.(origin_request).(problem_right) child.(origin_request).(problem_type) ∥).
Proof.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_split_value_endpoint_represents wfΣ hInj hNorm parent.(origin_request) left queryL.(head_task_end)
   value nonproof repL queryL.(head_task_red) queryL.(head_task_stop))
   as [typedL [resL [selectedL [convertedL [boundL strictL]]]]].
 destruct (template_split_value_endpoint_represents wfΣ hInj hNorm (origin_problem parent.(request_origin)) right queryR.(head_task_end)
   value own_nonproof repR queryR.(head_task_red) queryR.(head_task_stop))
   as [typedR [resR [selectedR [convertedR [boundR strictR]]]]].
 exists typedL,typedR,convertedR. cbn zeta. exists [resL;resR]. split.
 - exact (template_split_value_endpoints_represents wfΣ parent _ _ typedL typedR convertedR resL resR selectedL selectedR).
 - split.
   + rw forest. change (comparison_certificate_size resL + (comparison_certificate_size resR + 0) <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia.
   + split.
     * intros [different|different]; left; cbn [fst]; rw forest.
       all: change (comparison_certificate_size resL + (comparison_certificate_size resR + 0) <
         comparison_certificate_size left + (comparison_certificate_size right + 0)).
       -- specialize (strictL different). lia.
       -- specialize (strictR different). lia.
     * exact (template_split_value_endpoints_conversion wfΣ parent _ _ typedL typedR convertedR convertedL).
Qed.
End RetainedOrigins.
