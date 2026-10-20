(* Distributed under the terms of the MIT license. *)
(** Joint comparison induction carrying normalization evidence for contexts.
    The context is a proof resource: head queries can keep it unchanged, and
    binder descent can move a retained domain into its extended certificate.
    No context evidence is constructed or inspected by the executable checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSize PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICRenameDef PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalRenaming.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionPartialOrder TemplateConversionPartialHeadProgress
 TemplateConversionPrincipalOrder TemplateConversionPartialTypes TemplateConversionTypeOrigins
 TemplateConversionContextOrder TemplateConversionPartialJoint TemplateConversionCertifiedReader
 TemplateConversionPartialTransport
 TemplateConversionPartialGraph TemplateConversionPartialProgress TemplateConversionContexts
 TemplateConversionOriginProgress TemplateConversionTranslation TemplateConversionComparison
 PCUICSafeConversionComplete PCUICConversionCongruence
 PCUICCertifiedComparisonOrder PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Measure.
Local Open Scope nat_scope.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_contextual_measure Γ nΓ (context : C.deep_context Σ [] Γ nΓ)
 (evidence : template_partial_evidence (Σ := Σ)) : template_partial_evidence (Σ := Σ) :=
 (pack_comparison_certificate context :: evidence.1, evidence.2).

(** Calls that preserve the context retain every existing strict decrease,
    including the syntax tie-break used by forced head frames. *)
Lemma template_contextual_keep Γ nΓ (context : C.deep_context Σ [] Γ nΓ) child parent :
 template_partial_evidence_lt child parent ->
 template_partial_evidence_lt (template_contextual_measure Γ nΓ context child)
   (template_contextual_measure Γ nΓ context parent).
Proof.
 intros [lower|[same lower]].
 - left. change (certified_derivation_size _ context + comparison_forest_size child.1 <
     certified_derivation_size _ context + comparison_forest_size parent.1). lia.
 - right. split; [|exact lower].
   change (certified_derivation_size _ context + comparison_forest_size child.1 =
     certified_derivation_size _ context + comparison_forest_size parent.1). now rw same.
Qed.

Definition template_contextual_extend Γ nΓ na sa A nA
 (context : C.deep_context Σ [] Γ nΓ) (domain : C.deep_type Σ Γ A nA sa) :
 C.deep_context Σ [] (Γ ,, vass na sa A)
   (nfCons (nfAssum na.(binder_relevance) sa nA) nΓ) :=
 C.dn_context_assum Σ [] Γ na sa A nΓ nA context
   (eq_rect Γ (fun Ξ => C.deep_type Σ Ξ A nA sa) domain ([] ,,, Γ)
     (eq_sym (app_context_nil_l Γ))).

Lemma template_contextual_extend_size Γ nΓ na sa A nA context domain :
 certified_derivation_size _ (template_contextual_extend Γ nΓ na sa A nA context domain) =
 Datatypes.S (certified_derivation_size _ context + certified_derivation_size _ domain).
Proof.
 assert (cast_size : forall Γ Δ (same : Γ = Δ) A nA sa (domain : C.deep_type Σ Γ A nA sa),
   certified_derivation_size _ (eq_rect Γ (fun Ξ => C.deep_type Σ Ξ A nA sa) domain Δ same) =
   certified_derivation_size _ domain).
 { intros Γ' Δ same. destruct same. reflexivity. }
 change (Datatypes.S (certified_derivation_size _ context +
   certified_derivation_size _ (eq_rect Γ (fun Ξ => C.deep_type Σ Ξ A nA sa)
     domain ([] ,,, Γ) (eq_sym (app_context_nil_l Γ)))) =
   Datatypes.S (certified_derivation_size _ context + certified_derivation_size _ domain)).
 now rw cast_size.
Qed.

(** Binder calls use the actual left domain. The right certificate remains
    in its own context; no conversion transport of its size is assumed. *)
Lemma template_contextual_product Γ nΓ Δ
 na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ [] Γ nΓ)
 (left_typed : typing Σ Γ (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ Γ A nA sa)
 (left_body : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd) :
 template_partial_evidence_lt
   (template_contextual_measure (Γ ,, vass na sa A) _
     (template_contextual_extend Γ nΓ na sa A nA context left_domain)
     ([pack_comparison_certificate left_body; pack_comparison_certificate right_body], 0))
   (template_contextual_measure Γ nΓ context
     ([pack_comparison_certificate (C.dn_type_prod Σ Γ na sa sb A B S nA nB
         left_typed left_sort left_domain left_body);
       pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
         right_typed right_sort right_domain right_body)], 0)).
Proof.
 left.
 change (certified_derivation_size _
   (template_contextual_extend Γ nΓ na sa A nA context left_domain) +
   (certified_derivation_size _ left_body + (certified_derivation_size _ right_body + 0)) <
   certified_derivation_size _ context +
   (Datatypes.S (certified_derivation_size _ left_domain + certified_derivation_size _ left_body) +
    (Datatypes.S (certified_derivation_size _ right_domain + certified_derivation_size _ right_body) + 0))).
 rw template_contextual_extend_size. lia.
Qed.

Lemma template_contextual_product_domain Γ nΓ Δ
 na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ [] Γ nΓ)
 (left_typed : typing Σ Γ (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ Γ A nA sa)
 (left_body : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd) :
 template_partial_evidence_lt
   (template_contextual_measure Γ nΓ context
     ([pack_comparison_certificate left_domain; pack_comparison_certificate right_domain], 0))
   (template_contextual_measure Γ nΓ context
     ([pack_comparison_certificate (C.dn_type_prod Σ Γ na sa sb A B S nA nB
         left_typed left_sort left_domain left_body);
       pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
         right_typed right_sort right_domain right_body)], 0)).
Proof.
 apply template_contextual_keep. left.
 change (certified_derivation_size _ left_domain + (certified_derivation_size _ right_domain + 0) <
   Datatypes.S (certified_derivation_size _ left_domain + certified_derivation_size _ left_body) +
    (Datatypes.S (certified_derivation_size _ right_domain + certified_derivation_size _ right_body) + 0)).
 lia.
Qed.

(** A declaration query runs in the complete runtime context. Renaming its
    retained prefix certificate preserves its size; no normalization is redone. *)
Lemma template_contextual_entry_select (wfΣ : wf Σ) Γ (wfΓ : wf_local Σ Γ)
 nΓ (context : C.deep_context Σ [] Γ nΓ)
 i decl (selected : nth_error Γ i = Some decl) evidence :
 {nPrefix : normal_form &
 {prefix : C.deep_context Σ [] (skipn (S i) Γ) nPrefix &
 {head : template_head_task (Σ := Σ) Γ (rename (lift_renaming (S i) 0) decl.(decl_type)) &
   (typing Σ Γ (rename (lift_renaming (S i) 0) decl.(decl_type)) (tSort decl.(decl_sort)) *
   template_partial_evidence_lt
     (template_contextual_measure (skipn (S i) Γ) nPrefix prefix
       (template_task_forest (task_head _ _ head), template_task_syntax (task_head _ _ head)))
     (template_contextual_measure Γ nΓ context evidence))%type}}}.
Proof.
 destruct (template_context_entry_prefix _ context i decl selected)
   as [nPrefix [prefix [n [entry lower]]]].
 destruct (template_retained_type_head _ entry) as [head smaller].
 assert (renaming : nren (Σ := Σ) ([] ,,, skipn (S i) Γ) Γ (lift_renaming (S i) 0)).
 { rw app_context_nil_l. exact (template_declaration_prefix_renaming Γ wfΓ i decl selected). }
 exists nPrefix, prefix, (template_head_task_rename wfΣ _ _ _ renaming _ head). split.
 - exact (nren_typing renaming (C.deep_type_has_type Σ _ _ _ _ entry)).
 - left.
   change (certified_derivation_size _ prefix + comparison_forest_size (template_task_forest (task_head _ _
     (template_head_task_rename wfΣ _ _ _ renaming _ head))) <
     certified_derivation_size _ context + comparison_forest_size evidence.1).
   rw template_task_forest_size.
   change (certified_derivation_size _ prefix +
     template_head_task_size (template_head_task_rename wfΣ _ _ _ renaming _ head) <
     certified_derivation_size _ context + comparison_forest_size evidence.1).
   rw template_head_task_rename_size. lia.
Qed.

End Measure.

Section ContextualJoint.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Variable comparison_progress : context -> template_partial_obligation (Σ := Σ) -> Prop.

Definition template_contextual_joint_core (reserve : context) (request : template_partial_obligation (Σ := Σ)) : Prop :=
 match request with
 | partial_evaluation task => template_partial_head_call_progress (declarations := declarations) (model := template_partial_local_model declarations universes) task
 | partial_comparison (simulation_types p) =>
     template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p
 | _ => comparison_progress reserve request
 end.

(** The induction hypothesis may change the retained context. Its measure
    includes both that context certificate and the ordinary request evidence.
    All head-evaluation and principal-reader branches are discharged here. *)
Theorem template_contextual_joint_induction
 (step : forall Γ nΓ (context : C.deep_context Σ [] Γ nΓ) parent evidence,
   template_partial_comparison_branch parent -> template_partial_represents parent evidence ->
   (forall Δ nΔ (context' : C.deep_context Σ [] Δ nΔ) child residual,
     template_principal_represents child residual ->
     template_partial_evidence_lt (template_contextual_measure Δ nΔ context' residual)
       (template_contextual_measure Γ nΓ context evidence) ->
     template_principal_progress (declarations := declarations) universes
       (template_contextual_joint_core Δ) child) ->
   template_contextual_joint_core Γ parent) :
 forall Γ (wfΓ : wf_local Σ Γ) request,
   ∥ {evidence & template_principal_represents request evidence} ∥ ->
   template_principal_progress (declarations := declarations) universes
     (template_contextual_joint_core Γ) request.
Proof.
 assert (progress : forall total Γ nΓ (context : C.deep_context Σ [] Γ nΓ) request evidence,
   total = template_contextual_measure Γ nΓ context evidence ->
   template_principal_represents request evidence ->
   template_principal_progress (declarations := declarations) universes
     (template_contextual_joint_core Γ) request).
 { intro total. induction (template_partial_evidence_well_founded total)
     as [total accessible earlier].
   intros reserve nReserve context request evidence -> represented.
   assert (previous : forall Δ nΔ (context' : C.deep_context Σ [] Δ nΔ) child residual,
     template_principal_represents child residual ->
     template_partial_evidence_lt (template_contextual_measure Δ nΔ context' residual)
       (template_contextual_measure reserve nReserve context evidence) ->
     template_principal_progress (declarations := declarations) universes
       (template_contextual_joint_core Δ) child).
   { intros Δ nΔ context' child residual selected lower.
     exact (earlier _ lower Δ nΔ context' child residual eq_refl selected). }
   assert (keep : forall child residual, template_principal_represents child residual ->
     template_partial_evidence_lt residual evidence ->
     template_principal_progress (declarations := declarations) universes
       (template_contextual_joint_core reserve) child).
   { intros child residual selected lower.
     exact (previous reserve nReserve context child residual selected
       (template_contextual_keep _ _ context _ _ lower)). }
   destruct request as [parent|Γ f|Γ T args].
   - destruct parent as [request|task|Γ t u|Γ Δ t u].
     + exact (step reserve nReserve context (partial_comparison request) evidence I represented previous).
     + destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
       * cbn [template_principal_represents template_partial_represents] in represented. subst evidence.
         apply (template_partial_head_body wfΣ hInj hNorm hComparison translated (model := template_partial_local_model declarations universes)).
         intros child lower.
         apply (keep (principal_core (partial_evaluation child))
           (template_task_forest child, template_task_syntax child) eq_refl).
         unfold template_partial_evidence_lt. cbv beta iota zeta delta [fst snd].
         rw !template_task_forest_size. exact lower.
       * cbn [template_principal_represents template_partial_represents] in represented. subst evidence.
         destruct parent as [n m left right].
         pose (p := template_partial_guard_origin wfΣ Γ A B s s
           (sq (C.deep_type_has_type Σ _ _ _ _ left))
           (sq (C.deep_type_has_type Σ _ _ _ _ right))).
         assert (selected : template_principal_represents
           (principal_core (partial_comparison (simulation_types p)))
           ([pack_comparison_certificate left; pack_comparison_certificate right], 0)).
         { split; [apply template_partial_guard_represents|reflexivity]. }
         assert (lower : template_partial_evidence_lt
           ([pack_comparison_certificate left; pack_comparison_certificate right], 0)
           (template_task_forest (task_types Γ A B s
             {| type_task_left := left; type_task_right := right |}),
            template_task_syntax (task_types Γ A B s
             {| type_task_left := left; type_task_right := right |}))).
         { right. split; [reflexivity|].
           change (0 < size A + size B). destruct A; cbn [size]; lia. }
         pose proof (ready := keep _ _ selected lower).
         change (template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p) in ready.
         unfold template_partial_type_agreement in ready.
         rw (template_partial_guard_answer wfΣ hInj hNorm hComparison
           Γ A B n m s s left right) in ready. exact ready.
       * exact I.
     + exact (step reserve nReserve context (partial_neutral Γ t u) evidence I represented previous).
     + exact (step reserve nReserve context (partial_neutral_between Γ Δ t u) evidence I represented previous).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (template_certified_neutral_reader wfΣ hNorm hInj translated universes Γ f n A s cert)
       as [T [source [typed [trace [[sorted smaller] read]]]]].
     exists T. split; [exact (sq (source, typed))|].
     apply (read ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU.
     exact (keep (principal_core (partial_evaluation (task_head Δ U query))) _ eq_refl lower
       (tSort u) typedU).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     exists A. split; [exact (sq (template_certified_spine_source _ cert))|].
     apply (template_certified_spine_reader wfΣ hNorm hInj universes Γ h T args n A cert
       ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU.
     exact (keep (principal_core (partial_evaluation (task_head Δ U query))) _ eq_refl lower
       (tSort u) typedU). }
 intros Γ wfΓ request [[evidence represented]].
 destruct (template_context_certificate wfΣ hNorm Γ wfΓ) as [nΓ context].
 exact (progress _ Γ nΓ context request evidence eq_refl represented).
Qed.

(** The variable reader's lifted type query is an actual smaller head call
    in the joint induction, for arbitrary retained reduction certificates. *)
Theorem template_contextual_declaration_head_progress Γ (wfΓ : wf_local Σ Γ)
 nΓ (context : C.deep_context Σ [] Γ nΓ)
 i decl (selected : nth_error Γ i = Some decl) evidence
 (earlier : forall Δ nΔ (context' : C.deep_context Σ [] Δ nΔ) child residual,
   template_principal_represents child residual ->
   template_partial_evidence_lt (template_contextual_measure Δ nΔ context' residual)
     (template_contextual_measure Γ nΓ context evidence) ->
   template_principal_progress (declarations := declarations) universes
     (template_contextual_joint_core Δ) child) :
 exists u, graph (TemplatePartial.step declarations universes)
   (request_whnf (trans_local Γ) (trans (lift (S i) 0 decl.(decl_type)))) (Some (trans u)).
Proof.
 destruct (template_contextual_entry_select wfΣ Γ wfΓ nΓ context i decl selected evidence)
   as [nPrefix [prefix [head [typed lower]]]].
 pose proof (ready := earlier (skipn (S i) Γ) nPrefix prefix
   (principal_core (partial_evaluation (task_head _ _ head)))
   (template_task_forest (task_head _ _ head), template_task_syntax (task_head _ _ head))
   eq_refl lower).
 change (template_partial_head_call_progress (declarations := declarations) (model := template_partial_local_model declarations universes) (task_head _ _ head)) in ready.
 exists head.(head_task_end). rw lift_rename.
 exact (ready (tSort decl.(decl_sort)) typed).
Qed.

End ContextualJoint.

Section TypeOrigins.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition template_contextual_types Γ Δ A B s r
 (left : ∥ typing Σ Γ A (tSort s) ∥) (right : ∥ typing Σ Δ B (tSort r) ∥)
 (contexts : ∥ conv_ctx Σ Γ Δ ∥) : template_type_origin (Σ := Σ) :=
 {| types_left := template_type_self wfΣ Γ A s left;
    types_right := template_type_self wfΣ Δ B r right;
    types_left_sort := s; types_right_sort := r;
    types_left_kind := eq_refl; types_right_kind := eq_refl;
    types_left_shape := eq_refl; types_right_shape := eq_refl;
    types_contexts := contexts |}.

Lemma template_contextual_types_represents Γ Δ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Δ B m r) contexts :
 template_principal_represents (principal_core (partial_comparison
   (simulation_types (template_contextual_types Γ Δ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)) contexts))))
   ([pack_comparison_certificate left; pack_comparison_certificate right], 0).
Proof.
 split; [|reflexivity].
 exists (pack_comparison_certificate left), (pack_comparison_certificate right).
 split; [reflexivity|]. split.
 - right. exists s. split; [reflexivity|]. exists n, left. reflexivity.
 - right. exists r. split; [reflexivity|]. exists m, right. reflexivity.
Qed.
End TypeOrigins.

Section Products.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplatePartial.step declarations universes.

Context Γ nΓ Δ na sa sb A B S nA nB nb sc sd D E T nD nE
 (context : C.deep_context Σ [] Γ nΓ)
 (left_typed : typing Σ Γ (tProd na sa sb A B) (tSort S))
 (left_sort : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
 (left_domain : C.deep_type Σ Γ A nA sa)
 (left_body : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (right_typed : typing Σ Δ (tProd nb sc sd D E) (tSort T))
 (right_sort : normal_sort_eqb Σ T (Sort.sort_of_product sc sd) = true)
 (right_domain : C.deep_type Σ Δ D nD sc)
 (right_body : C.deep_type Σ (Δ ,, vass nb sc D) E nE sd).

Let parent :=
 ([pack_comparison_certificate (C.dn_type_prod Σ Γ na sa sb A B S nA nB
      left_typed left_sort left_domain left_body);
   pack_comparison_certificate (C.dn_type_prod Σ Δ nb sc sd D E T nD nE
      right_typed right_sort right_domain right_body)], 0).

(** The only recursive premises are instances of the contextual joint
    induction hypothesis. The codomain call retains the domain in its context
    evidence and executes both operands in the left extended context. *)
Theorem template_contextual_products_agreement
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (earlier : forall reserve nReserve (context' : C.deep_context Σ [] reserve nReserve) p residual,
   template_principal_represents (principal_core (partial_comparison (simulation_types p))) residual ->
   template_partial_evidence_lt (template_contextual_measure reserve nReserve context' residual)
     (template_contextual_measure Γ nΓ context parent) ->
   template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p)
 (shortcut : template_partial_shortcut (trans (tProd na sa sb A B))
   (trans (tProd nb sc sd D E)) = false) :
 template_partial_type_agreement wfΣ hInj hNorm hComparison declarations
   (template_contextual_types wfΣ Γ Δ (tProd na sa sb A B) (tProd nb sc sd D E) S T
     (sq left_typed) (sq right_typed) contexts).
Proof.
 pose (products := template_contextual_types wfΣ Γ Δ (tProd na sa sb A B) (tProd nb sc sd D E) S T
     (sq left_typed) (sq right_typed) contexts).
 pose proof (template_type_origin_right_common wfΣ products) as [right_common_product].
 pose proof (parts := template_products_conversion_iff wfΣ hInj hNorm left_typed right_common_product).
 change (graph body (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (tProd na sa sb A B)) (trans (tProd nb sc sd D E)))
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison products)))).
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:binders.
 2: {
   assert (rejected : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison products) = false).
   { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison products) as [yes|error no];
       [|reflexivity].
     destruct (proj1 parts yes) as [same _].
     change (na.(binder_relevance) = nb.(binder_relevance)) in same.
     rw same ReflectEq.eqb_refl in binders. discriminate binders. }
   rw rejected. apply template_partial_compare_products; [exact shortcut|]. rw binders. constructor. }
 pose proof (ReflectEq.eqb_eq _ _ binders) as annots.
   pose (domain_request := template_contextual_types wfΣ Γ Δ A D sa sc
     (sq (C.deep_type_has_type Σ _ _ _ _ left_domain))
     (sq (C.deep_type_has_type Σ _ _ _ _ right_domain)) contexts).
   pose proof (domain_graph := earlier Γ nΓ context domain_request
     ([pack_comparison_certificate left_domain; pack_comparison_certificate right_domain], 0)
     (template_contextual_types_represents wfΣ _ _ _ _ _ _ _ _ left_domain right_domain contexts)
     (template_contextual_product_domain Γ nΓ Δ na sa sb A B S nA nB nb sc sd D E T nD nE
       context left_typed left_sort left_domain left_body right_typed right_sort right_domain right_body)).
   unfold template_partial_type_agreement in domain_graph.
   destruct (template_type_origin_decide wfΣ hInj hNorm hComparison domain_request)
     as [domains|error rejected] eqn:decision.
   2: {
     assert (rejected_product : conversion_answer
       (template_type_origin_decide wfΣ hInj hNorm hComparison products) = false).
     { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison products) as [yes|err no];
         [|reflexivity].
       exfalso. apply rejected. exact (proj1 (proj2 (proj1 parts yes))). }
     rw rejected_product. apply template_partial_compare_products; [exact shortcut|].
     rw binders. apply template_partial_and_false, template_partial_compare. exact domain_graph. }
   assert (right_common : ∥ typing Σ Γ D (tSort sa) ∥).
   { destruct domains as [converted]. exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2). }
   assert (sortsA : compare_sort Σ Conv sa sc).
   { destruct right_common as [at_left].
     pose proof (template_type_origin_right_common wfΣ domain_request) as [at_right].
     exact (sort_of_type_unique wfΣ hNorm hInj at_left at_right). }
   pose (body_contexts := origin_contexts_vass Γ Δ na nb sa sc A D contexts
     annots sortsA domains right_common).
   pose (body_request := template_contextual_types wfΣ (Γ ,, vass na sa A) (Δ ,, vass nb sc D) B E sb sd
     (sq (C.deep_type_has_type Σ _ _ _ _ left_body))
     (sq (C.deep_type_has_type Σ _ _ _ _ right_body)) body_contexts).
   pose proof (body_graph := earlier (Γ ,, vass na sa A) _
     (template_contextual_extend Γ nΓ na sa A nA context left_domain) body_request
     ([pack_comparison_certificate left_body; pack_comparison_certificate right_body], 0)
     (template_contextual_types_represents wfΣ _ _ _ _ _ _ _ _ left_body right_body body_contexts)
     (template_contextual_product Γ nΓ Δ na sa sb A B S nA nB nb sc sd D E T nD nE
       context left_typed left_sort left_domain left_body right_typed right_sort right_domain right_body)).
   unfold template_partial_type_agreement in body_graph.
   assert (same_answer : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison products) =
     conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison body_request)).
   { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison products) as [yes|error no];
     destruct (template_type_origin_decide wfΣ hInj hNorm hComparison body_request) as [body_yes|err body_no];
       try reflexivity.
     - exfalso. apply body_no. exact (proj2 (proj2 (proj1 parts yes))).
     - exfalso. apply no. apply (proj2 parts). exact (conj annots (conj domains body_yes)). }
   rw same_answer. apply template_partial_compare_products; [exact shortcut|]. rw binders.
   apply template_partial_and_true.
   + apply template_partial_compare. exact domain_graph.
   + apply template_partial_compare. rw -(trans_local_assumption na sa A Γ). exact body_graph.
Qed.

Corollary template_contextual_products_progress
 (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (earlier : forall reserve nReserve (context' : C.deep_context Σ [] reserve nReserve) p residual,
   template_principal_represents (principal_core (partial_comparison (simulation_types p))) residual ->
   template_partial_evidence_lt (template_contextual_measure reserve nReserve context' residual)
     (template_contextual_measure Γ nΓ context parent) ->
   template_partial_type_agreement wfΣ hInj hNorm hComparison declarations p) :
 exists answer, graph body (request_compare (trans_local Γ)
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (tProd na sa sb A B)) (trans (tProd nb sc sd D E))) (Some answer).
Proof.
 destruct (template_partial_shortcut (trans (tProd na sa sb A B))
   (trans (tProd nb sc sd D E))) eqn:shortcut.
 - exists true. apply template_partial_compare_shortcut. exact shortcut.
 - pose proof (ready := template_contextual_products_agreement contexts earlier shortcut).
   exists (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison
     (template_contextual_types wfΣ Γ Δ (tProd na sa sb A B) (tProd nb sc sd D E) S T
       (sq left_typed) (sq right_typed) contexts))).
   exact ready.
Qed.
End Products.
