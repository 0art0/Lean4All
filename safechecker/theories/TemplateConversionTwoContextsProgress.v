(* Distributed under the terms of the MIT license. *)
(** Binder descent for the two-context checker follows the original
    certificates, without normalization after context conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTranslation TemplateConversionContexts
 TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionPrincipalOrder
 TemplateConversionContextualJoint TemplateConversionOriginProgress TemplateConversionComparison
 TemplateSyntaxEquality TemplateConversionTwoContexts TemplateConversionTwoContextsGraph PCUICSafeConversionComplete
 PCUICConversionCongruence PCUICCertifiedComparisonOrder.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_partial_shortcut_reflexive t : template_partial_shortcut t t = true.
Proof.
 assert (same : eqb_template_term t t = true) by
   exact (@ReflectEq.eqb_refl Ast.term template_term_reflect t).
 destruct t; unfold template_partial_shortcut; fold template_partial_shortcut;
   rw same; reflexivity.
Qed.

Lemma template_partial_shortcut_product_components na A B nb D E
 (accepted : template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb D E) = true) :
 eq_binder_annot na nb /\ template_partial_shortcut A D = true /\
   template_partial_shortcut B E = true.
Proof.
 change ((if eqb_template_term (Ast.tProd na A B) (Ast.tProd nb D E) then true else
   if (if eqb na.(binder_relevance) nb.(binder_relevance) then template_partial_shortcut A D else false)
   then template_partial_shortcut B E else false) = true) in accepted.
 destruct (eqb_template_term (Ast.tProd na A B) (Ast.tProd nb D E)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   injection same as -> -> ->. split; [reflexivity|].
   split; apply template_partial_shortcut_reflexive.
 - destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names; [|discriminate].
   destruct (template_partial_shortcut A D) eqn:domains; [|discriminate].
   split; [exact (ReflectEq.eqb_eq _ _ names)|]. exact (conj eq_refl accepted).
Qed.

Definition template_split_type_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (declarations : Ast.Env.global_declarations)
 (p : template_type_origin (Σ := Σ)) : Prop :=
 graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_compare (trans_local p.(types_left).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local p.(types_right).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)))
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p))).

Lemma template_split_type_shortcut_conversion {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 (p : template_type_origin (Σ := Σ))
 (agreement : template_split_type_agreement wfΣ hInj hNorm hComparison declarations p)
 (shortcut : template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left)) = true) :
 template_type_origin_conversion p.
Proof.
 unfold template_split_type_agreement in agreement.
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison p) as [yes|error no];
   [exact yes|].
 pose proof (accepted := template_split_compare_shortcut declarations (template_constraint_universes Σ)
   (trans_local p.(types_left).(problem_context)) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local p.(types_right).(problem_context)) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)) shortcut).
 pose proof (impossible := graph_functional (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_compare (trans_local p.(types_left).(problem_context)) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local p.(types_right).(problem_context)) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)))
   _ _ agreement accepted).
 discriminate.
Qed.



Section RetainedProducts.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.

(** Product requests can carry either value or type certificates, including
    retained reduction prefixes. The component selector handles all of these
    representations, so the shared induction can use this theorem directly. *)
Theorem template_split_type_products_agreement (parent : template_type_origin (Σ := Σ))
 na sa sb A B nb sc sd D E
 (left_shape : parent.(types_left).(problem_left) = tProd na sa sb A B)
 (right_shape : parent.(types_right).(problem_left) = tProd nb sc sd D E)
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child, template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left_typed].
 pose proof (template_type_origin_right parent) as [right_typed].
 pose proof (template_type_origin_right_common wfΣ parent) as [right_common_product].
 rw left_shape in left_typed. rw right_shape in right_typed, right_common_product.
 pose proof (parts := template_products_conversion_iff wfΣ hInj hNorm left_typed right_common_product).
 assert (parent_parts : template_type_origin_conversion parent <->
   eq_binder_annot na nb /\
   ∥ cumulSpec0 typing Σ parent.(types_left).(problem_context) Conv A D (tSort sa) ∥ /\
   ∥ cumulSpec0 typing Σ (parent.(types_left).(problem_context) ,, vass na sa A) Conv B E (tSort sb) ∥).
 { unfold template_type_origin_conversion. rw left_shape right_shape. exact parts. }
 change (graph body (split_compare (trans_local parent.(types_left).(problem_context))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local parent.(types_right).(problem_context)) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans parent.(types_left).(problem_left)) (trans parent.(types_right).(problem_left)))
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison parent)))).
 rw left_shape right_shape.
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:binders.
 2: {
   assert (shortcut : template_partial_shortcut (trans (tProd na sa sb A B))
     (trans (tProd nb sc sd D E)) = false).
   { destruct (template_partial_shortcut _ _) eqn:checked; [|reflexivity].
     destruct (template_partial_shortcut_product_components _ _ _ _ _ _ checked) as [annots _].
     change (na.(binder_relevance) = nb.(binder_relevance)) in annots.
     rw annots ReflectEq.eqb_refl in binders. discriminate. }
   assert (rejected : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison parent) = false).
   { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison parent) as [yes|error no]; [|reflexivity].
     destruct (proj1 parent_parts yes) as [annots _].
     change (na.(binder_relevance) = nb.(binder_relevance)) in annots.
     rw annots ReflectEq.eqb_refl in binders. discriminate. }
   rw rejected. apply template_split_compare_products; [exact shortcut|]. rw binders. constructor. }
 pose proof (ReflectEq.eqb_eq _ _ binders) as annots.
 pose (domain_request := template_contextual_types wfΣ
   parent.(types_left).(problem_context) parent.(types_right).(problem_context) A D sa sc
   (prod_domain (sq wfΣ) (sq left_typed)) (prod_domain (sq wfΣ) (sq right_typed)) parent.(types_contexts)).
 pose (domain_lower := template_type_product_select wfΣ hInj hNorm hComparison
   parent domain_request na sa sb A B nb sc sd D E left_shape right_shape supported
   (or_introl eq_refl) (or_introl eq_refl)).
 pose proof (domain_graph := earlier domain_request domain_lower).
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison domain_request)
   as [domains|error rejected] eqn:domain_decision.
 2: {
   assert (shortcut : template_partial_shortcut (trans (tProd na sa sb A B))
     (trans (tProd nb sc sd D E)) = false).
   { destruct (template_partial_shortcut _ _) eqn:checked; [|reflexivity].
     destruct (template_partial_shortcut_product_components _ _ _ _ _ _ checked) as [_ [domain_shortcut _]].
     exfalso. apply rejected. exact (template_split_type_shortcut_conversion wfΣ hInj hNorm hComparison
       declarations domain_request domain_graph domain_shortcut). }
   assert (rejected_product : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison parent) = false).
   { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison parent) as [yes|err no]; [|reflexivity].
     exfalso. apply rejected. exact (proj1 (proj2 (proj1 parent_parts yes))). }
   rw rejected_product. apply template_split_compare_products; [exact shortcut|]. rw binders.
   apply template_split_and_false, template_split_compare.
   unfold template_split_type_agreement in domain_graph. rw domain_decision in domain_graph. exact domain_graph. }
 assert (right_common : ∥ typing Σ parent.(types_left).(problem_context) D (tSort sa) ∥).
 { destruct domains as [converted]. exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2). }
 assert (sortsA : compare_sort Σ Conv sa sc).
 { destruct right_common as [at_left].
   pose proof (template_type_origin_right_common wfΣ domain_request) as [at_right].
   exact (sort_of_type_unique wfΣ hNorm hInj at_left at_right). }
 pose (body_contexts := origin_contexts_vass parent.(types_left).(problem_context)
   parent.(types_right).(problem_context) na nb sa sc A D parent.(types_contexts)
   annots sortsA domains right_common).
 pose (body_request := template_contextual_types wfΣ
   (parent.(types_left).(problem_context) ,, vass na sa A)
   (parent.(types_right).(problem_context) ,, vass nb sc D) B E sb sd
   (prod_codomain (sq wfΣ) (sq left_typed)) (prod_codomain (sq wfΣ) (sq right_typed)) body_contexts).
 pose (body_lower := template_type_product_select wfΣ hInj hNorm hComparison
   parent body_request na sa sb A B nb sc sd D E left_shape right_shape supported
   (or_intror eq_refl) (or_intror eq_refl)).
 pose proof (body_graph := earlier body_request body_lower).
 assert (same_answer : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison parent) =
   conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison body_request)).
 { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison parent) as [yes|error no];
   destruct (template_type_origin_decide wfΣ hInj hNorm hComparison body_request) as [body_yes|err body_no];
     try reflexivity.
   - exfalso. apply body_no. exact (proj2 (proj2 (proj1 parent_parts yes))).
   - exfalso. apply no, (proj2 parent_parts). exact (conj annots (conj domains body_yes)). }
 rw same_answer.
 destruct (template_partial_shortcut (trans (tProd na sa sb A B))
   (trans (tProd nb sc sd D E))) eqn:shortcut.
 - destruct (template_partial_shortcut_product_components _ _ _ _ _ _ shortcut) as [_ [_ body_shortcut]].
   pose proof (converted := template_split_type_shortcut_conversion wfΣ hInj hNorm hComparison
     declarations body_request body_graph body_shortcut).
   destruct (template_type_origin_decide wfΣ hInj hNorm hComparison body_request) as [yes|error no];
     [now apply template_split_compare_shortcut|contradiction].
 - apply template_split_compare_products; [exact shortcut|]. rw binders.
   apply template_split_and_true.
   + apply template_split_compare. unfold template_split_type_agreement in domain_graph.
     rw domain_decision in domain_graph. exact domain_graph.
   + apply template_split_compare.
     rw -(trans_local_assumption na sa A parent.(types_left).(problem_context))
       -(trans_local_assumption nb sc D parent.(types_right).(problem_context)). exact body_graph.
Qed.
End RetainedProducts.

Section Sorts.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).

Lemma template_split_sorts_compute Γ Δ x y :
 graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))
   (Some (normal_sort_eqb Σ x y)).
Proof.
 assert (shortcut : template_partial_shortcut (Ast.tSort x) (Ast.tSort y) = eqb x y).
 { cbn [template_partial_shortcut eqb_template_term template_surface_step].
   destruct (eqb x y); reflexivity. }
 destruct (eqb x y) eqn:same.
 - apply ReflectEq.eqb_eq in same. subst y. rw normal_sort_eqb_refl.
   apply template_split_compare_shortcut. exact shortcut.
 - apply template_split_compare_sorts. exact shortcut.
Qed.

(** Sort comparison agrees with declarative conversion even when the two
    sorting judgments and their source contexts differ. *)
Theorem template_split_sorts_agreement (p : template_type_origin (Σ := Σ)) x y
 (left_shape : p.(types_left).(problem_left) = tSort x)
 (right_shape : p.(types_right).(problem_left) = tSort y) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations p.
Proof.
 pose proof (template_type_origin_left p) as [left].
 pose proof (template_type_origin_right_common wfΣ p) as [right].
 rw left_shape in left. rw right_shape in right.
 assert (verdict : normal_sort_eqb Σ x y = true <-> template_type_origin_conversion p).
 { split.
   - intro equal. apply normal_sort_eqb_spec in equal.
     change (∥ cumulSpec0 typing Σ p.(types_left).(problem_context) Conv
       p.(types_left).(problem_left) p.(types_right).(problem_left) (tSort p.(types_left_sort)) ∥).
     rw left_shape right_shape. apply sq.
     refine (conv_retarget (wfΣ := wfΣ) (A := tSort (Sort.super y)) _ left).
     apply cumul_Sort; [exact (typing_wf_local left)|exact (typing_sort_wf wfΣ left)|
       exact (typing_sort_wf wfΣ right)|exact equal].
   - intros [converted]. rw left_shape right_shape in converted.
     apply normal_sort_eqb_spec.
     exact (property1_sort hInj _ Conv x y _ _ _
       (C.dn_whnf_sort Σ _ x) (C.dn_whnf_sort Σ _ y) left right converted). }
 unfold template_split_type_agreement. rw left_shape right_shape.
 assert (answer : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p) =
   normal_sort_eqb Σ x y).
 { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison p) as [yes|error no].
   - symmetry. exact (proj2 verdict yes).
   - destruct (normal_sort_eqb Σ x y) eqn:equal; [|reflexivity].
     exfalso. exact (no (proj1 verdict eq_refl)). }
 rw answer. apply template_split_sorts_compute.
Qed.
End Sorts.

Section SortProduct.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).

Theorem template_split_sort_product_agreement (parent : template_type_origin (Σ := Σ))
 x na sa sb A B (product_left : bool)
 (left_shape : parent.(types_left).(problem_left) =
   if product_left then tProd na sa sb A B else tSort x)
 (right_shape : parent.(types_right).(problem_left) =
   if product_left then tSort x else tProd na sa sb A B) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left_typed].
 pose proof (template_type_origin_right_common wfΣ parent) as [right_typed].
 rw left_shape in left_typed. rw right_shape in right_typed.
 assert (rejected : ~ template_type_origin_conversion parent).
 { intros [converted]. rw left_shape right_shape in converted.
   destruct product_left.
   - destruct (property1_product_left hInj _ Conv na sa sb A B (tSort x) _ _ _
       (C.dn_whnf_prod Σ _ _ _ _ _ _) (C.dn_whnf_sort Σ _ _)
       left_typed right_typed converted) as [name [domSort [codSort [dom [cod [same _]]]]]].
     discriminate same.
   - destruct (property1_product_left hInj _ Conv na sa sb A B (tSort x) _ _ _
       (C.dn_whnf_prod Σ _ _ _ _ _ _) (C.dn_whnf_sort Σ _ _)
       right_typed left_typed (cumul_Sym typing Σ _ Conv _ _ _ converted))
       as [name [domSort [codSort [dom [cod [same _]]]]]]. discriminate same. }
 assert (answer : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison parent) = false).
 { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison parent) as [yes|error no];
     [contradiction|reflexivity]. }
 unfold template_split_type_agreement. rw answer left_shape right_shape.
 destruct product_left.
 - exact (template_split_compare_sort_product declarations (template_constraint_universes Σ)
     _ _ x na (trans A) (trans B) true).
 - exact (template_split_compare_sort_product declarations (template_constraint_universes Σ)
     _ _ x na (trans A) (trans B) false).
Qed.
End SortProduct.

(** These exposed type families are discharged by the shared induction. *)
Definition template_split_type_heads (t u : term) : bool :=
 match t, u with
 | tSort _, tSort _ | tProd _ _ _ _ _, tProd _ _ _ _ _
 | tSort _, tProd _ _ _ _ _ | tProd _ _ _ _ _, tSort _ => true
 | _, _ => false
 end.

Theorem template_split_type_heads_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 (parent : template_type_origin (Σ := Σ))
 (heads : template_split_type_heads parent.(types_left).(problem_left)
   parent.(types_right).(problem_left) = true)
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child, template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations parent.
Proof.
 unfold template_split_type_heads in heads.
 destruct parent.(types_left).(problem_left) eqn:left_shape; try discriminate heads;
   destruct parent.(types_right).(problem_left) eqn:right_shape; try discriminate heads.
 - eapply template_split_sorts_agreement; eassumption.
 - eapply (template_split_sort_product_agreement _ _ _ _ _ _ _ _ _ _ _ _ false); eassumption.
 - eapply (template_split_sort_product_agreement _ _ _ _ _ _ _ _ _ _ _ _ true); eassumption.
 - eapply template_split_type_products_agreement; eassumption.
Qed.

Section Guards.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).

(** A singleton guard reuses its two retained certificates. Its answer is
    the certificate's normal-form comparison, with no additional reader or
    normalization call. *)
Theorem template_split_retained_guard_progress Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r)
 (evidence : template_partial_evidence (Σ := Σ))
 (lower : certified_derivation_size _ left + certified_derivation_size _ right <
   comparison_forest_size evidence.1)
 (earlier : forall p residual,
   template_principal_represents (principal_core (partial_comparison (simulation_types p))) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hNorm hComparison declarations p) :
 graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans A) (trans B))
   (Some (normal_form_eqb Σ n m)).
Proof.
 pose (p := template_partial_guard_origin wfΣ Γ A B s r
   (sq (C.deep_type_has_type Σ _ _ _ _ left))
   (sq (C.deep_type_has_type Σ _ _ _ _ right))).
 assert (selected : template_principal_represents
   (principal_core (partial_comparison (simulation_types p)))
   ([pack_comparison_certificate left; pack_comparison_certificate right], 0)).
 { split; [apply template_partial_guard_represents|reflexivity]. }
 assert (smaller : template_partial_evidence_lt
   ([pack_comparison_certificate left; pack_comparison_certificate right], 0) evidence).
 { left. change (certified_derivation_size _ left +
     (certified_derivation_size _ right + 0) < comparison_forest_size evidence.1). lia. }
 pose proof (ready := earlier p _ selected smaller).
 unfold template_split_type_agreement in ready.
 rw (template_partial_guard_answer wfΣ hInj hNorm hComparison
   Γ A B n m s r left right) in ready.
 exact ready.
Qed.
End Guards.
