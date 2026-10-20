(* Distributed under the terms of the MIT license. *)
(** Application spines retain the products exposed by their own principal
    types, the next argument, and the remaining dependent spine. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionRank TemplateConversionPositive TemplateConversionPartial TemplateConversionPartialOrder
 PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsRelevance PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).
Record template_split_spine_view {Γ h T a args n R}
 (parent : C.deep_spine Σ Γ h T (a :: args) n R) := {
 spine_name : aname;
 spine_domain_sort : sort;
 spine_codomain_sort : sort;
 spine_domain : term;
 spine_codomain : term;
 spine_type_sort : sort;
 spine_domain_form : normal_form;
 spine_argument_form : normal_form;
 spine_rest_form : normal_form;
 spine_type_sorted : typing Σ Γ T (tSort spine_type_sort);
 spine_red : C.whred Σ Γ T
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain);
 spine_stop : C.whnf Σ Γ
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain);
 spine_relevance : Sort.is_sprop (template_relevance_sort spine_name.(binder_relevance)) =
   Sort.is_sprop spine_domain_sort;
 spine_argument : C.deep_normal Σ Γ a.(aa_arg) spine_argument_form
   spine_domain spine_domain_form spine_domain_sort;
 spine_rest : C.deep_spine Σ Γ (mkApp a h) (subst0 [a.(aa_arg)] spine_codomain)
   args spine_rest_form R;
 spine_smaller : csize spine_red + csize spine_stop + csize spine_argument + csize spine_rest < csize parent;
 spine_product_sorted : typing Σ Γ
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain) (tSort spine_type_sort);
 spine_head_exposed : typing Σ Γ h
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain);
 spine_applied : typing Σ Γ (mkApp a h) (subst0 [a.(aa_arg)] spine_codomain)
}.

Lemma template_split_spine_view_of (wfΣ : wf Σ) Γ h T a args n R
 (parent : C.deep_spine Σ Γ h T (a :: args) n R) : template_split_spine_view parent.
Proof.
 depelim parent. depelim parent4.
 refine {| spine_name := na'; spine_domain_sort := sA'; spine_codomain_sort := sB';
   spine_domain := A'; spine_codomain := B'; spine_type_sort := sT;
   spine_domain_form := nA'; spine_argument_form := narg'; spine_rest_form := nargs;
   spine_red := parent4_1; spine_stop := parent4_2;
   spine_argument := parent6; spine_rest := parent7 |}.
 - assumption.
 - exact (template_binder_relevance_sort
     (inversion_tProd (cumul_typing wfΣ _ Conv _ _ _ c).2).1).
 - change (csize parent4_1 + csize parent4_2 + csize parent6 + csize parent7 <
     S (csize parent1 + csize parent2 + csize parent3 +
       S (csize parent4_1 + csize parent4_2) + csize parent5 + csize parent6 + csize parent7 + csize parent8)). lia. - exact (cumul_typing wfΣ _ Conv _ _ _ c).2.
 - eapply type_Cumul; [exact t|exact (cumul_typing wfΣ _ Conv _ _ _ c).2|exact c].
 - assumption.
Qed.
End Views.

Section Arguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (Γ Δ : context) (evidence : template_partial_evidence (Σ := Σ)).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall a b D E sa sb nD nE nx ny
 (left : C.deep_normal Σ Γ a nx D nD sa) (right : C.deep_normal Σ Δ b ny E nE sb),
 csize left + csize right < comparison_forest_size evidence.1 ->
 exists answer, graph body
   (split_compare (trans_local Γ) (trans D) sa (trans_local Δ) (trans E) sb (trans a) (trans b)) (Some answer).

(** Structural spine recursion and semantic argument comparisons use distinct
    decreases: the remaining lists shorten, and every queried certificate is
    strictly smaller than the caller's retained evidence. *)
Theorem template_split_certified_arguments_progress (args : list app_annot) :
 forall h T n R (left : C.deep_spine Σ Γ h T args n R)
 k U bs m S (right : C.deep_spine Σ Δ k U bs m S),
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ) (trans T) (trans U)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) bs)) (Some answer).
Proof.
 induction args as [|a args ih]; intros h T n R left k U bs m S right bounded;
   destruct bs as [|b bs].
 - exists true. constructor.
 - exists false. constructor.
 - exists false. constructor.
 - destruct (template_split_spine_view_of wfΣ _ _ _ _ _ _ _ left)
     as [na sa sb D E sT nD nx nxs sortedL redL stopL relevanceL argL restL smallerL productL headL appliedL].
   destruct (template_split_spine_view_of wfΣ _ _ _ _ _ _ _ right)
     as [nb sc sd F G sU nF ny nys sortedR redR stopR relevanceR argR restR smallerR productR headR appliedR].
   pose (queryL := ({| head_task_end := tProd na sa sb D E;
     head_task_red := redL; head_task_stop := stopL |} : template_head_task (Σ := Σ) Γ T)).
   pose (queryR := ({| head_task_end := tProd nb sc sd F G;
     head_task_red := redR; head_task_stop := stopR |} : template_head_task (Σ := Σ) Δ U)).
   assert (lowerL : template_partial_evidence_lt
     (template_task_forest (task_head Γ T queryL), template_task_syntax (task_head Γ T queryL)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redL + csize stopL < comparison_forest_size evidence.1). lia. }
   assert (lowerR : template_partial_evidence_lt
     (template_task_forest (task_head Δ U queryR), template_task_syntax (task_head Δ U queryR)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redR + csize stopR < comparison_forest_size evidence.1). lia. }
   pose proof (exposedL := earlier_heads Γ T queryL lowerL sT sortedL).
   pose proof (exposedR := earlier_heads Δ U queryR lowerR sU sortedR).
   destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names.
   2: {
     exists false. cbn [map TemplateSplit.arguments].
     eapply template_split_bind; [apply template_split_head; exact exposedL|].
     eapply template_split_bind; [apply template_split_head; exact exposedR|].
     cbn [trans binder_relevance queryL queryR head_task_end]. rw names. constructor. }
   assert (argument_lower : csize argL + csize argR < comparison_forest_size evidence.1) by lia.
   destruct (earlier_values _ _ _ _ _ _ _ _ _ _ argL argR argument_lower) as [answer compared].
   assert (argument : graph body
     (split_compare (trans_local Γ) (trans D) (template_relevance_sort na.(binder_relevance))
       (trans_local Δ) (trans F) (template_relevance_sort nb.(binder_relevance))
       (trans a.(aa_arg)) (trans b.(aa_arg))) (Some answer)).
   { eapply template_split_compare_relevance; [symmetry; exact relevanceL|symmetry; exact relevanceR|exact compared]. }
   destruct answer.
   + assert (rest_bound : csize restL + csize restR <= comparison_forest_size evidence.1) by lia.
     destruct (ih _ _ _ _ restL _ _ _ _ _ restR rest_bound) as [last continued].
     exists last. cbn [map].
     eapply template_split_arguments_cons;
       [exact exposedL|exact exposedR|exact names|exact argument|].
     rw -(trans_subst E [a.(aa_arg)] 0) -(trans_subst G [b.(aa_arg)] 0). exact continued.
   + exists false. cbn [map].
     eapply template_split_arguments_cons;
       [exact exposedL|exact exposedR|exact names|exact argument|constructor].
Qed.

Corollary template_split_certified_spine_application_progress h T args n R
 (left : C.deep_spine Σ Γ h T args n R) k U bs m S
 (right : C.deep_spine Σ Δ k U bs m S)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (shortcut : template_partial_shortcut
   (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
   (Ast.tApp (trans k) (map (fun a => trans a.(aa_arg)) bs)) = false)
 (heads : graph body (split_neutral (trans_local Γ) (trans_local Δ) (trans h) (trans k)) (Some true))
 (inferredL : graph body (split_local (request_infer (trans_local Γ) (trans h))) (Some (trans T)))
 (inferredR : graph body (split_local (request_infer (trans_local Δ) (trans k))) (Some (trans U))) :
 exists answer, graph body
   (split_neutral (trans_local Γ) (trans_local Δ)
     (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
     (Ast.tApp (trans k) (map (fun a => trans a.(aa_arg)) bs))) (Some answer).
Proof.
 destruct (template_split_certified_arguments_progress args h T n R left k U bs m S right bounded)
   as [answer arguments].
 exists answer. eapply template_split_application; eassumption.
Qed.
End Arguments.
