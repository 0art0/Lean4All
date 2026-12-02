(* Distributed under the terms of the MIT license. *)
(** Every successful retained head evaluation is quantitatively repeatable. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
 TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress
 TemplateConversionHeadStable TemplateConversionHeadStableEliminations TemplateConversionDeltaFreeFusion.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Module TemplateHeadStableComplete.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeProgress TemplateHeadStable.
Section Complete.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : TemplateDeltaFreeWork.head_backend declarations universes).
Local Abbreviation reference := (@TemplateDeltaFreeWork.head_backend_step declarations universes backend).
Local Abbreviation head_work := (@TemplateDeltaFreeProgress.head_work declarations universes backend).
Local Abbreviation stable_calls := (@TemplateHeadStable.stable_calls declarations universes backend).
Local Abbreviation stable_split := (@TemplateHeadStable.stable_split declarations universes backend).
Local Abbreviation normal := (@TemplateHeadStable.normal declarations universes backend).
Local Abbreviation terminal_atomic := (@TemplateHeadStable.terminal_atomic declarations universes backend).

Ltac stopping_tree :=
  repeat first [ progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option
                  TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
                  TemplatePartial.p_compare_types TemplatePartial.p_singleton_finish orec_bind]
    | apply stopping_head
    | apply stopping_return; solve [left;reflexivity|right;reflexivity]
    | apply stopping_guard; intro
    | apply stopping_request; intro
    | match goal with |- stopping _ _ (match ?value with _ => _ end) => destruct value end ].

Lemma whnf_normal Γ source result work :
  weighted stable_calls (TemplatePartial.whnf_step declarations universes Γ source)
    (Some result) work -> normal Γ result work.
Proof.
  intro original. destruct source as [index|name|ev evargs|universe|term type|binder domain body|
    binder domain body|binder value type body|function arguments|name instance|ind instance|
    ind ctor instance|info predicate subject branches|projection subject|
    definitions index|definitions index|primitive|hint|code lhs rhs|code lhs rhs|native_ind native_value| ].
  all: try solve [match type of original with
      weighted _ (TemplatePartial.whnf_step _ _ _ ?subject) _ _ =>
        eapply (terminal_atomic Γ subject result work)
      end; [exact I|unfold TemplatePartial.whnf_step;stopping_tree|exact original]].
  - exact (application_normal declarations universes backend Γ function arguments result work original).
  - destruct (template_inductive declarations info.(ci_ind)) as [[md id]|] eqn:found.
    2: { eapply (terminal_atomic Γ (Ast.tCase info predicate subject branches) result work);
      [exact I|cbn [TemplatePartial.whnf_step];unfold TemplatePartial.p_case_step;
      rewrite found;stopping_tree|exact original]. }
    destruct id.(Ast.Env.ind_relevance) eqn:relevant.
    + exact (TemplateHeadStableEliminations.case_relevant_normal declarations universes backend
        Γ info predicate subject branches md id result work found relevant original).
    + eapply (terminal_atomic Γ (Ast.tCase info predicate subject branches) result work);
      [exact I|cbn [TemplatePartial.whnf_step];unfold TemplatePartial.p_case_step;
        rewrite found;cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];
        rewrite relevant;stopping_tree|exact original].
  - exact (TemplateHeadStableEliminations.projection_normal declarations universes backend
      Γ projection subject result work original).
Qed.

Lemma stable_import_inv {X} (tree : orec template_request template_response X) result work :
  weighted stable_split (template_split_import tree) result work -> weighted stable_calls tree result work.
Proof.
  induction tree as [value|condition next IH|query next IH] in work |- *;
    cbn [template_split_import]; intro execution.
  - depelim execution. constructor.
  - depelim execution. econstructor; now apply IH.
  - destruct query; depelim execution; econstructor; eauto.
Qed.

Lemma stable_erase {X} (tree : orec template_split_request template_split_response X) result work :
  weighted stable_split tree result work ->
  weighted (@TemplateHeadStable.base_split declarations universes backend) tree result work.
Proof.
  intro execution. induction execution; econstructor; try eassumption. exact (proj1 H).
Qed.

Lemma stable_closed query answer work :
  weighted stable_split (reference query) answer work -> stable_split query answer work.
Proof.
  intro execution. split.
  - apply (base_weighted_execution declarations universes backend query _ answer work).
    now apply stable_erase.
  - destruct query as [query| | ]; try exact I.
    destruct query as [Γ source| | | | ]; try exact I.
    destruct answer as [result|]; [|exact I].
    rewrite TemplateDeltaFreeWork.head_backend_whnf in execution.
    apply (whnf_normal Γ source result work). now apply stable_import_inv.
Qed.

Theorem retained_head_normal Γ source result work :
  head_work Γ source result work -> normal Γ result work.
Proof.
  intro execution.
  pose proof (weighted_graph_induction stable_split reference stable_closed
    _ _ _ _ execution) as annotated.
  exact (proj2 (stable_closed _ _ _ annotated)).
Qed.

Theorem retained_fusion_normal Γ source result work :
  head_work Γ source result work ->
  TemplateDeltaFreeFusion.normal declarations universes backend Γ result.
Proof.
  intro execution. destruct (retained_head_normal Γ source result work execution)
    as [opaque canonical reconstruct [whole [self self_bound]] [atom [fixed atom_bound]]].
  split.
  - exact (execution_work_graph reference _ _ _ _ self).
  - destruct (AstUtils.decompose_app result) as [head arguments] eqn:spine.
    cbn in canonical,reconstruct,fixed |- *.
    split.
    + destruct head; cbn [not_application] in canonical; try contradiction; reflexivity.
    + split; [exact reconstruct|]. exact (execution_work_graph reference _ _ _ _ fixed).
Qed.

Corollary retained_application_flatten Γ function arguments result work :
  head_work Γ (Ast.tApp function arguments) result work ->
  exists remaining, head_work Γ (Ast.mkApps function arguments) result remaining /\ remaining <= work.
Proof.
  exact (TemplateDeltaFreeFusion.retained_application_flatten declarations universes backend
    retained_fusion_normal Γ function arguments result work).
Qed.
End Complete.
End TemplateHeadStableComplete.
