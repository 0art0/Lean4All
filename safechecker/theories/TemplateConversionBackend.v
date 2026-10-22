(* Distributed under the terms of the MIT license. *)
(** Local reduction and inference over a split backend. All calls retain the
    backend's graph, including recursive calls to comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionVerdicts TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionPartialProofs
  PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionLocalModel TemplateConversionTwoContextsGraph.
Set Default Goal Selector "!".

Section BackendLocalModel.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Definition template_backend_run q := computational_pfix body q.

Lemma template_backend_graph_value q result :
  graph body q result -> template_backend_run q ↦ result.
Proof.
  intro execution. split; [exists result; exact execution|].
  intro h. eapply graph_functional; [apply computational_pfix_graph|exact execution].
Qed.

Lemma template_backend_value_graph q result :
  template_backend_run q ↦ result -> graph body q result.
Proof.
  intros [domain computed]. rewrite <- (computed domain). apply computational_pfix_graph.
Qed.

Definition template_backend_local_model : template_local_model declarations universes.
Proof.
  refine {| template_local_call := fun q result => graph body (split_local q) result;
    template_local_exec := fun X tree result => @orec_returns _ _ body X (template_split_import tree) result;
    template_local_run := fun q => template_backend_run (split_local q) |}.
  - intros q x y first second. exact (graph_functional body (split_local q) x y first second).
  - intros X x. constructor.
  - intros X x y. apply orec_returns_ret_inv.
  - intros X q k x y called continued. destruct q; cbn [template_split_import].
    all: econstructor; [|exact continued].
    + exact called.
    + exact called.
    + exact called.
    + apply template_backend_local_compare. exact called.
    + apply template_backend_local_neutral. exact called.
  - intros X q k y execution. destruct q; cbn [template_split_import] in execution.
    all: destruct (orec_returns_call_inv body _ _ _ execution) as [x [called continued]];
      exists x; split; [|exact continued].
    + exact called.
    + exact called.
    + exact called.
    + apply template_backend_local_compare. exact called.
    + apply template_backend_local_neutral. exact called.
  - intros. eapply template_backend_import_bind; eassumption.
  - intros. eapply template_backend_import_bind_inv; eassumption.
  - intros q result local.
    assert (shared : template_split_shared_request (split_local q) = true).
    { destruct q; try discriminate local; try reflexivity.
      destruct t; try reflexivity; discriminate local. }
    assert (step : body (split_local q) = template_split_import (TemplatePartial.step declarations universes q)).
    { unfold body. rw (@template_split_body_step declarations universes backend (split_local q) shared).
      destruct q; try discriminate local; reflexivity. }
    split; intro execution.
    + pose proof (tree := orec_graph_returns body _ _ _ execution). now rw step in tree.
    + apply (orec_returns_graph body (split_local q)). rw step. exact execution.
  - intros q h. apply computational_pfix_graph.
  - intros q result ready. apply template_backend_graph_value. exact ready.
Defined.
End BackendLocalModel.

From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionFoundations.
Import TemplateConversionTranslation TemplateConversionEnvironment.

Lemma template_backend_constructor_reader {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    (wfΣ : wf Σ) declarations (view : template_environment_view Σ declarations)
    universes `{backend : template_split_backend declarations universes}
    Γ ind k inst md id cd
    (declared : declared_constructor Σ (ind,k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  graph (@template_split_body declarations universes backend)
    (split_local (request_infer Γ (Ast.tConstruct ind k inst)))
    (Some (trans (subst_instance inst cd.(cstr_type)))).
Proof.
  destruct (template_view_constructor _ _ view ind k md id cd declared)
    as [rmd [rid [[block one] lookup]]].
  apply (orec_returns_graph _ (split_local (request_infer Γ (Ast.tConstruct ind k inst)))).
  template_split_unfold backend.
  cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step].
  unfold template_constructor. rw lookup /=.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ one)
    nth_error_map (proj2 (declared_constructor_to_gen (wfΣ := wfΣ) declared)) /=.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
  rw (template_constructor_type_restored ind inst md rmd cd block consistent).
  constructor.
Qed.
