(* Distributed under the terms of the MIT license. *)
(** Staged split conversion reuses the existing reduction/comparison steps.
    Completed metadata is exposed through a shadow-preserving projection;
    only reading an inductive's type needs pending signature access. This is
    a partial internal worker: totality on pending environments still needs
    the staged semantic simulation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionVerdicts
  TemplateStagedEnvironment TemplateConversionOrigins TemplateConversionBackend
  PartialFixpoint PartialFixpointGraph.
From Equations Require Import Equations.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition staged_split_step ds universes :=
  let completed := staged_completed_view ds in
  fun q : template_split_request =>
  match q as q return orec template_split_request template_split_response (template_split_response q) with
  | split_local (request_infer _ (Ast.tInd ind inst)) =>
      o_ret (option_map (fun mdid => subst_instance inst mdid.2.(signature_type))
        (staged_signature ds ind))
  | q => TemplateSplit.step completed universes q
  end.
Definition staged_split_backend ds universes :
    template_split_backend (staged_completed_view ds) universes.
Proof.
  refine {| template_split_body := staged_split_step ds universes |}.
  intros [q| |] shared; [destruct q| |]; try reflexivity.
  destruct t; try reflexivity; discriminate shared.
Defined.

Definition staged_split_run ds universes q := computational_pfix (staged_split_step ds universes) q.
Definition isconv_template_staged ds universes Γ A s t u :=
  staged_split_run ds universes (split_compare Γ A s Γ A s t u).

Lemma staged_split_step_completed ds universes q :
  staged_split_step (stage_completed ds) universes q = TemplateSplit.step ds universes q.
Proof.
  destruct q as [q| |]; [destruct q as [Γ t|Γ t|Γ t| |]| |];
    try (cbn [staged_split_step]; now rw staged_completed_view_completed).
  destruct t; try (cbn [staged_split_step]; now rw staged_completed_view_completed).
  cbn [staged_split_step]. rw staged_signature_completed.
  cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step].
  match goal with
  | |- context [template_inductive ds ?ind] => destruct (template_inductive ds ind) as [[md id]|]
  end; reflexivity.
Qed.

(** Pointwise equality of step trees suffices; no function-extensionality
    axiom is needed to transfer executions between the two fixed points. *)
Lemma staged_graph_step_ext {A B} (f g : forall a : A, orec A B (B a))
    (same : forall a, f a = g a) a (tree : orec A B (B a)) result :
  orec_graph f tree result -> orec_graph g tree result.
Proof.
  intro execution.
  refine (@orec_graph_ind_dep A B f
    (fun a tree result _ => orec_graph g tree result) _ _ _ a tree result execution).
  - intros. constructor.
  - intros a' P k v h d ih. econstructor. exact ih.
  - intros a' x k v w first ihfirst rest ihrest.
    eapply rec_graph; [|exact ihrest].
    unfold graph. rewrite <- same. exact ihfirst.
Qed.

Lemma staged_split_graph_completed ds universes q result :
  graph (staged_split_step (stage_completed ds) universes) q result <->
  graph (TemplateSplit.step ds universes) q result.
Proof.
  split; unfold graph; intro execution.
  - rewrite <- (staged_split_step_completed ds universes q).
    eapply staged_graph_step_ext; [apply staged_split_step_completed|exact execution].
  - rw (staged_split_step_completed ds universes q).
    eapply staged_graph_step_ext; [intro a; symmetry; apply staged_split_step_completed|exact execution].
Qed.

Lemma staged_split_graph_value ds universes q result :
  graph (staged_split_step ds universes) q result -> staged_split_run ds universes q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

Lemma staged_split_value_graph ds universes q result :
  staged_split_run ds universes q ↦ result -> graph (staged_split_step ds universes) q result.
Proof. apply (proj2 (computational_pfix_graph_iff _ _ _)). Qed.

Lemma staged_split_execution_completed ds universes q result :
  staged_split_run (stage_completed ds) universes q ↦ result <->
  template_split_run ds universes q ↦ result.
Proof.
  split; intros [defined computed].
  - apply template_split_graph_value, (proj1 (staged_split_graph_completed ds universes q result)).
    rewrite <- (computed defined). apply computational_pfix_graph.
  - apply staged_split_graph_value, (proj2 (staged_split_graph_completed ds universes q result)).
    rewrite <- (computed defined). apply template_split_run_graph.
Qed.

(** The pending-head reader executes against the genuine source arity
    environment. This lemma concerns reading its declared type; it does not
    replace the instance validation performed by checking mode. *)
Lemma staged_split_inductive_reader {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (wfΣ : wf Σ) raw (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) raw)
    universes Γ ind inst md id (declared : declared_inductive Σ ind md id) :
  staged_split_run raw universes (split_local (request_infer Γ (Ast.tInd ind inst))) ↦
    Some (trans (subst_instance inst id.(ind_type))).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
  apply staged_split_graph_value. unfold graph. cbn [staged_split_step].
  rw (staged_signature_translation _ _ _ _ _ translated (proj1 source) (proj2 source)).
  cbn [option_map trans_inductive_signature signature_type snd].
  rw trans_subst_instance. constructor.
Qed.

Lemma staged_split_constant_reader {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (wfΣ : wf Σ) raw (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) raw)
    universes Γ kn inst cb (declared : declared_constant Σ kn cb) :
  staged_split_run raw universes (split_local (request_infer Γ (Ast.tConst kn inst))) ↦
    Some (trans (subst_instance inst cb.(cst_type))).
Proof.
  pose proof (source := declared_constant_to_gen (wfΣ := wfΣ) declared).
  apply staged_split_graph_value. unfold graph.
  cbn [staged_split_step TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step].
  rw staged_completed_view_lookup (staged_constant_translation _ _ _ _ translated source).
  cbn [TemplatePartial.lift_option TemplatePartial.action_bind orec_bind trans_constant_body Ast.Env.cst_type].
  rw trans_subst_instance. constructor.
Qed.

(** The local evaluator interface deliberately leaves global inductive-head
    reading abstract. All other local operations, including their recursive
    comparison effects, use exactly the existing split evaluator. *)
Import TemplateConversionLocalModel TemplateConversionTwoContextsGraph.

Section StagedLocalModel.
Context (ds : template_staged_declarations) (universes : template_universe_comparison).
Let body := staged_split_step ds universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Lemma staged_split_local_compare Γ A s t u result :
  graph body (split_local (request_compare Γ A s t u)) result <->
  graph body (split_compare Γ A s Γ A s t u) result.
Proof.
  apply (@template_backend_local_compare (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

Lemma staged_split_local_neutral Γ t u result :
  graph body (split_local (request_neutral Γ t u)) result <->
  graph body (split_neutral Γ Γ t u) result.
Proof.
  apply (@template_backend_local_neutral (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

Lemma staged_split_import_bind {X Y} (tree : orec template_request template_response X)
    (k : X -> orec template_request template_response Y) x result :
  exec tree x -> exec (k x) result -> exec (orec_bind tree k) result.
Proof.
  apply (@template_backend_import_bind (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

Lemma staged_split_import_bind_inv {X Y} (tree : orec template_request template_response X)
    (k : X -> orec template_request template_response Y) result :
  exec (orec_bind tree k) result -> exists x, exec tree x /\ exec (k x) result.
Proof.
  apply (@template_backend_import_bind_inv (staged_completed_view ds) universes
    (staged_split_backend ds universes)).
Qed.

(** The staged reader supplies a backend; all local-model laws are shared
    with conversion over completed environments. *)
Definition staged_split_local_model : template_local_model (staged_completed_view ds) universes :=
  @template_backend_local_model (staged_completed_view ds) universes
    (staged_split_backend ds universes).
End StagedLocalModel.
