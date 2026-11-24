(* Distributed under the terms of the MIT license. *)
(** Local reduction and inference over a split backend. All calls retain the
    backend's graph, including recursive calls to comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionVerdicts TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionPartialProofs.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionLocalModel TemplateConversionTwoContextsGraph.
Set Default Goal Selector "!".

(** Strong induction on the graph of a recorded recursion: a property of
    calls follows from the property of the calls of the body. *)
Section GraphInduction.
Context {A : Type} {B : A -> Type} (f : forall a, orec A B (B a)).

Inductive orec_returns_with (Q : forall a, B a -> Prop) {C : Type} : orec A B C -> C -> Prop :=
| returns_with_ret x : orec_returns_with Q (o_ret x) x
| returns_with_guard (P : hProp) (k : P -> orec A B C) (result : C) (h : P) :
    orec_returns_with Q (k h) result -> orec_returns_with Q (o_grd P k) result
| returns_with_call (a : A) (k : B a -> orec A B C) (value : B a) (result : C) :
    graph f a value -> Q a value -> orec_returns_with Q (k value) result ->
    orec_returns_with Q (o_rec a k) result.

Derive Signature for orec_returns_with.

Lemma orec_returns_with_ret_inv Q {C} (x y : C) :
  orec_returns_with Q (o_ret x) y -> x = y.
Proof. intro execution. depelim execution. reflexivity. Qed.

Lemma orec_returns_with_guard_inv Q {C} (P : hProp) (k : P -> orec A B C) result :
  orec_returns_with Q (o_grd P k) result -> exists h, orec_returns_with Q (k h) result.
Proof. intro execution. depelim execution. eexists; eassumption. Qed.

Lemma orec_returns_with_call_inv Q {C} a (k : B a -> orec A B C) result :
  orec_returns_with Q (o_rec a k) result ->
  exists value, graph f a value /\ Q a value /\ orec_returns_with Q (k value) result.
Proof. intro execution. depelim execution. eexists; repeat split; eassumption. Qed.

Lemma orec_returns_guard_inv {C} (P : hProp) (k : P -> orec A B C) result :
  orec_returns f (o_grd P k) result -> exists h, orec_returns f (k h) result.
Proof. intro execution. depelim execution. eexists; eassumption. Qed.

Lemma graph_strong_ind (Q : forall a, B a -> Prop) :
  (forall a value, graph f a value -> orec_returns_with Q (f a) value -> Q a value) ->
  forall a value, graph f a value -> Q a value.
Proof.
  intros step a value ready. apply (step a value ready).
  unfold graph in ready. induction ready.
  - constructor.
  - econstructor. exact IHready.
  - econstructor; [exact ready1| |exact IHready2].
    apply step; [exact ready1|exact IHready1].
Qed.
End GraphInduction.

Definition template_backend_run declarations universes
 `{driver : template_split_driver declarations universes} q := template_split_execute q.

Section BackendLocalModel.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.



Lemma template_backend_graph_value q result :
  graph body q result -> (@template_backend_run declarations universes backend q) ↦ result.
Proof. apply template_split_graph_execute. Qed.

Definition template_backend_local_model : template_local_model declarations universes.
Proof.
  refine {| template_local_call := fun q result => graph body (split_local q) result;
    template_local_exec := fun X tree result => @orec_returns _ _ body X (template_split_import tree) result;
    template_local_run := fun q => (@template_backend_run declarations universes backend (split_local q)) |}.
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
  - intros X G k h y execution. cbn [template_split_import]. econstructor. exact execution.
  - intros X G k y execution. cbn [template_split_import] in execution.
    exact (orec_returns_guard_inv body G _ y execution).
  - intros P local foreign q result ready.
    pose (Q := fun (a : template_split_request) =>
      match a return template_split_response a -> Prop with
      | split_local q => P q
      | _ => fun _ => True
      end).
    assert (import : forall X (tree : orec template_request template_response X) value,
      orec_returns_with body Q (template_split_import tree) value ->
      template_exec_with (fun q result => graph body (split_local q) result) P tree value).
    { intros X tree value.
      induction tree as [x | G next ih | q' next ih]; cbn [template_split_import]; intro below.
      - rw -(orec_returns_with_ret_inv body Q _ _ below). constructor.
      - destruct (orec_returns_with_guard_inv body Q _ _ _ below) as [h rest].
        econstructor. apply (ih h). exact rest.
      - destruct q'; cbn [template_split_import] in below.
        all: destruct (orec_returns_with_call_inv body Q _ _ _ below) as [x [called [holds rest]]].
        all: eapply template_exec_with_rec; [| |apply ih; exact rest].
        + exact called.
        + exact holds.
        + exact called.
        + exact holds.
        + exact called.
        + exact holds.
        + apply template_backend_local_compare. exact called.
        + apply foreign; [reflexivity|]. apply template_backend_local_compare. exact called.
        + apply template_backend_local_neutral. exact called.
        + apply foreign; [reflexivity|]. apply template_backend_local_neutral. exact called. }
    refine (graph_strong_ind body Q _ (split_local q) result ready).
    clear q result ready.
    intros a value ready below. destruct a as [q| |]; [|exact I|exact I].
    cbn [Q]. destruct (template_local_request q) eqn:kind; [|exact (foreign q value kind ready)].
    apply (local q value kind ready).
    assert (shared : template_split_shared_request (split_local q) = true).
    { destruct q; try discriminate kind; try reflexivity.
      destruct t; try reflexivity; discriminate kind. }
    assert (step : body (split_local q) = template_split_import (TemplatePartial.step declarations universes q)).
    { unfold body. rw (@template_split_body_step declarations universes backend (split_local q) shared).
      destruct q; try discriminate kind; reflexivity. }
    rw step in below. exact (import _ _ _ below).
  - intros q h. apply template_split_execute_graph.
  - intros q result ready. apply template_backend_graph_value. exact ready.
Defined.
End BackendLocalModel.

From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionFoundations.
Import TemplateConversionTranslation TemplateConversionEnvironment.

Lemma template_backend_constructor_reader {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) declarations (view : template_environment_view Σ declarations)
    universes `{backend : template_split_backend declarations universes}
    Γ ind k inst md id cd
    (declared : declared_constructor Σ (ind,k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  graph (@template_split_body declarations universes backend)
    (split_local (request_infer Γ (Ast.tConstruct ind k inst)))
    (Some (trans cd.(cstr_type)@[inst])).
Proof.
  destruct (template_view_constructor _ _ view ind k md id cd declared)
    as [rmd [rid [[block one] lookup]]].
  apply (orec_returns_graph _ (split_local (request_infer Γ (Ast.tConstruct ind k inst)))).
  template_split_unfold backend.
  cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.p_infer_step].
  unfold template_constructor. rw lookup /=.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ one)
    nth_error_map (proj2 (declared_constructor_to_gen (wfΣ := wfΣ) declared)) /=.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
  rw (template_constructor_type_restored ind inst md rmd cd block consistent).
  constructor.
Qed.
