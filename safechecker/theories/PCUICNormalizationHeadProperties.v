(* Distributed under the terms of the MIT license. *)
(** * Completeness of the weak-head neutral cache

    A successful head computation preserves a neutral source in its cache.
    This invariant follows from the evaluator and reduction determinism;
    no recursive normalization bound is assumed. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import PCUICNormalization
  PCUICNormalizationProperties TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section HeadCache.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition head_cache_complete {Γ t} (head : computed_head (Σ := Σ) Γ t) : Type :=
  whne Σ Γ t -> {neutral : whne Σ Γ t & head.(head_source_neutral) = Some neutral}.

Lemma neutral_head_complete Γ t (normal : whnf Σ Γ t) :
  whne Σ Γ t -> {neutral : whne Σ Γ t & neutral_head Γ t normal = Some neutral}.
Proof.
  intro neutral. depelim normal.
  all: try solve [exists normal; reflexivity].
  all: exfalso.
  all: first [exact (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix _ _ _ _ neutral)|
    pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral) as invalid;
    discriminate invalid].
Qed.

Lemma finished_head_cache Γ t (normal : whnf Σ Γ t) :
  head_cache_complete (finished_head Γ t normal).
Proof. exact (neutral_head_complete Γ t normal). Qed.

Lemma prepend_reduction_cache Γ t u (red : whred Σ Γ t u) (head : computed_head (Σ := Σ) Γ u) :
  head_cache_complete head -> head_cache_complete (prepend_reduction Γ t u red head).
Proof.
  intros complete neutral. depelim red.
  - exact (complete neutral).
  - exfalso. eapply (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ
      (dn_whnf_ne Σ Γ t neutral)); eassumption.
Qed.

Lemma continue_step_cache worker Γ t u (step : whred1 Σ Γ t u) result :
  continue_step worker Γ t u step = Some result -> head_cache_complete result.
Proof.
  intro succeeds. intro neutral. exfalso.
  eapply (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ
    (dn_whnf_ne Σ Γ t neutral)); exact step.
Qed.

Lemma option_map_prepend_cache Γ t u (red : whred Σ Γ t u) input result :
  (forall head, input = Some head -> head_cache_complete head) ->
  option_map (prepend_reduction Γ t u red) input = Some result -> head_cache_complete result.
Proof.
  intros complete succeeds. destruct input as [head|]; [|discriminate succeeds].
  inversion succeeds; subst. apply prepend_reduction_cache. exact (complete head eq_refl).
Qed.
End HeadCache.

Section HeadCachePreservation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma verified_head_cache Γ t test (next : test = true -> option (computed_head (Σ := Σ) Γ t)) result :
  (forall witness head, next witness = Some head -> head_cache_complete head) ->
  when_verified test next = Some result -> head_cache_complete result.
Proof. intros complete. unfold when_verified. destruct test; cbn; [apply complete|discriminate]. Qed.

Lemma transport_head_cache {I : Type} Γ (source : I -> term) i j (e : j = i)
    (input : option (computed_head (Σ := Σ) Γ (source i))) result :
  (forall head, input = Some head -> head_cache_complete head) ->
  eq_rect_r (fun x => option (computed_head (Σ := Σ) Γ (source x))) input e = Some result ->
  head_cache_complete result.
Proof. destruct e. cbn. intros complete. exact (complete result). Qed.

Lemma inspect_head_cache {I : Type} Γ (P : I -> Type) (source : I -> term) input
    (next : forall x, P x -> option (computed_head (Σ := Σ) Γ (source x)))
    (witness : P input) result :
  (forall x evidence head, next x evidence = Some head -> head_cache_complete head) ->
  next input witness = Some result -> head_cache_complete result.
Proof. intros complete. exact (complete input witness result). Qed.

Local Ltac inspect_cache_at input H :=
  lazymatch type of H with ?F ?witness = Some ?result =>
    let abstracted := eval pattern input at 1 in F in
    lazymatch abstracted with ?fn ?arg =>
      eapply inspect_head_cache with (next := fn);
      [let observed := fresh "observed" in let evidence := fresh "evidence" in
        let head := fresh "head" in let success := fresh "success" in
        intros observed evidence head success; clear H; rename success into H;
        destruct observed |exact H]
    end
  end.

Local Ltac inspect_cache H :=
  match type of H with
  | _ (@eq_refl ?I ?input) = Some _ => inspect_cache_at input H
  | ?F ?witness = Some _ =>
    lazymatch type of witness with
    | whnf _ _ ?t => inspect_cache_at t H
    end
  | context [PCUICAstUtils.decompose_app ?t] =>
    inspect_cache_at (PCUICAstUtils.decompose_app t) H
  end.

Local Ltac prove_head_cache worker H :=
  repeat first [solve [discriminate H] |
    solve [eapply (continue_step_cache wfΣ); exact H] |
    solve [inversion H; subst;
      repeat first [apply finished_head_cache|apply (prepend_reduction_cache wfΣ)]] |
    progress cbn [normalization_output] in * |
    match type of H with
    | option_map (prepend_reduction ?g ?t ?u ?red) ?observed = Some ?result =>
      eapply (option_map_prepend_cache wfΣ) with (input := observed);
      [let head := fresh "head" in let success := fresh "success" in
        intros head success; clear H; rename success into H|exact H]
    | eq_rect_r ?family ?observed ?e = Some ?result =>
      let point := fresh "transport_point" in
      lazymatch type of e with @eq ?I ?target ?original => pose (point := original) end;
      let at_point := eval cbv beta in (family point) in
      lazymatch at_point with option (computed_head ?ctx ?term) =>
        let abstracted := eval pattern point in term in
        lazymatch abstracted with ?src ?arg =>
          clear point;
          eapply transport_head_cache with (source := src) (input := observed)
        end
      end;
      [let head := fresh "head" in let success := fresh "success" in
        intros head success; clear H; rename success into H|exact H]
    | when_verified ?test ?continuation = Some ?result =>
      eapply verified_head_cache with (next := continuation);
      [let witness := fresh "witness" in let head := fresh "head" in let success := fresh "success" in
        intros witness head success; clear H; rename success into H|exact H]
    end |
    multimatch type of H with
    | context [worker ?q] =>
      let E := fresh "query" in destruct (worker q) as [value|] eqn:E
    end |
    inspect_cache H |
    multimatch type of H with
    | context [match ?observed with _ => _ end] =>
      destruct observed
    end].

Lemma normalize_head_cache_complete (worker : normalization_worker (Σ := Σ)) Γ t result :
  normalize_head worker Γ t = Some result -> head_cache_complete result.
Proof.
  intro H.
  unfold normalize_head, normalize_application_head, normalize_application_endpoint, normalize_recursive_head,
    normalize_fix_head, normalize_fix_result, normalize_projection_head, normalize_projection_endpoint, normalize_projection_other,
    normalize_case_head, normalize_case_endpoint, normalize_case_other, normalize_irrelevant_case_head in H.
  prove_head_cache worker H.
  all: cbn [decompose_app decompose_app_rec computational_decomposition computational_decomposition_rec] in H.
  all: prove_head_cache worker H.
Qed.
End HeadCachePreservation.

Section EvaluatedHeadCache.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma run_normalization_head_cache fuel Γ t result :
  run_normalization (sq wfΣ) guards fuel (task_head Γ t) = Some result ->
  head_cache_complete result.
Proof.
  intro succeeds. destruct fuel as [|fuel]; [discriminate succeeds|].
  exact (normalize_head_cache_complete wfΣ (run_normalization (sq wfΣ) guards fuel)
    Γ t result succeeds).
Qed.

Lemma run_original_neutral_complete fuel Γ t result :
  whne Σ Γ t ->
  run_normalization (sq wfΣ) guards fuel (task_head Γ t) = Some result ->
  {neutral : whne Σ Γ t &
    original_neutral (run_normalization (sq wfΣ) guards fuel) Γ t = Some neutral}.
Proof.
  intros neutral succeeds.
  destruct (run_normalization_head_cache fuel Γ t result succeeds neutral)
    as [cached complete].
  exists cached. unfold original_neutral. rw succeeds. exact complete.
Defined.

Lemma original_neutral_fuel_from_head Γ t :
  whne Σ Γ t ->
  {fuel : nat & run_normalization (sq wfΣ) guards fuel (task_head Γ t) <> None} ->
  {fuel : nat & {neutral : whne Σ Γ t &
    original_neutral (run_normalization (sq wfΣ) guards fuel) Γ t = Some neutral}}.
Proof.
  intros neutral [fuel succeeds].
  destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ t)) as [result|] eqn:computed;
    [|contradiction].
  exists fuel. exact (run_original_neutral_complete fuel Γ t result neutral computed).
Defined.
End EvaluatedHeadCache.
