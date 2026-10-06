(* Distributed under the terms of the MIT license. *)
(** * Fuel for deep type normalization *)
From MetaRocq.Utils Require Import utils.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import PCUICNormalization
  PCUICNormalizationProperties PCUICNormalizationCompleteness
  PCUICNormalizationFuel PCUICNormalizationHeadFuel PCUICSafeConversionView TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypeFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** The evaluator exposes the inferred type at weak-head form. If another
    computational certificate reads the neutral at a sort, determinism forces
    that exposed type to be the same sort. *)
Lemma neutral_sort_cache_shape Γ A n s S
    (reference : deep_neutral Σ Γ A n (tSort s) S)
    (head : computed_neutral (Σ := Σ) Γ A) :
  (head.(neutral_type) = tSort s) *
  (normal_sort_eqb Σ head.(neutral_sort) (Sort.super s) = true).
Proof.
  destruct head as [m T U nT neutral typeNormal]. cbn.
  destruct (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ reference
    m T U neutral).2 as [join [left right]].
  assert (leftEndpoint : join = tSort s).
  { eapply (whred_from_whnf wfΣ); [apply dn_whnf_sort|exact left]. }
  assert (rightEndpoint : join = T).
  { eapply (whred_from_whnf wfΣ);
      [exact (computed_type_head_whnf _ typeNormal)|exact right]. }
  assert (same : T = tSort s) by congruence. subst T.
  depelim typeNormal; try discriminate same.
  - injection same as <-. split; [reflexivity|exact e].
  - exfalso.
    match goal with h : normal_derivation _ (nj_whne _ _) |- _ =>
      rw same in h;
      pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ _ h); discriminate
    end.
Defined.

Lemma normalize_type_neutral_success (worker : normalization_worker (Σ := Σ))
    Γ A n s s' S (reference : deep_neutral Σ Γ A n (tSort s') S)
    (head : computed_neutral (Σ := Σ) Γ A) :
  wf_sort Σ s -> normal_sort_eqb Σ s s' = true ->
  worker (task_neutral Γ A (Sort.super s)) = Some head ->
  normalize_type_neutral worker Γ A s <> None.
Proof.
  intros sorted equal success.
  destruct (neutral_sort_cache_shape Γ A n s' S reference head) as [same typeSort].
  destruct head as [m T U nT neutral typeNormal]. cbn in same, typeSort, success.
  subst T. unfold normalize_type_neutral.
  destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid];
    [|contradiction].
  rw success. cbn beta iota zeta.
  apply verified_not_none; [exact typeSort|intro witness].
  apply verified_not_none; [exact equal|intro witness']. discriminate.
Qed.

Lemma normalize_type_sort_success (worker : normalization_worker (Σ := Σ)) Γ s S :
  wf_sort Σ s -> wf_sort Σ S -> normal_sort_eqb Σ S (Sort.super s) = true ->
  normalize_type_head worker Γ (tSort s) S <> None.
Proof.
  intros sorted valid equal. cbn [normalize_type_head].
  destruct (decide_reflected (wf_sort_reflect Σ (s := s))); [|contradiction].
  destruct (decide_reflected (wf_sort_reflect Σ (s := S))); [|contradiction].
  apply verified_not_none; [exact equal|intro witness]. discriminate.
Qed.

Lemma normalize_type_product_success (worker : normalization_worker (Σ := Σ))
    Γ na sa sb A B S :
  wf_sort Σ S -> isSortRel sa na.(binder_relevance) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  worker (task_type Γ A sa) <> None ->
  worker (task_type (Γ ,, vass na sa A) B sb) <> None ->
  normalize_type_head worker Γ (tProd na sa sb A B) S <> None.
Proof.
  intros sorted relevance equal domain codomain. cbn [normalize_type_head].
  destruct (decide_reflected (wf_sort_reflect Σ (s := S))); [|contradiction].
  destruct (Classes.eq_dec (relevance_of_sort sa) na.(binder_relevance)); [|contradiction].
  apply verified_not_none; [exact equal|intro witness].
  destruct (worker (task_type Γ A sa)) as [[nA hA]|]; [|contradiction].
  destruct (worker (task_type (Γ ,, vass na sa A) B sb)) as [[nB hB]|];
    [discriminate|contradiction].
Qed.
Lemma normalize_type_inductive_success (worker : normalization_worker (Σ := Σ))
    Γ i u args md id S :
  declared_inductive Σ i md id -> consistent_instance_ext Σ md.(ind_universes) u ->
  wf_sort Σ S -> normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  worker (task_args Γ args (List.rev (ind_telescope md id u))) <> None ->
  normalize_type_head worker Γ (tInd i u args) S <> None.
Proof.
  intros declared instance sorted equal arguments.
  assert (lookup : lookup_inductive Σ i = Some (md, id)).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  cbn [normalize_type_head].
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ i) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (md, id));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|contradiction].
  destruct (decide_reflected (wf_sort_reflect Σ (s := S))); [|contradiction].
  apply verified_not_none; [exact equal|intro witness].
  destruct (worker (task_args Γ args (List.rev (ind_telescope md id u)))) as [[nargs hargs]|];
    [discriminate|contradiction].
Qed.

Lemma normalize_type_head_neutral Γ A s (worker : normalization_worker (Σ := Σ)) :
  whne Σ Γ A -> normalize_type_neutral worker Γ A s <> None ->
  normalize_type_head worker Γ A s <> None.
Proof.
  intros neutral succeeds. destruct A; cbn [normalize_type_head]; try exact succeeds.
  all: exfalso; pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ _ neutral);
    discriminate.
Qed.

Definition type_head_fuel_bound Γ A s : Type :=
  {fuel : nat & normalize_type_head (run_normalization wfΣ guards fuel) Γ A s <> None}.

Lemma type_head_fuel_extends Γ A s old more :
  old <= more ->
  normalize_type_head (run_normalization wfΣ guards old) Γ A s <> None ->
  normalize_type_head (run_normalization wfΣ guards more) Γ A s <> None.
Proof.
  intros enough succeeds. eapply option_success_transfer; [|exact succeeds].
  intros result success.
  rw (normalize_type_head_extends (run_normalization wfΣ guards old)
    (run_normalization wfΣ guards more)
    (run_normalization_extends wfΣ guards old more enough) _ _ _ _ success).
  discriminate.
Qed.

Lemma type_fuel_from_head_bounds Γ A A' s :
  whred Σ Γ A A' -> whnf Σ Γ A' ->
  query_fuel_bound wfΣ guards (task_head Γ A) -> type_head_fuel_bound Γ A' s ->
  query_fuel_bound wfΣ guards (task_type Γ A s).
Proof.
  intros red normal [headFuel [head headSuccess]] [nodeFuel nodeSuccess].
  pose (fuel := (headFuel + nodeFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (type_head_fuel_extends Γ A' s nodeFuel fuel ltac:(unfold fuel; lia)
    nodeSuccess) as nodeLater.
  assert (endpoint : head.(head_term) = A').
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_type (run_normalization wfΣ guards fuel) Γ A s <> None).
  unfold normalize_type. rw headLater.
  destruct head as [v reduction computed cache]. cbn [head_term] in endpoint |- *.
  subst v. destruct (normalize_type_head (run_normalization wfΣ guards fuel) Γ A' s)
    as [[nA hA]|]; [discriminate|contradiction].
Defined.

Lemma type_head_sort_fuel Γ s S :
  wf_sort Σ s -> wf_sort Σ S -> normal_sort_eqb Σ S (Sort.super s) = true ->
  type_head_fuel_bound Γ (tSort s) S.
Proof.
  intros sorted valid equal. exists 0.
  exact (normalize_type_sort_success _ Γ s S sorted valid equal).
Defined.

Lemma type_head_product_fuel Γ na sa sb A B S :
  wf_sort Σ S -> isSortRel sa na.(binder_relevance) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  query_fuel_bound wfΣ guards (task_type Γ A sa) ->
  query_fuel_bound wfΣ guards (task_type (Γ ,, vass na sa A) B sb) ->
  type_head_fuel_bound Γ (tProd na sa sb A B) S.
Proof.
  intros sorted relevance equal [domainFuel [domain domainSuccess]]
    [codomainFuel [codomain codomainSuccess]].
  pose (fuel := (domainFuel + codomainFuel)%nat).
  exists fuel. apply normalize_type_product_success;
    [exact sorted|exact relevance|exact equal| |].
  - rw (run_normalization_extends wfΣ guards domainFuel fuel ltac:(unfold fuel; lia)
      _ _ domainSuccess). discriminate.
  - rw (run_normalization_extends wfΣ guards codomainFuel fuel ltac:(unfold fuel; lia)
      _ _ codomainSuccess). discriminate.
Defined.

Lemma type_head_inductive_fuel Γ i u args md id S :
  declared_inductive Σ i md id -> consistent_instance_ext Σ md.(ind_universes) u ->
  wf_sort Σ S -> normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  query_fuel_bound wfΣ guards (task_args Γ args (List.rev (ind_telescope md id u))) ->
  type_head_fuel_bound Γ (tInd i u args) S.
Proof.
  intros declared instance sorted equal [fuel [result success]]. exists fuel.
  apply (normalize_type_inductive_success _ Γ i u args md id S declared instance sorted equal).
  rw success. discriminate.
Defined.

Lemma type_head_neutral_fuel Γ A n s s' S
    (reference : deep_neutral Σ Γ A n (tSort s') S) :
  wf_sort Σ s -> normal_sort_eqb Σ s s' = true ->
  query_fuel_bound wfΣ guards (task_neutral Γ A (Sort.super s)) ->
  type_head_fuel_bound Γ A s.
Proof.
  intros sorted equal [fuel [head success]]. exists fuel.
  apply normalize_type_head_neutral.
  - exact (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne reference).
  - exact (normalize_type_neutral_success _ Γ A n s s' S reference head sorted equal success).
Defined.

(** Head and type calls share one certificate induction. In particular, the
    type queries made by irrelevant reduction are strict subcertificates; no
    global type-termination premise is needed at that boundary. *)
Definition head_type_fuel_statement j : Type :=
  match j with
  | nj_step Γ t u | nj_red Γ t u =>
      query_fuel_bound wfΣ guards (task_head Γ u) ->
      query_fuel_bound wfΣ guards (task_head Γ t)
  | nj_whne Γ t | nj_whnf Γ t | nj_red_type Γ t _ _ | nj_red_term Γ t _ _ _ =>
      query_fuel_bound wfΣ guards (task_head Γ t)
  | nj_type Γ A _ s => query_fuel_bound wfΣ guards (task_type Γ A s)
  | nj_type_whnf Γ A _ s => type_head_fuel_bound Γ A s
  | _ => unit
  end.

Lemma computational_head_type_fuel
    (arguments_bounds : forall Γ args Δ n, deep_args Σ Γ args Δ n ->
      query_fuel_bound wfΣ guards (task_args Γ args Δ))
    (neutral_sort_bounds : forall Γ A n s s' S, wf_sort Σ s ->
      normal_sort_eqb Σ S (Sort.super s') = true -> normal_sort_eqb Σ s s' = true ->
      deep_neutral Σ Γ A n (tSort s') S ->
      query_fuel_bound wfΣ guards (task_neutral Γ A (Sort.super s)))
    j (cert : normal_derivation Σ j) : head_type_fuel_statement j.
Proof.
  induction cert; cbn [head_type_fuel_statement] in *; try exact tt.
  - intro bound. apply (beta_head_fuel wfΣ guards). exact bound.
  - intro bound. apply (zeta_head_fuel wfΣ guards). exact bound.
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as defined.
    exact (rel_definition_head_fuel wfΣ guards Γ i decl body lookup defined).
  - exact (delta_head_fuel wfΣ guards Γ c u decl body d e).
  - exact (iota_head_fuel wfΣ guards Γ ci k u args p brs br mdecl idecl d e e0 e1 e2).
  - exact (iota_irrelevant_head_fuel wfΣ guards Γ ci p c brs d nl nr cert1 cert2 e
      IHcert1 IHcert2).
  - exact (cofix_case_head_fuel wfΣ guards Γ ci p mfix idx args narg fn brs mdecl idecl d e e0).
  - exact (cofix_projection_head_fuel wfΣ guards Γ p u pars s mfix idx args narg fn e).
  - exact (constructor_projection_head_fuel wfΣ guards Γ p u pars s u' args arg e e0).
  - exact (fix_contraction_head_fuel wfΣ guards Γ mfix idx args narg fn a e e0 e1 e2).
  - exact (fix_argument_congruence_head_fuel wfΣ guards Γ mfix idx pre a suffix a' narg fn
      e e0 e1 (dn_red_step Σ Γ a.(aa_arg) a' a' cert (dn_red_refl Σ Γ a')) IHcert).
  - exact (application_congruence_head_fuel wfΣ guards Γ na sA sB A B f f' a
      (dn_red_step Σ Γ f f' f' cert (dn_red_refl Σ Γ f')) IHcert).
  - exact (case_congruence_head_fuel wfΣ guards Γ ci p c c' brs mdecl idecl d e
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) IHcert).
  - exact (projection_congruence_head_fuel wfΣ guards Γ p u pars s c c'
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) IHcert).
  - exact (fun bound => bound).
  - intro bound. exact (IHcert1 (IHcert2 bound)).
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as assumption.
    exact (rel_head_fuel wfΣ guards Γ i decl lookup assumption).
  - exact (opaque_head_fuel wfΣ guards Γ c u decl d e).
  - exact (neutral_application_head_fuel wfΣ guards Γ na sA sB A B f a cert e IHcert).
  - exact (neutral_case_head_fuel wfΣ guards Γ ci p c brs mdecl idecl d e cert IHcert).
  - exact (neutral_irrelevant_case_head_fuel wfΣ guards Γ ci p c brs d nl nr cert1 cert2 e
      IHcert1 IHcert2).
  - exact (empty_irrelevant_case_head_fuel wfΣ guards Γ ci p c brs mdecl idecl d e e0 e1).
  - exact (neutral_projection_head_fuel wfΣ guards Γ p u pars s c cert IHcert).
  - exact (undefined_fix_head_fuel wfΣ guards Γ mfix idx e).
  - exact (short_fix_head_fuel wfΣ guards Γ mfix idx args narg fn e e0).
  - exact (stuck_fix_head_fuel wfΣ guards Γ mfix idx args narg fn a e e0 cert IHcert).
  - exact (irrelevant_fix_head_fuel wfΣ guards Γ mfix idx args narg fn a e e0 e1).
  - exact IHcert.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (value_head_fuel wfΣ guards). reflexivity.
  - apply (cofix_head_fuel wfΣ guards).
  - exact (IHcert1 IHcert2).
  - exact (IHcert1 IHcert2).
  - depelim cert1.
    match goal with
    | red : normal_derivation _ (nj_red ?ctx ?source ?target),
      normal : normal_derivation _ (nj_whnf ?ctx ?target) |- _ =>
        exact (type_fuel_from_head_bounds ctx source target s red normal IHcert1 IHcert2)
    end.
  - exact (type_head_sort_fuel Γ s S w w0 e).
  - exact (type_head_product_fuel Γ na sA sB A B S w e e0 IHcert1 IHcert2).
  - exact (type_head_inductive_fuel Γ i u args mdecl idecl S d c w e
      (arguments_bounds _ _ _ _ cert)).
  - exact (type_head_neutral_fuel Γ A nA s s' S cert2 w e0
      (neutral_sort_bounds _ _ _ _ _ _ w e e0 cert2)).
Defined.

End TypeFuel.
