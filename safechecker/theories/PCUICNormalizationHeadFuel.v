(* Distributed under the terms of the MIT license. *)
(** * Fuel for weak-head computation *)
From MetaRocq.Utils Require Import utils.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import PCUICNormalization
  PCUICNormalizationProperties PCUICNormalizationCompleteness
  PCUICNormalizationHeadProperties PCUICNormalizationFuel PCUICSafeConversionView
  TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma option_map_not_none {A B : Type} (f : A -> B) input :
  input <> None -> option_map f input <> None.
Proof. intro succeeds. destruct input; [discriminate|contradiction]. Qed.

Lemma option_success_transfer {A B : Type} (left : option A) (right : option B) :
  (forall result, left = Some result -> right <> None) ->
  left <> None -> right <> None.
Proof. intros complete success. destruct left; [apply (complete a eq_refl)|contradiction]. Qed.

Lemma option_map_not_none_inverse {A B : Type} (f : A -> B) input :
  option_map f input <> None -> input <> None.
Proof. destruct input; [discriminate|intro impossible; exfalso; apply impossible; reflexivity]. Qed.

Lemma transport_option_not_none_inverse {I : Type} (P : I -> Type) x y
    (same : x = y) input :
  eq_rect_r (fun i => option (P i)) input same <> None -> input <> None.
Proof. destruct same. exact (fun success => success). Qed.

Lemma verified_not_none {A : Type} test (next : test = true -> option A) :
  test = true -> (forall evidence, next evidence <> None) ->
  TemplateAnnotationSearch.when_verified test next <> None.
Proof.
  intros verified succeeds. unfold TemplateAnnotationSearch.when_verified.
  destruct test; [apply succeeds|discriminate verified].
Qed.

Lemma verified_success_implies {A : Type} test (next : test = true -> option A)
    result (Q : Type) :
  (forall evidence, next evidence = Some result -> Q) ->
  TemplateAnnotationSearch.when_verified test next = Some result -> Q.
Proof.
  intro complete. unfold TemplateAnnotationSearch.when_verified.
  destruct test; [apply complete|intro impossible; discriminate impossible].
Defined.

Lemma verified_not_none_transfer {A : Type} test
    (next next' : test = true -> option A) :
  (forall evidence, next evidence <> None -> next' evidence <> None) ->
  TemplateAnnotationSearch.when_verified test next <> None ->
  TemplateAnnotationSearch.when_verified test next' <> None.
Proof.
  intro complete. unfold TemplateAnnotationSearch.when_verified.
  destruct test; [apply complete|exact (fun success => success)].
Qed.

Lemma observed_value {I A : Type} (P : I -> Type) input observed
    (next : forall x, P x -> A) (witness : P input) expected :
  input = observed ->
  (forall evidence, next observed evidence = expected) ->
  next input witness = expected.
Proof. intros same complete. subst input. exact (complete witness). Qed.

Lemma observed_success_implies {I A : Type} (P : I -> Type) input observed
    (next : forall x, P x -> option A) (witness : P input) result (Q : Type) :
  input = observed ->
  (forall evidence, next observed evidence = Some result -> Q) ->
  next input witness = Some result -> Q.
Proof. intros same complete success. subst input. exact (complete witness success). Defined.

(** This fragment includes beta, zeta, local-definition, constant-unfolding
    iota, projection and fixpoint contraction steps, and closes them under
    application, projection, relevant case and recursive fixpoint argument congruence. *)
Fixpoint elementary_reduction_certificate {cf : checker_flags} {Σ : global_env_ext}
    {j} (cert : normal_derivation Σ j) : Type :=
  match cert with
  | dn_beta _ _ _ _ _ _ _ _ _ _ _ _ _
  | dn_zeta _ _ _ _ _ _ _ | dn_rel _ _ _ _ | dn_delta _ _ _ _ _ _ _
  | dn_iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | dn_fix _ _ _ _ _ _ _ _ _ _ _
  | dn_proj _ _ _ _ _ _ _ _ _ _
  | dn_cofix_proj _ _ _ _ _ _ _ _ _ _ _
  | dn_cofix_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_fix_arg _ _ _ _ _ _ _ _ _ _ _ _ inner
  | dn_step_app _ _ _ _ _ _ _ _ _ inner
  | dn_step_proj _ _ _ _ _ _ _ inner
  | dn_step_case _ _ _ _ _ _ _ _ _ _ inner => elementary_reduction_certificate inner
  | dn_red_refl _ _ => unit
  | dn_red_step _ _ _ _ step rest =>
      elementary_reduction_certificate step * elementary_reduction_certificate rest
  | _ => Empty_set
  end.

(** Values, applied cofixpoints and neutral heads whose recursive calls stay
    within weak-head evaluation need no guard-type normalization calls. *)
Fixpoint simple_head_certificate {cf : checker_flags} {Σ : global_env_ext}
    {j} (cert : normal_derivation Σ j) : Type :=
  match cert with
  | dn_whne_rel _ _ _ | dn_whne_const _ _ _ _ _ _
  | dn_whne_fix_undef _ _ _ _ | dn_whne_fix_short _ _ _ _ _ _ _ _
  | dn_whne_fix_irrel _ _ _ _ _ _ _ _ _ _ => unit
  | dn_whne_app _ _ _ _ _ _ _ _ inner _ => simple_head_certificate inner
  | dn_whne_proj _ _ _ _ _ _ inner
  | dn_whne_case _ _ _ _ _ _ _ _ _ inner => simple_head_certificate inner
  | dn_whne_case_empty _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_whne_fix_stuck _ _ _ _ _ _ _ _ _ inner => simple_head_certificate inner
  | dn_whnf_ne _ _ inner => simple_head_certificate inner
  | dn_whnf_sort _ _ | dn_whnf_prod _ _ _ _ _ _
  | dn_whnf_lambda _ _ _ _ _ _ _ | dn_whnf_ind _ _ _ _
  | dn_whnf_construct _ _ _ _ _ | dn_whnf_cofix _ _ _
  | dn_whnf_cofix_app _ _ _ _ => unit
  | _ => Empty_set
  end.

Lemma inspect_not_none {I A : Type} (P : I -> Type) input
    (next next' : forall x, P x -> option A) (witness : P input) :
  (forall x evidence, next x evidence <> None -> next' x evidence <> None) ->
  next input witness <> None -> next' input witness <> None.
Proof. intros complete. exact (complete input witness). Qed.

(** Normality certificates do not affect whether application dispatch succeeds.
    Neutrality is transferred by [neutral_head_complete], without equating the
    certificates themselves. *)
Lemma application_endpoint_normality {cf : checker_flags} {Σ : global_env_ext}
    (worker : normalization_worker (Σ := Σ)) Γ na sa sb A B f a
    (normal normal' : whnf Σ Γ f) :
  normalize_application_endpoint worker Γ na sa sb A B f a normal <> None ->
  normalize_application_endpoint worker Γ na sa sb A B f a normal' <> None.
Proof.
  unfold normalize_application_endpoint.
  destruct (direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f a)) as [[u step]|];
    [exact (fun success => success)|].
  lazymatch goal with |- ?F ?witness <> None -> ?G ?witness' <> None =>
    let abstracted := eval pattern (isFixApp f) at 1 in F in
    let abstracted' := eval pattern (isFixApp f) at 1 in G in
    lazymatch abstracted with ?fn ?input =>
      lazymatch abstracted' with ?fn' ?input' =>
        apply inspect_not_none with (next := fn) (next' := fn');
        intros observed evidence; destruct observed
      end
    end
  end.
  - exact (fun success => success).
  - cbn beta iota zeta.
    destruct (neutral_head Γ f normal) as [neutral|].
    + intro success.
      destruct (neutral_head_complete Γ f normal' neutral) as [witness present].
      rw present. discriminate.
    + destruct (neutral_head Γ f normal');
        [intro success; discriminate|exact (fun success => success)].
Qed.

Lemma continue_step_certificate {cf : checker_flags} {Σ : global_env_ext}
    (worker : normalization_worker (Σ := Σ)) Γ t u
    (step step' : whred1 Σ Γ t u) :
  continue_step worker Γ t u step <> None ->
  continue_step worker Γ t u step' <> None.
Proof.
  unfold continue_step. destruct (worker (task_head Γ u));
    [intro success; discriminate|exact (fun success => success)].
Qed.

Lemma projection_other_normality {cf : checker_flags} {Σ : global_env_ext}
    (worker : normalization_worker (Σ := Σ)) Γ p u params s c
    (normal normal' : whnf Σ Γ c) :
  normalize_projection_other worker Γ p u params s c normal <> None ->
  normalize_projection_other worker Γ p u params s c normal' <> None.
Proof.
  unfold normalize_projection_other.
  destruct (neutral_head Γ c normal) as [neutral|].
  - intro success.
    destruct (neutral_head_complete Γ c normal' neutral) as [witness present].
    rw present. discriminate.
  - destruct (neutral_head Γ c normal');
      [intro success; discriminate|exact (fun success => success)].
Qed.

Lemma projection_endpoint_normality {cf : checker_flags} {Σ : global_env_ext}
    (worker : normalization_worker (Σ := Σ)) Γ p u params s c
    (normal normal' : whnf Σ Γ c) :
  normalize_projection_endpoint worker Γ p u params s c normal <> None ->
  normalize_projection_endpoint worker Γ p u params s c normal' <> None.
Proof.
  destruct c; cbn [normalize_projection_endpoint];
    try solve [apply projection_other_normality].
  lazymatch type of normal with whnf _ _ (tConstruct ?ind ?index ?instance ?args) =>
    destruct (Classes.eq_dec ind p.(proj_ind)); [|exact (fun success => success)];
    destruct index; [|exact (fun success => success)];
    lazymatch goal with |- ?F ?witness <> None -> ?G ?witness' <> None =>
      let abstracted := eval pattern (nth_error args (p.(proj_npars) + p.(proj_arg))) at 1 in F in
      let abstracted' := eval pattern (nth_error args (p.(proj_npars) + p.(proj_arg))) at 1 in G in
      lazymatch abstracted with ?fn ?input =>
        lazymatch abstracted' with ?fn' ?input' =>
          apply inspect_not_none with (next := fn) (next' := fn');
          intros observed evidence; destruct observed
        end
      end
    end
  end.
  - cbn beta iota zeta. apply verified_not_none_transfer.
    intro instances. apply continue_step_certificate.
  - exact (fun success => success).
Qed.

Lemma transport_not_none_transfer {I : Type} (P : I -> Type) x y
    (same : x = y) (left right : option (P y)) :
  (left <> None -> right <> None) ->
  eq_rect_r (fun i => option (P i)) left same <> None ->
  eq_rect_r (fun i => option (P i)) right same <> None.
Proof. destruct same. exact (fun complete => complete). Qed.

Lemma case_other_certificates {cf : checker_flags} {Σ : global_env_ext}
    (worker : normalization_worker (Σ := Σ)) Γ ci p c brs md id
    declared declared' relevance relevance' (normal normal' : whnf Σ Γ c) :
  normalize_case_other worker Γ ci p c brs md id declared relevance normal <> None ->
  normalize_case_other worker Γ ci p c brs md id declared' relevance' normal' <> None.
Proof.
  unfold normalize_case_other.
  destruct (neutral_head Γ c normal) as [neutral|].
  - intro success.
    destruct (neutral_head_complete Γ c normal' neutral) as [witness present].
    rw present. discriminate.
  - destruct (neutral_head Γ c normal'); [intro success; discriminate|].
    lazymatch goal with |- ?F ?witness <> None -> ?G ?witness' <> None =>
      let abstracted := eval pattern (decompose_app c) at 1 in F in
      let abstracted' := eval pattern (decompose_app c) at 1 in G in
      lazymatch abstracted with ?fn ?input =>
        lazymatch abstracted' with ?fn' ?input' =>
          apply inspect_not_none with (next := fn) (next' := fn');
          intros [head args] evidence
        end
      end
    end.
    cbn beta iota zeta.
    apply (transport_not_none_transfer (fun c => computed_head Γ (tCase ci p c brs))).
    destruct head; try exact (fun success => success).
    lazymatch goal with |- ?F ?witness <> None -> ?G ?witness' <> None =>
      lazymatch type of witness with @eq _ ?input _ =>
        let abstracted := eval pattern input at 1 in F in
        let abstracted' := eval pattern input at 1 in G in
        lazymatch abstracted with ?fn ?arg =>
          lazymatch abstracted' with ?fn' ?arg' =>
            apply inspect_not_none with (next := fn) (next' := fn');
            intros observed evidence'; destruct observed as [[narg body]|]
          end
        end
      end
    end.
    + cbn beta iota zeta. apply continue_step_certificate.
    + exact (fun success => success).
Qed.

Lemma case_endpoint_certificates {cf : checker_flags} {Σ : global_env_ext}
    (worker : normalization_worker (Σ := Σ)) Γ ci p c brs md id
    declared declared' relevance relevance' (normal normal' : whnf Σ Γ c) :
  normalize_case_endpoint worker Γ ci p c brs md id declared relevance normal <> None ->
  normalize_case_endpoint worker Γ ci p c brs md id declared' relevance' normal' <> None.
Proof.
  destruct c; cbn [normalize_case_endpoint]; try solve [apply case_other_certificates].
  lazymatch type of normal with whnf _ _ (tConstruct ?ind ?index ?instance ?args) =>
    destruct (Classes.eq_dec ind ci.(ci_ind)); [|exact (fun success => success)];
    lazymatch goal with |- ?F ?witness <> None -> ?G ?witness' <> None =>
      let abstracted := eval pattern (nth_error brs index) at 1 in F in
      let abstracted' := eval pattern (nth_error brs index) at 1 in G in
      lazymatch abstracted with ?fn ?input =>
        lazymatch abstracted' with ?fn' ?input' =>
          apply inspect_not_none with (next := fn) (next' := fn');
          intros observed evidence; destruct observed as [br|];
          [cbn beta iota zeta;
           destruct (Nat.eq_dec #|args| (ci.(ci_npar) + context_assumptions br.(bcontext)))|
           exact (fun success => success)]
        end
      end
    end
  end.
  - apply verified_not_none_transfer. intro instances. apply continue_step_certificate.
  - exact (fun success => success).
Qed.

Section HeadFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma head_fuel_after_direct_step Γ t u (step : shallow_step (Σ := Σ) Γ t u) :
  direct_head_step (Σ := Σ) Γ t = Some (existT _ u step) ->
  query_fuel_bound wfΣ guards (task_head Γ u) ->
  query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intros direct [fuel [head success]].
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel) Γ t <> None).
  unfold normalize_head. rw direct.
  unfold continue_step. rw success. discriminate.
Defined.

Lemma head_fuel_after_direct_target Γ t u :
  option_map (@projT1 term (shallow_step (Σ := Σ) Γ t))
    (direct_head_step (Σ := Σ) Γ t) = Some u ->
  query_fuel_bound wfΣ guards (task_head Γ u) ->
  query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intros target bound.
  destruct (direct_head_step (Σ := Σ) Γ t) as [[v step]|] eqn:direct;
    [|discriminate target].
  cbn in target. injection target as same. subst v.
  exact (head_fuel_after_direct_step Γ t u step direct bound).
Defined.

Lemma beta_head_fuel Γ na sa sb A B na' sa' sb' A' B' b a :
  query_fuel_bound wfΣ guards (task_head Γ (b{0 := a})) ->
  query_fuel_bound wfΣ guards
    (task_head Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a)).
Proof. apply head_fuel_after_direct_target. reflexivity. Defined.

Lemma zeta_head_fuel Γ na s b B body T :
  query_fuel_bound wfΣ guards (task_head Γ (body{0 := b})) ->
  query_fuel_bound wfΣ guards (task_head Γ (tLetIn na s b B body T)).
Proof. apply head_fuel_after_direct_target. reflexivity. Defined.

Lemma rel_head_target Γ i decl b :
  nth_error Γ i = Some decl -> decl.(decl_body) = Some b ->
  option_map (@projT1 term (shallow_step (Σ := Σ) Γ (tRel i)))
    (direct_head_step (Σ := Σ) Γ (tRel i)) = Some (lift0 (S i) b).
Proof.
  intros lookup body.
  destruct decl as [na [definition|] A s]; [|discriminate body].
  cbn in body. injection body as same. subst definition.
  unfold direct_head_step. cbn beta iota zeta.
  lazymatch goal with |- option_map ?mapping (?F ?witness) = ?expected =>
    let abstracted := eval pattern (nth_error Γ i) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_value with
        (next := fun x evidence => option_map mapping (fn x evidence))
        (observed := Some (vdef na s b A));
      [exact lookup|intro evidence]
    end
  end.
  reflexivity.
Qed.

Lemma rel_definition_head_fuel Γ i decl b :
  nth_error Γ i = Some decl -> decl.(decl_body) = Some b ->
  query_fuel_bound wfΣ guards (task_head Γ (lift0 (S i) b)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tRel i)).
Proof.
  intros lookup body. apply head_fuel_after_direct_target.
  exact (rel_head_target Γ i decl b lookup body).
Defined.

Lemma constant_head_target Γ c u decl b :
  declared_constant Σ c decl -> decl.(cst_body) = Some b ->
  option_map (@projT1 term (shallow_step (Σ := Σ) Γ (tConst c u)))
    (direct_head_step (Σ := Σ) Γ (tConst c u)) = Some b@[u].
Proof.
  intros declared body.
  assert (lookup : lookup_env Σ c = Some (ConstantDecl decl)).
  { exact (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  unfold direct_head_step. cbn beta iota zeta.
  lazymatch goal with |- option_map ?mapping (?F ?witness) = ?expected =>
    let abstracted := eval pattern (lookup_env Σ c) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_value with
        (next := fun x evidence => option_map mapping (fn x evidence))
        (observed := Some (ConstantDecl decl));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- option_map ?mapping (?F ?witness) = ?expected =>
    let abstracted := eval pattern decl.(cst_body) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_value with
        (next := fun x bodyEvidence => option_map mapping (fn x bodyEvidence))
        (observed := Some b);
      [exact body|intro bodyEvidence]
    end
  end.
  reflexivity.
Qed.

Lemma delta_head_fuel Γ c u decl b :
  declared_constant Σ c decl -> decl.(cst_body) = Some b ->
  query_fuel_bound wfΣ guards (task_head Γ b@[u]) ->
  query_fuel_bound wfΣ guards (task_head Γ (tConst c u)).
Proof.
  intros declared body. apply head_fuel_after_direct_target.
  exact (constant_head_target Γ c u decl b declared body).
Defined.

Definition backward_head_fuel_statement j : Type :=
  match j with
  | nj_step Γ t u | nj_red Γ t u =>
      query_fuel_bound wfΣ guards (task_head Γ u) ->
      query_fuel_bound wfΣ guards (task_head Γ t)
  | _ => unit
  end.

Lemma value_head_fuel Γ t :
  PCUICDeepNormalDeterminism.value_former t = true ->
  query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  destruct t; cbn [PCUICDeepNormalDeterminism.value_former];
    intro value; try discriminate value.
  all: apply (query_fuel_bound_of_success wfΣ guards _ 1); discriminate.
Defined.

(** A function which reaches a neutral head cannot already be a lambda.
    This rules out the evaluator's initial beta branch before it follows the
    reduction of the function. *)
Lemma neutral_reduct_application_direct_none Γ na sa sb A B f g a :
  whred Σ Γ f g -> whne Σ Γ g ->
  direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f a) = None.
Proof.
  intros red neutral. destruct f; try reflexivity.
  exfalso.
  pose proof (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
    red (dn_whnf_ne Σ Γ _ neutral)
    (dn_red_refl Σ Γ _) (dn_whnf_lambda Σ Γ _ _ _ _ _ _)) as same.
  subst g.
  exact (Bool.diff_true_false
    (PCUICDeepNormalDeterminism.whne_not_value_former Γ _ neutral)).
Qed.

Lemma reduced_neutral_application_head_fuel Γ na sa sb A B f g a :
  whred Σ Γ f g -> whne Σ Γ g -> isFixApp g = false ->
  query_fuel_bound wfΣ guards (task_head Γ f) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)).
Proof.
  intros red neutral notfix [fuel [head success]].
  pose (source := dn_whne_app Σ Γ na sa sb A B g a neutral notfix).
  pose proof (neutral_reduct_application_direct_none Γ na sa sb A B f g a
    red neutral) as initial.
  pose proof (neutral_direct_step_none wfΣ Γ _ source) as direct.
  assert (endpoint : head.(head_term) = g).
  { eapply run_normalization_head_endpoint;
      [exact red|exact (dn_whnf_ne Σ Γ g neutral)|exact success]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B f a) <> None).
  unfold normalize_head. rw initial.
  unfold normalize_application_head, normalize_application_endpoint. rw success.
  destruct head as [v reduction normal cache]. cbn [head_term head_reduction head_normal head_source_neutral]
    in endpoint |- *. subst v.
  rw direct. apply option_map_not_none.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (isFixApp g) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := false);
      [exact notfix|intro evidence]
    end
  end.
  cbn beta iota zeta.
  destruct (neutral_head_complete Γ g normal neutral) as [witness present].
  rw present. discriminate.
Defined.

Lemma neutral_application_head_fuel Γ na sa sb A B f a :
  whne Σ Γ f -> isFixApp f = false ->
  query_fuel_bound wfΣ guards (task_head Γ f) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)).
Proof. exact (reduced_neutral_application_head_fuel Γ na sa sb A B f f a
  (dn_red_refl Σ Γ f)). Defined.

(** The application worker first normalizes its function, then follows the
    beta reduct. Both recursive calls can share one enlarged fuel bound. *)
Lemma recursive_cofix_head_success (worker : normalization_worker (Σ := Σ)) Γ ds idx args :
  normalize_recursive_head worker Γ (mkApps (tCoFix ds idx) args) <> None.
Proof.
  unfold normalize_recursive_head.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (decompose_app (mkApps (tCoFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := (tCoFix ds idx, args));
      [apply decompose_app_mkApps; reflexivity|intro evidence]
    end
  end.
  cbn beta iota zeta. apply transport_option_not_none. discriminate.
Qed.

Lemma cofix_application_head_fuel Γ na sa sb A B ds idx args a :
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tCoFix ds idx) args)) ->
  query_fuel_bound wfΣ guards
    (task_head Γ (tApp na sa sb A B (mkApps (tCoFix ds idx) args) a)).
Proof.
  intros [fuel [head success]].
  assert (initial : direct_head_step (Σ := Σ) Γ
    (tApp na sa sb A B (mkApps (tCoFix ds idx) args) a) = None).
  { remember (mkApps (tCoFix ds idx) args) as f eqn:same.
    destruct f; try reflexivity.
    exfalso. apply (f_equal PCUICAstUtils.head) in same.
    rw head_mkApps in same. discriminate same. }
  assert (endpoint : head.(head_term) = mkApps (tCoFix ds idx) args).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|apply dn_whnf_cofix_app|exact success]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel) Γ
    (tApp na sa sb A B (mkApps (tCoFix ds idx) args) a) <> None).
  unfold normalize_head. rw initial.
  unfold normalize_application_head. rw success. apply option_map_not_none.
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v. unfold normalize_application_endpoint. rw initial.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (isFixApp (mkApps (tCoFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := false);
      [unfold isFixApp; rw head_mkApps; reflexivity|intro evidence]
    end
  end.
  cbn beta iota zeta.
  destruct (neutral_head Γ (mkApps (tCoFix ds idx) args) normal) as [neutral|];
    [exfalso; exact (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix Γ ds idx args neutral)|].
  pose proof (recursive_cofix_head_success (run_normalization wfΣ guards fuel)
    Γ ds idx (args ++ [mk_app_annot na sa sb A B a])) as complete.
  rw mkApps_app in complete. cbn [mkApps mkApp] in complete. exact complete.
Defined.

Lemma cofix_head_fuel Γ ds idx args :
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tCoFix ds idx) args)).
Proof.
  induction args using rev_ind.
  - apply value_head_fuel. reflexivity.
  - rw mkApps_app. destruct x. cbn [mkApps mkApp].
    apply cofix_application_head_fuel. exact IHargs.
Defined.

(** Fixpoint applications dispatch through their decomposed argument spine. *)
Lemma recursive_fix_head_success (worker : normalization_worker (Σ := Σ)) Γ ds idx args :
  normalize_fix_head worker Γ ds idx args <> None ->
  normalize_recursive_head worker Γ (mkApps (tFix ds idx) args) <> None.
Proof.
  intro succeeds. unfold normalize_recursive_head.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (decompose_app (mkApps (tFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := (tFix ds idx, args));
      [apply decompose_app_mkApps; reflexivity|intro evidence]
    end
  end.
  cbn beta iota zeta. apply transport_option_not_none. exact succeeds.
Qed.

Lemma recursive_fix_head_input (worker : normalization_worker (Σ := Σ)) Γ ds idx args :
  normalize_recursive_head worker Γ (mkApps (tFix ds idx) args) <> None ->
  normalize_fix_head worker Γ ds idx args <> None.
Proof.
  intro succeeds.
  destruct (normalize_recursive_head worker Γ (mkApps (tFix ds idx) args))
    as [result|] eqn:success; [|contradiction].
  unfold normalize_recursive_head in success.
  lazymatch type of success with ?F ?witness = Some ?output =>
    let abstracted := eval pattern (decompose_app (mkApps (tFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_success_implies with (next := fn0) (observed := (tFix ds idx, args));
      [apply decompose_app_mkApps; reflexivity| |exact success]
    end
  end.
  intros evidence present. cbn beta iota zeta in present.
  apply (transport_option_not_none_inverse (fun t => computed_head Γ t) _ _ evidence _).
  rw present. discriminate.
Qed.

Lemma fix_application_head_fuel_from_dispatch Γ na sa sb A B ds idx args a :
  whnf Σ Γ (mkApps (tFix ds idx) args) ->
  {dispatch_fuel : nat & forall fuel, dispatch_fuel <= fuel ->
    normalize_fix_head (run_normalization wfΣ guards fuel) Γ ds idx
      (args ++ [mk_app_annot na sa sb A B a]) <> None} ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)) ->
  query_fuel_bound wfΣ guards
    (task_head Γ (tApp na sa sb A B (mkApps (tFix ds idx) args) a)).
Proof.
  intros normal [dispatch_fuel complete] [prefix_fuel [head prefix_success]].
  pose (fuel := (prefix_fuel + dispatch_fuel)%nat).
  assert (success : run_normalization wfΣ guards fuel
    (task_head Γ (mkApps (tFix ds idx) args)) = Some head).
  { exact (run_normalization_extends wfΣ guards prefix_fuel fuel
      ltac:(unfold fuel; lia) _ _ prefix_success). }
  assert (initial : direct_head_step (Σ := Σ) Γ
    (tApp na sa sb A B (mkApps (tFix ds idx) args) a) = None).
  { remember (mkApps (tFix ds idx) args) as f eqn:same.
    destruct f; try reflexivity.
    exfalso. apply (f_equal PCUICAstUtils.head) in same.
    rw head_mkApps in same. discriminate same. }
  assert (endpoint : head.(head_term) = mkApps (tFix ds idx) args).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|exact normal|exact success]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel) Γ
    (tApp na sa sb A B (mkApps (tFix ds idx) args) a) <> None).
  unfold normalize_head. rw initial.
  unfold normalize_application_head. rw success. apply option_map_not_none.
  destruct head as [v reduction computed cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v. unfold normalize_application_endpoint. rw initial.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (isFixApp (mkApps (tFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := true);
      [unfold isFixApp; rw head_mkApps; reflexivity|intro evidence]
    end
  end.
  cbn beta iota zeta.
  pose proof (recursive_fix_head_success (run_normalization wfΣ guards fuel)
    Γ ds idx (args ++ [mk_app_annot na sa sb A B a]) (complete fuel ltac:(unfold fuel; lia))) as succeeds.
  rw mkApps_app in succeeds. cbn [mkApps mkApp] in succeeds. exact succeeds.
Defined.

Lemma fix_application_head_fuel Γ na sa sb A B ds idx args a :
  whnf Σ Γ (mkApps (tFix ds idx) args) ->
  (forall worker : normalization_worker (Σ := Σ),
    normalize_fix_head worker Γ ds idx (args ++ [mk_app_annot na sa sb A B a]) <> None) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)) ->
  query_fuel_bound wfΣ guards
    (task_head Γ (tApp na sa sb A B (mkApps (tFix ds idx) args) a)).
Proof.
  intros normal complete bound.
  apply fix_application_head_fuel_from_dispatch; [exact normal| |exact bound].
  exists 0. intros fuel enough. apply complete.
Defined.

(** Successful dispatch either unfolds a constructor argument or records a
    neutral argument. The outcome depends on its term, not on proof objects. *)
Definition fix_head_outcome (worker : normalization_worker (Σ := Σ)) Γ fn args a : Type :=
  match isConstruct_app a.(aa_arg) return Type with
  | true => worker (task_head Γ (mkApps fn args)) <> None
  | false => whne Σ Γ a.(aa_arg)
  end.

Lemma fix_result_outcome (worker : normalization_worker (Σ := Σ))
    Γ ds idx args narg fn a unfolding selected rel normal result :
  normalize_fix_result worker Γ ds idx args narg fn a unfolding selected rel normal = Some result ->
  fix_head_outcome worker Γ fn args a.
Proof.
  intro success. unfold normalize_fix_result in success.
  lazymatch type of success with ?F ?witness = Some ?output =>
    let abstracted := eval pattern (is_constructor narg (map aa_arg args)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_success_implies with (next := fn0) (input := is_constructor narg (map aa_arg args))
        (observed := isConstruct_app a.(aa_arg));
      [unfold is_constructor; rw nth_error_map selected; reflexivity| |exact success]
    end
  end.
  intros evidence present. unfold fix_head_outcome.
  destruct (isConstruct_app a.(aa_arg)); cbn beta iota zeta in present.
  - unfold continue_step in present.
    destruct (worker (task_head Γ (mkApps fn args))) as [head|] eqn:query;
      [discriminate|discriminate present].
  - destruct (neutral_head Γ a.(aa_arg) normal) as [neutral|];
      [exact neutral|discriminate present].
Defined.

Lemma fix_result_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx args narg fn a unfolding selected rel normal :
  fix_head_outcome worker Γ fn args a ->
  normalize_fix_result worker Γ ds idx args narg fn a unfolding selected rel normal <> None.
Proof.
  intro outcome. unfold normalize_fix_result.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (is_constructor narg (map aa_arg args)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (input := is_constructor narg (map aa_arg args))
        (observed := isConstruct_app a.(aa_arg));
      [unfold is_constructor; rw nth_error_map selected; reflexivity|intro evidence]
    end
  end.
  unfold fix_head_outcome in outcome.
  destruct (isConstruct_app a.(aa_arg)); cbn beta iota zeta.
  - unfold continue_step. apply option_map_not_none. exact outcome.
  - destruct (neutral_head_complete Γ a.(aa_arg) normal outcome) as [neutral complete].
    rw complete. discriminate.
Qed.

Definition updated_fix_argument (a : app_annot) (v : term) :=
  mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) v.

Lemma fix_dispatch_input (worker : normalization_worker (Σ := Σ))
    Γ ds idx args narg fn a :
  unfold_fix ds idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant -> normalize_fix_head worker Γ ds idx args <> None ->
  {arg : computed_head Γ a.(aa_arg) &
    (worker (task_head Γ a.(aa_arg)) = Some arg) *
    fix_head_outcome worker Γ fn
      (firstn narg args ++ updated_fix_argument a arg.(head_term) :: skipn (S narg) args)
      (updated_fix_argument a arg.(head_term))}.
Proof.
  intros unfolding selected relevant succeeds.
  destruct (normalize_fix_head worker Γ ds idx args) as [result|] eqn:success;
    [|contradiction].
  unfold normalize_fix_head in success.
  lazymatch type of success with ?F ?witness = Some ?output =>
    let abstracted := eval pattern (unfold_fix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_success_implies with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding| |exact success]
    end
  end.
  intros evidence present. cbn beta iota zeta in present.
  lazymatch type of present with ?F ?witness = Some ?output =>
    let abstracted := eval pattern (nth_error args narg) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_success_implies with (next := fn0) (observed := Some a);
      [exact selected| |exact present]
    end
  end.
  intros evidence' continued. cbn beta iota zeta in continued.
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Irrelevant) as [irrel|not_irrel];
    [congruence|].
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|bad];
    [|contradiction].
  destruct (worker (task_head Γ a.(aa_arg))) as [arg|] eqn:query;
    [|discriminate continued].
  exists arg. split; [reflexivity|].
  cbn beta iota zeta in continued.
  lazymatch type of continued with option_map ?mapper ?input = Some _ =>
    destruct input as [tail|] eqn:tail_success; [|discriminate continued];
    eapply fix_result_outcome; exact tail_success
  end.
Defined.

Lemma fix_dispatch_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx args narg fn a (arg : computed_head Γ a.(aa_arg)) :
  unfold_fix ds idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant -> worker (task_head Γ a.(aa_arg)) = Some arg ->
  fix_head_outcome worker Γ fn
    (firstn narg args ++ updated_fix_argument a arg.(head_term) :: skipn (S narg) args)
    (updated_fix_argument a arg.(head_term)) ->
  normalize_fix_head worker Γ ds idx args <> None.
Proof.
  intros unfolding selected relevant success outcome. unfold normalize_fix_head.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_fix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error args narg) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some a);
      [exact selected|intro evidence']
    end
  end.
  cbn beta iota zeta.
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Irrelevant) as [irrel|not_irrel];
    [congruence|].
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|bad];
    [|contradiction].
  rw success. cbn beta iota zeta. apply option_map_not_none.
  apply fix_result_success. exact outcome.
Qed.

Lemma fix_head_outcome_extends w w' (ext : worker_extends w w') Γ fn args a :
  fix_head_outcome w Γ fn args a -> fix_head_outcome w' Γ fn args a.
Proof.
  unfold fix_head_outcome. destruct (isConstruct_app a.(aa_arg)); [|exact (fun neutral => neutral)].
  intro succeeds. destruct (w (task_head Γ (mkApps fn args))) as [head|] eqn:success;
    [|contradiction].
  rw (ext _ _ success). discriminate.
Qed.

Lemma short_fix_head_success (worker : normalization_worker (Σ := Σ)) Γ ds idx args narg fn :
  unfold_fix ds idx = Some (narg, fn) -> nth_error args narg = None ->
  normalize_fix_head worker Γ ds idx args <> None.
Proof.
  intros unfolding absent. unfold normalize_fix_head, normalize_fix_result.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_fix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error args narg) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := None);
      [exact absent|intro evidence']
    end
  end.
  discriminate.
Qed.

Lemma short_fix_head_fuel Γ ds idx args narg fn :
  unfold_fix ds idx = Some (narg, fn) ->
  nth_error (map aa_arg args) narg = None ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)).
Proof.
  intros unfolding absent.
  assert (short : #|args| <= narg).
  { apply nth_error_None in absent. now rw length_map in absent. }
  clear absent. induction args using rev_ind.
  - apply (query_fuel_bound_of_success wfΣ guards _ 1).
    change (normalize_head (run_normalization wfΣ guards 0) Γ (tFix ds idx) <> None).
    cbn [normalize_head direct_head_step].
    apply (short_fix_head_success _ Γ ds idx [] narg fn unfolding). destruct narg; reflexivity.
  - assert (prefix : #|args| <= narg) by (rw length_app in short; cbn in short; lia).
    specialize (IHargs prefix).
    assert (absent : nth_error args narg = None) by (apply nth_error_None; exact prefix).
    assert (last_absent : nth_error (args ++ [x]) narg = None) by
      (apply nth_error_None; exact short).
    pose proof (dn_whnf_ne Σ Γ _ (dn_whne_fix_short Σ Γ ds idx args narg fn
      unfolding ltac:(now rw nth_error_map absent))) as normal.
    rw mkApps_app. destruct x. cbn [mkApps mkApp].
    apply fix_application_head_fuel; [exact normal| |exact IHargs].
    intro worker. exact (short_fix_head_success worker Γ ds idx _ narg fn unfolding last_absent).
Defined.

Lemma undefined_fix_head_fuel Γ ds idx :
  unfold_fix ds idx = None -> query_fuel_bound wfΣ guards (task_head Γ (tFix ds idx)).
Proof.
  intro unfolding. apply (query_fuel_bound_of_success wfΣ guards _ 1).
  change (normalize_head (run_normalization wfΣ guards 0) Γ (tFix ds idx) <> None).
  cbn [normalize_head direct_head_step]. unfold normalize_fix_head, normalize_fix_result.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_fix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := None);
      [exact unfolding|intro evidence]
    end
  end.
  discriminate.
Defined.

(** Missing and irrelevant recursive arguments need no recursive worker call. *)
Lemma skipped_fix_head_success (worker : normalization_worker (Σ := Σ)) Γ ds idx args narg fn :
  unfold_fix ds idx = Some (narg, fn) ->
  (forall a, nth_error args narg = Some a -> isSortRel a.(aa_sdom) Irrelevant) ->
  normalize_fix_head worker Γ ds idx args <> None.
Proof.
  intros unfolding irrelevant.
  destruct (nth_error args narg) as [a|] eqn:selected;
    [|exact (short_fix_head_success worker Γ ds idx args narg fn unfolding selected)].
  specialize (irrelevant a eq_refl).
  unfold normalize_fix_head, normalize_fix_result.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_fix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error args narg) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some a);
      [exact selected|intro evidence']
    end
  end.
  cbn beta iota zeta.
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Irrelevant);
    [discriminate|contradiction].
Qed.

Lemma skipped_fix_head_fuel Γ ds idx args narg fn :
  unfold_fix ds idx = Some (narg, fn) ->
  (forall a, nth_error args narg = Some a -> isSortRel a.(aa_sdom) Irrelevant) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)).
Proof.
  intro unfolding. induction args using rev_ind; intro irrelevant.
  - apply (short_fix_head_fuel Γ ds idx [] narg fn unfolding).
    destruct narg; reflexivity.
  - assert (prefix : forall a, nth_error args narg = Some a -> isSortRel a.(aa_sdom) Irrelevant).
    { intros a selected. apply (irrelevant a).
      rw nth_error_app1; [exact (nth_error_Some_length selected)|exact selected]. }
    specialize (IHargs prefix).
    assert (normal : whnf Σ Γ (mkApps (tFix ds idx) args)).
    { apply dn_whnf_ne. destruct (nth_error args narg) as [a|] eqn:selected.
      - exact (dn_whne_fix_irrel Σ Γ ds idx args narg fn a unfolding selected
          (prefix a eq_refl)).
      - apply (dn_whne_fix_short Σ Γ ds idx args narg fn unfolding).
        now rw nth_error_map selected. }
    rw mkApps_app. destruct x. cbn [mkApps mkApp].
    apply fix_application_head_fuel; [exact normal| |exact IHargs].
    intro worker. exact (skipped_fix_head_success worker Γ ds idx _ narg fn unfolding irrelevant).
Defined.

Lemma irrelevant_fix_head_fuel Γ ds idx args narg fn a :
  unfold_fix ds idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Irrelevant ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)).
Proof.
  intros unfolding selected irrelevant.
  apply (skipped_fix_head_fuel Γ ds idx args narg fn unfolding).
  intros other same. rw selected in same. injection same as <-. exact irrelevant.
Defined.

(** A successful call on a neutral recursive argument cannot change it. *)
Lemma stuck_fix_head_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx args narg fn a (arg : computed_head Γ a.(aa_arg)) :
  unfold_fix ds idx = Some (narg, fn) -> nth_error args narg = Some a ->
  whne Σ Γ a.(aa_arg) -> worker (task_head Γ a.(aa_arg)) = Some arg ->
  arg.(head_term) = a.(aa_arg) ->
  normalize_fix_head worker Γ ds idx args <> None.
Proof.
  intros unfolding selected neutral success endpoint.
  destruct a as [na sa sb A B t]. destruct arg as [v reduction normal cache].
  cbn [head_term aa_arg] in endpoint. subst v.
  assert (not_constructor : isConstruct_app t = false).
  { destruct (isConstruct_app t) eqn:constructor; [|reflexivity].
    pose proof (PCUICDeepNormalDeterminism.isConstruct_app_value_former _ constructor).
    pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ t neutral).
    congruence. }
  unfold normalize_fix_head, normalize_fix_result.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_fix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error args narg) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0)
        (observed := Some (mk_app_annot na sa sb A B t));
      [exact selected|intro evidence']
    end
  end.
  cbn beta iota zeta.
  cbn [aa_sdom aa_scod aa_name aa_dom aa_cod aa_arg].
  destruct (Classes.eq_dec (relevance_of_sort sa) Irrelevant) as [irrel|relevant];
    [discriminate|].
  destruct (Classes.eq_dec (relevance_of_sort sa) Relevant) as [rel|bad].
  2: { exfalso. destruct sa; cbn in relevant, bad; contradiction. }
  cbn [aa_arg] in success. rw success. cbn [head_term]. apply option_map_not_none.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern
      (is_constructor narg (map aa_arg
        (firstn narg args ++ mk_app_annot na sa sb A B t :: skipn (S narg) args))) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := false)
    end
  end.
  - assert (prelength : #|firstn narg args| = narg).
    { rw length_firstn. apply Nat.min_l.
      pose proof (nth_error_Some_length selected). lia. }
    unfold is_constructor. rw nth_error_map nth_error_app2.
    + rw prelength. lia.
    + rw prelength Nat.sub_diag. cbn [aa_arg]. exact not_constructor.
  - intro evidence''. cbn beta iota zeta.
    destruct (neutral_head_complete Γ t normal neutral) as [witness complete].
    rw complete. discriminate.
Qed.

Lemma constructor_fix_head_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx args narg fn a (arg : computed_head Γ a.(aa_arg)) :
  unfold_fix ds idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant -> isConstruct_app a.(aa_arg) = true ->
  worker (task_head Γ a.(aa_arg)) = Some arg ->
  arg.(head_term) = a.(aa_arg) ->
  worker (task_head Γ (mkApps fn args)) <> None ->
  normalize_fix_head worker Γ ds idx args <> None.
Proof.
  intros unfolding selected relevant constructor success endpoint reduct.
  destruct a as [na sa sb A B t]. destruct arg as [v reduction normal cache].
  cbn [head_term aa_arg] in endpoint. subst v.
  assert (splitargs : args = firstn narg args ++
    mk_app_annot na sa sb A B t :: skipn (S narg) args).
  { pose proof (skipn_nth_error args narg) as split. rw selected in split.
    rw -split. symmetry. apply firstn_skipn. }
  unfold normalize_fix_head, normalize_fix_result.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_fix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error args narg) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0)
        (observed := Some (mk_app_annot na sa sb A B t));
      [exact selected|intro evidence']
    end
  end.
  cbn beta iota zeta.
  cbn [aa_sdom aa_scod aa_name aa_dom aa_cod aa_arg].
  destruct (Classes.eq_dec (relevance_of_sort sa) Irrelevant) as [irrel|not_irrel];
    [cbn [aa_sdom] in relevant; congruence|].
  destruct (Classes.eq_dec (relevance_of_sort sa) Relevant) as [rel|bad].
  2: { exfalso. cbn [aa_sdom] in relevant. exact (bad relevant). }
  cbn [aa_arg] in success. rw success. cbn [head_term]. apply option_map_not_none.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern
      (is_constructor narg (map aa_arg
        (firstn narg args ++ mk_app_annot na sa sb A B t :: skipn (S narg) args))) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := true)
    end
  end.
  - assert (prelength : #|firstn narg args| = narg).
    { rw length_firstn. apply Nat.min_l.
      pose proof (nth_error_Some_length selected). lia. }
    unfold is_constructor. rw nth_error_map nth_error_app2.
    + rw prelength. lia.
    + rw prelength Nat.sub_diag. cbn [aa_arg]. exact constructor.
  - intro evidence''. cbn beta iota zeta.
    unfold continue_step. apply option_map_not_none.
    rw -splitargs. exact reduct.
Qed.

(** The first application supplying a constructor recursive argument unfolds
    the fixpoint; its function prefix is still a short fixpoint application. *)
Lemma minimal_fix_contraction_head_fuel Γ ds idx pre a narg fn :
  unfold_fix ds idx = Some (narg, fn) -> #|pre| = narg ->
  isSortRel a.(aa_sdom) Relevant -> isConstruct_app a.(aa_arg) = true ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps fn (pre ++ [a]))) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) (pre ++ [a]))).
Proof.
  intros unfolding prelength relevant constructor [redfuel [result redsuccess]].
  assert (argument_normal : whnf Σ Γ a.(aa_arg)).
  { destruct a as [na sa sb A B t]. destruct t; try discriminate constructor.
    apply dn_whnf_construct. }
  assert (argument_bound : query_fuel_bound wfΣ guards (task_head Γ a.(aa_arg))).
  { apply value_head_fuel. destruct a as [na sa sb A B t].
    destruct t; try discriminate constructor. reflexivity. }
  destruct argument_bound as [argfuel [arg argsuccess]].
  assert (endpoint : arg.(head_term) = a.(aa_arg)).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|exact argument_normal|exact argsuccess]. }
  assert (selected : nth_error (pre ++ [a]) narg = Some a).
  { rw nth_error_app2; [lia|]. rw prelength Nat.sub_diag. reflexivity. }
  assert (absent : nth_error (map aa_arg pre) narg = None).
  { apply nth_error_None. rw length_map prelength. lia. }
  pose proof (short_fix_head_fuel Γ ds idx pre narg fn unfolding absent) as prefix.
  assert (dispatch : {fuel : nat & forall more, fuel <= more ->
    normalize_fix_head (run_normalization wfΣ guards more) Γ ds idx (pre ++ [a]) <> None}).
  { exists (argfuel + redfuel)%nat. intros more enough.
    pose proof (run_normalization_extends wfΣ guards argfuel more ltac:(lia)
      _ _ argsuccess) as arg_success.
    pose proof (run_normalization_extends wfΣ guards redfuel more ltac:(lia)
      _ _ redsuccess) as red_success.
    apply (constructor_fix_head_success (run_normalization wfΣ guards more)
      Γ ds idx (pre ++ [a]) narg fn a arg unfolding selected relevant constructor
      arg_success endpoint). rw red_success. discriminate. }
  rw mkApps_app. destruct a. cbn [mkApps mkApp].
  apply fix_application_head_fuel_from_dispatch; [|exact dispatch|exact prefix].
  apply dn_whnf_ne. exact (dn_whne_fix_short Σ Γ ds idx pre narg fn unfolding absent).
Defined.

Lemma neutral_argument_fix_head_fuel Γ ds idx args narg fn t :
  unfold_fix ds idx = Some (narg, fn) -> whne Σ Γ t ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  (forall a, nth_error args narg = Some a -> a.(aa_arg) = t) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)).
Proof.
  intros unfolding neutral [argfuel [arg argsuccess]].
  assert (endpoint : arg.(head_term) = t).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|apply dn_whnf_ne; exact neutral|exact argsuccess]. }
  induction args using rev_ind; intro selected_term.
  - apply (short_fix_head_fuel Γ ds idx [] narg fn unfolding).
    destruct narg; reflexivity.
  - assert (prefix : forall a, nth_error args narg = Some a -> a.(aa_arg) = t).
    { intros a selected. apply (selected_term a).
      rw nth_error_app1; [exact (nth_error_Some_length selected)|exact selected]. }
    specialize (IHargs prefix).
    assert (normal : whnf Σ Γ (mkApps (tFix ds idx) args)).
    { apply dn_whnf_ne. destruct (nth_error args narg) as [a|] eqn:selected.
      - apply (dn_whne_fix_stuck Σ Γ ds idx args narg fn t unfolding).
        + rw nth_error_map selected. exact (f_equal Some (prefix a eq_refl)).
        + exact neutral.
      - apply (dn_whne_fix_short Σ Γ ds idx args narg fn unfolding).
        now rw nth_error_map selected. }
    assert (dispatch : {fuel : nat & forall more, fuel <= more ->
      normalize_fix_head (run_normalization wfΣ guards more) Γ ds idx (args ++ [x]) <> None}).
    { exists argfuel. intros more enough.
      destruct (nth_error (args ++ [x]) narg) as [a|] eqn:selected.
      - pose proof (selected_term a eq_refl) as same.
        pose proof (run_normalization_extends wfΣ guards argfuel more enough
          (task_head Γ t) arg argsuccess) as success.
        destruct same.
        exact (stuck_fix_head_success (run_normalization wfΣ guards more)
          Γ ds idx (args ++ [x]) narg fn a arg unfolding selected neutral success endpoint).
      - exact (short_fix_head_success _ Γ ds idx (args ++ [x]) narg fn unfolding selected). }
    rw mkApps_app. destruct x. cbn [mkApps mkApp].
    apply fix_application_head_fuel_from_dispatch; [exact normal|exact dispatch|exact IHargs].
Defined.

Lemma stuck_fix_head_fuel Γ ds idx args narg fn t :
  unfold_fix ds idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = Some t ->
  whne Σ Γ t -> query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)).
Proof.
  intros unfolding selected neutral bound.
  apply (neutral_argument_fix_head_fuel Γ ds idx args narg fn t unfolding neutral bound).
  intros a same. rw nth_error_map same in selected. now injection selected.
Defined.

Lemma reduced_lambda_application_head_fuel_nonlambda
    Γ na sa sb A B f a na' sa' sb' A' B' b :
  direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f a) = None ->
  whred Σ Γ f (tLambda na' sa' sb' A' B' b) ->
  query_fuel_bound wfΣ guards (task_head Γ f) ->
  query_fuel_bound wfΣ guards (task_head Γ (b{0 := a})) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)).
Proof.
  intros initial red [ffuel [head fsuccess]] [bfuel [result bsuccess]].
  pose (fuel := Nat.max ffuel bfuel).
  assert (fsuccess' : run_normalization wfΣ guards fuel (task_head Γ f) = Some head).
  { exact (run_normalization_extends wfΣ guards ffuel fuel
      (Nat.le_max_l _ _) _ _ fsuccess). }
  assert (bsuccess' : run_normalization wfΣ guards fuel
      (task_head Γ (b{0 := a})) = Some result).
  { exact (run_normalization_extends wfΣ guards bfuel fuel
      (Nat.le_max_r _ _) _ _ bsuccess). }
  assert (endpoint : head.(head_term) = tLambda na' sa' sb' A' B' b).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_lambda|exact fsuccess]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B f a) <> None).
  unfold normalize_head. rw initial.
  unfold normalize_application_head, normalize_application_endpoint. rw fsuccess'.
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v. cbn [direct_head_step].
  apply option_map_not_none. unfold continue_step. rw bsuccess'. discriminate.
Defined.

Lemma reduced_lambda_application_head_fuel
    Γ na sa sb A B f a na' sa' sb' A' B' b :
  whred Σ Γ f (tLambda na' sa' sb' A' B' b) ->
  query_fuel_bound wfΣ guards (task_head Γ f) ->
  query_fuel_bound wfΣ guards (task_head Γ (b{0 := a})) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)).
Proof.
  intros red fbound bbound.
  destruct f; try solve [eapply reduced_lambda_application_head_fuel_nonlambda;
    [reflexivity|exact red|exact fbound|exact bbound]].
  pose proof (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
    red (dn_whnf_lambda Σ Γ _ _ _ _ _ _)
    (dn_red_refl Σ Γ _) (dn_whnf_lambda Σ Γ _ _ _ _ _ _)) as same.
  injection same as same_na same_sa same_sb same_A same_B same_b.
  subst. exact (beta_head_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ bbound).
Defined.

Lemma reduced_neutral_projection_head_fuel Γ p u params s c v :
  whred Σ Γ c v -> whne Σ Γ v ->
  query_fuel_bound wfΣ guards (task_head Γ c) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)).
Proof.
  intros red neutral [fuel [head success]].
  assert (endpoint : head.(head_term) = v).
  { eapply run_normalization_head_endpoint;
      [exact red|exact (dn_whnf_ne Σ Γ v neutral)|exact success]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tProj p u params s c) <> None).
  unfold normalize_head. cbn [direct_head_step].
  unfold normalize_projection_head, normalize_projection_endpoint. rw success.
  destruct head as [v' reduction normal cache]. cbn [head_term head_reduction head_normal head_source_neutral]
    in endpoint |- *. subst v'.
  pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ v neutral)
    as notvalue.
  destruct v; try discriminate notvalue.
  all: cbn beta iota zeta.
  all: unfold normalize_projection_other.
  all: lazymatch type of neutral with whne _ _ ?term =>
    destruct (neutral_head_complete Γ term normal neutral)
      as [witness present]; rw present; discriminate
  end.
Defined.

Lemma reduced_constructor_projection_head_fuel Γ p u params s c u' args arg :
  whred Σ Γ c (tConstruct p.(proj_ind) 0 u' args) ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  query_fuel_bound wfΣ guards (task_head Γ c) ->
  query_fuel_bound wfΣ guards (task_head Γ arg) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)).
Proof.
  intros red selected instances [cfuel [head csuccess]] [afuel [result asuccess]].
  pose (fuel := Nat.max cfuel afuel).
  assert (csuccess' : run_normalization wfΣ guards fuel (task_head Γ c) = Some head).
  { exact (run_normalization_extends wfΣ guards cfuel fuel
      (Nat.le_max_l _ _) _ _ csuccess). }
  assert (asuccess' : run_normalization wfΣ guards fuel (task_head Γ arg) = Some result).
  { exact (run_normalization_extends wfΣ guards afuel fuel
      (Nat.le_max_r _ _) _ _ asuccess). }
  assert (endpoint : head.(head_term) = tConstruct p.(proj_ind) 0 u' args).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_construct|exact csuccess]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tProj p u params s c) <> None).
  unfold normalize_head. cbn [direct_head_step].
  unfold normalize_projection_head, normalize_projection_endpoint. rw csuccess'.
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v. cbn beta iota zeta.
  apply option_map_not_none.
  destruct (Classes.eq_dec p.(proj_ind) p.(proj_ind)) as [same|different];
    [|contradiction different; reflexivity].
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error args (p.(proj_npars) + p.(proj_arg))) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some arg);
      [exact selected|intro evidence]
    end
  end.
  cbn beta iota zeta.
  apply verified_not_none; [exact instances|intro equal].
  unfold continue_step. rw asuccess'. discriminate.
Defined.

Lemma constructor_projection_head_fuel Γ p u params s u' args arg :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  query_fuel_bound wfΣ guards (task_head Γ arg) ->
  query_fuel_bound wfΣ guards
    (task_head Γ (tProj p u params s (tConstruct p.(proj_ind) 0 u' args))).
Proof.
  intros selected instances bound.
  eapply reduced_constructor_projection_head_fuel;
    [apply dn_red_refl|exact selected|exact instances| |exact bound].
  apply value_head_fuel. reflexivity.
Defined.

Lemma cofix_projection_other_success (worker : normalization_worker (Σ := Σ))
    Γ p u params s ds idx args narg fn (normal : whnf Σ Γ (mkApps (tCoFix ds idx) args)) :
  unfold_cofix ds idx = Some (narg, fn) ->
  worker (task_head Γ (tProj p u params s (mkApps fn args))) <> None ->
  normalize_projection_other worker Γ p u params s (mkApps (tCoFix ds idx) args) normal <> None.
Proof.
  intros unfolding bound. unfold normalize_projection_other.
  destruct (neutral_head Γ (mkApps (tCoFix ds idx) args) normal) as [neutral|];
    [exfalso; exact (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix Γ ds idx args neutral)|].
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (decompose_app (mkApps (tCoFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := (tCoFix ds idx, args));
      [apply decompose_app_mkApps; reflexivity|intro evidence]
    end
  end.
  cbn beta iota zeta.
  apply (transport_option_not_none (fun c => computed_head Γ (tProj p u params s c))).
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_cofix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding|intro evidence']
    end
  end.
  cbn beta iota zeta. unfold continue_step.
  destruct (worker (task_head Γ (tProj p u params s (mkApps fn args))));
    [discriminate|exfalso; exact (bound eq_refl)].
Qed.

Lemma cofix_projection_endpoint_other (worker : normalization_worker (Σ := Σ))
    Γ p u params s ds idx args (normal : whnf Σ Γ (mkApps (tCoFix ds idx) args)) :
  normalize_projection_endpoint worker Γ p u params s (mkApps (tCoFix ds idx) args) normal =
  normalize_projection_other worker Γ p u params s (mkApps (tCoFix ds idx) args) normal.
Proof.
  remember (mkApps (tCoFix ds idx) args) as c eqn:same.
  destruct c; try reflexivity.
  exfalso. apply (f_equal PCUICAstUtils.head) in same.
  rw head_mkApps in same. discriminate same.
Qed.

Lemma cofix_projection_head_fuel Γ p u params s ds idx args narg fn :
  unfold_cofix ds idx = Some (narg, fn) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s (mkApps fn args))) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s (mkApps (tCoFix ds idx) args))).
Proof.
  intros unfolding [fuel [result success]].
  destruct (cofix_head_fuel Γ ds idx args) as [cfuel [head csuccess]].
  pose (later := Nat.max fuel cfuel).
  assert (csuccess' : run_normalization wfΣ guards later
      (task_head Γ (mkApps (tCoFix ds idx) args)) = Some head).
  { exact (run_normalization_extends wfΣ guards cfuel later
      (Nat.le_max_r _ _) _ _ csuccess). }
  assert (success' : run_normalization wfΣ guards later
      (task_head Γ (tProj p u params s (mkApps fn args))) = Some result).
  { exact (run_normalization_extends wfΣ guards fuel later
      (Nat.le_max_l _ _) _ _ success). }
  assert (endpoint : head.(head_term) = mkApps (tCoFix ds idx) args).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|apply dn_whnf_cofix_app|exact csuccess]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S later)).
  change (normalize_head (run_normalization wfΣ guards later) Γ
    (tProj p u params s (mkApps (tCoFix ds idx) args)) <> None).
  unfold normalize_head. cbn [direct_head_step].
  unfold normalize_projection_head. rw csuccess'. apply option_map_not_none.
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v. rw cofix_projection_endpoint_other.
  eapply cofix_projection_other_success; [exact unfolding|].
  rw success'. discriminate.
Defined.

Lemma checked_case_constraints_complete ci p md id
    (constraints : normal_case_constraints Σ ci p p.(psort) md id) :
  {result & checked_case_constraints (Σ := Σ) ci p md id = Some result}.
Proof.
  assert (shape : TemplateBidirectional.case_annotation_constraints (Σ := Σ)
    ci p p.(psort) md id p.(pindices)).
  { destruct constraints. constructor; assumption || reflexivity. }
  destruct (check_case_shape_complete shape) as [checked success].
  unfold checked_case_constraints. rw success. destruct checked.
  eexists. reflexivity.
Defined.

Lemma checked_irrelevant_case_complete Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) declared constraints irrelevant :
  {result & checked_irrelevant_case (Σ := Σ) Γ ci p c brs data.(ic_mdecl) data.(ic_idecl)
    declared constraints irrelevant = Some result}.
Proof.
  assert (elimination : data.(ic_idecl).(ind_kelim) = IntoAny).
  { pose proof (ic_elimination data (Sort.type0)) as permits.
    destruct data.(ic_idecl).(ind_kelim);
      cbn [is_allowed_elimination Sort.type0 Sort.is_sprop Sort.is_propositional] in permits;
      try discriminate permits; reflexivity. }
  destruct data as [md id cd br declaration relevance allowed constructors branches shape names].
  cbn [ic_mdecl ic_idecl] in declared, constraints, irrelevant, elimination |- *.
  subst brs.
  assert (complete : checked_irrelevant_case (Σ := Σ) Γ ci p c [br] md id
    declared constraints irrelevant <> None).
  { unfold checked_irrelevant_case.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern id.(ind_ctors) at 1 in F in
      lazymatch abstracted with ?fn ?input =>
        eapply observed_not_none with (next := fn) (observed := [cd]);
        [exact constructors|intro evidence]
      end
    end.
    cbn beta iota zeta.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern id.(ind_kelim) at 1 in F in
      lazymatch abstracted with ?fn ?input =>
        eapply observed_not_none with (next := fn) (observed := IntoAny);
        [exact elimination|intro evidence']
      end
    end.
    cbn beta iota zeta.
    destruct (TemplateAnnotationSearch.context_names_dec br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd)) as [valid|invalid];
      [discriminate|contradiction invalid]. }
  destruct (checked_irrelevant_case (Σ := Σ) Γ ci p c [br] md id declared constraints irrelevant)
    as [result|] eqn:success; [exists result; reflexivity|contradiction complete; reflexivity].
Defined.

Lemma irrelevant_case_head_success (worker : normalization_worker (Σ := Σ))
    Γ ci p c brs (data : irrelevant_case_data Σ Γ ci p c brs) :
  (forall actual, normalize_irrelevant_case_head worker Γ ci p c brs actual <> None) ->
  normalize_case_head worker Γ ci p c brs <> None.
Proof.
  intro complete.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (data.(ic_mdecl), data.(ic_idecl))).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) data.(ic_declared)). }
  unfold normalize_case_head.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some (data.(ic_mdecl), data.(ic_idecl)));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern data.(ic_idecl).(ind_relevance) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Irrelevant);
      [exact data.(ic_relevance)|intro evidence']
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern data.(ic_idecl).(ind_ctors) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := [data.(ic_cdecl)]);
      [exact data.(ic_one_constructor)|intro evidence'']
    end
  end.
  cbn beta iota zeta.
  destruct (checked_case_constraints_complete ci p data.(ic_mdecl) data.(ic_idecl)
    data.(ic_constraints)) as [constraints present].
  rw present.
  lazymatch goal with |- context [checked_irrelevant_case _ _ _ _ _ _ _ ?declared ?constraints' ?irrelevant] =>
    destruct (checked_irrelevant_case_complete Γ ci p c brs data declared constraints' irrelevant)
      as [actual available]; rw available
  end.
  apply complete.
Qed.

Lemma run_type_success_transport fuel Γ A n s (cert : deep_type Σ Γ A n s) Γ' A' :
  Γ = Γ' -> A = A' ->
  run_normalization wfΣ guards fuel (task_type Γ A s) = Some (existT _ n cert) ->
  {cert' : deep_type Σ Γ' A' n s &
    run_normalization wfΣ guards fuel (task_type Γ' A' s) = Some (existT _ n cert')}.
Proof. intros <- <- success. exists cert. exact success. Defined.

Definition optional_head_fuel_bound (enabled : bool) Γ t : Type :=
  if enabled then query_fuel_bound wfΣ guards (task_head Γ t) else unit.

Lemma optional_head_fuel Γ t enabled : optional_head_fuel_bound enabled Γ t ->
  {fuel : nat & enabled = true -> run_normalization wfΣ guards fuel (task_head Γ t) <> None}.
Proof.
  destruct enabled; cbn [optional_head_fuel_bound].
  - intros [fuel [result success]]. exists fuel. intro enabled. rw success. discriminate.
  - intro empty. exists 0. intro impossible. discriminate impossible.
Defined.

Lemma irrelevant_case_head_fuel Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : deep_type Σ (ic_context data) (ic_left data) nl p.(psort))
    (right : deep_type Σ (ic_context data) (ic_right data) nr p.(psort)) :
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_left data) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_right data) p.(psort)) ->
  optional_head_fuel_bound (normal_form_eqb Σ nl nr) Γ (ic_reduct data) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)).
Proof.
  intros [lfuel [[ml hl] lsuccess]] [rfuel [[mr hr] rsuccess]] tail.
  destruct (optional_head_fuel Γ (ic_reduct data) _ tail) as [tfuel tsuccess].
  pose (fuel := (lfuel + rfuel + tfuel)%nat).
  assert (lsuccess' : run_normalization wfΣ guards fuel
      (task_type (ic_context data) (ic_left data) p.(psort)) = Some (existT _ ml hl)).
  { exact (run_normalization_extends wfΣ guards lfuel fuel
      ltac:(unfold fuel; lia) _ _ lsuccess). }
  assert (rsuccess' : run_normalization wfΣ guards fuel
      (task_type (ic_context data) (ic_right data) p.(psort)) = Some (existT _ mr hr)).
  { exact (run_normalization_extends wfΣ guards rfuel fuel
      ltac:(unfold fuel; lia) _ _ rsuccess). }
  assert (comparison : normal_form_eqb Σ ml mr = normal_form_eqb Σ nl nr).
  { symmetry. apply normal_form_eqb_compat;
      [exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ left hl).1
      |exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ right hr).1]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel) Γ (tCase ci p c brs) <> None).
  unfold normalize_head. cbn [direct_head_step]. apply (irrelevant_case_head_success _ Γ ci p c brs data).
  intro actual.
  destruct (run_type_success_transport fuel _ _ _ _ hl _ _
    (PCUICDeepNormalDeterminism.ic_context_unique wfΣ data actual)
    (PCUICDeepNormalDeterminism.ic_left_unique wfΣ data actual) lsuccess') as [hal left_actual].
  destruct (run_type_success_transport fuel _ _ _ _ hr _ _
    (PCUICDeepNormalDeterminism.ic_context_unique wfΣ data actual)
    (PCUICDeepNormalDeterminism.ic_right_unique wfΣ data actual) rsuccess') as [har right_actual].
  unfold normalize_irrelevant_case_head. rw left_actual right_actual.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (normal_form_eqb Σ ml mr) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := normal_form_eqb Σ nl nr);
      [exact comparison|intro evidence]
    end
  end.
  destruct (normal_form_eqb Σ nl nr) eqn:enabled; cbn beta iota zeta; [|discriminate].
  unfold continue_step.
  assert (target : run_normalization wfΣ guards fuel (task_head Γ (ic_reduct actual)) <> None).
  { rw -(PCUICDeepNormalDeterminism.ic_reduct_unique wfΣ data actual).
    eapply option_success_transfer.
    - intros result success.
      rw (run_normalization_extends wfΣ guards tfuel fuel
        ltac:(unfold fuel; lia) _ _ success). discriminate.
    - exact (tsuccess eq_refl). }
  destruct (run_normalization wfΣ guards fuel (task_head Γ (ic_reduct actual)));
    [discriminate|exfalso; exact (target eq_refl)].
Defined.

Lemma iota_irrelevant_head_fuel Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : deep_type Σ (ic_context data) (ic_left data) nl p.(psort))
    (right : deep_type Σ (ic_context data) (ic_right data) nr p.(psort)) :
  normal_form_eqb Σ nl nr = true ->
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_left data) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_right data) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_head Γ (ic_reduct data)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)).
Proof.
  intros equal lbound rbound target.
  eapply irrelevant_case_head_fuel; [exact left|exact right|exact lbound|exact rbound|].
  unfold optional_head_fuel_bound. rw equal. exact target.
Defined.

Lemma neutral_irrelevant_case_head_fuel Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : deep_type Σ (ic_context data) (ic_left data) nl p.(psort))
    (right : deep_type Σ (ic_context data) (ic_right data) nr p.(psort)) :
  normal_form_eqb Σ nl nr = false ->
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_left data) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_right data) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)).
Proof.
  intros different lbound rbound.
  eapply irrelevant_case_head_fuel; [exact left|exact right|exact lbound|exact rbound|].
  unfold optional_head_fuel_bound. rw different. exact tt.
Defined.

Lemma relevant_case_head_success (worker : normalization_worker (Σ := Σ))
    Γ ci p c brs md id (declared : declared_inductive Σ ci.(ci_ind) md id)
    (relevance : id.(ind_relevance) = Relevant) (head : computed_head Γ c) :
  worker (task_head Γ c) = Some head ->
  (forall declared' relevance', normalize_case_endpoint worker Γ ci p
    head.(head_term) brs md id declared' relevance' head.(head_normal) <> None) ->
  normalize_case_head worker Γ ci p c brs <> None.
Proof.
  intros success complete.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (md, id)).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  unfold normalize_case_head.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some (md, id));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern id.(ind_relevance) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Relevant);
      [exact relevance|intro evidence']
    end
  end.
  cbn beta iota zeta. rw success. apply option_map_not_none. apply complete.
Qed.

Definition relevant_case_head_data fuel Γ ci p c brs md id : Type :=
  {head : computed_head Γ c &
    {declared : declared_inductive Σ ci.(ci_ind) md id &
      {relevance : id.(ind_relevance) = Relevant &
        (run_normalization wfΣ guards fuel (task_head Γ c) = Some head) *
        (normalize_case_endpoint (run_normalization wfΣ guards fuel) Γ ci p
          head.(head_term) brs md id declared relevance head.(head_normal) <> None)}}}.

Lemma relevant_case_head_input Γ ci p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)) ->
  {fuel : nat & relevant_case_head_data fuel Γ ci p c brs md id}.
Proof.
  intros declared relevance [fuel [result success]].
  destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel) Γ (tCase ci p c brs) = Some result) in success.
  unfold normalize_head in success. cbn [direct_head_step] in success.
  unfold normalize_case_head in success.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (md, id)).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  lazymatch type of success with ?F ?witness = Some ?output =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_success_implies with (next := fn) (observed := Some (md, id));
      [exact lookup| |exact success]
    end
  end.
  intros evidence succeeds. cbn beta iota zeta in succeeds.
  lazymatch type of succeeds with ?F ?witness = Some ?output =>
    let abstracted := eval pattern id.(ind_relevance) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_success_implies with (next := fn) (observed := Relevant);
      [exact relevance| |exact succeeds]
    end
  end.
  intros evidence' succeeds'. cbn beta iota zeta in succeeds'.
  destruct (run_normalization wfΣ guards fuel (task_head Γ c)) as [head|] eqn:present;
    [|discriminate succeeds'].
  unfold relevant_case_head_data.
  lazymatch type of succeeds' with
  | option_map _ (normalize_case_endpoint _ _ _ _ _ _ _ _ ?declaration ?rel _) = Some _ =>
    exists fuel, head, declaration, rel
  end.
  split; [exact present|].
  intro absent. rw absent in succeeds'. discriminate succeeds'.
Defined.

Lemma constructor_case_endpoint_success (worker : normalization_worker (Σ := Σ))
    Γ ci k u args p brs br md id declared relevance
    (normal : whnf Σ Γ (tConstruct ci.(ci_ind) k u args)) :
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true ->
  worker (task_head Γ (iota_red ci.(ci_npar) p args br)) <> None ->
  normalize_case_endpoint worker Γ ci p (tConstruct ci.(ci_ind) k u args)
    brs md id declared relevance normal <> None.
Proof.
  intros selected length instances bound. cbn [normalize_case_endpoint].
  destruct (Classes.eq_dec ci.(ci_ind) ci.(ci_ind)) as [same|different];
    [|contradiction different; reflexivity].
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error brs k) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some br);
      [exact selected|intro evidence]
    end
  end.
  cbn beta iota zeta.
  destruct (Nat.eq_dec #|args| (ci.(ci_npar) + context_assumptions br.(bcontext))) as [valid|invalid];
    [|contradiction invalid].
  apply verified_not_none; [exact instances|intro equal].
  unfold continue_step. destruct (worker (task_head Γ (iota_red ci.(ci_npar) p args br)));
    [discriminate|exfalso; exact (bound eq_refl)].
Qed.

Lemma iota_head_fuel Γ ci k u args p brs br md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true ->
  query_fuel_bound wfΣ guards (task_head Γ (iota_red ci.(ci_npar) p args br)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)).
Proof.
  intros declared relevance selected length instances [fuel [result success]].
  destruct (value_head_fuel Γ (tConstruct ci.(ci_ind) k u args) eq_refl)
    as [cfuel [head csuccess]].
  pose (later := Nat.max fuel cfuel).
  assert (csuccess' : run_normalization wfΣ guards later
      (task_head Γ (tConstruct ci.(ci_ind) k u args)) = Some head).
  { exact (run_normalization_extends wfΣ guards cfuel later
      (Nat.le_max_r _ _) _ _ csuccess). }
  assert (success' : run_normalization wfΣ guards later
      (task_head Γ (iota_red ci.(ci_npar) p args br)) = Some result).
  { exact (run_normalization_extends wfΣ guards fuel later
      (Nat.le_max_l _ _) _ _ success). }
  assert (endpoint : head.(head_term) = tConstruct ci.(ci_ind) k u args).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|apply dn_whnf_construct|exact csuccess]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S later)).
  change (normalize_head (run_normalization wfΣ guards later) Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) <> None).
  unfold normalize_head. cbn [direct_head_step].
  eapply relevant_case_head_success; [exact declared|exact relevance|exact csuccess'|].
  intros declared' relevance'. destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *. subst v.
  eapply constructor_case_endpoint_success;
    [exact selected|exact length|exact instances|].
  rw success'. discriminate.
Defined.

Lemma cofix_case_other_success (worker : normalization_worker (Σ := Σ))
    Γ ci p ds idx args narg fn brs md id declared relevance
    (normal : whnf Σ Γ (mkApps (tCoFix ds idx) args)) :
  unfold_cofix ds idx = Some (narg, fn) ->
  worker (task_head Γ (tCase ci p (mkApps fn args) brs)) <> None ->
  normalize_case_other worker Γ ci p (mkApps (tCoFix ds idx) args) brs
    md id declared relevance normal <> None.
Proof.
  intros unfolding bound. unfold normalize_case_other.
  destruct (neutral_head Γ (mkApps (tCoFix ds idx) args) normal) as [neutral|];
    [exfalso; exact (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix Γ ds idx args neutral)|].
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (decompose_app (mkApps (tCoFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := (tCoFix ds idx, args));
      [apply decompose_app_mkApps; reflexivity|intro evidence]
    end
  end.
  cbn beta iota zeta.
  apply (transport_option_not_none (fun c => computed_head Γ (tCase ci p c brs))).
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (unfold_cofix ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (narg, fn));
      [exact unfolding|intro evidence']
    end
  end.
  cbn beta iota zeta. unfold continue_step.
  destruct (worker (task_head Γ (tCase ci p (mkApps fn args) brs)));
    [discriminate|exfalso; exact (bound eq_refl)].
Qed.

Lemma cofix_case_endpoint_other (worker : normalization_worker (Σ := Σ))
    Γ ci p ds idx args brs md id declared relevance
    (normal : whnf Σ Γ (mkApps (tCoFix ds idx) args)) :
  normalize_case_endpoint worker Γ ci p (mkApps (tCoFix ds idx) args) brs
    md id declared relevance normal =
  normalize_case_other worker Γ ci p (mkApps (tCoFix ds idx) args) brs
    md id declared relevance normal.
Proof.
  remember (mkApps (tCoFix ds idx) args) as c eqn:same.
  destruct c; try reflexivity.
  exfalso. apply (f_equal PCUICAstUtils.head) in same.
  rw head_mkApps in same. discriminate same.
Qed.

Lemma cofix_case_head_fuel Γ ci p ds idx args narg fn brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  unfold_cofix ds idx = Some (narg, fn) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p (mkApps fn args) brs)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p (mkApps (tCoFix ds idx) args) brs)).
Proof.
  intros declared relevance unfolding [fuel [result success]].
  destruct (cofix_head_fuel Γ ds idx args) as [cfuel [head csuccess]].
  pose (later := Nat.max fuel cfuel).
  assert (csuccess' : run_normalization wfΣ guards later
      (task_head Γ (mkApps (tCoFix ds idx) args)) = Some head).
  { exact (run_normalization_extends wfΣ guards cfuel later
      (Nat.le_max_r _ _) _ _ csuccess). }
  assert (success' : run_normalization wfΣ guards later
      (task_head Γ (tCase ci p (mkApps fn args) brs)) = Some result).
  { exact (run_normalization_extends wfΣ guards fuel later
      (Nat.le_max_l _ _) _ _ success). }
  assert (endpoint : head.(head_term) = mkApps (tCoFix ds idx) args).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|apply dn_whnf_cofix_app|exact csuccess]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S later)).
  change (normalize_head (run_normalization wfΣ guards later) Γ
    (tCase ci p (mkApps (tCoFix ds idx) args) brs) <> None).
  unfold normalize_head. cbn [direct_head_step].
  eapply relevant_case_head_success; [exact declared|exact relevance|exact csuccess'|].
  intros declared' relevance'. destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *. subst v.
  rw cofix_case_endpoint_other.
  eapply cofix_case_other_success; [exact unfolding|].
  rw success'. discriminate.
Defined.

(** An irrelevant case with no constructors and no branches never inspects
    its scrutinee or requests any recursive normalization. *)
Lemma empty_irrelevant_case_head_fuel Γ ci p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Irrelevant ->
  id.(ind_ctors) = [] -> brs = [] ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)).
Proof.
  intros declared relevance empty branches. subst brs.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (md, id)).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  apply (query_fuel_bound_of_success wfΣ guards _ 1).
  change (normalize_head (run_normalization wfΣ guards 0) Γ (tCase ci p c []) <> None).
  unfold normalize_head. cbn [direct_head_step]. unfold normalize_case_head.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some (md, id));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern id.(ind_relevance) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Irrelevant);
      [exact relevance|intro evidence']
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern id.(ind_ctors) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := []);
      [exact empty|intro evidence'']
    end
  end.
  discriminate.
Defined.

Lemma neutral_case_endpoint_success (worker : normalization_worker (Σ := Σ))
    Γ ci p c brs md id declared relevance (normal : whnf Σ Γ c) :
  whne Σ Γ c ->
  normalize_case_endpoint worker Γ ci p c brs md id declared relevance normal <> None.
Proof.
  intro neutral.
  pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ c neutral) as notvalue.
  destruct c; try discriminate notvalue.
  all: cbn [normalize_case_endpoint].
  all: unfold normalize_case_other.
  all: lazymatch type of neutral with whne _ _ ?term =>
    destruct (neutral_head_complete Γ term normal neutral) as [witness present];
    rw present; discriminate
  end.
Qed.

Lemma neutral_case_head_fuel Γ ci p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  whne Σ Γ c -> query_fuel_bound wfΣ guards (task_head Γ c) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)).
Proof.
  intros declared relevance neutral [fuel [head success]].
  assert (endpoint : head.(head_term) = c).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|apply dn_whnf_ne; exact neutral|exact success]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_head (run_normalization wfΣ guards fuel) Γ (tCase ci p c brs) <> None).
  unfold normalize_head. cbn [direct_head_step].
  eapply relevant_case_head_success; [exact declared|exact relevance|exact success|].
  intros declared' relevance'. destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *. subst v.
  apply neutral_case_endpoint_success. exact neutral.
Defined.

Lemma neutral_projection_head_fuel Γ p u params s c :
  whne Σ Γ c ->
  query_fuel_bound wfΣ guards (task_head Γ c) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)).
Proof. exact (reduced_neutral_projection_head_fuel Γ p u params s c c
  (dn_red_refl Σ Γ c)). Defined.

(** Successful compound-head computations expose the fuel used for their
    subterms. These bounds can feed the induction hypothesis for congruence. *)
Lemma projection_scrutinee_head_fuel Γ p u params s c :
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)) ->
  query_fuel_bound wfΣ guards (task_head Γ c).
Proof.
  intros [fuel [result success]]. destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tProj p u params s c) = Some result) in success.
  unfold normalize_head in success. cbn [direct_head_step] in success.
  unfold normalize_projection_head, normalize_projection_endpoint in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ c)) as [head|] eqn:present;
    [|discriminate success].
  exists fuel, head. exact present.
Defined.

Lemma minimal_fix_head_input Γ ds idx pre a narg fn :
  unfold_fix ds idx = Some (narg, fn) -> #|pre| = narg ->
  isSortRel a.(aa_sdom) Relevant ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) (pre ++ [a]))) ->
  {fuel : nat & {arg : computed_head Γ a.(aa_arg) &
    (run_normalization wfΣ guards fuel (task_head Γ a.(aa_arg)) = Some arg) *
    fix_head_outcome (run_normalization wfΣ guards fuel) Γ fn
      (pre ++ [updated_fix_argument a arg.(head_term)])
      (updated_fix_argument a arg.(head_term))}}.
Proof.
  intros unfolding prelength relevant bound.
  destruct a as [na sa sb A B t].
  rw mkApps_app in bound. cbn [mkApps mkApp] in bound.
  destruct bound as [fuel [result success]].
  destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel) Γ
    (tApp na sa sb A B (mkApps (tFix ds idx) pre) t) = Some result) in success.
  assert (initial : direct_head_step (Σ := Σ) Γ
    (tApp na sa sb A B (mkApps (tFix ds idx) pre) t) = None).
  { remember (mkApps (tFix ds idx) pre) as f eqn:same.
    destruct f; try reflexivity.
    exfalso. apply (f_equal PCUICAstUtils.head) in same.
    rw head_mkApps in same. discriminate same. }
  unfold normalize_head in success. rw initial in success.
  unfold normalize_application_head in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ (mkApps (tFix ds idx) pre)))
    as [head|] eqn:present; [|discriminate success].
  assert (absent : nth_error (map aa_arg pre) narg = None).
  { apply nth_error_None. rw length_map prelength. lia. }
  assert (endpoint : head.(head_term) = mkApps (tFix ds idx) pre).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|apply dn_whnf_ne;
        exact (dn_whne_fix_short Σ Γ ds idx pre narg fn unfolding absent)|exact present]. }
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint, success.
  subst v. unfold normalize_application_endpoint in success. rw initial in success.
  lazymatch type of success with option_map ?mapper (?F ?witness) = Some ?output =>
    let abstracted := eval pattern (isFixApp (mkApps (tFix ds idx) pre)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_success_implies with
        (next := fun x evidence => option_map mapper (fn0 x evidence))
        (input := isFixApp (mkApps (tFix ds idx) pre)) (observed := true);
      [unfold isFixApp; rw head_mkApps; reflexivity| |exact success]
    end
  end.
  intros evidence continued. cbn beta iota zeta in continued.
  assert (dispatch : normalize_fix_head (run_normalization wfΣ guards fuel) Γ ds idx
    (pre ++ [mk_app_annot na sa sb A B t]) <> None).
  { apply recursive_fix_head_input.
    rw mkApps_app. cbn [mkApps mkApp].
    lazymatch type of continued with option_map ?mapper ?input0 = Some _ =>
      apply (option_map_not_none_inverse mapper input0); rw continued; discriminate
    end. }
  assert (selected : nth_error (pre ++ [mk_app_annot na sa sb A B t]) narg =
    Some (mk_app_annot na sa sb A B t)).
  { rw nth_error_app2; [lia|]. rw prelength Nat.sub_diag. reflexivity. }
  destruct (fix_dispatch_input (run_normalization wfΣ guards fuel) Γ ds idx
    (pre ++ [mk_app_annot na sa sb A B t]) narg fn _ unfolding selected relevant dispatch)
    as [arg [query outcome]].
  assert (first : firstn narg (pre ++ [mk_app_annot na sa sb A B t]) = pre).
  { apply firstn_app_left. symmetry. exact prelength. }
  assert (rest : skipn (S narg) (pre ++ [mk_app_annot na sa sb A B t]) = []).
  { apply skipn_all2. rw length_app prelength. cbn. lia. }
  rw first rest in outcome.
  exists fuel, arg. split; [exact query|exact outcome].
Defined.

Lemma minimal_fix_argument_congruence_head_fuel Γ ds idx pre a a' narg fn :
  unfold_fix ds idx = Some (narg, fn) -> #|pre| = narg ->
  isSortRel a.(aa_sdom) Relevant -> whred Σ Γ a.(aa_arg) a' ->
  (query_fuel_bound wfΣ guards (task_head Γ a') ->
    query_fuel_bound wfΣ guards (task_head Γ a.(aa_arg))) ->
  query_fuel_bound wfΣ guards
    (task_head Γ (mkApps (tFix ds idx) (pre ++ [updated_fix_argument a a']))) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) (pre ++ [a]))).
Proof.
  intros unfolding prelength relevant red backward bound.
  destruct (minimal_fix_head_input Γ ds idx pre (updated_fix_argument a a') narg fn
    unfolding prelength relevant bound) as [fuel [arg' [arg_success outcome]]].
  destruct (backward (existT _ fuel (existT _ arg' arg_success)))
    as [argfuel [arg success]].
  assert (endpoint : arg.(head_term) = arg'.(head_term)).
  { exact (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
      arg.(head_reduction) arg.(head_normal)
      (PCUICDeepNormalDeterminism.whred_trans red arg'.(head_reduction)) arg'.(head_normal)). }
  assert (dispatch : {base : nat & forall more, base <= more ->
    normalize_fix_head (run_normalization wfΣ guards more) Γ ds idx (pre ++ [a]) <> None}).
  { exists (fuel + argfuel)%nat. intros more enough.
    pose proof (run_normalization_extends wfΣ guards argfuel more ltac:(lia)
      _ _ success) as argument.
    pose proof (fix_head_outcome_extends (run_normalization wfΣ guards fuel)
      (run_normalization wfΣ guards more)
      (run_normalization_extends wfΣ guards fuel more ltac:(lia)) _ _ _ _ outcome) as later.
    assert (selected : nth_error (pre ++ [a]) narg = Some a).
    { rw nth_error_app2; [lia|]. rw prelength Nat.sub_diag. reflexivity. }
    apply (fix_dispatch_success (run_normalization wfΣ guards more) Γ ds idx
      (pre ++ [a]) narg fn a arg unfolding selected relevant argument).
    assert (first : firstn narg (pre ++ [a]) = pre).
    { apply firstn_app_left. symmetry. exact prelength. }
    assert (rest : skipn (S narg) (pre ++ [a]) = []).
    { apply skipn_all2. rw length_app prelength. cbn. lia. }
    rw first rest endpoint.
    destruct a. exact later. }
  assert (absent : nth_error (map aa_arg pre) narg = None).
  { apply nth_error_None. rw length_map prelength. lia. }
  pose proof (short_fix_head_fuel Γ ds idx pre narg fn unfolding absent) as prefix.
  rw mkApps_app. destruct a. cbn [mkApps mkApp].
  apply fix_application_head_fuel_from_dispatch; [|exact dispatch|exact prefix].
  apply dn_whnf_ne. exact (dn_whne_fix_short Σ Γ ds idx pre narg fn unfolding absent).
Defined.

Lemma application_function_head_fuel_nonlambda Γ na sa sb A B f a :
  direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f a) = None ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)) ->
  query_fuel_bound wfΣ guards (task_head Γ f).
Proof.
  intros initial [fuel [result success]]. destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B f a) = Some result) in success.
  unfold normalize_head in success. rw initial in success.
  unfold normalize_application_head, normalize_application_endpoint in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ f)) as [head|] eqn:present;
    [|discriminate success].
  exists fuel, head. exact present.
Defined.

Lemma application_function_head_fuel Γ na sa sb A B f a :
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)) ->
  query_fuel_bound wfΣ guards (task_head Γ f).
Proof.
  intro bound. destruct f; try solve
    [eapply application_function_head_fuel_nonlambda; [reflexivity|exact bound]].
  apply value_head_fuel. reflexivity.
Defined.

Lemma beta_reduct_head_fuel Γ na sa sb A B na' sa' sb' A' B' b a :
  query_fuel_bound wfΣ guards
    (task_head Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a)) ->
  query_fuel_bound wfΣ guards (task_head Γ (b{0 := a})).
Proof.
  intros [fuel [result success]]. destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a) = Some result) in success.
  unfold normalize_head in success. cbn [direct_head_step] in success.
  unfold continue_step in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ (b{0 := a})))
    as [head|] eqn:present; [|discriminate success].
  exists fuel, head. exact present.
Defined.

Lemma reduced_lambda_application_reduct_head_fuel_nonlambda
    Γ na sa sb A B f a na' sa' sb' A' B' b :
  direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f a) = None ->
  whred Σ Γ f (tLambda na' sa' sb' A' B' b) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)) ->
  query_fuel_bound wfΣ guards (task_head Γ (b{0 := a})).
Proof.
  intros initial red [fuel [result success]]. destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B f a) = Some result) in success.
  unfold normalize_head in success. rw initial in success.
  unfold normalize_application_head, normalize_application_endpoint in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ f)) as [head|] eqn:present;
    [|discriminate success].
  assert (endpoint : head.(head_term) = tLambda na' sa' sb' A' B' b).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_lambda|exact present]. }
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint, success.
  subst v. cbn [direct_head_step] in success. unfold continue_step in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ (b{0 := a})))
    as [head|] eqn:reduct; [|discriminate success].
  exists fuel, head. exact reduct.
Defined.

Lemma reduced_lambda_application_reduct_head_fuel
    Γ na sa sb A B f a na' sa' sb' A' B' b :
  whred Σ Γ f (tLambda na' sa' sb' A' B' b) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)) ->
  query_fuel_bound wfΣ guards (task_head Γ (b{0 := a})).
Proof.
  intros red bound. destruct f; try solve
    [lazymatch type of red with whred _ _ ?source _ =>
      eapply (reduced_lambda_application_reduct_head_fuel_nonlambda
        Γ na sa sb A B source a na' sa' sb' A' B' b);
      [reflexivity|exact red|exact bound]
    end].
  pose proof (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
    red (dn_whnf_lambda Σ Γ _ _ _ _ _ _)
    (dn_red_refl Σ Γ _) (dn_whnf_lambda Σ Γ _ _ _ _ _ _)) as same.
  injection same as same_na same_sa same_sb same_A same_B same_b.
  subst. exact (beta_reduct_head_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ bound).
Defined.

Lemma application_congruence_head_fuel_nonlambda Γ na sa sb A B f f' a :
  direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f a) = None ->
  direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f' a) = None ->
  whred Σ Γ f f' ->
  (query_fuel_bound wfΣ guards (task_head Γ f') ->
   query_fuel_bound wfΣ guards (task_head Γ f)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f' a)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)).
Proof.
  intros initial initial' red backward [fuel [result success]].
  destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B f' a) = Some result) in success.
  unfold normalize_head in success. rw initial' in success.
  unfold normalize_application_head in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ f')) as [head'|] eqn:present;
    [|discriminate success].
  assert (tail : normalize_application_endpoint (run_normalization wfΣ guards fuel)
    Γ na sa sb A B head'.(head_term) a head'.(head_normal) <> None).
  { intro absent. rw absent in success. discriminate success. }
  destruct (backward (existT _ fuel (existT _ head' present)))
    as [ffuel [head fsuccess]].
  pose (later := Nat.max fuel ffuel).
  assert (fsuccess' : run_normalization wfΣ guards later (task_head Γ f) = Some head).
  { exact (run_normalization_extends wfΣ guards ffuel later
      (Nat.le_max_r _ _) _ _ fsuccess). }
  assert (endpoint : head.(head_term) = head'.(head_term)).
  { exact (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
      head.(head_reduction) head.(head_normal)
      (PCUICDeepNormalDeterminism.whred_trans red head'.(head_reduction)) head'.(head_normal)). }
  assert (tail' : normalize_application_endpoint (run_normalization wfΣ guards later)
    Γ na sa sb A B head'.(head_term) a head'.(head_normal) <> None).
  { eapply option_success_transfer; [|exact tail].
    intros output complete.
    pose proof (normalize_application_endpoint_extends
      (run_normalization wfΣ guards fuel) (run_normalization wfΣ guards later)
      (run_normalization_extends wfΣ guards fuel later (Nat.le_max_l _ _))
      Γ na sa sb A B head'.(head_term) a head'.(head_normal) output complete) as preserved.
    rw preserved. discriminate. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S later)).
  change (normalize_head (run_normalization wfΣ guards later)
    Γ (tApp na sa sb A B f a) <> None).
  unfold normalize_head. rw initial.
  unfold normalize_application_head. rw fsuccess'.
  apply option_map_not_none.
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v.
  exact (application_endpoint_normality _ Γ na sa sb A B head'.(head_term) a
    head'.(head_normal) normal tail').
Defined.

Lemma whred_from_whnf Γ t u : whnf Σ Γ t -> whred Σ Γ t u -> u = t.
Proof.
  intros normal red. depelim red; [reflexivity|].
  exfalso. exact (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ normal red1).
Qed.

(** General application congruence uses only the induction hypothesis for the
    function reduction. Its computed endpoint may have any weak-head shape. *)
Lemma application_congruence_head_fuel Γ na sa sb A B f f' a :
  whred Σ Γ f f' ->
  (query_fuel_bound wfΣ guards (task_head Γ f') ->
   query_fuel_bound wfΣ guards (task_head Γ f)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f' a)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)).
Proof.
  intros red backward bound.
  destruct f; try solve
    [destruct f'; try solve
      [lazymatch type of red with whred _ _ ?source ?target =>
        eapply (application_congruence_head_fuel_nonlambda
          Γ na sa sb A B source target a);
        [reflexivity|reflexivity|exact red|exact backward|exact bound]
      end];
    lazymatch type of red with whred _ _ ?source (tLambda ?name ?sdom ?scod ?dom ?cod ?body) =>
      eapply (reduced_lambda_application_head_fuel
        Γ na sa sb A B source a name sdom scod dom cod body);
      [exact red|apply backward; apply value_head_fuel; reflexivity|];
      exact (beta_reduct_head_fuel Γ na sa sb A B name sdom scod dom cod body a bound)
    end].
  pose proof (whred_from_whnf Γ _ _ (dn_whnf_lambda Σ Γ _ _ _ _ _ _) red) as same.
  subst f'. exact bound.
Defined.

(** Congruence extends through an entire annotated application spine. *)
Lemma application_spine_congruence_head_fuel Γ args f f' :
  whred Σ Γ f f' ->
  (query_fuel_bound wfΣ guards (task_head Γ f') ->
   query_fuel_bound wfΣ guards (task_head Γ f)) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps f' args)) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps f args)).
Proof.
  revert f f'. induction args as [|a args IH]; intros f f' red backward bound.
  - exact (backward bound).
  - destruct a as [na sa sb A B a]. cbn [mkApps mkApp] in bound |- *.
    apply (IH (tApp na sa sb A B f a) (tApp na sa sb A B f' a)).
    + exact (mapped_reduction Γ f f' red (fun x => tApp na sa sb A B x a)
        (fun x y step => dn_step_app Σ Γ na sa sb A B x y a step)).
    + exact (application_congruence_head_fuel Γ na sa sb A B f f' a red backward).
    + exact bound.
Defined.

Lemma fix_argument_congruence_head_fuel Γ ds idx pre a suffix a' narg fn :
  unfold_fix ds idx = Some (narg, fn) -> #|pre| = narg ->
  isSortRel a.(aa_sdom) Relevant -> whred Σ Γ a.(aa_arg) a' ->
  (query_fuel_bound wfΣ guards (task_head Γ a') ->
    query_fuel_bound wfΣ guards (task_head Γ a.(aa_arg))) ->
  query_fuel_bound wfΣ guards
    (task_head Γ (mkApps (tFix ds idx) (pre ++ updated_fix_argument a a' :: suffix))) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) (pre ++ a :: suffix))).
Proof.
  intros unfolding prelength relevant red backward bound.
  assert (spine : forall b, mkApps (tFix ds idx) (pre ++ b :: suffix) =
    mkApps (mkApps (tFix ds idx) (pre ++ [b])) suffix).
  { intro b. rw -mkApps_app -app_assoc. reflexivity. }
  rw spine in bound. rw spine.
  apply (application_spine_congruence_head_fuel Γ suffix
    (mkApps (tFix ds idx) (pre ++ [a]))
    (mkApps (tFix ds idx) (pre ++ [updated_fix_argument a a']))).
  - destruct a as [na sa sb A B t].
    exact (mapped_reduction Γ t a' red
      (fun x => mkApps (tFix ds idx) (pre ++ [mk_app_annot na sa sb A B x]))
      (fun x y step => dn_fix_arg Σ Γ ds idx pre (mk_app_annot na sa sb A B x)
        [] y narg fn unfolding prelength relevant step)).
  - exact (minimal_fix_argument_congruence_head_fuel Γ ds idx pre a a' narg fn
      unfolding prelength relevant red backward).
  - exact bound.
Defined.

Lemma fix_contraction_head_fuel Γ ds idx args narg fn a :
  unfold_fix ds idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps fn args)) ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)).
Proof.
  intros unfolding constructor selected relevant bound.
  pose (pre := firstn narg args). pose (suffix := skipn (S narg) args).
  assert (prelength : #|pre| = narg).
  { unfold pre. rw length_firstn. apply Nat.min_l.
    pose proof (nth_error_Some_length selected). lia. }
  assert (splitargs : args = (pre ++ [a]) ++ suffix).
  { rw -app_assoc. cbn. unfold pre, suffix.
    pose proof (skipn_nth_error args narg) as split. rw selected in split.
    rw -split. symmetry. apply firstn_skipn. }
  assert (argument_constructor : isConstruct_app a.(aa_arg) = true).
  { unfold is_constructor in constructor. rw nth_error_map selected in constructor.
    exact constructor. }
  assert (minimal_selected : nth_error (pre ++ [a]) narg = Some a).
  { rw nth_error_app2; [lia|]. rw prelength Nat.sub_diag. reflexivity. }
  assert (minimal_constructor : is_constructor narg (map aa_arg (pre ++ [a])) = true).
  { unfold is_constructor. rw nth_error_map minimal_selected. exact argument_constructor. }
  rw splitargs in bound |- *.
  rw mkApps_app in bound. rw mkApps_app.
  apply (application_spine_congruence_head_fuel Γ suffix
    (mkApps (tFix ds idx) (pre ++ [a])) (mkApps fn (pre ++ [a]))).
  - exact (dn_red_step Σ Γ _ _ _
      (dn_fix Σ Γ ds idx (pre ++ [a]) narg fn a unfolding minimal_constructor
        minimal_selected relevant) (dn_red_refl Σ Γ _)).
  - exact (minimal_fix_contraction_head_fuel Γ ds idx pre a narg fn
      unfolding prelength relevant argument_constructor).
  - exact bound.
Defined.

Lemma reduced_constructor_projection_argument_head_fuel Γ p u params s c u' args arg :
  whred Σ Γ c (tConstruct p.(proj_ind) 0 u' args) ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)) ->
  query_fuel_bound wfΣ guards (task_head Γ arg).
Proof.
  intros red selected [fuel [result success]].
  destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tProj p u params s c) = Some result) in success.
  unfold normalize_head in success. cbn [direct_head_step] in success.
  unfold normalize_projection_head, normalize_projection_endpoint in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ c)) as [head|] eqn:present;
    [|discriminate success].
  assert (endpoint : head.(head_term) = tConstruct p.(proj_ind) 0 u' args).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_construct|exact present]. }
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint, success.
  subst v. cbn beta iota zeta in success.
  destruct (Classes.eq_dec p.(proj_ind) p.(proj_ind)) as [same|different];
    [|contradiction different; reflexivity].
  lazymatch type of success with option_map ?mapper ?input = Some _ =>
    destruct input as [tail|] eqn:tail_success; [|discriminate success];
    clear success; rename tail_success into success
  end.
  lazymatch type of success with ?F ?witness = Some ?output =>
    let abstracted := eval pattern (nth_error args (p.(proj_npars) + p.(proj_arg))) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_success_implies with (next := fn) (observed := Some arg);
      [exact selected| |exact success]
    end
  end.
  intros evidence succeeds. cbn beta iota zeta in succeeds.
  eapply verified_success_implies; [|exact succeeds].
  intros equal continued. unfold continue_step in continued.
  destruct (run_normalization wfΣ guards fuel (task_head Γ arg)) as [head|] eqn:argument;
    [|discriminate continued].
  exists fuel, head. exact argument.
Defined.

(** General projection congruence, including cofixpoint endpoints. *)
Lemma projection_congruence_head_fuel Γ p u params s c c' :
  whred Σ Γ c c' ->
  (query_fuel_bound wfΣ guards (task_head Γ c') ->
   query_fuel_bound wfΣ guards (task_head Γ c)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c')) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)).
Proof.
  intros red backward [fuel [result success]].
  destruct fuel as [|fuel]; [discriminate success|].
  change (normalize_head (run_normalization wfΣ guards fuel)
    Γ (tProj p u params s c') = Some result) in success.
  unfold normalize_head in success. cbn [direct_head_step] in success.
  unfold normalize_projection_head in success.
  destruct (run_normalization wfΣ guards fuel (task_head Γ c')) as [head'|] eqn:present;
    [|discriminate success].
  assert (tail : normalize_projection_endpoint (run_normalization wfΣ guards fuel)
    Γ p u params s head'.(head_term) head'.(head_normal) <> None).
  { intro absent. rw absent in success. discriminate success. }
  destruct (backward (existT _ fuel (existT _ head' present)))
    as [cfuel [head csuccess]].
  pose (later := Nat.max fuel cfuel).
  assert (csuccess' : run_normalization wfΣ guards later (task_head Γ c) = Some head).
  { exact (run_normalization_extends wfΣ guards cfuel later
      (Nat.le_max_r _ _) _ _ csuccess). }
  assert (endpoint : head.(head_term) = head'.(head_term)).
  { exact (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
      head.(head_reduction) head.(head_normal)
      (PCUICDeepNormalDeterminism.whred_trans red head'.(head_reduction)) head'.(head_normal)). }
  assert (tail' : normalize_projection_endpoint (run_normalization wfΣ guards later)
    Γ p u params s head'.(head_term) head'.(head_normal) <> None).
  { eapply option_success_transfer; [|exact tail].
    intros output complete.
    pose proof (normalize_projection_endpoint_extends
      (run_normalization wfΣ guards fuel) (run_normalization wfΣ guards later)
      (run_normalization_extends wfΣ guards fuel later (Nat.le_max_l _ _))
      Γ p u params s head'.(head_term) head'.(head_normal) output complete) as preserved.
    rw preserved. discriminate. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S later)).
  change (normalize_head (run_normalization wfΣ guards later)
    Γ (tProj p u params s c) <> None).
  unfold normalize_head. cbn [direct_head_step].
  unfold normalize_projection_head. rw csuccess'.
  apply option_map_not_none.
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v.
  exact (projection_endpoint_normality _ Γ p u params s head'.(head_term)
    head'.(head_normal) normal tail').
Defined.

Lemma case_congruence_head_fuel Γ ci p c c' brs md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  whred Σ Γ c c' ->
  (query_fuel_bound wfΣ guards (task_head Γ c') ->
   query_fuel_bound wfΣ guards (task_head Γ c)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c' brs)) ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)).
Proof.
  intros declared relevance red backward bound.
  destruct (relevant_case_head_input Γ ci p c' brs md id declared relevance bound)
    as [fuel [head' [declared' [relevance' [present tail]]]]].
  destruct (backward (existT _ fuel (existT _ head' present)))
    as [cfuel [head csuccess]].
  pose (later := Nat.max fuel cfuel).
  assert (csuccess' : run_normalization wfΣ guards later (task_head Γ c) = Some head).
  { exact (run_normalization_extends wfΣ guards cfuel later
      (Nat.le_max_r _ _) _ _ csuccess). }
  assert (endpoint : head.(head_term) = head'.(head_term)).
  { exact (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
      head.(head_reduction) head.(head_normal)
      (PCUICDeepNormalDeterminism.whred_trans red head'.(head_reduction)) head'.(head_normal)). }
  assert (tail' : normalize_case_endpoint (run_normalization wfΣ guards later)
    Γ ci p head'.(head_term) brs md id declared' relevance' head'.(head_normal) <> None).
  { eapply option_success_transfer; [|exact tail].
    intros output complete.
    pose proof (normalize_case_endpoint_extends
      (run_normalization wfΣ guards fuel) (run_normalization wfΣ guards later)
      (run_normalization_extends wfΣ guards fuel later (Nat.le_max_l _ _))
      Γ ci p head'.(head_term) brs md id declared' relevance' head'.(head_normal) output complete) as preserved.
    rw preserved. discriminate. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S later)).
  change (normalize_head (run_normalization wfΣ guards later) Γ (tCase ci p c brs) <> None).
  unfold normalize_head. cbn [direct_head_step].
  eapply relevant_case_head_success; [exact declared|exact relevance|exact csuccess'|].
  intros declared'' relevance''.
  destruct head as [v reduction normal cache].
  cbn [head_term head_reduction head_normal head_source_neutral] in endpoint |- *.
  subst v.
  exact (case_endpoint_certificates _ Γ ci p head'.(head_term) brs md id
    declared' declared'' relevance' relevance'' head'.(head_normal) normal tail').
Defined.

(** Fuel for each intermediate term comes from the induction hypothesis,
    rather than from a bound assumed for that term. *)
Lemma elementary_reduction_head_fuel j (cert : normal_derivation Σ j) :
  elementary_reduction_certificate cert -> backward_head_fuel_statement j.
Proof.
  induction cert; cbn [elementary_reduction_certificate backward_head_fuel_statement] in *;
    try solve [intro impossible; destruct impossible].
  - intros direct bound. apply beta_head_fuel. exact bound.
  - intros direct bound. apply zeta_head_fuel. exact bound.
  - intro direct.
    destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as defined.
    exact (rel_definition_head_fuel Γ i decl body lookup defined).
  - intro direct. exact (delta_head_fuel Γ c u decl body d e).
  - intro direct. exact (iota_head_fuel Γ ci k u args p brs br mdecl idecl d e e0 e1 e2).
  - intro direct. exact (cofix_case_head_fuel Γ ci p mfix idx args narg fn brs mdecl idecl d e e0).
  - intro direct. exact (cofix_projection_head_fuel Γ p u pars s mfix idx args narg fn e).
  - intro direct. exact (constructor_projection_head_fuel Γ p u pars s u' args arg e e0).
  - intro direct. exact (fix_contraction_head_fuel Γ mfix idx args narg fn a e e0 e1 e2).
  - intro direct. exact (fix_argument_congruence_head_fuel Γ mfix idx pre a suffix a' narg fn
      e e0 e1 (dn_red_step Σ Γ a.(aa_arg) a' a' cert (dn_red_refl Σ Γ a')) (IHcert direct)).
  - intro direct. exact (application_congruence_head_fuel Γ na sA sB A B f f' a
      (dn_red_step Σ Γ f f' f' cert (dn_red_refl Σ Γ f')) (IHcert direct)).
  - intro direct. exact (case_congruence_head_fuel Γ ci p c c' brs mdecl idecl d e
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) (IHcert direct)).
  - intro direct. exact (projection_congruence_head_fuel Γ p u pars s c c'
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) (IHcert direct)).
  - intro direct. exact (fun bound => bound).
  - intros [step rest] bound. exact (IHcert1 step (IHcert2 rest bound)).
Defined.

Definition simple_head_fuel_statement j : Type :=
  match j with
  | nj_whne Γ t | nj_whnf Γ t => query_fuel_bound wfΣ guards (task_head Γ t)
  | _ => unit
  end.

Lemma simple_head_fuel j (cert : normal_derivation Σ j) :
  simple_head_certificate cert -> simple_head_fuel_statement j.
Proof.
  induction cert; cbn [simple_head_certificate simple_head_fuel_statement] in *;
    try solve [intro impossible; destruct impossible].
  - intro simple.
    destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as assumption.
    exact (rel_head_fuel wfΣ guards Γ i decl lookup assumption).
  - intro simple. exact (opaque_head_fuel wfΣ guards Γ c u decl d e).
  - intro simple. exact (neutral_application_head_fuel Γ na sA sB A B f a
      cert e (IHcert simple)).
  - intro simple. exact (neutral_case_head_fuel Γ ci p c brs mdecl idecl d e
      cert (IHcert simple)).
  - intro simple. exact (empty_irrelevant_case_head_fuel Γ ci p c brs mdecl idecl d e e0 e1).
  - intro simple. exact (neutral_projection_head_fuel Γ p u pars s c
      cert (IHcert simple)).
  - intro simple. exact (undefined_fix_head_fuel Γ mfix idx e).
  - intro simple. exact (short_fix_head_fuel Γ mfix idx args narg fn e e0).
  - intro simple. exact (stuck_fix_head_fuel Γ mfix idx args narg fn a e e0 cert (IHcert simple)).
  - intro simple. exact (irrelevant_fix_head_fuel Γ mfix idx args narg fn a e e0 e1).
  - exact IHcert.
  - intro simple. apply value_head_fuel. reflexivity.
  - intro simple. apply value_head_fuel. reflexivity.
  - intro simple. apply value_head_fuel. reflexivity.
  - intro simple. apply value_head_fuel. reflexivity.
  - intro simple. apply value_head_fuel. reflexivity.
  - intro simple. apply value_head_fuel. reflexivity.
  - intro simple. apply cofix_head_fuel.
Defined.

(** Head evaluation needs type evaluation only for the two guard queries of
    singleton irrelevant cases. All other recursive head calls are covered
    by induction on the computational certificate. *)
Definition head_fuel_statement j : Type :=
  match j with
  | nj_step Γ t u | nj_red Γ t u =>
      query_fuel_bound wfΣ guards (task_head Γ u) ->
      query_fuel_bound wfΣ guards (task_head Γ t)
  | nj_whne Γ t | nj_whnf Γ t => query_fuel_bound wfΣ guards (task_head Γ t)
  | _ => unit
  end.

Lemma computational_head_fuel_from_type_calls
    (type_bounds : forall Γ A nA s, deep_type Σ Γ A nA s ->
      query_fuel_bound wfΣ guards (task_type Γ A s))
    j (cert : normal_derivation Σ j) : head_fuel_statement j.
Proof.
  induction cert; cbn [head_fuel_statement] in *; try exact tt.
  - intro bound. apply beta_head_fuel. exact bound.
  - intro bound. apply zeta_head_fuel. exact bound.
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as defined.
    exact (rel_definition_head_fuel Γ i decl body lookup defined).
  - exact (delta_head_fuel Γ c u decl body d e).
  - exact (iota_head_fuel Γ ci k u args p brs br mdecl idecl d e e0 e1 e2).
  - exact (iota_irrelevant_head_fuel Γ ci p c brs d nl nr cert1 cert2 e
      (type_bounds _ _ _ _ cert1) (type_bounds _ _ _ _ cert2)).
  - exact (cofix_case_head_fuel Γ ci p mfix idx args narg fn brs mdecl idecl d e e0).
  - exact (cofix_projection_head_fuel Γ p u pars s mfix idx args narg fn e).
  - exact (constructor_projection_head_fuel Γ p u pars s u' args arg e e0).
  - exact (fix_contraction_head_fuel Γ mfix idx args narg fn a e e0 e1 e2).
  - exact (fix_argument_congruence_head_fuel Γ mfix idx pre a suffix a' narg fn
      e e0 e1 (dn_red_step Σ Γ a.(aa_arg) a' a' cert (dn_red_refl Σ Γ a')) IHcert).
  - exact (application_congruence_head_fuel Γ na sA sB A B f f' a
      (dn_red_step Σ Γ f f' f' cert (dn_red_refl Σ Γ f')) IHcert).
  - exact (case_congruence_head_fuel Γ ci p c c' brs mdecl idecl d e
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) IHcert).
  - exact (projection_congruence_head_fuel Γ p u pars s c c'
      (dn_red_step Σ Γ c c' c' cert (dn_red_refl Σ Γ c')) IHcert).
  - exact (fun bound => bound).
  - intro bound. exact (IHcert1 (IHcert2 bound)).
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|discriminate e].
    cbn in e. injection e as assumption.
    exact (rel_head_fuel wfΣ guards Γ i decl lookup assumption).
  - exact (opaque_head_fuel wfΣ guards Γ c u decl d e).
  - exact (neutral_application_head_fuel Γ na sA sB A B f a cert e IHcert).
  - exact (neutral_case_head_fuel Γ ci p c brs mdecl idecl d e cert IHcert).
  - exact (neutral_irrelevant_case_head_fuel Γ ci p c brs d nl nr cert1 cert2 e
      (type_bounds _ _ _ _ cert1) (type_bounds _ _ _ _ cert2)).
  - exact (empty_irrelevant_case_head_fuel Γ ci p c brs mdecl idecl d e e0 e1).
  - exact (neutral_projection_head_fuel Γ p u pars s c cert IHcert).
  - exact (undefined_fix_head_fuel Γ mfix idx e).
  - exact (short_fix_head_fuel Γ mfix idx args narg fn e e0).
  - exact (stuck_fix_head_fuel Γ mfix idx args narg fn a e e0 cert IHcert).
  - exact (irrelevant_fix_head_fuel Γ mfix idx args narg fn a e e0 e1).
  - exact IHcert.
  - apply value_head_fuel. reflexivity.
  - apply value_head_fuel. reflexivity.
  - apply value_head_fuel. reflexivity.
  - apply value_head_fuel. reflexivity.
  - apply value_head_fuel. reflexivity.
  - apply value_head_fuel. reflexivity.
  - apply cofix_head_fuel.
Defined.

Theorem computational_reduction_head_fuel_from_type_calls
    (type_bounds : forall Γ A nA s, deep_type Σ Γ A nA s ->
      query_fuel_bound wfΣ guards (task_type Γ A s))
    Γ t u (red : whred Σ Γ t u) (normal : whnf Σ Γ u) :
  query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  exact (computational_head_fuel_from_type_calls type_bounds _ red
    (computational_head_fuel_from_type_calls type_bounds _ normal)).
Defined.

Theorem elementary_reduction_to_simple_head_fuel Γ t u
    (red : whred Σ Γ t u) (normal : whnf Σ Γ u) :
  elementary_reduction_certificate red -> simple_head_certificate normal ->
  query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intros direct simple.
  exact (elementary_reduction_head_fuel _ red direct (simple_head_fuel _ normal simple)).
Defined.
End HeadFuel.
