(* Distributed under the terms of the MIT license. *)
(** Execution evidence for pending reductions is stable under the renamings
    introduced by binders and by the local contexts of singleton guards. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalRenaming
  PCUICNormalCertificateRename PCUICRenameConv PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionOriginPrefixes TemplateMetadataCompleteness
  PCUICSafeConversionComplete PCUICConversionCongruence.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Renamings.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma template_nren_compose Γ Δ Ξ f g
  (first : nren (Σ := Σ) Γ Δ f) (second : nren (Σ := Σ) Δ Ξ g) :
  nren (Σ := Σ) Γ Ξ (g ∘ f).
Proof.
  destruct first as [[wfΔ first] [injectiveF [bodiesF sortsF]]].
  destruct second as [[wfΞ second] [injectiveG [bodiesG sortsG]]].
  split; [split; [exact wfΞ|]|split; [|split]].
  - intros i decl enabled found.
    destruct (first i decl enabled found) as [middle [foundM [namesF [typesF valuesF]]]].
    destruct (second (f i) middle eq_refl foundM) as [last [foundL [namesG [typesG valuesG]]]].
    exists last. split; [exact foundL|]. split; [etransitivity; eassumption|]. split.
    + rw - (rename_compose g (f ∘ rshiftk (S i)) decl.(decl_type)) typesF rename_compose.
      exact typesG.
    + destruct decl.(decl_body) as [value|] eqn:body; cbn in valuesF |- *; [|exact I].
      destruct middle.(decl_body) as [middle_value|] eqn:middle_body; [|discriminate valuesF].
      cbn in valuesF. injection valuesF as valuesF.
      cbn in valuesG.
      destruct last.(decl_body) as [last_value|] eqn:last_body; [|discriminate valuesG].
      cbn in valuesG. injection valuesG as valuesG.
      cbn. f_equal.
      rw - (rename_compose g (f ∘ rshiftk (S i)) value) valuesF rename_compose.
      exact valuesG.
  - intros i j same. apply injectiveF, injectiveG. exact same.
  - intros i assumption. apply bodiesG, bodiesF. exact assumption.
  - intro i. exact (eq_trans (sortsF i) (sortsG (f i))).
Qed.
Lemma template_nren_compose_squash Γ Δ Ξ f g
  (first : ∥ nren (Σ := Σ) Γ Δ f ∥) (second : ∥ nren (Σ := Σ) Δ Ξ g ∥) :
  ∥ nren (Σ := Σ) Γ Ξ (g ∘ f) ∥.
Proof. destruct first as [first], second as [second]. exact (sq (template_nren_compose _ _ _ _ _ first second)). Qed.
End Renamings.

Section Evidence.
Context {cf : checker_flags} {Σ : global_env_ext}
  (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** A guard's known answer remains available in every admissible renamed
    context. This is evidence to retain after simulating that guard. *)
Definition template_open_guard_ready Γ A B answer : Prop :=
  forall Δ f, ∥ nren (Σ := Σ) Γ Δ f ∥ ->
  ∥ eventually (fun fuel => template_compare_types
    (template_compare_with fuel (template_compare_worker declarations universes fuel))
    (trans_local Δ) (trans (rename f A)) (trans (rename f B)) = Some answer) ∥.

Lemma template_open_guard_rename Γ Δ f A B answer
  (renaming : ∥ nren (Σ := Σ) Γ Δ f ∥)
  (ready : template_open_guard_ready Γ A B answer) :
  template_open_guard_ready Δ (rename f A) (rename f B) answer.
Proof.
  intros Ξ g next. specialize (ready Ξ (g ∘ f) (template_nren_compose_squash _ _ _ _ _ renaming next)).
  now rw !rename_compose.
Qed.

(** All pending application arguments are included because Template erasure
    flattens applications. The continuation provides the endpoint's actual
    head computation; no global evaluator termination premise is used. *)
Definition template_open_prefix_execution Γ t u : Prop :=
  forall Δ f, ∥ nren (Σ := Σ) Γ Δ f ∥ -> forall args result,
    ∥ eventually (fun fuel => template_whnf declarations universes fuel (trans_local Δ)
      (Ast.mkApps (trans (rename f u)) args) = Some result) ∥ ->
    ∥ eventually (fun fuel => template_whnf declarations universes fuel (trans_local Δ)
      (Ast.mkApps (trans (rename f t)) args) = Some result) ∥.

Lemma template_open_prefix_refl Γ t : template_open_prefix_execution Γ t t.
Proof. intros Δ f renaming args result complete. exact complete. Qed.

Lemma template_open_prefix_trans Γ t u v :
  template_open_prefix_execution Γ t u -> template_open_prefix_execution Γ u v ->
  template_open_prefix_execution Γ t v.
Proof.
  intros first second Δ f renaming args result complete.
  exact (first Δ f renaming args result (second Δ f renaming args result complete)).
Qed.

Lemma template_open_prefix_rename Γ Δ f t u
  (renaming : ∥ nren (Σ := Σ) Γ Δ f ∥)
  (ready : template_open_prefix_execution Γ t u) :
  template_open_prefix_execution Δ (rename f t) (rename f u).
Proof.
  intros Ξ g next args result complete. rw !rename_compose in complete |- *.
  exact (ready Ξ (g ∘ f) (template_nren_compose_squash _ _ _ _ _ renaming next) args result complete).
Qed.

Record template_executable_prefix (p : origin_view_problem (Σ := Σ)) := {
  executable_source : template_value_prefix p;
  executable_left : template_open_prefix_execution p.(origin_request).(problem_context)
    executable_source.(prefix_left) p.(origin_request).(problem_left);
  executable_right : template_open_prefix_execution p.(request_origin).(origin_context)
    executable_source.(prefix_right) p.(origin_request).(problem_right)
}.
End Evidence.
Arguments executable_source {cf Σ declarations p} _.
Arguments executable_left {cf Σ declarations p} _.
Arguments executable_right {cf Σ declarations p} _.

Section Transport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma template_open_guard_here Γ A B answer (context : ∥ wf_local Σ Γ ∥)
  (ready : template_open_guard_ready (Σ := Σ) declarations Γ A B answer) :
  ∥ eventually (fun fuel => template_compare_types
    (template_compare_with fuel (template_compare_worker declarations universes fuel))
    (trans_local Γ) (trans A) (trans B) = Some answer) ∥.
Proof.
  assert (renaming : ∥ nren (Σ := Σ) Γ Γ (lift_renaming 0 0) ∥).
  { destruct context as [context]. exact (sq (nren_weaken (Σ := Σ) (Ξ := []) context)). }
  pose proof (here := ready Γ (lift_renaming 0 0) renaming).
  now rw -!lift_rename !lift0_id in here.
Qed.

Lemma template_open_prefix_here Γ t u result (context : ∥ wf_local Σ Γ ∥)
  (ready : template_open_prefix_execution (Σ := Σ) declarations Γ t u) :
  ∥ eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans u) = Some result) ∥ ->
  ∥ eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some result) ∥.
Proof.
  assert (renaming : ∥ nren (Σ := Σ) Γ Γ (lift_renaming 0 0) ∥).
  { destruct context as [context]. exact (sq (nren_weaken (Σ := Σ) (Ξ := []) context)). }
  pose proof (here := ready Γ (lift_renaming 0 0) renaming [] result).
  now rw -!lift_rename !lift0_id in here.
Qed.

Lemma template_open_guard_case_rename Γ Δ f (renaming : nren (Σ := Σ) Γ Δ f)
  ci p c brs (d : C.irrelevant_case_data Σ Γ ci p c brs) answer
  (ready : template_open_guard_ready (Σ := Σ) declarations (C.ic_context d) (C.ic_left d) (C.ic_right d) answer) :
  template_open_guard_ready (Σ := Σ) declarations (C.ic_context (rename_case_data renaming d))
    (C.ic_left (rename_case_data renaming d)) (C.ic_right (rename_case_data renaming d)) answer.
Proof.
  rw rename_case_data_left rename_case_data_right.
  eapply template_open_guard_rename; [exact (sq (rename_case_data_nren renaming d))|exact ready].
Qed.

Lemma template_open_prefix_eta Γ na sa sb A B t u
  (context : ∥ wf_local Σ (Γ ,, vass na sa A) ∥)
  (ready : template_open_prefix_execution (Σ := Σ) declarations Γ t u) :
  template_open_prefix_execution (Σ := Σ) declarations (Γ ,, vass na sa A)
    (template_eta_source na sa sb A B t) (template_eta_source na sa sb A B u).
Proof.
  intros Δ f renaming args result complete.
  assert (base : ∥ nren (Σ := Σ) Γ (Γ ,, vass na sa A) (lift_renaming 1 0) ∥).
  { destruct context as [context]. exact (sq (nren_weaken (Σ := Σ) (Ξ := [vass na sa A]) context)). }
  pose (combined := template_nren_compose_squash _ _ _ _ _ base renaming).
  unfold template_eta_source in complete |- *. cbn [rename trans] in complete |- *.
  rw !AstUtils.mkApps_app !lift_rename !rename_compose in complete |- *.
  exact (ready Δ (f ∘ lift_renaming 1 0) combined (Ast.tRel (f 0) :: args) result complete).
Qed.
End Transport.


Section ExecutableEta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations).

Definition template_reflexive_executable_prefix (p : origin_view_problem (Σ := Σ)) : template_executable_prefix declarations p :=
  {| executable_source := template_reflexive_prefix p;
     executable_left := template_open_prefix_refl declarations _ _;
     executable_right := template_open_prefix_refl declarations _ _ |}.

Definition template_function_executable_prefix (parent : origin_view_problem (Σ := Σ))
  (prefix : template_executable_prefix declarations parent)
  na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' :
  template_executable_prefix declarations (origin_function_body (sq wfΣ) (sq hInj) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
Proof.
  refine {| executable_source := template_function_prefix wfΣ hInj parent prefix.(executable_source)
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' |}.
  - change (template_open_prefix_execution (Σ := Σ) declarations
      (parent.(origin_request).(problem_context) ,, vass na sa A)
      (template_eta_source na sa sb A B prefix.(executable_source).(prefix_left))
      (template_eta_source na sa sb A B parent.(origin_request).(problem_left))).
    apply (template_open_prefix_eta declarations); [|exact prefix.(executable_left)].
    pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
    destruct (eta_codomain (sq wfΣ) (sq sorted)) as [codomain]. exact (sq (typing_wf_local codomain)).
  - change (template_open_prefix_execution (Σ := Σ) declarations
      (parent.(request_origin).(origin_context) ,, vass nb sa' A')
      (template_eta_source nb sa' sb' A' B' prefix.(executable_source).(prefix_right))
      (template_eta_source nb sa' sb' A' B' parent.(origin_request).(problem_right))).
    apply (template_open_prefix_eta declarations); [|exact prefix.(executable_right)].
    pose proof parent.(request_origin).(origin_type_sorted) as [sorted]. rw own_shape in sorted.
    destruct (eta_codomain (sq wfΣ) (sq sorted)) as [codomain]. exact (sq (typing_wf_local codomain)).
Defined.

(** Only executable prefixes are quantified by the recursive hypothesis.
    The child's prefix evidence is built by transport, not assumed afresh. *)
Theorem template_function_executable_prefix_progress (parent : origin_view_problem (Σ := Σ))
  (prefix : template_executable_prefix declarations parent) na sa sb A B nb sa' sb' A' B'
  (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
  (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
  (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
  (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
  (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
  (value : parent.(origin_request).(problem_kind) = CompareValue)
  (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
  (left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
  (right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
  (supported : origin_forest_supported parent)
  (earlier : forall child, origin_forest_lt child parent ->
    forall pending : template_executable_prefix declarations child,
      template_prefix_progress declarations child pending.(executable_source)) :
  template_prefix_progress declarations parent prefix.(executable_source).
Proof.
  pose (child := origin_function_body (sq wfΣ) (sq hInj) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
  pose (pending := template_function_executable_prefix parent prefix
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
  pose (lower := origin_function_body_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
    value nonproof left_head right_head supported).
  exact (template_function_prefix_body_progress wfΣ hInj declarations parent prefix.(executable_source)
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
    (earlier child lower pending)).
Qed.
End ExecutableEta.
