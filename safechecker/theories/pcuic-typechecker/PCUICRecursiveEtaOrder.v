(* Distributed under the terms of the MIT license. *)
(** Accessibility for exposing a type head and descending into its codomain. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete.
From Equations Require Import Equations.
From Stdlib Require Import Init.Wf.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module EC := TypingCertificates.

Section TypeOrder.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

(** A type head step exposes its next shape. A product instead continues in
    its codomain's context; these are the two recursive calls of the checker. *)
Inductive recursive_eta_type_step : context * term -> context * term -> Prop :=
| eta_type_reduction Γ A B :
    ∥ EC.whred1 Σ Γ A B ∥ -> recursive_eta_type_step (Γ, B) (Γ, A)
| eta_type_codomain Γ na sa sb A B :
    recursive_eta_type_step (Γ ,, vass na sa A, B) (Γ, tProd na sa sb A B).
Derive Signature for recursive_eta_type_step.

Definition eta_type_accessibility_statement (j : EC.normalization_judgment) : Prop :=
  match j with
  | EC.nj_red Γ A B => Acc recursive_eta_type_step (Γ, B) -> Acc recursive_eta_type_step (Γ, A)
  | EC.nj_red_type Γ A B _ => Acc recursive_eta_type_step (Γ, B) -> Acc recursive_eta_type_step (Γ, A)
  | EC.nj_type Γ A _ _ => Acc recursive_eta_type_step (Γ, A)
  | EC.nj_type_whnf Γ A _ _ => ∥ EC.whnf Σ Γ A ∥ -> Acc recursive_eta_type_step (Γ, A)
  | _ => True
  end.

Context (w : wf Σ) (normalizes : EC.DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (heads : DeclarativeNeutralInjectivity Σ).

Lemma eta_type_step_accessible Γ A B :
  EC.whred1 Σ Γ A B -> Acc recursive_eta_type_step (Γ, B) -> Acc recursive_eta_type_step (Γ, A).
Proof.
  intros step accessible. constructor. intros q child. depelim child.
  - match goal with h : ∥ EC.whred1 _ _ _ _ ∥ |- _ => destruct h as [other] end.
    pose proof (PCUICNormalComplete.weak_head_step_unique w normalizes injective _ _ _ _ step other) as same.
    subst. exact accessible.
  - exfalso. pose proof (PCUICNormalComplete.step_not_value_former _ _ _ step) as impossible.
    discriminate impossible.
Qed.

Lemma eta_type_whnf_accessible Γ A :
  EC.whnf Σ Γ A ->
  (forall na sa sb D B, A = tProd na sa sb D B ->
    Acc recursive_eta_type_step (Γ ,, vass na sa D, B)) ->
  Acc recursive_eta_type_step (Γ, A).
Proof.
  intros normal codomain. constructor. intros q child. depelim child.
  - match goal with h : ∥ EC.whred1 _ _ _ _ ∥ |- _ => destruct h as [step] end. exfalso.
    exact (PCUICNormalComplete.deep_whnf_nostep w normalizes injective normal step).
  - exact (codomain _ _ _ _ _ eq_refl).
Qed.

Lemma red_type_target_whnf {Γ A A' s} :
  EC.certified_derivation Σ (EC.nj_red_type Γ A A' s) -> EC.whnf Σ Γ A'.
Proof. intro h. depelim h. assumption. Qed.

Lemma certified_type_eta_accessible j (cert : EC.certified_derivation Σ j) :
  eta_type_accessibility_statement j.
Proof.
  induction cert; cbn [eta_type_accessibility_statement] in *; try exact I.
  - intro accessible. exact accessible.
  - intro accessible. exact (eta_type_step_accessible _ _ _ cert1 (IHcert2 accessible)).
  - intro accessible. exact (IHcert1 accessible).
  - exact (IHcert1 (IHcert2 (sq (red_type_target_whnf cert1)))).
  - intros _. apply eta_type_whnf_accessible; [apply EC.dn_whnf_sort|]. intros; discriminate.
  - intros _. apply eta_type_whnf_accessible; [apply EC.dn_whnf_prod|].
    intros na' sa' sb' D B' same. injection same as e1 e2 e3 e4 e5.
    subst. exact IHcert2.
  - intros _. apply eta_type_whnf_accessible; [apply EC.dn_whnf_ind|]. intros; discriminate.
  - intros _. apply eta_type_whnf_accessible; [apply EC.dn_whnf_ind|]. intros; discriminate.
  - intros _. apply eta_type_whnf_accessible; [now apply EC.dn_whnf_ne|].
    intros na sa sb D B same. subst A. exfalso. now eapply deep_whne_not_product.
  - (* A stuck lift is a weak-head normal form by its own certificate. *)
    intros [normal]. apply eta_type_whnf_accessible; [exact normal|]. intros; discriminate.
Qed.

Lemma sorted_type_eta_accessible Γ A s :
  typing Σ Γ A (tSort s) -> Acc recursive_eta_type_step (Γ, A).
Proof.
  intro sorted.
  pose proof (type_Sort Σ Γ s (typing_wf_local sorted) (typing_wf_sort w sorted)) as sort_sorted.
  destruct (@EC.deep_type_normalization_in cf gc Σ normalizes Γ A (tSort s) (Sort.super s)
    sorted sort_sorted) as [nA [n normal]].
  destruct (PCUICNormalComplete.deep_normal_typed_at_sort w normalizes injective normal sorted)
    as [R type_normal].
  exact (certified_type_eta_accessible _ type_normal).
Qed.
End TypeOrder.

(** Restrict the combined order to sorted types. The sorting proof justifies
    accessibility and is not inspected by the running type walk. *)
Record recursive_eta_type_problem {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) := {
  eta_context : context;
  eta_type : term;
  eta_sort : sort;
  eta_sorted : ∥ typing Σ eta_context eta_type (tSort eta_sort) ∥
}.
Arguments eta_context {cf gc pc pst Σ} _.
Arguments eta_type {cf gc pc pst Σ} _.
Arguments eta_sort {cf gc pc pst Σ} _.
Arguments eta_sorted {cf gc pc pst Σ} _.

Definition recursive_eta_problem_step {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (p q : recursive_eta_type_problem Σ) : Prop :=
  recursive_eta_type_step (Σ := Σ) (p.(eta_context), p.(eta_type)) (q.(eta_context), q.(eta_type)).

Lemma recursive_eta_problem_accessible {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} x :
  Acc (recursive_eta_type_step (Σ := Σ)) x ->
  forall p : recursive_eta_type_problem Σ,
    (p.(eta_context), p.(eta_type)) = x -> Acc recursive_eta_problem_step p.
Proof.
  intro accessible. induction accessible as [x earlier ih]. intros p same.
  constructor. intros q step. apply (ih (q.(eta_context), q.(eta_type))).
  - unfold recursive_eta_problem_step in step. now rewrite <- same.
  - reflexivity.
Qed.

Lemma recursive_eta_problem_well_founded {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) (hNorm : ∥ EC.DeepNormalizationIn Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) :
  well_founded (@recursive_eta_problem_step cf gc pc pst Σ).
Proof.
  intros [Γ A s sorted]. destruct wfΣ as [w], hNorm as [n], hInj as [i], sorted as [sorted].
  eapply recursive_eta_problem_accessible; [|reflexivity].
  exact (sorted_type_eta_accessible w n i Γ A s sorted).
Qed.
