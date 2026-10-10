(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Conversion by a view and shallow reduction

    Reflexivity and SProp proof irrelevance conclude immediately. Otherwise
    the view exposes a computational head step on either side. The shallow
    budget bounds this optimization; exhausting it invokes the complete deep
    checker and never reports non-conversion by itself. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
  PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export PCUICSafeConversion.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Computational evidence for a shallow step, with the residual condition
    used by the existing reduction soundness theorem. No typing is stored. *)
Record shallow_step (Γ : context) (t u : term) : Type := {
  shallow_derivation : normal_derivation Σ (nj_step Γ t u);
  shallow_elementary : ComputationalSoundness.elementary_reduction shallow_derivation
}.
Arguments shallow_derivation {Γ t u} _.
Arguments shallow_elementary {Γ t u} _.

Definition shallow_beta Γ na sA sB A B na' sA' sB' A' B' b a :
    shallow_step Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) :=
  {| shallow_derivation := dn_beta Σ Γ na sA sB A B na' sA' sB' A' B' b a;
     shallow_elementary := tt |}.

Definition shallow_zeta Γ na sB b B t T :
    shallow_step Γ (tLetIn na sB b B t T) (t{0 := b}) :=
  {| shallow_derivation := dn_zeta Σ Γ na sB b B t T;
     shallow_elementary := tt |}.

Definition direct_head_step Γ (t : term) : option ({ u : term & shallow_step Γ t u }).
Proof.
  refine (match t as t0 return option ({ u : term & shallow_step Γ t0 u }) with
  | tRel i => _
  | tLetIn na sB b B body T => Some (existT _ _ (shallow_zeta Γ na sB b B body T))
  | tApp na sA sB A B f a => _
  | tConst c inst => _
  | _ => None
  end).
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [na [body|] A sd]; [|exact None].
    refine (Some (existT _ (lift0 (S i) body) _)).
    unshelve refine {| shallow_derivation := dn_rel Σ Γ i body _;
      shallow_elementary := tt |}.
    rewrite lookup. reflexivity.
  - exact (match f as f0 return option ({ u : term & shallow_step Γ (tApp na sA sB A B f0 a) u }) with
    | tLambda na' sa sb A' B' b =>
      Some (existT _ _ (shallow_beta Γ na sA sB A B na' sa sb A' B' b a))
    | _ => None end).
  - destruct (lookup_env Σ c) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [decl|decl]; [|exact None].
    destruct decl.(cst_body) as [body|] eqn:body_eq; [|exact None].
    refine (Some (existT _ (body@[inst]) _)).
    unshelve refine {| shallow_derivation := dn_delta Σ Γ c decl body inst _ body_eq;
      shallow_elementary := tt |}.
    apply declared_constant_from_gen. exact lookup.
Defined.

Definition shallow_app Γ na sA sB A B f f' a (h : shallow_step Γ f f') :
    shallow_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a) :=
  {| shallow_derivation := dn_step_app Σ Γ na sA sB A B f f' a h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

Definition shallow_proj Γ p inst pars s c c' (h : shallow_step Γ c c') :
    shallow_step Γ (tProj p inst pars s c) (tProj p inst pars s c') :=
  {| shallow_derivation := dn_step_proj Σ Γ p inst pars s c c' h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

(** Search the head spine only, preserving domains, codomains, arguments and
    binder bodies. Applications of transparent constants can expose beta. *)
Fixpoint shallow_head_step Γ (t : term) {struct t} :
    option ({ u : term & shallow_step Γ t u }) :=
  match direct_head_step Γ t with
  | Some result => Some result
  | None =>
    match t as t0 return option ({ u : term & shallow_step Γ t0 u }) with
    | tApp na sA sB A B f a =>
      match shallow_head_step Γ f with
      | Some (existT f' h) =>
        Some (existT _ _ (shallow_app Γ na sA sB A B f f' a h))
      | None => None end
    | tProj p inst pars s c =>
      match shallow_head_step Γ c with
      | Some (existT c' h) => Some (existT _ _ (shallow_proj Γ p inst pars s c c' h))
      | None => None end
    | _ => None end
  end.

Inductive conversion_view (Γ : context) (A t u : term) : Type :=
| ViewReflexive : t = u -> conversion_view Γ A t u
| ViewProof : ∥ is_irrelevant typing Σ Γ A ∥ -> conversion_view Γ A t u
| ViewReduceLeft : forall t', shallow_step Γ t t' -> conversion_view Γ A t u
| ViewReduceRight : forall u', shallow_step Γ u u' -> conversion_view Γ A t u
| ViewSort : forall sl sr, t = tSort sl -> u = tSort sr -> conversion_view Γ A t u
| ViewDeep : conversion_view Γ A t u.
Arguments ViewReflexive {Γ A t u} _.
Arguments ViewProof {Γ A t u} _.
Arguments ViewReduceLeft {Γ A t u} _ _.
Arguments ViewReduceRight {Γ A t u} _ _.
Arguments ViewSort {Γ A t u} _ _ _ _.
Arguments ViewDeep {Γ A t u}.

Definition shape_view Γ A t u : conversion_view Γ A t u :=
  match t as t0 return conversion_view Γ A t0 u with
  | tSort sl => match u as u0 return conversion_view Γ A (tSort sl) u0 with
    | tSort sr => ViewSort sl sr eq_refl eq_refl
    | _ => ViewDeep end
  | _ => ViewDeep end.

Definition reduction_view Γ A t u : conversion_view Γ A t u :=
  match shallow_head_step Γ t with
  | Some (existT t' h) => ViewReduceLeft t' h
  | None => match shallow_head_step Γ u with
    | Some (existT u' h) => ViewReduceRight u' h
    | None => shape_view Γ A t u end
  end.

(** Equality is checked before inspecting the type or looking for reductions.
    Equality of the Template views alone does not justify this branch. *)
Definition conversion_viewc {Γ A s}
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) (t u : term) : conversion_view Γ A t u.
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ViewReflexive same).
  - destruct s.
    + apply ViewProof. sq. exists sSProp. exact (hAs, eq_refl).
    + exact (reduction_view Γ A t u).
    + exact (reduction_view Γ A t u).
Defined.

Definition reflexivity_conversion {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (same : t = u) :
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. subst u. sq. now apply cumul_Refl. Defined.

Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥).

(** The step itself stays computational: it is built from syntax and costs no
    assumption.  What it JUSTIFIES is a proposition, which is where the
    injectivity assumption is used and therefore erased. *)
Definition shallow_step_sound {Γ t u A} (h : shallow_step Γ t u)
    (ht : ∥ typing Σ Γ t A ∥) :
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  sq.
  pose proof (ComputationalSoundness.normal_derivation_elementary_reduction_sound
    wfΣ hInj _ h.(shallow_derivation) h.(shallow_elementary) A ht) as hc.
  exact ((cumul_typing wfΣ _ _ _ _ _ hc).2, hc).
Defined.

(** Sorts compare directly under the universe constraints at the canonical
    right-hand type. A type transported by conversion uses the fallback. *)
Definition sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (canonical : A = tSort (Sort.super sr))
    (equal : normal_sort_eqb Σ sl sr = true) :
    ∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥.
Proof.
  subst A. sq. apply cumul_Sort.
  - exact (typing_wf_local ht).
  - exact (typing_sort_wf wfΣ ht).
  - exact (typing_sort_wf wfΣ hu).
  - apply normal_sort_eqb_spec in equal. exact equal.
Defined.

Definition check_sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥).
Proof.
  destruct (eq_dec A (tSort (Sort.super sr))) as [canonical|other]; [|exact None].
  destruct (normal_sort_eqb Σ sl sr) eqn:equal; [|exact None].
  exact (Some (sort_conversion ht hu canonical equal)).
Defined.

Context (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

(** Retain the caller's translated terms in error reports after head reduction. *)
Definition original_error t u (e : conversion_error) : conversion_error :=
  {| error_left := trans t; error_right := trans u;
     error_left_normal := e.(error_left_normal);
     error_right_normal := e.(error_right_normal) |}.

Fixpoint isconv_view_at (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) {struct budget} :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (conversion_viewc hAs t u) as [same|irrel|t' step|u' step|sl sr left_eq right_eq|].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - apply ConvSuccess. sq. apply cumul_PI; assumption.
  - destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + pose proof (hstep := shallow_step_sound step ht).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (map_squash fst hstep) hu hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact hstep.2|exact yes].
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hstep.1)
          | |exact conv].
        now apply cumul_Sym.
  - destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + pose proof (hstep := shallow_step_sound step hu).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        ht (map_squash fst hstep) hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|].
        now apply cumul_Sym.
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact conv|exact hstep.2].
  - subst t u. destruct (check_sort_conversion ht hu) as [hc|].
    + exact (ConvSuccess hc).
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
  - exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Defined.

(** Check reflexivity even before asking typing validity for the type's sort. *)
(** The sort of the common type is supplied by the caller: reading it off a
    typing derivation would make that derivation computational. *)
Definition isconv_term_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - exact (isconv_view_at budget normalize ht hu hAs).
Defined.

Definition isconv_template_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ A v w} (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
    conversion_result (∥ translated_conversion left right ∥) :=
  isconv_term_view budget normalize left.(translation_typing)
    right.(translation_typing) left.(translation_sorted).

(** These equations hold for an arbitrary backend: the fast branches do not
    evaluate it, even when the shallow reduction budget is zero. *)
Theorem isconv_term_view_reflexive budget normalize {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) = true.
Proof.
  unfold isconv_term_view. destruct (eq_dec t t) as [same|different].
  - reflexivity.
  - exfalso. apply different. reflexivity.
Qed.

Theorem isconv_view_at_proof budget normalize {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_view_at budget normalize ht hu hAs) = true.
Proof.
  destruct budget; cbn [isconv_view_at]; unfold conversion_viewc at 1;
    destruct (eq_dec t u) as [same|different]; reflexivity.
Qed.

Theorem isconv_term_view_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

(** Equivalence also holds when the caller supplies the sort of the common
    type instead of recovering it through typing validity. *)
Theorem isconv_view_at_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_view_at budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_view_at budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

(** Rejection is exactly the absence of declarative conversion, rather than
    exhaustion of the optimization budget or failure of a shallow check. *)
Theorem isconv_term_view_rejection_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = false) <~>
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False).
Proof.
  split; [apply conversion_result_rejects|].
  intro no. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e rejected]; cbn.
  - exfalso. exact (no yes).
  - reflexivity.
Qed.

Theorem isconv_template_view_iff budget normalize {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
  (conversion_answer (isconv_template_view budget normalize left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof.
  exact (isconv_term_view_iff budget normalize
    left.(translation_typing) right.(translation_typing)
    left.(translation_sorted)).
Qed.

(** Fully expanded specification for the Template translations of two
    well-typed PCUIC terms. The right side is the original [cumulSpec0]
    judgment, with no intermediate conversion alias. *)
Theorem isconv_translated_terms_view_iff budget normalize {Γ t u A s}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hAs : typing Σ Γ A (tSort s)) :
  (conversion_answer (isconv_template_view budget normalize
    (translate_typed ht hAs) (translate_typed hu hAs)) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. exact (isconv_term_view_iff budget normalize (sq ht) (sq hu) (sq hAs)). Qed.

Theorem isconv_term_view_agrees budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Proof.
  destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no];
    destruct (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs) as [yes'|e' no']; cbn.
  - reflexivity.
  - exfalso. exact (no' yes).
  - exfalso. exact (no yes').
  - reflexivity.
Qed.

Theorem isconv_term_view_budget_independent first second normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view first normalize ht hu hAs) =
  conversion_answer (isconv_term_view second normalize ht hu hAs).
Proof. rewrite !isconv_term_view_agrees. reflexivity. Qed.

End Views.

Arguments shallow_derivation {cf Σ Γ t u} _.
Arguments shallow_elementary {cf Σ Γ t u} _.
Arguments ViewReflexive {cf Σ Γ A t u} _.
Arguments ViewProof {cf Σ Γ A t u} _.
Arguments ViewReduceLeft {cf Σ Γ A t u} _ _.
Arguments ViewReduceRight {cf Σ Γ A t u} _ _.
Arguments ViewSort {cf Σ Γ A t u} _ _ _ _.
Arguments ViewDeep {cf Σ Γ A t u}.
