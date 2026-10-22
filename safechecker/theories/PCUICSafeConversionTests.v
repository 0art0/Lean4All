(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms
  PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion.
From MetaRocq.Template Require Ast.
Set Default Goal Selector "!".

(** Comparison must distinguish the two propositional families, and retain
    relevance even though both proof-relevant and irrelevant binders erase
    their extra typing annotations. *)
Example proposition_families_distinct phi :
  normal_form_eqb phi (nfSort sSProp) (nfSort sProp) = false.
Proof. reflexivity. Qed.

Example proof_propositions_distinct phi :
  normal_form_eqb phi (nfProof (nfRel 0)) (nfProof (nfRel 1)) = false.
Proof. reflexivity. Qed.

Example binder_relevance_distinct phi :
  normal_form_eqb phi
    (nfProd Relevant sProp sProp (nfRel 0) (nfRel 0))
    (nfProd Irrelevant sProp sProp (nfRel 0) (nfRel 0)) = false.
Proof. reflexivity. Qed.

Section CheckedSort.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (Γ : context).
Context (s : sort) (hs : wf_sort Σ s).
Let S := Sort.super s.
Let U := Sort.super S.
Let hS : wf_sort Σ S := wf_sort_super' hs.
Let hU : wf_sort Σ U := wf_sort_super' hS.

(** A concrete computational normalization witness, built without typing. *)
Definition sort_normalization : normalization_result (Σ := Σ) Γ (tSort s) (tSort S) U.
Proof.
  refine {| normalized_term := nfSort s; normalized_type := nfSort S |}.
  eapply dn_normal_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_red_term; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_normal_sort.
    + exact hs.
    + apply dn_type_sort; [exact hS|exact hU|apply normal_sort_eqb_refl].
    + apply normal_sort_eqb_refl.
  - unfold U, S. destruct s; reflexivity.
Defined.

Context (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Context (hΓ : wf_local Σ Γ).
Let ht : typing Σ Γ (tSort s) (tSort S) := type_Sort _ _ _ hΓ hs.
Let hAs : typing Σ Γ (tSort S) (tSort U) := type_Sort _ _ _ hΓ hS.

Example translated_sort_view :
  trans (translation_source (translate_typed ht hAs)) = Ast.tSort s.
Proof. reflexivity. Qed.

(** The actual proof-producing witness checker accepts, not only its boolean
    comparator. All metatheoretic assumptions remain explicit parameters, and
    they are propositions: what the checker returns is the typability, not a
    derivation. *)
Example normalized_sort_accepted :
  conversion_answer (isconv_normalized (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (translate_typed ht hAs) (translate_typed ht hAs)
    sort_normalization sort_normalization) = true.
Proof.
  rewrite isconv_normalized_answer. apply normal_form_eqb_refl.
Qed.

Example accepted_sort_has_conversion :
  ∥ cumulSpec0 typing Σ Γ Conv (tSort s) (tSort s) (tSort S) ∥.
Proof.
  apply (conversion_result_sound (isconv_normalized (sq wfΣ) (sq hInj)
    (sq hNorm) (sq hComparison) (translate_typed ht hAs) (translate_typed ht hAs)
    sort_normalization sort_normalization)).
  exact normalized_sort_accepted.
Qed.
End CheckedSort.

(** Failure includes both unannotated views and a refutation. *)
Example failed_verdict_computes (v w : Ast.term) :
  conversion_answer (ConvError (P := False)
    {| error_left := v; error_right := w;
       error_left_normal := nfRel 0; error_right_normal := nfRel 1 |}
    (fun h => h)) = false.
Proof. reflexivity. Qed.

Section DistinctVariables.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (s : sort) (hs : wf_sort Σ s).
Let sd := Sort.super s.
Let hsd : wf_sort Σ sd := wf_sort_super' hs.

Definition variable_normalization {Γ i na}
    (lookup : nth_error Γ i = Some (vass na sd (tSort s))) :
    normalization_result (Σ := Σ) Γ (tRel i) (tSort s) sd.
Proof.
  assert (hwh : normal_derivation Σ (nj_whne Γ (tRel i))).
  { apply dn_whne_rel. rewrite lookup. reflexivity. }
  assert (htwh : normal_derivation Σ (nj_type_whnf Γ (tSort s) (nfSort s) sd)).
  { apply dn_type_sort; [exact hs|exact hsd|apply normal_sort_eqb_refl]. }
  assert (ht : normal_derivation Σ (nj_type Γ (tSort s) (nfSort s) sd)).
  { eapply dn_type_red; [|exact htwh].
    apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort]. }
  refine {| normalized_term := nfRel i; normalized_type := nfSort s |}.
  eapply dn_normal_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_red_term; [apply dn_red_refl|apply dn_whnf_ne; exact hwh].
  - eapply dn_normal_neutral with (A' := tSort s) (nA' := nfSort s) (s' := sd).
    + apply normal_sort_eqb_refl.
    + exact htwh.
    + exact I.
    + intros; discriminate.
    + eapply dn_neutral_rel with (decl := vass na sd (tSort s)).
      * exact lookup.
      * apply normal_sort_eqb_refl.
      * exact hwh.
      * exact ht.
    + exact ht.
    + apply normal_form_eqb_refl.
  - unfold sd. destruct s; reflexivity.
Defined.

Context (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Context (na : aname).
Let Γ := [vass na sd (tSort s); vass na sd (tSort s)].
Context (hΓ : wf_local Σ Γ).
Let ht : typing Σ Γ (tRel 0) (tSort s) :=
  type_Rel Σ Γ 0 (vass na sd (tSort s)) hΓ eq_refl.
Let hu : typing Σ Γ (tRel 1) (tSort s) :=
  type_Rel Σ Γ 1 (vass na sd (tSort s)) hΓ eq_refl.
Let hAs : typing Σ Γ (tSort s) (tSort sd) := type_Sort _ _ _ hΓ hs.
Let nl := variable_normalization (Γ := Γ) (i := 0) (na := na) eq_refl.
Let nr := variable_normalization (Γ := Γ) (i := 1) (na := na) eq_refl.

Example distinct_variables_rejected :
  conversion_answer (isconv_normalized (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (translate_typed ht hAs) (translate_typed hu hAs) nl nr) = false.
Proof. rewrite isconv_normalized_answer. reflexivity. Qed.

Example rejected_variables_have_no_conversion :
  ∥ cumulSpec0 typing Σ Γ Conv (tRel 0) (tRel 1) (tSort s) ∥ -> False.
Proof.
  apply (conversion_result_rejects (isconv_normalized (sq wfΣ) (sq hInj)
    (sq hNorm) (sq hComparison) (translate_typed ht hAs) (translate_typed hu hAs)
    nl nr)).
  exact distinct_variables_rejected.
Qed.
End DistinctVariables.
