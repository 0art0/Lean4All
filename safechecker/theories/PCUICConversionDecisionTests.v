(* Distributed under the terms of the MIT license. *)
(** Acceptance and rejection through the certified comparison interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICTypeJoin
  PCUICCumulTypingCore PCUICCumulTyping PCUICOpenStatementsCore.
From MetaRocq.PCUIC Require PCUICSortedInjectivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalInjectivity PCUICDeepNormalize PCUICInstConv PCUICAlgoConv PCUICAlgoConvCompleteness PCUICAlgoConvInversion
  PCUICCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICDeepTypeJoin.
From MetaRocq.SafeChecker Require Import PCUICConversionFragment PCUICConversionDecision
  PCUICCheckInferredType.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Endpoint typing can still be supplied explicitly, rather than hidden in
    normalization: that is [PCUICCumulTypingCore.cumulSpec0_typing_of_boundary],
    which takes the statement and nothing else. *)
Example conversion_endpoint_interface :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> CumulTypingStatement Σ -> forall Γ pb t u A,
    cumulSpec0 typing Σ Γ pb t u A -> typing Σ Γ t A × typing Σ Γ u A.
Proof. exact @cumulSpec0_typing_of_boundary. Qed.

(** And it can be PROVED, from the two endpoint-typing obligations that are
    still open, together with normalization, the two telescope restrictions,
    and the sorted Property 1 with its sort coherence that the relevant iota
    case reads. Nothing in this list is provable in the tree; everything else
    [cumul_typing] once assumed is now applied. *)
Example conversion_typing_interface :
  forall (cf : checker_flags) (Σ : global_env_ext) (wfΣ : wf Σ)
         (norm : DeepNormalizationIn Σ),
    ind_telescope_let_free Σ -> ctor_args_let_free Σ ->
    CaseRightStatement Σ -> ProjRhsStatement Σ ->
    SortCoherence Σ ->
    PCUICSortedInjectivity.SortedTypeCtorInjStatement Σ ->
    forall Γ t u A,
    Σ ;;; Γ |- t =s u : A -> typing Σ Γ t A × typing Σ Γ u A.
Proof. exact @Conversion_implies_typing. Qed.

Example cumulativity_typing_interface :
  forall (cf : checker_flags) (Σ : global_env_ext) (wfΣ : wf Σ)
         (norm : DeepNormalizationIn Σ),
    ind_telescope_let_free Σ -> ctor_args_let_free Σ ->
    CaseRightStatement Σ -> ProjRhsStatement Σ ->
    SortCoherence Σ ->
    PCUICSortedInjectivity.SortedTypeCtorInjStatement Σ ->
    forall Γ t u A,
    Σ ;;; Γ |- t <=s u : A -> typing Σ Γ t A × typing Σ Γ u A.
Proof. exact @Cumulativity_implies_typing. Qed.

(** The legacy Property 1 follows from the explicit deep Property 1 alone. *)
Example property_one_interface :
  forall (cf : checker_flags) (Σ : global_env_ext),
    DeepTypeCtorInjStatement Σ -> PCUICInjectivity.TypeCtorInjStatement Σ.
Proof. exact @type_ctor_inj_closed. Qed.

(** Soundness must not acquire the still-open completeness hypotheses. *)
Example conversion_soundness_interface :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> DeepNormalizationIn Σ ->
    ind_telescope_let_free Σ -> ctor_args_let_free Σ ->
    CaseRightStatement Σ -> ProjRhsStatement Σ ->
    DeepTypeCtorInjStatement Σ ->
    forall Γ pb t u A,
      conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof. exact @sound_closed. Qed.

(** The fresh-variable bridge needs neither endpoint typing nor existence
    of normalization: it operates on the supplied derivations. *)
Example term_completeness_from_types_interface :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> DeepTypeComparisonComplete Σ -> NormalComparisonComplete Σ.
Proof. exact @normal_comparison_complete_of_types. Qed.

(** The other direction documents that the remaining type-comparison
    premise is a completeness obligation, not a proved consequence of
    Property 1 or a weaker normalization assumption. *)
Example type_completeness_from_terms_interface :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> DeepNormalizationIn Σ ->
    NormalComparisonComplete Σ -> DeepTypeComparisonComplete Σ.
Proof. exact @type_comparison_complete_of_normal. Qed.

Example conversion_completeness_interface :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> DeepNormalizationIn Σ ->
    ind_telescope_let_free Σ -> ctor_args_let_free Σ ->
    CaseRightStatement Σ -> ProjRhsStatement Σ ->
    DeepTypeCtorInjStatement Σ ->
    DeepTypeComparisonComplete Σ -> CompleteStatement Σ.
Proof. exact @complete_closed. Qed.

(** The declaration check accepts lets before and after products. *)
Example checked_cofix_type_allows_nested_lets nl b B na A nr c C i u args :
  cofix_telescope (tLetIn nl b B (tProd na A (tLetIn nr c C (mkApps (tInd i u) args)))).
Proof.
  apply (check_one_cofix_telescope
    (mkdef term nl (tLetIn nl b B (tProd na A (tLetIn nr c C (mkApps (tInd i u) args))))
      (tRel 0) 0) i.(inductive_mind)).
  unfold check_one_cofix. cbn [dtype decompose_prod_assum].
  rw decompose_prod_assum_mkApps /= decompose_app_mkApps //.
  now destruct i.
Qed.

Section ComparisonTests.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).
Context (hCase : CaseRightStatement Σ) (hProjRed : ProjRhsStatement Σ).
Context (hInj : DeepTypeCtorInjStatement Σ)
  (hTypeComplete : DeepTypeComparisonComplete Σ).

(** The examples below still take endpoint typing as an argument; it is no
    longer assumed, but derived from the two remaining endpoint-typing
    obligations, the sort coherence that follows from normalization, and the
    assumed Property 1 in its sorted presentation. *)
Let boundary : CumulTypingStatement Σ :=
  cumul_typing hIndLF hCtorLF hCase hProjRed
    PCUICDeepTypeJoin.sort_coherence_deep
    (PCUICSortedInjectivity.sorted_type_ctor_inj_of_deep hInj).

(** Cofix completeness needs only the shared type-comparison obligation. *)
Example cofix_conversion_coincidence Γ pb mfix idx args u A :
  (cumulSpec0 typing Σ Γ pb (mkApps (tCoFix mfix idx) args) u A ->
    conv_check Σ Γ pb (mkApps (tCoFix mfix idx) args) u A) ×
  (conv_check Σ Γ pb (mkApps (tCoFix mfix idx) args) u A ->
    cumulSpec0 typing Σ Γ pb (mkApps (tCoFix mfix idx) args) u A).
Proof using wfΣ norm hIndLF hCtorLF hCase
  hProjRed hInj hTypeComplete.
  exact (coincidence hIndLF hCtorLF hCase hProjRed
           hInj hTypeComplete Γ pb _ u A).
Qed.

(** Proof bodies may differ or contain redexes; only their proposition matters. *)
Example comparison_accepts_erased_proofs Γ t u P
  (ht : typing Σ Γ t P) (hu : typing Σ Γ u P)
  (hP : deep_type Σ Γ P (nfRel 0) sProp) :
  proj1_sig (compare_normalization_witnesses (wfΣ := wfΣ) boundary hTypeComplete hIndLF hCtorLF (pb := Conv)
    (dn_normal_irrel Σ Γ t P (nfRel 0) ht hP)
    (dn_normal_irrel Σ Γ u P (nfRel 0) hu hP)) = true.
Proof. reflexivity. Qed.

(** Comparing propositions is distinct from comparing their erased proofs. *)
Example comparison_rejects_distinct_propositions Γ t u
  (ht : deep_normal Σ Γ t (nfRel 0) (tSort sProp) (nfSort sProp) (Sort.super sProp))
  (hu : deep_normal Σ Γ u (nfRel 1) (tSort sProp) (nfSort sProp) (Sort.super sProp)) :
  proj1_sig (compare_normalization_witnesses (wfΣ := wfΣ) boundary hTypeComplete hIndLF hCtorLF (pb := Conv) ht hu) = false.
Proof. reflexivity. Qed.

Example rejection_refutes_declarative_conversion Γ t u
  (ht : deep_normal Σ Γ t (nfRel 0) (tSort sProp) (nfSort sProp) (Sort.super sProp))
  (hu : deep_normal Σ Γ u (nfRel 1) (tSort sProp) (nfSort sProp) (Sort.super sProp)) :
  cumulSpec0 typing Σ Γ Conv t u (tSort sProp) -> False.
Proof.
  exact (proj2_sig (compare_normalization_witnesses (wfΣ := wfΣ) boundary hTypeComplete hIndLF hCtorLF ht hu)).
Qed.

Example checking_a_different_proposition_rejects Γ t P Q
  (ht : typing Σ Γ t P)
  (hP : deep_type Σ Γ P (nfRel 0) sProp) (hQ : deep_type Σ Γ Q (nfRel 1) sProp) :
  proj1_sig (check_inferred_type_from_normals (wfΣ := wfΣ) boundary hTypeComplete hInj hIndLF hCtorLF ht hP hQ) = false.
Proof. reflexivity. Qed.

Example rejected_expected_type_has_no_typing Γ t P Q
  (ht : typing Σ Γ t P)
  (hP : deep_type Σ Γ P (nfRel 0) sProp) (hQ : deep_type Σ Γ Q (nfRel 1) sProp) :
  typing Σ Γ t Q -> False.
Proof.
  exact (proj2_sig (check_inferred_type_from_normals (wfΣ := wfΣ) boundary hTypeComplete hInj hIndLF hCtorLF ht hP hQ)).
Qed.

Example unsupported_telescopes_have_no_verdict Γ t u A n m nA nB s s'
  (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Γ u m A nB s') :
  check_conversion_telescopes Σ.1 = false ->
  option_map (@proj1_sig _ _) (check_normalized_conversion (wfΣ := wfΣ) boundary hTypeComplete (pb := Conv) ht hu) = None.
Proof. intro h. now rw check_normalized_conversion_answer h. Qed.
End ComparisonTests.
