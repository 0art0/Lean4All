(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICRecordEta PCUICNormalReduction PCUICNormalReductionSound
  PCUICAlgoConvHybrid PCUICAlgoConvHybridSound PCUICNormal.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma hybrid_red_whred {cf : checker_flags} {Σ Γ A t u} :
  hybrid_red_typed Σ Γ A t u -> whred Σ Γ t u.
Proof.
  induction 1 as [t ht|t v u ht r rr IH].
  - exact (dn_red_refl Σ Γ t).
  - exact (dn_red_step Σ Γ t v u r IH).
Qed.

Section Soundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).

Theorem hybrid_reduction_sound_from_normalization : HybridReductionSound Σ.
Proof.
  intros Γ A t u h.
  exact (deep_whred_typed_sound hTest Γ t u A
    (hybrid_red_source _ _ _ _ _ h) (hybrid_red_target _ _ _ _ _ h)
    (hybrid_red_whred h)).
Qed.

(** Normalization supplies the reduction certificates; local test
    consistency supplies their uniqueness. The declaration obligations for
    record eta are kept explicit. This route needs neither product-path
    injectivity, specification endpoint typing, nor an independent theorem
    about the soundness of the deep comparator. *)
Theorem hybrid_sound_from_normalization
    (hParams : @ctor_param_telescope cf Σ) (hProjs : @record_proj_telescope cf Σ)
    (hRetype : SpecRetypeStatement Σ)
    Γ pb t u A :
  hybrid_conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof.
  exact (hybrid_impl_spec_of_red_sound hybrid_reduction_sound_from_normalization
    hParams hProjs hRetype Γ pb t u A).
Qed.

Theorem hybrid_ne_sound_from_normalization
    (hParams : @ctor_param_telescope cf Σ) (hProjs : @record_proj_telescope cf Σ)
    (hRetype : SpecRetypeStatement Σ)
    Γ pb t u A :
  hybrid_conv_ne Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof.
  exact (hybrid_ne_impl_spec_of_red_sound hybrid_reduction_sound_from_normalization
    hParams hProjs hRetype Γ pb t u A).
Qed.
End Soundness.
