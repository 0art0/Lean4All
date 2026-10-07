(* Distributed under the terms of the MIT license. *)
(** * Normal-form comparison and declarative conversion

    The comparison is [normal_form_eqb Σ n m = true], and declarative
    conversion is [cumulSpec0 typing Σ Γ Conv t u A]. Both terms have the
    same assigned type [A]. The index [Conv] fixes declarative conversion.

    [normal_derivation_comparison_iff] states the equivalence for the
    computational [normal_derivation]. Besides well-formedness,
    normalization existence, [Property1], and [CertifiedNeutralAppComparison], its completeness
    direction uses [computational_normal_certification] to recover certified
    derivations with the same forms from the supplied typing evidence.
    [certify_computational_projection_step] certifies computational projection
    reduction from source typing, including convertible parameters.

    [certified_normal_comparison_iff] gives the equivalence for supplied
    certified derivations using the existing completeness assumptions.

    Conversion carries evidence in [Type], so [<~>] is the equivalence
    consisting of a function in each direction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound
  PCUICComputationalNormalComparison PCUICComputationalNormalCertification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Equivalence.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Context (hInj : Property1 Σ) (hApp : CertifiedNeutralAppComparison Σ).

(** The certified derivations contain the typing evidence for both terms. *)
Theorem certified_normal_comparison_iff
    {Γ t u A n m nA mA s s'}
    (ht : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (hu : TypingCertificates.deep_normal Σ Γ u m A mA s') :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ Γ t u A n m nA mA s s' ht hu).
  - exact (deep_normal_comparison_complete wfΣ hNorm hInj hApp
      Γ t u A n m nA mA s s' ht hu).
Qed.

(** Equivalence for two well-typed terms and their supplied computational
    normalizations. The stored type sorts are justified by the two sorting
    premises. Certification is obtained from well-formedness and [Property1]. *)
Theorem normal_derivation_comparison_iff
    {Γ t u A n m nA mA s s'}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
    (hAs : typing Σ Γ A (tSort s))
    (hAs' : typing Σ Γ A (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ u m A mA s')) :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - intro e.
    eapply (ComputationalComparison.comp_deep_normal_comparison_sound
      wfΣ hInj hn hm e).
    + exact (ComputationalComparison.comp_sorted_at_here hAs).
    + exact (ComputationalComparison.comp_sorted_at_here hAs').
    + exact ht.
    + exact hu.
  - exact (deep_normal_comparison_complete wfΣ hNorm hInj hApp
      Γ t u A n m nA mA s s'
      (computational_normal_certification wfΣ hInj Γ t A n nA s ht hAs hn)
      (computational_normal_certification wfΣ hInj Γ u A m mA s' hu hAs' hm)).
Qed.

End Equivalence.


(** A computational projection step can be certified from source typing.
    The source and constructor instances are compared, and parameters may be
    convertible. The field's typing and the constructor telescope are recovered
    from the source. *)
Theorem certify_computational_projection_step
    {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ)
    {Γ p u pars s args u' arg T}
    (ht : typing Σ Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T)
    (hnth : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg)
    (eu : normal_form_eqb Σ (normal_instance u) (normal_instance u') = true) :
  TypingCertificates.whred1 Σ Γ
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg.
Proof.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hc _]]]]]]].
  eapply TypingCertificates.dn_proj.
  - exact ht.
  - exact (ComputationalSoundness.projected_field_retyping wfΣ hInj
      Γ p u pars s args u' arg hnth eu T ht).
  - exact hnth.
  - exact hd.
  - eapply (ComputationalSoundness.constructor_telescope_at_compared_instance
      wfΣ (declared_projection_constructor' hd) hc cu).
    apply (proj1 (normal_instance_eqb_spec Σ _ _)).
    exact (normal_form_eqb_sym Σ _ _ eu).
  - exact eu.
Qed.
