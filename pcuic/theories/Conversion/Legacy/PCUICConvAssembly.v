(* Distributed under the terms of the MIT license. *)
(** Assemble legacy reduction soundness, conversion soundness, subject
   reduction, record eta, and type conversion from their named dependencies.
   Section parameters remain explicit in each resulting theorem's type.
   Longer notes: [proof-commentary-legacy.md#pcuicconvassembly]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet
     PCUICValidity PCUICValidityProj PCUICProjTypeValid PCUICValidityFull
     PCUICIndSpine PCUICRecordEta
     PCUICCumulTyping
     PCUICEquality PCUICAlgoConv PCUICAlgoConvSound PCUICAlgoConvProps PCUICTypeShape
     PCUICSortRelevance.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICAlgoConvType
     PCUICWhnfProgress PCUICWhredSR
     PCUICAlgoConvRename PCUICOpenStatements PCUICSoundnessOf.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Assembly.
Context {cf : checker_flags}.

(* Assemble the section's explicit dependencies. Projection sorting comes
   from the record telescope theorem, while relevant iota reconstructs its
   relevance certificate from the declaration. *)
Context (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
        (* For [wh_iota_irrel]: the rule chooses its own index list and
           [type_Case] has its own, so the irrelevance and branch type premises
           have to move between them. *)
        (hiotaidx : forall Σ : global_env_ext, wf Σ ->
            iota_irrel_indices_independent Σ)
        (* [wh_iota_irrel] guards on the DEEP TEST and [cumul_iota_irrel] on a
           declarative conversion; this maps one onto the other.  It is
           [PCUICNormal.DeepTypeComparisonSound]. *)
        (hdeepsound : forall Σ : global_env_ext, wf Σ ->
            DeepTypeComparisonSound Σ).

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v.  Both are statements about
    the shape of a record constructor's type; neither mentions the
    eta-expanded term. *)
Context (hCtorParams : forall Σ : global_env_ext, wf Σ ->
            @ctor_param_telescope cf Σ)
        (hRecordProj : forall Σ : global_env_ext, wf Σ ->
            @record_proj_telescope cf Σ).

(** (O10)'s third half, [record_eta_ctor_spine] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  [cumul_Construct] does not compare a
    spine, so the rebuilt record constructor has to be reached from the bare
    head by a chain of [cumul_App]s, and this is that chain. *)
Context (hCtorSpine : forall Σ : global_env_ext, wf Σ ->
            @record_eta_ctor_spine cf Σ).

(** [cumul_typing_gaps] of PCUICCumulTyping.v: the named obligations
    [cumulSpec0_typing] rests on, i.e. what it takes to read typings of the
    two sides off a declarative conversion.  Taken as one record because that
    is how [cumulSpec0_typing] and its clients consume it.

    Its first field, [validity_global], is a THEOREM and so costs nothing.
    Its other fields are genuinely open here, though PCUICIotaTyping.v and
    PCUICCongrRight.v reduce several of them further, to statements about a
    constructor spine; wiring those reductions into a builder for this record
    is a separate piece of assembly and is not done here. *)
Context (gaps : forall Σ : global_env_ext, wf Σ -> CumulTypingStatement Σ).

(** (O14), [NeTypeEqStatement] of Conversion/Legacy/PCUICAlgoConv.v: two types of the
    same NEUTRAL term are comparable.  This is logrel-mltt's [neTypeEq], and
    it is the only thing (O3) still needs beyond (O2) and (O10).  The
    consequence (O3) actually consumes, [ConvTypeIndependenceStatement], is
    derived from it below, so it is not assumed separately. *)
Context (hNeTypeEq : @NeTypeEqStatement cf).

(** Additional type-conversion dependencies: constructor and cofixpoint
   reindexing, sort relevance, rigid-head exclusion, and comparison of record
   projection type indices. *)
Context (hConstructReindex : @ConstructReindexEnvStatement cf).

Context (hCoFixReindex : @CoFixReindexEnvStatement cf).

(* Consistency of the deep test the irrelevant match guards on, and its
   transport along a context change: what separates [wh_iota_irrel] from
   [whne_tCase_irrel], and what moves their guards.  See
   Conversion/Legacy/PCUICNormalLegacy.v. *)
Context (hTestMove : forall (Σ : global_env_ext) (wfΣ : wf Σ),
            @IrrelevantTestMoveStatement cf Σ wfΣ).
Context (hTestConsistent : forall Σ : global_env_ext, wf Σ ->
            IrrelevantCaseTestConsistent Σ)
        (hNoSortSProp : forall Σ : global_env_ext, wf Σ -> @no_sort_at_sProp cf Σ)
        (hArityReach : forall Σ : global_env_ext, wf Σ ->
            @arity_reach_not_sort cf Σ)
        (hRelUniq : @RelSortUniqueEnvStatement cf)
        (hProjIndices : @ProjIndicesEnvStatement cf).

(* ========================================================================== *)
(** * Validity, and the two halves of (O10)                                   *)
(* ========================================================================== *)

(** Validity, which costs nothing: PCUICValidityFull.v runs the induction with
    [isType] as its predicate and fills all five global head cases, four of
    them outright and [type_Proj] from the rule's own premise. *)
Definition assembled_validity_global (Σ : global_env_ext) (wfΣ : wf Σ)
  : validity_global Σ :=
  @validity_global_of cf Σ wfΣ.

(** (O10)'s first half.  [ind_spine_inversion] is proved in PCUICIndSpine.v
    from validity alone, so it costs nothing at all. *)
Definition assembled_ind_spine (Σ : global_env_ext) (wfΣ : wf Σ)
  : ind_spine_inversion Σ :=
  @PCUICIndSpine.ind_spine_inversion cf Σ wfΣ (assembled_validity_global Σ wfΣ).

(** (O10)'s second half, [record_eta_typing] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  PCUICRecordEta.v proves it from
    validity, [ind_spine_inversion] and the two telescope facts; the first two
    are supplied above, so what is left of it is exactly [hCtorParams] and
    [hRecordProj]. *)
Definition assembled_record_eta (Σ : global_env_ext) (wfΣ : wf Σ)
  : record_eta_typing Σ :=
  @PCUICRecordEta.record_eta_typing_of cf Σ wfΣ
    (assembled_ind_spine Σ wfΣ)
    (hCtorParams Σ wfΣ) (hRecordProj Σ wfΣ).

(* ========================================================================== *)
(** * (O10)                                                                   *)
(* ========================================================================== *)

(** Pairwise record eta implies the declarative [cumul_η_record]. *)
Theorem assembled_eta_record_pairwise : @EtaRecordPairwiseStatement cf.
Proof using hCtorParams hRecordProj hCtorSpine.
  exact (O10_eta_record_pairwise assembled_ind_spine assembled_record_eta
           hCtorSpine).
Qed.

(* ========================================================================== *)
(** * (O2)                                                                    *)
(* ========================================================================== *)

(** One strategy step is a declarative conversion. *)
Theorem assembled_whred1_cumulSpec : @Whred1CumulSpecStatement cf.
Proof using hbeta hiotaidx hdeepsound.
  exact (O2_whred1_cumulSpec hbeta hiotaidx hdeepsound).
Qed.

(* ========================================================================== *)
(** * (O14), the consequence (O3) consumes                                    *)
(* ========================================================================== *)

(** [ne_type_eq_implies_type_independence] of
    Conversion/Legacy/PCUICAlgoConvProps.v: the retyping bundle turns the neutral
    type uniqueness principle into the form [cd_ne] wants. *)
Definition assembled_conv_type_independence : @ConvTypeIndependenceStatement cf :=
  ne_type_eq_implies_type_independence gaps hNeTypeEq.

(* ========================================================================== *)
(** * (O3), at both layers                                                    *)
(* ========================================================================== *)

Theorem assembled_algo_impl_spec : @AlgoImpliesSpecStatement cf.
Proof using hbeta hiotaidx hdeepsound hCtorParams hRecordProj hCtorSpine gaps hNeTypeEq.
  exact (O3_algo_impl_spec hbeta hiotaidx hdeepsound
           assembled_ind_spine assembled_record_eta hCtorSpine
           assembled_conv_type_independence).
Qed.

(** (O3) in the CHECK form, which carries NEITHER [wf Σ] NOR [wf_local Σ Γ],
    while [AlgoImpliesSpecStatement] above carries both.  The check form is
    therefore formally STRONGER, and this lemma is what shows the difference
    costs nothing: [wf Σ] is a section hypothesis wherever the statement is
    used, and [wf_local Σ Γ] does not have to be supplied at all, since
    [conv_check_wf_local] reads it off the derivation itself ([cc_red] carries
    a typing of the type, and typing carries its own well formed context).

    The consuming files apply [algo_impl_spec_check_of] of
    Conversion/Legacy/PCUICSoundnessOf.v rather than this lemma, which cannot serve
    them because it requires Conversion/Legacy/PCUICAlgoConvType.v and hence
    Conversion/Legacy/PCUICAlgoConvSubst.v. *)
Theorem assembled_algo_impl_spec_check (Σ : global_env_ext) (wfΣ : wf Σ) :
  AlgoImpliesSpecCheckStatement Σ.
Proof using hbeta hiotaidx hdeepsound hCtorParams hRecordProj hCtorSpine gaps
      hNeTypeEq.
  intros Γ pb t u A h.
  exact (assembled_algo_impl_spec Σ Γ pb t u A wfΣ (conv_check_wf_local h) h).
Qed.


Theorem assembled_neutral_impl_spec : @NeutralImpliesSpecStatement cf.
Proof using hbeta hiotaidx hdeepsound hCtorParams hRecordProj hCtorSpine gaps hNeTypeEq.
  exact (O3_neutral_impl_spec hbeta hiotaidx hdeepsound
           assembled_ind_spine assembled_record_eta hCtorSpine
           assembled_conv_type_independence).
Qed.

(** The two projections of the same mutual induction, which is what
    [AlgoImpliesSpecCheckStatement] and [AlgoImpliesSpecWhnfStatement] of
    Conversion/Legacy/PCUICOpenStatements.v are.  Written here as applications of
    Conversion/Legacy/PCUICSoundnessOf.v rather than as a second copy of the wiring,
    so that the two files cannot drift: that file is the one the consuming
    files use, since this one is out of their reach. *)
Definition assembled_O3A (Σ : global_env_ext) (wfΣ : wf Σ) :
  AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ
    (hbeta Σ wfΣ) (hiotaidx Σ wfΣ) (hdeepsound Σ wfΣ)
    (hCtorParams Σ wfΣ) (hRecordProj Σ wfΣ) (hCtorSpine Σ wfΣ)
    assembled_conv_type_independence.

Definition assembled_O3D (Σ : global_env_ext) (wfΣ : wf Σ) :
  AlgoImpliesSpecWhnfStatement Σ :=
  @algo_impl_spec_whnf_of cf Σ wfΣ
    (hbeta Σ wfΣ) (hiotaidx Σ wfΣ) (hdeepsound Σ wfΣ)
    (hCtorParams Σ wfΣ) (hRecordProj Σ wfΣ) (hCtorSpine Σ wfΣ)
    assembled_conv_type_independence.

(* ========================================================================== *)
(** * (O1) at the strategy                                                    *)
(* ========================================================================== *)

(** Subject reduction for ONE [whred1] step, which is the form
    Conversion/Legacy/PCUICWhnfProgress.v asks for.  Conversion/Legacy/PCUICWhredSR.v proves
    it from the retyping bundle and (O2)'s two other gaps, and adds no debt of
    its own: every field of its [whred_sr_gaps] is one of those. *)
Theorem assembled_whred1_sr (Σ : global_env_ext) (wfΣ : wf Σ) :
  @whred1_subject_reduction cf Σ.
Proof using gaps hbeta hiotaidx hdeepsound.
  exact (@whred1_sr_from_named_debt cf Σ wfΣ (gaps Σ wfΣ) (hbeta Σ wfΣ)
           (hiotaidx Σ wfΣ) (hdeepsound Σ wfΣ)).
Qed.

(* ========================================================================== *)
(** * (O4)                                                                    *)
(* ========================================================================== *)

(** (O4)'s constructor side condition, [hConstr], from
    [no_constructor_at_sort_from_reach] of PCUICRecordEta.v: a constructor
    spine is never typed at a sort, given [arity_reach_not_sort]. *)
Definition assembled_no_constructor_at_sort
  (Σ : global_env_ext) Γ i k u args S (wfΣ : wf Σ) :
  Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False :=
  @PCUICRecordEta.no_constructor_at_sort_from_reach cf Σ wfΣ
    (hArityReach Σ wfΣ) Γ i k u args S.

(** And [hCoFixTy], the [cd_CoFix] side condition, from the SAME hypothesis:
    PCUICRecordEta.v's [no_cofix_at_sort_from_reach] needs no more than
    [arity_reach_not_sort], since a bare cofixpoint reaches only [ar_arity]
    and [ar_step]. *)
Definition assembled_no_cofix_at_sort
  (Σ : global_env_ext) Γ mfix idx S (wfΣ : wf Σ) :
  Σ ;;; Γ |- tCoFix mfix idx : tSort S -> False :=
  @PCUICRecordEta.no_cofix_at_sort_from_reach cf Σ
    (hArityReach Σ wfΣ) Γ mfix idx S.

(** Admissibility of type conversion for the algorithmic judgement. *)
Theorem assembled_algo_type_conversion : @AlgoTypeConversionStatement cf.
Proof using hbeta hiotaidx hdeepsound hCtorParams hRecordProj gaps hNeTypeEq
            hTestMove hTestConsistent hNoSortSProp hArityReach hRelUniq
            hCoFixReindex hConstructReindex hProjIndices hCtorSpine.
  exact (algo_type_conversion hTestConsistent hdeepsound
           gaps hTestMove hNoSortSProp hArityReach
           hCoFixReindex hRelUniq
           hbeta hiotaidx
           hCtorParams hRecordProj hCtorSpine
           assembled_conv_type_independence
           hConstructReindex hProjIndices).
Qed.

(* ========================================================================== *)
(** * (O5), deliberately not wired                                            *)
(*                                                                            *)
(*  (O5), symmetry at [Conv], would fit here: Conversion/Legacy/PCUICAlgoConvSym.v    *)
(*  proves it under [relevance_exclusive], [no_sort_at_sProp],                 *)
(*  [cumul_typing_gaps] and (O1) at [whred1], and every one of those is        *)
(*  already a hypothesis of this section or assembled above.  Wiring it is     *)
(*  a one-line addition, not done here.                                        *)
(* ========================================================================== *)

End Assembly.

(* Section dependencies appear as theorem arguments, so [Print Assumptions]
   alone does not list them. Inspect the assembled theorem types for the
   complete interfaces. *)
