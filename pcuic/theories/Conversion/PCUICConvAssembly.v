(* Distributed under the terms of the MIT license. *)
(** * Assembling the conversion development: what is actually still assumed.

    Several of the files that DISCHARGE an obligation have to import the file
    that STATES it, in order to take the statement verbatim.  So the discharges
    cannot be wired inside the client, and this file is where they meet, the
    way PCUICValidityFull.v is for validity.

    The point of the file is that its theorems' hypotheses are, by
    construction, exactly what the development still assumes.  Anything not
    listed here is proved.

    Five obligations of Conversion/PCUICAlgoConv.v are assembled below, in
    dependency order: (O10), (O2), (O3), (O1) at the strategy, and (O4).  The
    reader who wants only the bottom line should skip to the block comment at
    the end of the file, which lists, per statement, the named hypotheses it
    rests on. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet
     PCUICValidity PCUICValidityProj PCUICProjTypeValid PCUICValidityFull
     PCUICIndSpine PCUICRecordEta
     PCUICCumulTyping
     PCUICEquality PCUICAlgoConv PCUICAlgoConvSound PCUICAlgoConvProps PCUICTypeShape
     PCUICSortRelevance PCUICNormal PCUICAlgoConvType
     PCUICWhnfProgress PCUICWhredSR
     PCUICAlgoConvRename PCUICOpenStatements PCUICSoundnessOf.
From MetaRocq.PCUIC Require Import PCUICOpenStatementsCore.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Assembly.
Context {cf : checker_flags}.

(* ========================================================================== *)
(** * What is still open                                                      *)
(*                                                                            *)
(*  Every hypothesis of this section is a named statement proved nowhere on    *)
(*  this branch.  Nothing else is assumed: each theorem below is built from    *)
(*  these and from results that end in [Qed].                                  *)
(* ========================================================================== *)

Context (hinj : @ChainTypeConstructorsInj_env cf)
        (hlet : @LetInSortInv_env cf).

(** What validity costs, [PCUICIndSpine.telescope_chain_app_env], is now
    DERIVED from the two above rather than assumed: section 120 of
    TO_REVIEW.md.  It is kept under its old name so that everything below
    reads as it did. *)
Let vgp : @telescope_chain_app_env cf :=
  @telescope_chain_app_env_of_inj cf hinj hlet.

(** (O2)'s two gaps other than validity, [beta_obligation] and
    [relevance_indices_independent] of Conversion/PCUICAlgoConvSound.v.  Each
    is documented where it is defined. *)
Context (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
        (hrelidx : forall Σ : global_env_ext, wf Σ ->
            relevance_indices_independent Σ)
        (* For [wh_iota_irrel]: the rule chooses its own index list and
           [type_Case] has its own, so the irrelevance and branch type premises
           have to move between them.  Same shape as [hrelidx]. *)
        (hiotaidx : forall Σ : global_env_ext, wf Σ ->
            iota_irrel_indices_independent Σ).

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v.  Both are statements about
    the shape of a record constructor's type; neither mentions the
    eta-expanded term. *)
Context (hCtorParams : forall Σ : global_env_ext, wf Σ ->
            @ctor_param_telescope cf Σ)
        (hRecordProj : forall Σ : global_env_ext, wf Σ ->
            @record_proj_telescope cf Σ).

(** (O10)'s third half, [record_eta_ctor_spine] of
    Conversion/PCUICAlgoConvSound.v.  [cumul_Construct] does not compare a
    spine, so the rebuilt record constructor has to be reached from the bare
    head by a chain of [cumul_App]s, and this is that chain. *)
Context (hCtorSpine : forall Σ : global_env_ext, wf Σ ->
            @record_eta_ctor_spine cf Σ).

(** [cumul_typing_gaps] of PCUICCumulTyping.v: the named obligations
    [cumulSpec0_typing] rests on, i.e. what it takes to read typings of the
    two sides off a declarative conversion.  Taken as one record because that
    is how [cumulSpec0_typing] and its clients consume it.

    NOT independent of [hinj] and [hlet]: its first field is
    [validity_global], which [assembled_validity_global] below produces from
    those two alone, through [vgp].  Its other
    fields are genuinely open here, though PCUICIotaTyping.v and
    PCUICCongrRight.v reduce several of them further, to statements about a
    constructor spine; wiring those reductions into a builder for this record
    is a separate piece of assembly and is not done here. *)
Context (gaps : forall Σ : global_env_ext, wf Σ -> cumul_typing_gaps Σ).

(** (O14), [NeTypeEqStatement] of Conversion/PCUICAlgoConv.v: two types of the
    same NEUTRAL term are comparable.  This is logrel-mltt's [neTypeEq], and
    it is the only thing (O3) still needs beyond (O2) and (O10).  The
    consequence (O3) actually consumes, [ConvTypeIndependenceStatement], is
    derived from it below, so it is not assumed separately. *)
Context (hNeTypeEq : @NeTypeEqStatement cf).

(** (O4)'s side conditions other than (O3) and the retyping bundle.

    - [relevance_exclusive] (Conversion/PCUICNormal.v): a term is not both
      relevant and irrelevant;
    - [no_sort_at_sProp] (Conversion/PCUICSortRelevance.v): a sort is never
      typed at [sProp];
    - [ChainReductionComplete], the reduction half of Property 1, which is all
      "a constructor spine is not a type" now costs: section 5 of
      PCUICRecordEta.v derives [arity_reach_not_sort] from the head view and
      this, and (O4)'s [hConstr] comes from it by
      [no_constructor_at_sort_from_reach], so neither [hConstr] nor
      [arity_reach_not_sort] is assumed;
    - [hRelUniq]: the relevance of the sort a type is typed at does not depend
      on which sorting derivation is used;
    - [hProjIndices]: the [cd_eta_record] residue of (O4), a comparison of the
      two TYPE INDICES, for the two parameter spines and the two universe
      instances that [cd_Ind] relates.  The looser shape that compares the two
      full PROJECTION TYPES, with the two parameter spines unrelated, is
      REFUTABLE: by [proj_types_refutes] of Conversion/PCUICSubstAudit.v it
      makes every comparison of two projections of the same name vacuous.
      This statement avoids it because the spines it relates are tied to each
      other by [cd_Ind]. *)
Context (hConstructReindex : @ConstructReindexEnvStatement cf).

Context (hCoFixReindex : @CoFixReindexEnvStatement cf).

Context (hRelExcl : forall Σ : global_env_ext, wf Σ -> relevance_exclusive Σ)
        (hNoSortSProp : forall Σ : global_env_ext, wf Σ -> @no_sort_at_sProp cf Σ)
        (hRed : @ChainReductionComplete_env cf)
        (hRelUniq : @RelSortUniqueEnvStatement cf)
        (hProjIndices : @ProjIndicesEnvStatement cf).

(** What both "a constructor spine is not a type" and "a bare cofixpoint is not
    a type" reduce to, DERIVED rather than assumed: section 5 of
    PCUICRecordEta.v proves [arity_reach_not_sort] from Property 1, its
    reduction half, both inputs to [arity_reach_not_sort_of] coming out of the
    head view.  Section 121 of TO_REVIEW.md records the wiring; the old name is
    kept. *)
Let hArityReach : forall Σ : global_env_ext, wf Σ -> @arity_reach_not_sort cf Σ :=
  @arity_reach_not_sort_env_of_inj cf hRelExcl hinj hRed.

(* ========================================================================== *)
(** * Validity, and the two halves of (O10)                                   *)
(* ========================================================================== *)

(** Validity, from the ONE fact it costs.  There is nothing to assemble any
    more: PCUICValidityFull.v runs the induction with [isType] as its predicate
    and fills all five global head cases, four of them outright and [type_Proj]
    from the induction hypothesis at the scrutinee. *)
Definition assembled_validity_global (Σ : global_env_ext) (wfΣ : wf Σ)
  : validity_global Σ :=
  @validity_global_of_telescope_chain cf Σ wfΣ vgp.

(** (O10)'s first half.  [ind_spine_inversion] is proved in PCUICIndSpine.v
    from validity alone, so it costs nothing beyond [hinj] and [hlet]. *)
Definition assembled_ind_spine (Σ : global_env_ext) (wfΣ : wf Σ)
  : ind_spine_inversion Σ :=
  @PCUICIndSpine.ind_spine_inversion cf Σ wfΣ (assembled_validity_global Σ wfΣ).

(** (O10)'s second half, [record_eta_typing] of
    Conversion/PCUICAlgoConvSound.v.  PCUICRecordEta.v proves it from
    validity, [ind_spine_inversion] and the two telescope facts; the first two
    are supplied above, so what is left of it is exactly [hCtorParams] and
    [hRecordProj]. *)
Definition assembled_record_eta (Σ : global_env_ext) (wfΣ : wf Σ)
  : record_eta_typing Σ :=
  @PCUICRecordEta.record_eta_typing_of cf Σ wfΣ
    (assembled_validity_global Σ wfΣ) (assembled_ind_spine Σ wfΣ)
    (hCtorParams Σ wfΣ) (hRecordProj Σ wfΣ).

(* ========================================================================== *)
(** * (O10)                                                                   *)
(* ========================================================================== *)

(** Pairwise record eta implies the declarative [cumul_η_record]. *)
Theorem assembled_eta_record_pairwise : @EtaRecordPairwiseStatement cf.
Proof using vgp hCtorParams hRecordProj hCtorSpine.
  exact (O10_eta_record_pairwise assembled_ind_spine assembled_record_eta
           hCtorSpine).
Qed.

(* ========================================================================== *)
(** * (O2)                                                                    *)
(* ========================================================================== *)

(** One strategy step is a declarative conversion. *)
Theorem assembled_whred1_cumulSpec : @Whred1CumulSpecStatement cf.
Proof using vgp hbeta hrelidx hiotaidx.
  exact (O2_whred1_cumulSpec hinj hlet hbeta hrelidx hiotaidx).
Qed.

(* ========================================================================== *)
(** * (O14), the consequence (O3) consumes                                    *)
(* ========================================================================== *)

(** [ne_type_eq_implies_type_independence] of
    Conversion/PCUICAlgoConvProps.v: the retyping bundle turns the neutral
    type uniqueness principle into the form [cd_ne] wants. *)
Definition assembled_conv_type_independence : @ConvTypeIndependenceStatement cf :=
  ne_type_eq_implies_type_independence gaps hNeTypeEq.

(* ========================================================================== *)
(** * (O3), at both layers                                                    *)
(* ========================================================================== *)

Theorem assembled_algo_impl_spec : @AlgoImpliesSpecStatement cf.
Proof using vgp hbeta hrelidx hiotaidx hCtorParams hRecordProj hCtorSpine gaps hNeTypeEq.
  exact (O3_algo_impl_spec hinj hlet hbeta hrelidx hiotaidx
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
    Conversion/PCUICSoundnessOf.v rather than this lemma, which cannot serve
    them because it requires Conversion/PCUICAlgoConvType.v and hence
    Conversion/PCUICAlgoConvSubst.v. *)
Theorem assembled_algo_impl_spec_check (Σ : global_env_ext) (wfΣ : wf Σ) :
  AlgoImpliesSpecCheckStatement Σ.
Proof using vgp hbeta hrelidx hiotaidx hCtorParams hRecordProj hCtorSpine gaps
      hNeTypeEq.
  intros Γ pb t u A h.
  exact (assembled_algo_impl_spec Σ Γ pb t u A wfΣ (conv_check_wf_local h) h).
Qed.


Theorem assembled_neutral_impl_spec : @NeutralImpliesSpecStatement cf.
Proof using vgp hbeta hrelidx hiotaidx hCtorParams hRecordProj hCtorSpine gaps hNeTypeEq.
  exact (O3_neutral_impl_spec hinj hlet hbeta hrelidx hiotaidx
           assembled_ind_spine assembled_record_eta hCtorSpine
           assembled_conv_type_independence).
Qed.

(** The two projections of the same mutual induction, which is what
    [AlgoImpliesSpecCheckStatement] and [AlgoImpliesSpecWhnfStatement] of
    Conversion/PCUICOpenStatements.v are.  Written here as applications of
    Conversion/PCUICSoundnessOf.v rather than as a second copy of the wiring,
    so that the two files cannot drift: that file is the one the consuming
    files use, since this one is out of their reach. *)
Definition assembled_O3A (Σ : global_env_ext) (wfΣ : wf Σ) :
  AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ hinj hlet
    (hbeta Σ wfΣ) (hrelidx Σ wfΣ) (hiotaidx Σ wfΣ)
    (hCtorParams Σ wfΣ) (hRecordProj Σ wfΣ) (hCtorSpine Σ wfΣ)
    assembled_conv_type_independence.

Definition assembled_O3D (Σ : global_env_ext) (wfΣ : wf Σ) :
  AlgoImpliesSpecWhnfStatement Σ :=
  @algo_impl_spec_whnf_of cf Σ wfΣ hinj hlet
    (hbeta Σ wfΣ) (hrelidx Σ wfΣ) (hiotaidx Σ wfΣ)
    (hCtorParams Σ wfΣ) (hRecordProj Σ wfΣ) (hCtorSpine Σ wfΣ)
    assembled_conv_type_independence.

(* ========================================================================== *)
(** * (O1) at the strategy                                                    *)
(* ========================================================================== *)

(** Subject reduction for ONE [whred1] step, which is the form
    Conversion/PCUICWhnfProgress.v asks for.  Conversion/PCUICWhredSR.v proves
    it from the retyping bundle and (O2)'s two other gaps, and adds no debt of
    its own: every field of its [whred_sr_gaps] is one of those. *)
Theorem assembled_whred1_sr (Σ : global_env_ext) (wfΣ : wf Σ) :
  @whred1_subject_reduction cf Σ.
Proof using gaps hbeta hrelidx hiotaidx.
  exact (@whred1_sr_from_named_debt cf Σ wfΣ (gaps Σ wfΣ) (hbeta Σ wfΣ)
           (hrelidx Σ wfΣ) (hiotaidx Σ wfΣ)).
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
Proof using vgp hbeta hrelidx hiotaidx hCtorParams hRecordProj gaps hNeTypeEq
            hRelExcl hNoSortSProp hArityReach hRelUniq hCoFixReindex
            hConstructReindex hProjIndices hCtorSpine.
  exact (algo_type_conversion hRelExcl gaps hNoSortSProp hRed
           hCoFixReindex hRelUniq
           hinj hlet hbeta hrelidx hiotaidx
           hCtorParams hRecordProj hCtorSpine
           assembled_conv_type_independence
           hConstructReindex hProjIndices).
Qed.

(* ========================================================================== *)
(** * (O5), deliberately not wired                                            *)
(*                                                                            *)
(*  (O5), symmetry at [Conv], would fit here: Conversion/PCUICAlgoConvSym.v    *)
(*  proves it under [relevance_exclusive], [no_sort_at_sProp],                 *)
(*  [cumul_typing_gaps] and (O1) at [whred1], and every one of those is        *)
(*  already a hypothesis of this section or assembled above.  Wiring it is     *)
(*  a one-line addition, not done here.                                        *)
(* ========================================================================== *)

End Assembly.

(* ========================================================================== *)
(** * The true surface                                                        *)
(*                                                                            *)
(*  Named hypotheses per assembled statement.  What used to be the single      *)
(*  fact [vgp], one application step down a telescope, is now DERIVED from      *)
(*  [hinj], Property 1, and [hlet], inversion of a let-in typed at a sort;      *)
(*  [vgp] survives as a local abbreviation for that derivation.  Validity's     *)
(*  other cases are proved outright, the case predicate's spine by              *)
(*  [case_predicate_spine_subst] and the projection's stored type by            *)
(*  [projection_type_valid], the latter under no hypothesis at all.             *)
(*                                                                            *)
(*  assembled_eta_record_pairwise   (O10, EtaRecordPairwiseStatement)          *)
(*      vgp, hCtorParams, hRecordProj, hCtorSpine                              *)
(*                                                                            *)
(*  assembled_whred1_cumulSpec      (O2, Whred1CumulSpecStatement)             *)
(*      vgp, hbeta, hrelidx, hiotaidx                                          *)
(*                                                                            *)
(*  assembled_algo_impl_spec        (O3, AlgoImpliesSpecStatement)             *)
(*  assembled_neutral_impl_spec     (O3, NeutralImpliesSpecStatement)          *)
(*      vgp, hbeta, hrelidx, hiotaidx, hCtorParams, hRecordProj,               *)
(*      hCtorSpine, gaps, hNeTypeEq                                            *)
(*                                                                            *)
(*  assembled_whred1_sr             (O1 at whred1)                             *)
(*      hbeta, hrelidx, hiotaidx, gaps                                         *)
(*                                                                            *)
(*  assembled_algo_type_conversion  (O4, AlgoTypeConversionStatement)          *)
(*      vgp, hbeta, hrelidx, hiotaidx, hCtorParams, hRecordProj,               *)
(*      hCtorSpine, gaps, hNeTypeEq, hRelExcl, hNoSortSProp,                   *)
(*      hArityReach, hRelUniq, hCoFixReindex, hConstructReindex,               *)
(*      hProjIndices                                                           *)
(*                                                                            *)
(*  [cd_CoFix] costs exactly ONE hypothesis here, [hCoFixReindex]; the         *)
(*  other side condition it creates, that a bare cofixpoint is not a type,     *)
(*  is assembled from [hArityReach], which the constructor case needs          *)
(*  anyway.                                                                    *)
(*                                                                            *)
(*  These are not independent facts: [gaps] carries a [validity_global]        *)
(*  field that [hinj] and [hlet] already produce, so a builder for             *)
(*  [cumul_typing_gaps] would subsume it.  Nothing here is about the           *)
(*  algorithmic judgement itself except [hNeTypeEq] and [hProjIndices];        *)
(*  the rest is validity, retyping, inductive declarations and relevance.      *)
(*                                                                            *)
(*  [Print Assumptions] on each of the theorems above reports exactly          *)
(*  [PCUICCumulativitySpec.guard_checking],                                    *)
(*  [PCUICGuardCondition.guard_checking_correct] and Rocq's primitive          *)
(*  int/float/string axioms, and nothing else.  The hypotheses listed above    *)
(*  do not appear there, and that is the point: section discharge turns each   *)
(*  of them into an ARGUMENT of the theorem, so it is visible in the type      *)
(*  rather than hidden in the axiom table.                                     *)
(* ========================================================================== *)
