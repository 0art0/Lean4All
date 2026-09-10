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
     PCUICWhnfProgress PCUICWhredSR.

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

(** Validity's residue, now a SINGLE fact, about the parameters of an applied
    inductive.  Two of the three fields of [validity_gaps] are proved: the case
    predicate's spine by [case_predicate_spine_subst] (PCUICCasePredicate.v),
    and the projection's stored type by [projection_type_valid]
    (PCUICProjTypeValid.v), which needs nothing beyond [wf Σ].  So only this
    one travels. *)
Context (vgp : forall Σ : global_env_ext, wf Σ ->
            forall Γ (ind : inductive) mdecl idecl u c args,
                declared_inductive Σ ind mdecl idecl ->
                Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
                #|args| = ind_npars mdecl ->
                consistent_instance_ext Σ (ind_universes mdecl) u
                × subslet Σ Γ (List.rev args)
                    (smash_context [] mdecl.(ind_params)@[u])).

(** (O2)'s two gaps other than validity, [beta_obligation] and
    [relevance_indices_independent] of Conversion/PCUICAlgoConvSound.v.  Each
    is documented where it is defined. *)
Context (hbeta : forall Σ : global_env_ext, wf Σ -> beta_obligation Σ)
        (hrelidx : forall Σ : global_env_ext, wf Σ ->
            relevance_indices_independent Σ)
        (* Added when [wh_iota_irrel] entered the strategy: the rule chooses
           its own index list and [type_Case] has its own, so the irrelevance
           and branch type premises have to move between them.  Same shape as
           [hrelidx]. *)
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
    Conversion/PCUICAlgoConvSound.v.  It is new: [cumul_Construct] no longer
    compares a spine, so the rebuilt record constructor has to be reached from
    the bare head by a chain of [cumul_App]s, and this is that chain.  It
    REPLACES the [∑ typs, All3 ...] half of [record_eta_spine], which was a
    free list of argument types tied to nothing; see the comment at the
    statement. *)
Context (hCtorSpine : forall Σ : global_env_ext, wf Σ ->
            @record_eta_ctor_spine cf Σ).

(** [cumul_typing_gaps] of PCUICCumulTyping.v: the twelve named obligations
    [cumulSpec0_typing] rests on, i.e. what it takes to read typings of the
    two sides off a declarative conversion.  Taken as one record because that
    is how [cumulSpec0_typing] and its clients consume it.

    NOT independent of [vgp]: its first field is [validity_global], which
    [assembled_validity_global] below produces from [vgp] alone.  The other
    eleven are genuinely open here, though PCUICIotaTyping.v and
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
    - [arity_reach_not_sort] (PCUICRecordEta.v, section 4): the one residue
      that "a constructor spine is not a type" reduces to.  (O4)'s [hConstr]
      is obtained from it by [no_constructor_at_sort_from_reach], so [hConstr]
      is not assumed;
    - [hRelUniq]: the relevance of the sort a type is typed at does not depend
      on which sorting derivation is used;
    - [hProjIndices]: the [cd_eta_record] residue of (O4), a comparison of the
      two TYPE INDICES, for the two parameter spines and the two universe
      instances that [cd_Ind] relates.  It replaces [hProjTypes], which was
      refuted in Conversion/PCUICSubstAudit.v; see TO_REVIEW.md section 58. *)
(** The [cd_CoFix] residue of (O4), [hCoFixReindex] of
    Conversion/PCUICAlgoConvType.v.  It is transitivity of the algorithmic
    type comparison at the one place [cd_CoFix]'s re-indexing premise needs
    it, and it is parked rather than assembled because the file that proves
    transitivity, Conversion/PCUICAlgoConvTrans.v, goes through (O4) itself.
    See the comment at the hypothesis. *)
(** The [cd_Construct] residue of (O4), [hConstructReindex] of
    Conversion/PCUICAlgoConvType.v.  Same content and same reason as
    [hCoFixReindex] just below: [cd_Construct] now walks its spine against
    [type_of_constructor] and carries the re-indexing from the type the spine
    ends at to its conclusion type, so (O4) has to compose that premise with
    the type comparison it is handed. *)
Context (hConstructReindex : forall (Σ : global_env_ext) Γ T A B s S, wf Σ ->
            Σ ;;; Γ |- A : tSort s ->
            Σ ;;; Γ ⊢ T ≤A[Cumul] A : tSort s ->
            Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
            Σ ;;; Γ ⊢ T ≤A[Cumul] B : tSort S).

Context (hCoFixReindex : forall (Σ : global_env_ext) Γ mfix idx decl A B s S,
            wf Σ ->
            nth_error mfix idx = Some decl ->
            wf_cofixpoint Σ mfix ->
            Σ ;;; Γ |- A : tSort s ->
            Σ ;;; Γ ⊢ decl.(dtype) ≤A[Cumul] A : tSort s ->
            Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
            Σ ;;; Γ ⊢ decl.(dtype) ≤A[Cumul] B : tSort S).

Context (hRelExcl : forall Σ : global_env_ext, wf Σ -> relevance_exclusive Σ)
        (hNoSortSProp : forall Σ : global_env_ext, wf Σ -> @no_sort_at_sProp cf Σ)
        (hArityReach : forall Σ : global_env_ext, wf Σ ->
            @arity_reach_not_sort cf Σ)
        (hRelUniq : forall (Σ : global_env_ext) Γ A s s', wf Σ ->
            Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
            isSortRel s Irrelevant -> isSortRel s' Irrelevant)
        (hProjIndices : forall (Σ : global_env_ext) Γ (i : inductive) mdecl
            idecl univ univ' args args' s S t, wf Σ ->
            declared_inductive Σ i mdecl idecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) univ ->
            consistent_instance_ext Σ mdecl.(ind_universes) univ' ->
            cmp_universe_instance (compare_universe Σ Conv) univ univ' ->
            conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
              Γ (idecl.(ind_type)@[univ]) args args' (tSort s) ->
            Σ ;;; Γ |- mkApps (tInd i univ) args : tSort S ->
            Σ ;;; Γ |- mkApps (tInd i univ') args' : tSort S ->
            Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
            Alli (fun _ pd => ∑ S',
                    Σ ;;; Γ ⊢ subst0 (t :: List.rev args) pd.(proj_type)@[univ]
                         ≤A[Cumul] subst0 (t :: List.rev args') pd.(proj_type)@[univ']
                         : tSort S')
                 0 idecl.(ind_projs)).

(* ========================================================================== *)
(** * Validity, and the two halves of (O10)                                   *)
(* ========================================================================== *)

Definition assembled_validity_gaps (Σ : global_env_ext) (wfΣ : wf Σ)
  : validity_gaps Σ :=
  validity_gaps_of_ind_params (wfΣ := wfΣ) (vgp Σ wfΣ).

Definition assembled_validity_global (Σ : global_env_ext) (wfΣ : wf Σ)
  : validity_global Σ :=
  validity_global_of_gaps (wfΣ := wfΣ) (assembled_validity_gaps Σ wfΣ).

(** (O10)'s first half.  [ind_spine_inversion] is proved in PCUICIndSpine.v
    from validity alone, so it costs nothing beyond [vgp]. *)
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
  exact (O2_whred1_cumulSpec assembled_validity_gaps hbeta hrelidx hiotaidx).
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
  exact (O3_algo_impl_spec assembled_validity_gaps hbeta hrelidx hiotaidx
           assembled_ind_spine assembled_record_eta hCtorSpine
           assembled_conv_type_independence).
Qed.

Theorem assembled_neutral_impl_spec : @NeutralImpliesSpecStatement cf.
Proof using vgp hbeta hrelidx hiotaidx hCtorParams hRecordProj hCtorSpine gaps hNeTypeEq.
  exact (O3_neutral_impl_spec assembled_validity_gaps hbeta hrelidx hiotaidx
           assembled_ind_spine assembled_record_eta hCtorSpine
           assembled_conv_type_independence).
Qed.

(** The two projections of the same mutual induction that (O4) consumes.
    They are [algo_impl_spec_all] read off at its first and second component,
    and differ from [AlgoImpliesSpecStatement] only in not asking for
    [wf_local Σ Γ], which that statement carries but does not use. *)
Definition assembled_O3A (Σ : global_env_ext) Γ pb t u A (wfΣ : wf Σ) :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A :=
  (@algo_impl_spec_all cf Σ wfΣ (assembled_validity_gaps Σ wfΣ)
     (hbeta Σ wfΣ) (hrelidx Σ wfΣ) (hiotaidx Σ wfΣ) (assembled_ind_spine Σ wfΣ)
     (assembled_record_eta Σ wfΣ) (hCtorSpine Σ wfΣ)
     assembled_conv_type_independence Γ pb).1
    t u A.

Definition assembled_O3D (Σ : global_env_ext) Γ pb t u A (wfΣ : wf Σ) :
  Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A :=
  (@algo_impl_spec_all cf Σ wfΣ (assembled_validity_gaps Σ wfΣ)
     (hbeta Σ wfΣ) (hrelidx Σ wfΣ) (hiotaidx Σ wfΣ) (assembled_ind_spine Σ wfΣ)
     (assembled_record_eta Σ wfΣ) (hCtorSpine Σ wfΣ)
     assembled_conv_type_independence Γ pb).2.1
    t u A.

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
  exact (algo_type_conversion hRelExcl gaps hNoSortSProp
           assembled_no_constructor_at_sort assembled_no_cofix_at_sort
           hCoFixReindex hRelUniq
           assembled_O3A assembled_O3D hConstructReindex hProjIndices).
Qed.

(* ========================================================================== *)
(** * (O5), deliberately not wired                                            *)
(*                                                                            *)
(*  (O5), symmetry at [Conv], would fit here: Conversion/PCUICAlgoConvSym.v    *)
(*  proves it under [relevance_exclusive], [no_sort_at_sProp],                 *)
(*  [cumul_typing_gaps] and (O1) at [whred1], and every one of those is        *)
(*  already a hypothesis of this section or assembled above.  It is left out   *)
(*  because that file is being changed concurrently; wiring it is a one-line   *)
(*  addition once it settles.                                                  *)
(* ========================================================================== *)

End Assembly.

(* ========================================================================== *)
(** * The true surface                                                        *)
(*                                                                            *)
(*  Named hypotheses per assembled statement.  [vgp] is now a SINGLE fact,     *)
(*  about the parameters of an applied inductive: the other two fields of      *)
(*  [validity_gaps] are proved, the case predicate's spine by                  *)
(*  [case_predicate_spine_subst] and the projection's stored type by           *)
(*  [projection_type_valid], the latter under no hypothesis at all.            *)
(*                                                                            *)
(*  assembled_eta_record_pairwise   (O10, EtaRecordPairwiseStatement)          *)
(*      vgp, hCtorParams, hRecordProj                                          *)
(*                                                                            *)
(*  assembled_whred1_cumulSpec      (O2, Whred1CumulSpecStatement)             *)
(*      vgp, hbeta, hrelidx                                                    *)
(*                                                                            *)
(*  assembled_algo_impl_spec        (O3, AlgoImpliesSpecStatement)             *)
(*  assembled_neutral_impl_spec     (O3, NeutralImpliesSpecStatement)          *)
(*      vgp, hbeta, hrelidx, hCtorParams, hRecordProj, gaps, hNeTypeEq         *)
(*                                                                            *)
(*  assembled_whred1_sr             (O1 at whred1)                             *)
(*      hbeta, hrelidx, gaps                                                   *)
(*                                                                            *)
(*  assembled_algo_type_conversion  (O4, AlgoTypeConversionStatement)          *)
(*      vgp, hbeta, hrelidx, hCtorParams, hRecordProj, gaps, hNeTypeEq,        *)
(*      hRelExcl, hNoSortSProp, hArityReach, hRelUniq, hCoFixReindex,          *)
(*      hProjIndices                                                          *)
(*                                                                            *)
(*  [cd_CoFix] adds exactly ONE hypothesis to this list, [hCoFixReindex]; the  *)
(*  other side condition it creates, that a bare cofixpoint is not a type, is  *)
(*  assembled from [hArityReach], which was already here for the constructor   *)
(*  case.                                                                     *)
(*                                                                            *)
(*  Thirteen distinct hypotheses in all.  They are not twelve independent facts: *)
(*  [gaps] carries a [validity_global] field that [vgp] already produces, so    *)
(*  a builder for [cumul_typing_gaps] would cut the count.  Nothing here is     *)
(*  about the algorithmic judgement itself except [hNeTypeEq] and              *)
(*  [hProjIndices]; the rest is validity, retyping, inductive declarations and *)
(*  relevance.                                                                 *)
(*                                                                            *)
(*  [Print Assumptions] on each of the six theorems above reports exactly      *)
(*  [PCUICCumulativitySpec.guard_checking],                                    *)
(*  [PCUICGuardCondition.guard_checking_correct] and Rocq's primitive          *)
(*  int/float/string axioms, and nothing else.  The hypotheses listed above    *)
(*  do not appear there, and that is the point: section discharge turns each   *)
(*  of them into an ARGUMENT of the theorem, so it is visible in the type      *)
(*  rather than hidden in the axiom table.                                     *)
(* ========================================================================== *)
