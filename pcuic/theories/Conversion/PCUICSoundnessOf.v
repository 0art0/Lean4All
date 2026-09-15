(* Distributed under the terms of the MIT license. *)
(** * (O3) at the two checking layers, at a fixed environment.

    [AlgoImpliesSpecCheckStatement] and [AlgoImpliesSpecWhnfStatement] of
    Conversion/PCUICOpenStatements.v are the first and the second projection
    of [algo_impl_spec_all] of Conversion/PCUICAlgoConvSound.v.  This file is
    where that application is written down, once, so that no file has to
    assume either statement.

    ** Why this is not done in Conversion/PCUICConvAssembly.v

    That file already proves both, as [assembled_O3A] and [assembled_O3D].
    It cannot serve them, though: it requires Conversion/PCUICAlgoConvType.v,
    which requires Conversion/PCUICAlgoConvSubst.v, and those two are
    themselves consumers of the statements.  So the discharge has to sit
    BEFORE Conversion/PCUICAlgoConvSubst.v, and no other file both sits there
    and requires all four of PCUICValidityFull.v, PCUICIndSpine.v,
    PCUICRecordEta.v and Conversion/PCUICAlgoConvSound.v.  Hence a file of its
    own, with nothing in it but the application.

    The placement is checked against [rocq dep], not against the order of
    pcuic/_RocqProject.in, which is grouped by topic and is not topological:
    none of those four depends on any of the seven consumers, and this file
    depends on no consumer either.

    ** What it costs

    Eight hypotheses, and each of them is already assumed somewhere else on
    this branch; the trade is therefore two named statements out of the open
    set and nothing new into it.  They are taken as eight separate [Context]s
    rather than as one record, so that the surface of the two theorems stays
    readable at the point of use:

      - [telescope_chain_app] (PCUICIndSpine.v), which is also what
        [ind_spine_inversion] and [record_eta_typing] are reconstructed from
        below, so neither of those is assumed here;
      - [beta_obligation], [relevance_indices_independent] and
        [iota_irrel_indices_independent] (Conversion/PCUICAlgoConvSound.v),
        which are (O2)'s three gaps other than validity;
      - [ctor_param_telescope] and [record_proj_telescope] (PCUICRecordEta.v),
        (O10)'s two telescope facts;
      - [record_eta_ctor_spine] (Conversion/PCUICAlgoConvSound.v), (O10)'s
        third half;
      - [ConvTypeIndependenceStatement], (O14) of Conversion/PCUICAlgoConv.v,
        in the consequence form [cd_ne] consumes.

    This is exactly the list Conversion/PCUICConvAssembly.v feeds to
    [assembled_O3A], with [vgp] the environment-quantified telescope fact
    and with (O14) taken directly instead of being rebuilt from a uniform
    [cumul_typing_gaps] and [NeTypeEqStatement].  Taking it directly is what
    keeps the count at eight: every consumer already carries a
    [cumul_typing_gaps] at ITS OWN environment, and a second, uniform one
    would be a new hypothesis rather than a shared one. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICValidity PCUICValidityFull PCUICIndSpine PCUICRecordEta.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICAlgoConv PCUICAlgoConvSound PCUICOpenStatements
     PCUICValidityProj.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SoundnessAt.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [ValidityProjStatement], the sort of a PROJECTION's instantiated type from
    the scrutinee's typing, used to stand here as a hypothesis.  It is a
    THEOREM now, [PCUICRecordEta.validity_proj_of_telescopes], proved from the
    two telescope facts this file already takes and from validity, and it is
    exported below as [validity_proj_of] for the one file that still needs it
    directly.  Section 129 of TO_REVIEW.md. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hRelIdx : relevance_indices_independent Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ)
        (** [wh_iota_irrel] guards on the deep test and [cumul_iota_irrel] on
            a declarative conversion; this maps one onto the other. *)
        (hDeepSound : DeepTypeComparisonSound Σ).

(** (O10)'s two telescope facts, about the shape of a record constructor's
    type; neither mentions the eta-expanded term. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ).

(** (O10)'s third half: [cumul_Construct] does not compare a spine, so the
    rebuilt record constructor has to be reached from the bare head by a chain
    of [cumul_App]s, and this is that chain. *)
Context (hCtorSpine : record_eta_ctor_spine Σ).

(** (O14) in the consequence form [cd_ne] consumes: the type at which a
    NEUTRAL comparison holds can be replaced by any type of the left side.
    It is the only thing (O3) needs beyond (O2) and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** Validity in the form the two reconstructions below want; a theorem. *)
Let gv : validity_global Σ := @validity_global_of cf Σ wfΣ.

(** (O10)'s first half, proved in PCUICIndSpine.v from validity alone, so it
    costs nothing at all now. *)
Let hIndSpine : ind_spine_inversion Σ :=
  @PCUICIndSpine.ind_spine_inversion cf Σ wfΣ gv.

(** (O10)'s second half.  PCUICRecordEta.v proves it from validity,
    [ind_spine_inversion] and the two telescope facts; the first two are
    supplied above, so what is left of it is exactly [hCtorParams] and
    [hRecordProj]. *)
Let hRecordEta : record_eta_typing Σ :=
  @PCUICRecordEta.record_eta_typing_of cf Σ wfΣ hIndSpine
    hCtorParams hRecordProj.

(** [ValidityProjStatement] itself, from the same two facts.  Exported so that
    Conversion/PCUICAlgoConvComplete.v, which is the only file left with a
    DIRECT use of it, does not have to rebuild [hIndSpine]. *)
Definition validity_proj_of : @ValidityProjStatement cf Σ :=
  @PCUICRecordEta.validity_proj_of_telescopes cf Σ wfΣ hIndSpine
    hCtorParams hRecordProj.

(** [AlgoImpliesSpecCheckStatement] of Conversion/PCUICOpenStatements.v: the
    first projection of the mutual induction, verbatim. *)
Definition algo_impl_spec_check_of : AlgoImpliesSpecCheckStatement Σ :=
  fun Γ pb t u A =>
    (@algo_impl_spec_all cf Σ wfΣ hBeta hRelIdx hIotaIdx hDeepSound
       hIndSpine hRecordEta hCtorSpine hO14 Γ pb).1 t u A.

(** [AlgoImpliesSpecWhnfStatement] of Conversion/PCUICOpenStatements.v: the
    second projection of the same induction.  Nothing separates the two but
    which component is read off, which is why they are discharged together. *)
Definition algo_impl_spec_whnf_of : AlgoImpliesSpecWhnfStatement Σ :=
  fun Γ pb t u A =>
    (@algo_impl_spec_all cf Σ wfΣ hBeta hRelIdx hIotaIdx hDeepSound
       hIndSpine hRecordEta hCtorSpine hO14 Γ pb).2.1 t u A.

End SoundnessAt.
