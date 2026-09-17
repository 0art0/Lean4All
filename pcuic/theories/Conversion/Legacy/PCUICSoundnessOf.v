(* Distributed under the terms of the MIT license. *)
(** Instantiate legacy soundness once at a fixed environment for the checking
   and weak-head layers. This module precedes substitution and type
   conversion in the dependency graph, allowing both to use the same
   soundness theorem. Longer notes:
   [proof-commentary-legacy.md#pcuicsoundnessof]. *)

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
    the scrutinee's typing, is not a hypothesis here: it is a THEOREM,
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    this file already takes and from validity.  It is exported below as
    [validity_proj_of] for the one file that needs it directly. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/Legacy/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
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
    Conversion/Legacy/PCUICAlgoConvComplete.v, which is the only file left with a
    DIRECT use of it, does not have to rebuild [hIndSpine]. *)
Definition validity_proj_of : @ValidityProjStatement cf Σ :=
  @PCUICRecordEta.validity_proj_of_telescopes cf Σ wfΣ hIndSpine
    hCtorParams hRecordProj.

(** [AlgoImpliesSpecCheckStatement] of Conversion/Legacy/PCUICOpenStatements.v: the
    first projection of the mutual induction, verbatim. *)
Definition algo_impl_spec_check_of : AlgoImpliesSpecCheckStatement Σ :=
  fun Γ pb t u A =>
    (@algo_impl_spec_all cf Σ wfΣ hBeta hIotaIdx hDeepSound
       hIndSpine hRecordEta hCtorSpine hO14 Γ pb).1 t u A.

(** [AlgoImpliesSpecWhnfStatement] of Conversion/Legacy/PCUICOpenStatements.v: the
    second projection of the same induction.  Nothing separates the two but
    which component is read off, which is why they are discharged together. *)
Definition algo_impl_spec_whnf_of : AlgoImpliesSpecWhnfStatement Σ :=
  fun Γ pb t u A =>
    (@algo_impl_spec_all cf Σ wfΣ hBeta hIotaIdx hDeepSound
       hIndSpine hRecordEta hCtorSpine hO14 Γ pb).2.1 t u A.

End SoundnessAt.
