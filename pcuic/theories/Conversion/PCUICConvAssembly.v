(* Distributed under the terms of the MIT license. *)
(** * Assembling the conversion development: what is actually still assumed.

    Several of the files that DISCHARGE an obligation have to import the file
    that STATES it, in order to take the statement verbatim.  So the discharges
    cannot be wired inside the client, and this file is where they meet, the
    way PCUICValidityFull.v is for validity.

    The point of the file is that its theorems' hypotheses are, by
    construction, exactly what the development still assumes.  Anything not
    listed here is proved. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet
     PCUICValidity PCUICValidityProj PCUICValidityFull PCUICIndSpine PCUICRecordEta
     PCUICAlgoConv PCUICAlgoConvSound PCUICTypeShape PCUICAlgoConvType.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(* ========================================================================== *)
(** * (O10), with its two halves plugged in                                   *)
(* ========================================================================== *)

(** [ind_spine_inversion] is proved in PCUICIndSpine.v from validity alone, and
    [record_eta_typing_of] in PCUICRecordEta.v from four named facts.  So (O10)
    assumes those four and validity's own residue, and nothing else. *)

Section Assembly.
Context {cf : checker_flags}.

(** Validity's residue, two facts about projections; see PCUICValidityFull.v. *)
Context (vgp : forall Σ : global_env_ext, wf Σ ->
            (forall (pr : projection) mdecl idecl cdecl pdecl,
                declared_projection Σ pr mdecl idecl cdecl pdecl ->
                isType (Σ.1, ind_universes mdecl)
                  (projection_context_gen pr.(proj_ind) mdecl idecl)
                  pdecl.(proj_type))
            × (forall Γ (ind : inductive) mdecl idecl u c args,
                declared_inductive Σ ind mdecl idecl ->
                Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
                #|args| = ind_npars mdecl ->
                consistent_instance_ext Σ (ind_universes mdecl) u
                × subslet Σ Γ (List.rev args)
                    (smash_context [] mdecl.(ind_params)@[u]))).

Definition assembled_validity_gaps (Σ : global_env_ext) (wfΣ : wf Σ)
  : validity_gaps Σ :=
  validity_gaps_of_proj (wfΣ := wfΣ) (vgp Σ wfΣ).1 (vgp Σ wfΣ).2.

Definition assembled_validity_global (Σ : global_env_ext) (wfΣ : wf Σ)
  : validity_global Σ :=
  validity_global_of_gaps (wfΣ := wfΣ) (assembled_validity_gaps Σ wfΣ).

(** (O10)'s two halves. *)
Definition assembled_ind_spine (Σ : global_env_ext) (wfΣ : wf Σ)
  : ind_spine_inversion Σ :=
  @PCUICIndSpine.ind_spine_inversion cf Σ wfΣ (assembled_validity_global Σ wfΣ).

(** (O10)'s other half, [record_eta_typing_of] of PCUICRecordEta.v, takes two
    further telescope facts about the constructor's parameters and the record's
    projections.  They are stated there as inline section hypotheses rather
    than named definitions, so they cannot be referred to from here; naming
    them in that file is the small change that would let (O10) be assembled
    here too. *)

End Assembly.
