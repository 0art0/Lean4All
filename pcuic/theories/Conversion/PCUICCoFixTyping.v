(* Distributed under the terms of the MIT license. *)
(** Cofix unfolding under projections, without conversion endpoint typing.
    Unfolding preserves the record type. Projection conversions and record
    eta then compare the scrutinees, allowing the dependent field type to
    be transported by substitution congruence. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICOpenStatementsCore
  PCUICFixTyping PCUICRecordEta PCUICAlgoConvRecord PCUICValidityProj.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma unfold_cofix_record_conv {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ}
    (hParams : @ctor_param_telescope cf Σ)
    (hProjs : @record_proj_telescope cf Σ)
    (hIndParams : @IndParamsStatement cf Σ)
    Γ p md id cd pd u params mfix idx args narg fn :
  declared_projection Σ p md id cd pd ->
  #|params| = md.(ind_npars) ->
  typing Σ Γ (mkApps (tCoFix mfix idx) args)
    (mkApps (tInd p.(proj_ind) u) params) ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix mfix idx) args)
    (mkApps fn args) (mkApps (tInd p.(proj_ind) u) params).
Proof.
  intros hd hlen hc hu.
  eapply (eta_record_cumul_pairwise hParams hProjs); [exact hd|exact hlen|exact hc| |].
  - exact (unfold_cofix_apps_typing hc hu).
  - apply forall_nth_error_Alli. intros i pd' hi. cbn [Nat.add].
    assert (hd' : declared_projection Σ (mkProjection p.(proj_ind) md.(ind_npars) i)
                    md id cd pd').
    { split; [exact (proj1 hd)|]. split; [exact hi|reflexivity]. }
    assert (hr : cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix mfix idx) args)
                   (mkApps (tCoFix mfix idx) args) (mkApps (tInd p.(proj_ind) u) params))
      by now apply cumul_Refl.
    destruct (conv_subst_proj_of_ind_params hIndParams Γ _ md id cd pd' u params _ _ hd' hlen hc hc hr)
      as [s [hs _]].
    eapply cumul_cofix_proj; [|exact hu].
    eapply type_Proj; [exact hd'|exact hc|exact hlen|exact hs].
Qed.

Lemma unfold_cofix_proj_typing {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ}
    (hParams : @ctor_param_telescope cf Σ)
    (hProjs : @record_proj_telescope cf Σ)
    (hIndParams : @IndParamsStatement cf Σ) {Γ t T} (ht : typing Σ Γ t T) :
  forall p mfix idx args narg fn, t = tProj p (mkApps (tCoFix mfix idx) args) ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    typing Σ Γ (tProj p (mkApps fn args)) T.
Proof.
  revert wfΣ hParams hProjs hIndParams.
  induction ht; intros wfΣ hParams hProjs hIndParams p0 mfix0 idx0 args0 narg fn et eu;
    try discriminate et.
  - noconf et.
    pose proof (hc' := unfold_cofix_apps_typing ht1 eu).
    pose proof (hconv := unfold_cofix_record_conv hParams hProjs hIndParams
      _ _ _ _ _ _ _ _ _ _ _ _ _ d e ht1 eu).
    destruct (conv_subst_proj_of_ind_params hIndParams _ _ _ _ _ _ _ _ _ _ d e ht1 hc' hconv) as [sp [hs [hs' heq]]].
    eapply type_Cumul; [|exact hs|].
    + eapply type_Proj; [exact d|exact hc'|exact e|exact hs'].
    + now apply cumul_Sym.
  - eapply type_Cumul; [eapply IHht1; eassumption|eassumption|eassumption].
Qed.

Theorem cofix_proj_rhs_typing {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ}
    (hParams : @ctor_param_telescope cf Σ)
    (hProjs : @record_proj_telescope cf Σ)
    (hIndParams : @IndParamsStatement cf Σ) :
  forall Γ p mfix idx args narg fn T,
  Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ |- tProj p (mkApps fn args) : T.
Proof.
  intros Γ p mfix idx args narg fn T ht eu.
  exact (unfold_cofix_proj_typing hParams hProjs hIndParams ht _ _ _ _ _ _ eq_refl eu).
Qed.
