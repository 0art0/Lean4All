(* Distributed under the terms of the MIT license. *)
(** * Substitution for typing and for typed conversion.

    The remaining half of upstream [PCUICSubstitution.v]: the part that follows
    from [type_inst].  Its substitution-list layer already lives in
    [PCUICSubslet.v], and [subslet_well_subst] there is the bridge, so
    everything below is a corollary of [Typing/PCUICInstTyp.v].

    Differences from upstream, all of them consequences of this fork's shape:

    - Upstream's [substitution_prop] is an [env_prop], because upstream's
      [type_inst] is one.  Here [type_inst] is proved for a fixed [Σ] over
      [typing_cumulSpec0_ind], so [substitution_prop] is a plain lemma and
      [substitution_wf_local] has to be proved separately rather than read off
      the [env_prop]'s local-context component; [inst_wf_local] below does that
      work, from [wf_local_app_inst_P].

    - [substitution_cumulSpec0] is the conversion companion of [substitution].
      Upstream has [substitution_wt_cumul_pb] instead, which substitutes into
      the *untyped* cumulativity relation this branch does not have. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICInduction
     PCUICLiftSubst PCUICEquality PCUICCases PCUICSigmaCalculus
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICContextSubst
     PCUICWeakeningEnvConv PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICClosed PCUICClosedConv PCUICClosedTyp
     PCUICRenameDef PCUICRenameConv PCUICInstDef PCUICInstConv PCUICOnFreeVars
     PCUICWeakeningConv PCUICRenameTyp PCUICWeakeningTyp PCUICSubslet
     PCUICInstTyp.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Local Set Keyed Unification.
Set Default Goal Selector "!".
Local Open Scope sigma_scope.

Section Substitution.

Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** Instantiating a whole local context extension

    The analogue of upstream's [All_local_env_inst]; it is what replaces the
    local-context component of upstream's [env_prop]. *)
Lemma inst_wf_local {Γ Ξ Δ σ} :
  wf_local Σ (Γ ,,, Ξ) ->
  wf_local Σ Δ ->
  Σ ;;; Δ ⊢ σ : Γ ->
  wf_local Σ (Δ ,,, inst_context σ Ξ).
Proof using wfΣ.
  intros wf hΔ hσ.
  eapply (wf_local_app_inst_P (Σ := Σ) Γ Ξ); [|exact hΔ|exact hσ].
  eapply All_local_env_impl.
  1: exact (snd (All_local_env_app_inv (Γ := Γ) (Γ' := Ξ) wf)).
  intros Ξ' j hj.
  eapply lift_typing_impl; [exact hj|].
  intros t T ht Δ' σ' hΔ' hσ'. exact (type_inst hΔ' hσ' ht).
Qed.

(** ** Substitution for typing *)

Lemma substitution_wf_local {Γ Γ' s Δ} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, Γ' ,,, Δ) ->
  wf_local Σ (Γ ,,, subst_context s 0 Δ).
Proof using wfΣ.
  intros hs wf.
  assert (wfΓ : wf_local Σ Γ).
  { apply All_local_env_app_inv in wf as [wf' _].
    now apply All_local_env_app_inv in wf' as [? _]. }
  assert (hσ : Σ ;;; Γ ⊢ (s ⋅n ids) : Γ ,,, Γ').
  { epose proof (subslet_well_subst (Δ := []) hs) as h.
    cbn in h. specialize (h wfΓ).
    eapply well_subst_ext; [exact h|exact (Upn_0 _)]. }
  rewrite subst_context0_inst_context.
  exact (inst_wf_local (Γ := Γ ,,, Γ') (Ξ := Δ) wf wfΓ hσ).
Qed.

(** The direct form: [type_inst] applied to [subslet_well_subst]. *)
Lemma substitution_prop {Γ Γ' Δ s t T} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, subst_context s 0 Δ) ->
  Σ ;;; Γ ,,, Γ' ,,, Δ |- t : T ->
  Σ ;;; Γ ,,, subst_context s 0 Δ |- subst s #|Δ| t : subst s #|Δ| T.
Proof using wfΣ.
  intros hs wf ht.
  rewrite !subst_inst.
  eapply type_inst; [exact wf| |exact ht].
  now eapply subslet_well_subst.
Qed.

Corollary substitution {Γ Γ' s Δ t T} :
  subslet Σ Γ s Γ' ->
  Σ ;;; Γ ,,, Γ' ,,, Δ |- t : T ->
  Σ ;;; Γ ,,, subst_context s 0 Δ |- subst s #|Δ| t : subst s #|Δ| T.
Proof using wfΣ.
  intros hs ht.
  eapply substitution_prop; [exact hs| |exact ht].
  eapply substitution_wf_local; [exact hs|].
  now eapply typing_wf_local.
Qed.

Corollary lift_typing_substitution {Γ Γ' s Δ} j :
  subslet Σ Γ s Γ' ->
  lift_typing typing Σ (Γ ,,, Γ' ,,, Δ) j ->
  lift_typing typing Σ (Γ ,,, subst_context s 0 Δ) (judgment_map (subst s #|Δ|) j).
Proof using wfΣ.
  intros Hs HT.
  apply lift_typing_f_impl with (1 := HT) => // ?? Ht.
  eapply substitution in Ht; tea.
Qed.

Corollary lift_typing_subst {Γ Γ' s} j :
  subslet Σ Γ s Γ' ->
  lift_typing typing Σ (Γ ,,, Γ') j ->
  lift_typing typing Σ Γ (judgment_map (subst0 s) j).
Proof using wfΣ.
  now apply @lift_typing_substitution with (Δ := []).
Qed.

Corollary isType_substitution {Γ Γ' s Δ T} :
  subslet Σ Γ s Γ' ->
  isType Σ (Γ ,,, Γ' ,,, Δ) T ->
  isType Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| T).
Proof using wfΣ.
  apply lift_typing_substitution.
Qed.

Corollary isType_subst {Γ Δ s T} :
  subslet Σ Γ s Δ ->
  isType Σ (Γ ,,, Δ) T ->
  isType Σ Γ (subst0 s T).
Proof using wfΣ.
  apply lift_typing_subst.
Qed.

Corollary isTypeRel_substitution {Γ Γ' s Δ T r} :
  subslet Σ Γ s Γ' ->
  isTypeRel Σ (Γ ,,, Γ' ,,, Δ) T r ->
  isTypeRel Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| T) r.
Proof using wfΣ.
  apply lift_typing_substitution.
Qed.

Corollary isTypeRel_subst {Γ Δ s T r} :
  subslet Σ Γ s Δ ->
  isTypeRel Σ (Γ ,,, Δ) T r ->
  isTypeRel Σ Γ (subst0 s T) r.
Proof using wfΣ.
  apply lift_typing_subst.
Qed.

Lemma substitution0 {Γ n u U t T} :
  Σ ;;; Γ ,, vass n U |- t : T -> Σ ;;; Γ |- u : U ->
  Σ ;;; Γ |- t {0 := u} : T {0 := u}.
Proof using wfΣ.
  intros Ht Hu.
  assert (wfΓ : wf_local Σ Γ).
  { apply typing_wf_local in Hu; eauto. }
  eapply (substitution (Γ' := [vass n U]) (Δ := [])); tea.
  now eapply subslet_ass_tip.
Qed.

Lemma substitution_let {Γ n u U t T} :
  Σ ;;; Γ ,, vdef n u U |- t : T ->
  Σ ;;; Γ |- t {0 := u} : T {0 := u}.
Proof using wfΣ.
  intros Ht.
  assert ((wf_local Σ Γ) * (Σ ;;; Γ |- u : U)%type) as [wfΓ tyu].
  { apply typing_wf_local in Ht; eauto with wf.
    depelim Ht; split; tas. now destruct l as (? & _). }
  eapply (substitution (Γ' := [vdef n u U]) (Δ := [])); tea.
  now eapply subslet_def_tip.
Qed.

(** ** Substitution for typed conversion

    The companion of [substitution]; upstream substitutes into the untyped
    cumulativity relation instead, which does not exist on this branch. *)
Lemma substitution_cumulSpec0 {Γ Γ' Δ s pb M N A} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, Γ' ,,, Δ) ->
  @cumulSpec0 cf typing Σ (Γ ,,, Γ' ,,, Δ) pb M N A ->
  @cumulSpec0 cf typing Σ (Γ ,,, subst_context s 0 Δ) pb
    (subst s #|Δ| M) (subst s #|Δ| N) (subst s #|Δ| A).
Proof using wfΣ.
  intros hs wf h.
  rewrite !subst_inst.
  eapply cumulSpec0_inst; [| |exact (wf_local_closed_context wf)|exact h].
  - eapply substitution_wf_local; [exact hs|exact wf].
  - eapply subslet_well_subst; [exact hs|].
    eapply substitution_wf_local; [exact hs|exact wf].
Qed.

Corollary substitution_cumulSpec0_0 {Γ Γ' s pb M N A} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, Γ') ->
  @cumulSpec0 cf typing Σ (Γ ,,, Γ') pb M N A ->
  @cumulSpec0 cf typing Σ Γ pb (subst0 s M) (subst0 s N) (subst0 s A).
Proof using wfΣ.
  intros hs wf h.
  exact (substitution_cumulSpec0 (Δ := []) hs wf h).
Qed.

End Substitution.
