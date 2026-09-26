(* Distributed under the terms of the MIT license. *)
(** Assemble validity from the global-head cases and [validity_mod].
   Constants, inductives, constructors, and cases use declaration lemmas;
   [type_Proj] and [type_Cumul] carry sorting of their conclusion types.
   Longer notes: [proof-commentary.md#pcuicvalidityfull]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICWeakeningTyp PCUICSubstitution PCUICWfUniverses
     PCUICContextConversionTyp PCUICSubslet PCUICValidity
     PCUICValidityDecl PCUICValidityCtor PCUICValidityProj PCUICValidityCase
     PCUICCasePredicate PCUICProjTypeValid PCUICIndSpine
     PCUICSubstCongr.

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags).

Section Assemble.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Use the declaration and case-spine validity lemmas. The projection case
   reads its sorting directly from [type_Proj], so the assembly needs no
   parameter-spine hypothesis. *)

Theorem validity_global_of : validity_global Σ.
Proof using wfΣ.
  intros Γ t T ht. induction ht; cbn; try discriminate; intros hg.
  - (* type_Const, proved *) eapply validity_Const; eassumption.
  - (* type_Ind, proved *) eapply validity_Ind; eassumption.
  - (* type_Construct, proved *) eapply validity_Construct; eassumption.
  - (* Case validity from the predicate-spine substitution. *)
    eapply (validity_Case (@PCUICCasePredicate.case_predicate_spine_subst cf Σ wfΣ));
      try eassumption.
    eapply typing_wf_local; eassumption.
  - (* type_Proj: the rule carries the typing of its conclusion type, so this
       case is one step *)
    now eapply has_sort_isType.
  - (* type_Cumul: the conclusion type is typed at a sort by the rule's own
       premise, so there is nothing to recurse on *)
    now eapply has_sort_isType.
Qed.

(** Validity proper, for this environment. *)
Theorem validity_full {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using wfΣ.
  exact (validity_mod validity_global_of).
Qed.

(** The sorting corollary, which is the shape the algorithmic conversion's
    clients want.  Unconditional, like the two above. *)
Corollary validity_sort_full {Γ t T} :
  Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s.
Proof using wfΣ.
  intro ht. destruct (validity_full ht) as (_ & s & hs & _). cbn in hs.
  now exists s.
Qed.

(** [ValidityProjStatement] from the parameter subslet.  What [type_Proj]
    carrying the typing of its conclusion type leaves open is exactly this,
    and a file that also wants the subslet itself can produce it from that
    rather than taking a second hypothesis. *)
Theorem validity_proj_of_ind_params (h : @IndParamsStatement cf Σ) :
  @ValidityProjStatement cf Σ.
Proof using wfΣ.
  intros Γ p c u mdecl idecl cdecl pdecl args wfΓ isdecl hc _ hlen.
  exact (validity_Proj (@projection_type_valid cf Σ wfΣ) h wfΓ isdecl hc hlen).
Qed.

(** Substitution congruence for a projection type when its scrutinee changes.
    Substitute the parameters first, leaving the record value as the final
    hole, then apply the one-hole congruence to the projection type under that
    record binder; [IndParamsStatement] supplies the parameter substitution.

    It lives here rather than in Typing/PCUICSubstCongr.v, which proves the
    congruence it uses: its other two ingredients, [proj_type_under_record_binder]
    and [projection_type_valid], are theorems of this layer, and that file may
    not import them, being the last of the block the direct endpoint typing
    rests on. *)
Theorem conv_subst_proj_of_ind_params (h : @IndParamsStatement cf Σ) :
  forall Γ p mdecl idecl cdecl pdecl u args c c',
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ |- c' : mkApps (tInd p.(proj_ind) u) args ->
  cumulSpec0 typing Σ Γ Conv c c' (mkApps (tInd p.(proj_ind) u) args) ->
  ∑ s, (Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s)
     × (Σ ;;; Γ |- subst0 (c' :: List.rev args) pdecl.(proj_type)@[u] : tSort s)
     × cumulSpec0 typing Σ Γ Conv
         (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
         (subst0 (c' :: List.rev args) pdecl.(proj_type)@[u]) (tSort s).
Proof using wfΣ.
  intros Γ p mdecl idecl cdecl pdecl u args c c' isdecl hlen hc hc' hconv.
  destruct (@proj_type_under_record_binder cf Σ wfΣ
              (@projection_type_valid cf Σ wfΣ) h Γ p c u mdecl idecl cdecl
              pdecl args isdecl hc hlen) as [s0 hB].
  assert (e : forall a : term,
            subst0 (a :: List.rev args) pdecl.(proj_type)@[u]
            = (subst (List.rev args) 1 pdecl.(proj_type)@[u]) {0 := a})
    by (intro a; exact (subst_app_simpl [a] (List.rev args) 0
                          pdecl.(proj_type)@[u])).
  exists s0. rw (e c) (e c'). split; [|split].
  - exact (substitution0 (wfΣ := wfΣ) hB hc).
  - exact (substitution0 (wfΣ := wfΣ) hB hc').
  - exact (conv_subst0 (wfΣ := wfΣ) hB hc hc' hconv).
Qed.

End Assemble.

(* ========================================================================== *)
(** * Validity at the [env_prop] statement upstream uses                      *)
(*                                                                            *)
(*  Upstream's [validity_env] is stated as an [env_prop], which additionally  *)
(*  asks for the judgement predicate on every judgement of the GLOBAL         *)
(*  environment.  That component is a property of the environment alone, so it*)
(*  is obtained by [on_global_env_impl] from well-formedness, with the        *)
(*  pointwise step being validity for the term half and [typing_wf_sort] for  *)
(*  the sort half.                                                            *)
(* ========================================================================== *)

Section EnvProp.
Context {cf : checker_flags}.

(** All five global head cases are closed: [type_Const], [type_Ind] and
    [type_Construct] in PCUICValidityDecl.v and PCUICValidityCtor.v,
    [type_Case] by [PCUICCasePredicate.case_predicate_spine_subst], and
    [type_Proj] by the rule's own premise.  Nothing is assumed here. *)

Lemma validity_any {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using Type.
  exact (validity_full (wfΣ := wfΣ)).
Qed.

Theorem validity_env_full :
  env_prop (fun Σ Γ t T => isType Σ Γ T)
    (fun Σ Γ j => lift_sorting (fun _ T => isType Σ Γ T) (fun _ s => wf_sort Σ s) j)
    (fun Σ Γ => wf_local Σ Γ).
Proof using Type.
  intros Σ wfΣ Γ t T ty.
  split; [|split].
  - (* the global environment.  [on_global_env_impl] reduces this to one
       judgement, where the term half is validity and the sort half is
       [typing_wf_sort]. *)
    eapply on_global_env_impl; [|exact wfΣ].
    intros Σ' Γ' j hP _ hj.
    destruct hj as [htm (s & hs & es)].
    split.
    + destruct (j_term j); [|exact tt].
      exact (validity_any (wfΣ := hP) htm).
    + exists s. split; [|exact es].
      exact (typing_wf_sort hP hs).
  - exact (typing_wf_local ty).
  - exact (validity_any (wfΣ := wfΣ) ty).
Qed.

End EnvProp.

(* Constructing a new projection typing still requires sorting its result
   type. The following bridges derive this from parameter substitutions;
   [PCUICRecordEta] provides another route through record telescopes. *)

Section FromAritySpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        (hsp : ind_app_arity_spine Σ).

(** [ValidityProjStatement] from the spine fact, through the parameter
    subslet. *)
Lemma validity_proj_of_arity_spine : @ValidityProjStatement cf Σ.
Proof using wfΣ hsp.
  intros Γ p c u mdecl idecl cdecl pdecl args wfΓ isdecl hc hisT hlen.
  destruct hisT as (_ & s & hs & _). cbn in hs.
  eapply (validity_Proj_at (@projection_type_valid cf Σ wfΣ)); try eassumption.
  exact (ind_params_subslet_at hsp (proj1 (proj1 isdecl)) hc (s; hs) hlen).
Qed.

End FromAritySpine.

(** Recover the typed parameter substitution from the telescope-chain property. *)
Theorem ind_params_of_telescope_chain {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} (h : @telescope_chain_app_env cf) : @IndParamsStatement cf Σ.
Proof.
  exact (ind_params_subslet (validity_global_of (wfΣ := wfΣ))
           (ind_app_arity_spine_from_telescope (wfΣ := wfΣ) (h Σ wfΣ))).
Qed.
