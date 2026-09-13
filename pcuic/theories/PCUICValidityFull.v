(* Distributed under the terms of the MIT license. *)
(** * Validity, in full: assembling the five global-head cases.

    PCUICValidity.v proves ten of the sixteen cases of [typing_ind_env]
    outright and parks the other five, exactly the rules whose conclusion type
    is read off a global declaration, behind the single statement
    [validity_global].  This file discharges [validity_global] from the five
    cases proved separately, and so turns [validity_mod] into validity proper.

    The induction is the one [no_global_head_no_decls] already uses: on the
    typing derivation, with [head_global t] as a side condition, so that every
    rule with a non-global head former is refuted by [discriminate] and only
    the five, plus [type_Cumul], survive.  [type_Cumul] does not recurse: its
    conclusion type is typed at a sort by its own premise. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICWeakeningTyp PCUICSubstitution PCUICWfUniverses
     PCUICContextConversionTyp PCUICSubslet PCUICValidity
     PCUICValidityDecl PCUICValidityCtor PCUICValidityProj PCUICValidityCase
     PCUICCasePredicate PCUICProjTypeValid PCUICIndSpine.

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags).

Section Assemble.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The five cases, each stated exactly as the corresponding typing rule
    concludes.  They are proved in PCUICValidityDecl.v, PCUICValidityCtor.v,
    PCUICValidityProj.v and PCUICValidityCase.v. *)

(* [type_Const] and [type_Ind] are PROVED in PCUICValidityDecl.v, and
   [type_Construct] in PCUICValidityCtor.v, so none of the three is a
   hypothesis here. *)

(** [type_Case] is reduced in PCUICValidityCase.v to one fact, the passage
    from the rule's [ctx_inst] premise to a [spine_subst] for the case
    predicate context, and that fact is PROVED, as
    [PCUICCasePredicate.case_predicate_spine_subst].  So it is applied here
    rather than assumed.

    [type_Proj] is reduced in PCUICValidityProj.v to two facts.  One of them,
    [ProjTypeStatement], is PROVED as [PCUICProjTypeValid.projection_type_valid]
    and is likewise applied.  The other travels on. *)
(** [hIndParams] is GONE.  [type_Proj] carries the typing of its conclusion
    type, so its case below is [has_sort_isType] and the induction needs
    nothing threaded through it.  Section 120 of TO_REVIEW.md records the
    change; what used to be parked here, [IndParamsStatement] and so
    [telescope_chain_app_env], is no longer validity's residue. *)

Theorem validity_global_of : validity_global Σ.
Proof using wfΣ.
  intros Γ t T ht. induction ht; cbn; try discriminate; intros hg.
  - (* type_Const, proved *) eapply validity_Const; eassumption.
  - (* type_Ind, proved *) eapply validity_Ind; eassumption.
  - (* type_Construct, proved *) eapply validity_Construct; eassumption.
  - (* type_Case, PROVED *)
    eapply (validity_Case (@PCUICCasePredicate.case_predicate_spine_subst cf Σ wfΣ));
      try eassumption.
    eapply typing_wf_local; eassumption.
  - (* type_Proj: the rule carries the typing of its conclusion type, so this
       case, which used to be the whole of validity's debt, is one step *)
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

(* ========================================================================== *)
(** * What is left, and where                                                 *)
(*                                                                            *)
(*  Validity is a THEOREM above, so nothing in the development takes it as a   *)
(*  hypothesis any more.  What a client can still need is the PROJECTION case  *)
(*  on its own: [type_Proj] carries the typing of its conclusion type, so a    *)
(*  file that BUILDS a projection typing rather than transporting one has to   *)
(*  produce that typing.  [ValidityProjStatement] is exactly that.  It used to *)
(*  be what eight files of Conversion/ assumed; it is PROVED now, as           *)
(*  [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts *)
(*  (O10) already assumes, so nothing assumes it any more and section 129 of   *)
(*  TO_REVIEW.md records the consequence.  The two bridges below are a SECOND  *)
(*  route to it, through the parameter subslet [IndParamsStatement] and in     *)
(*  turn the one application step down a telescope over a rigid codomain,      *)
(*  [telescope_chain_app]; they are kept because they are how the statement    *)
(*  relates to validity's own residue, not because anyone needs them.          *)
(*                                                                            *)
(*  Section 120 of TO_REVIEW.md records the change.  The wrappers that used to *)
(*  stand here, deriving validity itself from [IndParamsStatement], from       *)
(*  [ind_app_arity_spine] and from [telescope_chain_app_env], are gone: a      *)
(*  theorem stated with a hypothesis it does not use reads as a debt that is   *)
(*  not there.                                                                 *)
(* ========================================================================== *)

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

(** [IndParamsStatement] itself, which is what Conversion/PCUICAlgoConvSym.v
    takes, at the fact the development parks. *)
Theorem ind_params_of_telescope_chain {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} (h : @telescope_chain_app_env cf) : @IndParamsStatement cf Σ.
Proof.
  exact (ind_params_subslet (validity_global_of (wfΣ := wfΣ))
           (ind_app_arity_spine_from_telescope (wfΣ := wfΣ) (h Σ wfΣ))).
Qed.
