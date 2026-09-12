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

(** What is left of the five cases, now uniformly in the environment: ONE fact,
    about the parameter spine of an inductive application.  The other four
    cases are proved, [type_Const], [type_Ind] and [type_Construct] in
    PCUICValidityDecl.v and PCUICValidityCtor.v, and [type_Case] by
    [PCUICCasePredicate.case_predicate_spine_subst]. *)
Context (hIndParams : @IndParamsEnvStatement cf).

Lemma validity_any {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using Type.
  exact (validity_full (wfΣ := wfΣ)).
Qed.

Theorem validity_env_full :
  env_prop (fun Σ Γ t T => isType Σ Γ T)
    (fun Σ Γ j => lift_sorting (fun _ T => isType Σ Γ T) (fun _ s => wf_sort Σ s) j)
    (fun Σ Γ => wf_local Σ Γ).
Proof using hIndParams.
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
(** * The residue, at the ONE fact that is left                               *)
(*                                                                            *)
(*  A client of validity elsewhere in the development need not assume          *)
(*  [validity_global], nor validity itself, nor a bundle: of the five global   *)
(*  head cases, four are PROVED here and the fifth is reduced to               *)
(*  [IndParamsStatement], that the parameter spine of an inductive application *)
(*  is a substitution for the smashed parameter context.  So that is what a    *)
(*  client takes, and its type says so.                                       *)
(*                                                                            *)
(*  There used to be a record, [IndParamsStatement], with three fields.  Two of     *)
(*  them, [CaseSpineStatement] and [ProjTypeStatement], have been proved since *)
(*  it was written, by PCUICCasePredicate.v and PCUICProjTypeValid.v, and a    *)
(*  bundle whose fields are discharged makes a closed result look open in      *)
(*  every type that mentions it.  The record is gone.                          *)
(* ========================================================================== *)

Section FromIndParams.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        (vg : @IndParamsStatement cf Σ).

Theorem validity_global_of_ind_params : validity_global Σ.
Proof using wfΣ. exact validity_global_of. Qed.

(** Validity proper. *)
Theorem validity_of_ind_params {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using wfΣ vg. exact (validity_mod validity_global_of_ind_params). Qed.

(** The shape the algorithmic conversion's clients want. *)
Corollary validity_sort_of_ind_params {Γ t T} :
  Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s.
Proof using wfΣ vg.
  intro ht. destruct (validity_of_ind_params ht) as (_ & s & hs & _). cbn in hs.
  now exists s.
Qed.

End FromIndParams.


(* ========================================================================== *)
(** * Validity with NO residue of its own                                     *)
(*                                                                            *)
(*  [validity_global] exists because the five global head cases could not be   *)
(*  done inside PCUICValidity.v.  Four of them need nothing at all, and the    *)
(*  fifth, [type_Proj], needs the sort of the SCRUTINEE's type, which          *)
(*  [typing_ind_env] hands its case as an induction hypothesis.  So the        *)
(*  induction can be run with [isType] as its predicate and no hypothesis      *)
(*  threaded through it, which is [PCUICValidity.validity_env_of].             *)
(*                                                                            *)
(*  What is left is [ind_app_arity_spine], which PCUICIndSpine.v reduces to    *)
(*  [telescope_chain_app], injectivity of [tProd] for the typed conversion.    *)
(*  That is not a residue of validity: it is the same fact                     *)
(*  [ind_arity_upto_tProd_inv] and [ind_telescope_chain_ind] park at other     *)
(*  codomains.                                                                 *)
(* ========================================================================== *)

Section FromAritySpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        (hsp : ind_app_arity_spine Σ).

(** The [type_Proj] case, from the induction hypothesis and the spine fact. *)
Lemma validity_proj_of_arity_spine : @ValidityProjStatement cf Σ.
Proof using wfΣ hsp.
  intros Γ p c u mdecl idecl cdecl pdecl args wfΓ isdecl hc hisT hlen.
  destruct hisT as (_ & s & hs & _). cbn in hs.
  eapply (validity_Proj_at (@projection_type_valid cf Σ wfΣ)); try eassumption.
  exact (ind_params_subslet_at hsp (proj1 (proj1 isdecl)) hc (s; hs) hlen).
Qed.
(* [validity_env_of] no longer takes this as an argument: [type_Proj] carries
   the typing of its conclusion type.  It is kept because it is a theorem, and
   because a reader comparing this branch with upstream wants to see what the
   case USED to cost. *)

End FromAritySpine.

Theorem validity_env_of_arity_spine {cf : checker_flags}
  (hsp : forall Σ : global_env_ext, wf Σ -> ind_app_arity_spine Σ) :
  env_prop (fun Σ Γ t T => isType Σ Γ T)
           (fun Σ Γ j => unit)
           (fun Σ Γ => wf_local Σ Γ).
Proof.
  apply validity_env_of.
  - intros Σ wfΣ Γ cst u decl wfΓ hd hcu. exact (validity_Const wfΓ hd hcu).
  - intros Σ wfΣ Γ ind u mdecl idecl wfΓ hd hcu. exact (validity_Ind wfΓ hd hcu).
  - intros Σ wfΣ Γ ind i u mdecl idecl cdecl wfΓ hd hcu.
    exact (validity_Construct wfΓ hd hcu).
  - intros Σ wfΣ Γ ci p c brs indices ps mdecl idecl predctx ptm wfΓ hd hret hc
      hside hbrs.
    exact (validity_Case (@PCUICCasePredicate.case_predicate_spine_subst cf Σ wfΣ)
             Γ ci p c brs indices ps mdecl idecl wfΓ hd hret hc hside hbrs).
Qed.

(** Validity proper, for one environment, with [ind_app_arity_spine] as the
    only hypothesis. *)
Theorem validity_of_arity_spine {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} (hsp : forall Σ' : global_env_ext, wf Σ' -> ind_app_arity_spine Σ')
  {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof.
  intro ht.
  exact (env_prop_typing (validity_env_of_arity_spine hsp) _ wfΣ _ _ _ ht).
Qed.

(** And therefore [validity_global], which is what the development assumes
    today.  This is the theorem that makes [IndParamsStatement] replaceable by
    [ind_app_arity_spine] at every consumer. *)
Theorem validity_global_of_arity_spine {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} (hsp : forall Σ' : global_env_ext, wf Σ' -> ind_app_arity_spine Σ') :
  validity_global Σ.
Proof.
  intros Γ t T ht _. exact (validity_of_arity_spine hsp ht).
Qed.

(** And at the fact the development already parks.  PCUICIndSpine.v proves
    [ind_app_arity_spine] from [telescope_chain_app] and nothing else, so
    validity costs exactly one application step down a telescope over a rigid
    codomain, which is injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v parks the same fact as
    [ind_arity_upto_tProd_inv] and PCUICConstructSpine.v as
    [ind_telescope_chain_ind]; validity is now a third consumer of it rather
    than a source of debt of its own. *)
Theorem validity_global_of_telescope_chain {cf : checker_flags}
  {Σ : global_env_ext} {wfΣ : wf Σ}
  (h : @telescope_chain_app_env cf) :
  validity_global Σ.
Proof.
  refine (validity_global_of_arity_spine _).
  intros Σ' wfΣ'. exact (ind_app_arity_spine_from_telescope (wfΣ := wfΣ') (h Σ' wfΣ')).
Qed.

(** Validity proper and the sorting corollary, at the same hypothesis.  These
    are what the [Conversion/] files take: the shape they used to get from
    [IndParamsStatement], now from the fact that is actually left. *)
Theorem validity_of_telescope_chain {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} (h : @telescope_chain_app_env cf) {Γ t T} :
  Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof.
  intro ht. exact (validity_mod (validity_global_of_telescope_chain h) ht).
Qed.

Corollary validity_sort_of_telescope_chain {cf : checker_flags}
  {Σ : global_env_ext} {wfΣ : wf Σ} (h : @telescope_chain_app_env cf) {Γ t T} :
  Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s.
Proof.
  intro ht. destruct (validity_of_telescope_chain h ht) as (_ & s & hs & _).
  cbn in hs. now exists s.
Qed.

(** [IndParamsStatement] itself, for the few places that still want the
    parameter substitution rather than validity.  It is no longer an
    assumption anywhere: it follows from the one fact validity costs. *)
Theorem ind_params_of_telescope_chain {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} (h : @telescope_chain_app_env cf) : @IndParamsStatement cf Σ.
Proof.
  exact (ind_params_subslet (validity_global_of_telescope_chain h)
           (ind_app_arity_spine_from_telescope (wfΣ := wfΣ) (h Σ wfΣ))).
Qed.
