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
     PCUICCasePredicate PCUICProjTypeValid.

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

(** [type_Case] is reduced in PCUICValidityCase.v to one fact: the passage
    from the rule's [ctx_inst] premise to a [spine_subst] for the case
    predicate context.  Everything above that, the telescope plumbing, is
    proved there. *)
Context (hCaseSpine : forall Γ ci p c indices ps mdecl idecl
            (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p),
            wf_local Σ Γ ->
            declared_inductive Σ ci.(ci_ind) mdecl idecl ->
            case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                                 mdecl idecl indices predctx ->
            Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst))
                             (p.(pparams) ++ indices) ->
            ∑ s, spine_subst (Σ := Σ) Γ (indices ++ [c]) s predctx).

(** [type_Proj] is reduced in PCUICValidityProj.v to two facts about
    projections and inductive spines, which travel here so that the assembly's
    dependency on them stays visible. *)
Context (hProjType : forall (pr : projection) mdecl idecl cdecl pdecl,
            declared_projection Σ pr mdecl idecl cdecl pdecl ->
            isType (Σ.1, ind_universes mdecl)
              (projection_context_gen pr.(proj_ind) mdecl idecl)
              pdecl.(proj_type))
        (hIndParams : forall Γ (ind : inductive) mdecl idecl u c args,
            declared_inductive Σ ind mdecl idecl ->
            Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
            #|args| = ind_npars mdecl ->
            consistent_instance_ext Σ (ind_universes mdecl) u
            × subslet Σ Γ (List.rev args)
                (smash_context [] mdecl.(ind_params)@[u])).

Theorem validity_global_of : validity_global Σ.
Proof using wfΣ hCaseSpine hProjType hIndParams.
  intros Γ t T ht. induction ht; cbn; try discriminate; intros hg.
  - (* type_Const, proved *) eapply validity_Const; eassumption.
  - (* type_Ind, proved *) eapply validity_Ind; eassumption.
  - (* type_Construct, proved *) eapply validity_Construct; eassumption.
  - (* type_Case, reduced *) eapply (validity_Case hCaseSpine); try eassumption.
    eapply typing_wf_local; eassumption.
  - (* type_Proj, reduced *)
    eapply (validity_Proj hProjType hIndParams); try eassumption.
    eapply typing_wf_local; eassumption.
  - (* type_Cumul: the conclusion type is typed at a sort by the rule's own
       premise, so there is nothing to recurse on *)
    now eapply has_sort_isType.
Qed.

(** Validity proper, for this environment. *)
Theorem validity_full {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using wfΣ hCaseSpine hProjType hIndParams.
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

(** What is left of the five cases, now uniformly in the environment: one fact
    about the case predicate's spine and two about projections and inductive
    spines.  [type_Const], [type_Ind] and [type_Construct] are proved. *)
Context (hCaseSpine : forall (Σ : global_env_ext), wf Σ ->
            forall Γ ci p c indices ps mdecl idecl
              (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p),
            wf_local Σ Γ ->
            declared_inductive Σ ci.(ci_ind) mdecl idecl ->
            case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                                 mdecl idecl indices predctx ->
            Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst))
                             (p.(pparams) ++ indices) ->
            ∑ s, spine_subst (Σ := Σ) Γ (indices ++ [c]) s predctx)
        (hProjType : forall (Σ : global_env_ext), wf Σ ->
            forall (pr : projection) mdecl idecl cdecl pdecl,
            declared_projection Σ pr mdecl idecl cdecl pdecl ->
            isType (Σ.1, ind_universes mdecl)
              (projection_context_gen pr.(proj_ind) mdecl idecl)
              pdecl.(proj_type))
        (hIndParams : forall (Σ : global_env_ext), wf Σ ->
            forall Γ (ind : inductive) mdecl idecl u c args,
            declared_inductive Σ ind mdecl idecl ->
            Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
            #|args| = ind_npars mdecl ->
            consistent_instance_ext Σ (ind_universes mdecl) u
            × subslet Σ Γ (List.rev args)
                (smash_context [] mdecl.(ind_params)@[u])).

Lemma validity_any {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using hCaseSpine hProjType hIndParams.
  eapply (validity_full (wfΣ := wfΣ));
    [ exact (hCaseSpine Σ wfΣ) | exact (hProjType Σ wfΣ) | exact (hIndParams Σ wfΣ) ].
Qed.

Theorem validity_env_full :
  env_prop (fun Σ Γ t T => isType Σ Γ T)
    (fun Σ Γ j => lift_sorting (fun _ T => isType Σ Γ T) (fun _ s => wf_sort Σ s) j)
    (fun Σ Γ => wf_local Σ Γ).
Proof using hCaseSpine hProjType hIndParams.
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
(** * The residue, bundled                                                    *)
(*                                                                            *)
(*  Clients of validity elsewhere in the development assumed [validity_global]*)
(*  as a whole, or validity itself.  Three fifths of it is now proved, so what*)
(*  they should assume is only what is left, and only once.  [validity_gaps]  *)
(*  is that: the case predicate's spine, and the two projection facts.  Every *)
(*  one is a statement about INDUCTIVE DECLARATIONS; nothing about conversion,*)
(*  reduction or the algorithmic judgements survives here.                    *)
(* ========================================================================== *)

Record validity_gaps {cf : checker_flags} (Σ : global_env_ext) : Type := {
  vg_case_spine : forall Γ ci p c indices ps mdecl idecl
      (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p),
      wf_local Σ Γ ->
      declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                           mdecl idecl indices predctx ->
      Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst))
                       (p.(pparams) ++ indices) ->
      ∑ s, spine_subst (Σ := Σ) Γ (indices ++ [c]) s predctx ;

  vg_proj_type : forall (pr : projection) mdecl idecl cdecl pdecl,
      declared_projection Σ pr mdecl idecl cdecl pdecl ->
      isType (Σ.1, ind_universes mdecl)
        (projection_context_gen pr.(proj_ind) mdecl idecl) pdecl.(proj_type) ;

  vg_ind_params : forall Γ (ind : inductive) mdecl idecl u c args,
      declared_inductive Σ ind mdecl idecl ->
      Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
      #|args| = ind_npars mdecl ->
      consistent_instance_ext Σ (ind_universes mdecl) u
      × subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u])
}.

Arguments vg_case_spine {cf Σ} _.
Arguments vg_proj_type {cf Σ} _.
Arguments vg_ind_params {cf Σ} _.

Section FromGaps.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        (vg : validity_gaps Σ).

Theorem validity_global_of_gaps : validity_global Σ.
Proof using wfΣ vg.
  exact (validity_global_of (vg_case_spine vg) (vg_proj_type vg)
           (vg_ind_params vg)).
Qed.

(** Validity proper, from the bundle. *)
Theorem validity_of_gaps {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using wfΣ vg. exact (validity_mod validity_global_of_gaps). Qed.

(** The shape the algorithmic conversion's clients want. *)
Corollary validity_sort_of_gaps {Γ t T} :
  Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s.
Proof using wfΣ vg.
  intro ht. destruct (validity_of_gaps ht) as (_ & s & hs & _). cbn in hs.
  now exists s.
Qed.

End FromGaps.

(** [vg_case_spine] is PROVED, in PCUICCasePredicate.v: the passage from the
    rule's [ctx_inst] premise to a [spine_subst] for the case predicate context
    is not an assumption any more.  It cannot be wired inside
    PCUICValidityCase.v, which defines [spine_subst] and so is imported by the
    file that proves it; the discharge belongs here.  So a client of validity
    has to supply only the two PROJECTION facts. *)
Definition validity_gaps_of_proj {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ}
  (hProjType : forall (pr : projection) mdecl idecl cdecl pdecl,
      declared_projection Σ pr mdecl idecl cdecl pdecl ->
      isType (Σ.1, ind_universes mdecl)
        (projection_context_gen pr.(proj_ind) mdecl idecl) pdecl.(proj_type))
  (hIndParams : forall Γ (ind : inductive) mdecl idecl u c args,
      declared_inductive Σ ind mdecl idecl ->
      Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
      #|args| = ind_npars mdecl ->
      consistent_instance_ext Σ (ind_universes mdecl) u
      × subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u]))
  : validity_gaps Σ :=
  {| vg_case_spine := @PCUICCasePredicate.case_predicate_spine_subst cf Σ wfΣ ;
     vg_proj_type := hProjType ;
     vg_ind_params := hIndParams |}.



(* ========================================================================== *)
(** * [vg_proj_type] is PROVED too                                            *)
(*                                                                            *)
(*  PCUICProjTypeValid.v closes [hProjType]: the stored type of a projection  *)
(*  is a type in [projection_context_gen].  It is upstream's                  *)
(*  [PCUICInductives.declared_projection_type], reproved from the typed       *)
(*  system, and it is unconditional: what it needs beyond this branch, two    *)
(*  facts about the ABSTRACT INSTANCE of a declaration, is proved in          *)
(*  PCUICAbstractInstance.v.                                                  *)
(*                                                                            *)
(*  So a client of validity has to supply only [vg_ind_params], which         *)
(*  PCUICIndSpine.v reduces further.                                          *)
(* ========================================================================== *)

Definition validity_gaps_of_ind_params {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ}
  (hIndParams : forall Γ (ind : inductive) mdecl idecl u c args,
      declared_inductive Σ ind mdecl idecl ->
      Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
      #|args| = ind_npars mdecl ->
      consistent_instance_ext Σ (ind_universes mdecl) u
      × subslet Σ Γ (List.rev args) (smash_context [] mdecl.(ind_params)@[u]))
  : validity_gaps Σ :=
  {| vg_case_spine := @PCUICCasePredicate.case_predicate_spine_subst cf Σ wfΣ ;
     vg_proj_type := @projection_type_valid cf Σ wfΣ ;
     vg_ind_params := hIndParams |}.
