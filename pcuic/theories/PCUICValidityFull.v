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
     PCUICValidityDecl PCUICValidityCtor PCUICValidityProj.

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

(** [tCase] is taken at the HEAD rather than rule by rule, because its rule
    carries a dozen premises and the assembly looks at none of them: it only
    hands the derivation back. *)
Context (hCase : forall Γ ci p c brs T,
            Σ ;;; Γ |- tCase ci p c brs : T -> isType Σ Γ T).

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
Proof using wfΣ hCase hProjType hIndParams.
  intros Γ t T ht. induction ht; cbn; try discriminate; intros hg.
  - (* type_Const, proved *) eapply validity_Const; eassumption.
  - (* type_Ind, proved *) eapply validity_Ind; eassumption.
  - (* type_Construct, proved *) eapply validity_Construct; eassumption.
  - (* type_Case *) eapply hCase. eapply type_Case; eassumption.
  - (* type_Proj, reduced *) eapply (validity_Proj hProjType hIndParams); eassumption.
  - (* type_Cumul: the conclusion type is typed at a sort by the rule's own
       premise, so there is nothing to recurse on *)
    now eapply has_sort_isType.
Qed.

(** Validity proper, for this environment. *)
Theorem validity_full {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using wfΣ hCase hProjType hIndParams.
  exact (validity_mod validity_global_of).
Qed.

End Assemble.

(* ========================================================================== *)
(** * Validity at the [env_prop] statement upstream uses                      *)
(*                                                                            *)
(*  Upstream's [validity_env] is stated as an [env_prop], which additionally   *)
(*  asks for the judgement predicate on every judgement of the GLOBAL          *)
(*  environment.  That component is a property of the environment alone, so it *)
(*  is obtained by [on_global_env_impl] from well-formedness, with the         *)
(*  pointwise step being validity for the term half and [typing_wf_sort] for   *)
(*  the sort half.                                                            *)
(* ========================================================================== *)

Section EnvProp.
Context {cf : checker_flags}.

(** The five cases, now uniformly in the environment. *)
Context (hCase : forall (Σ : global_env_ext), wf Σ -> forall Γ ci p c brs T,
            Σ ;;; Γ |- tCase ci p c brs : T -> isType Σ Γ T)
        (hProj : forall (Σ : global_env_ext), wf Σ -> forall Γ pr c T,
            Σ ;;; Γ |- tProj pr c : T -> isType Σ Γ T).

Lemma validity_any {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using hCase hProj.
  eapply (validity_full (wfΣ := wfΣ));
    [ exact (hCase Σ wfΣ) | exact (hProj Σ wfΣ) ].
Qed.

Theorem validity_env_full :
  env_prop (fun Σ Γ t T => isType Σ Γ T)
    (fun Σ Γ j => lift_sorting (fun _ T => isType Σ Γ T) (fun _ s => wf_sort Σ s) j)
    (fun Σ Γ => wf_local Σ Γ).
Proof using hCase hProj.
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

