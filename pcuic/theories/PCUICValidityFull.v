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
     PCUICContextConversionTyp PCUICValidity.

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags).

Section Assemble.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The five cases, each stated exactly as the corresponding typing rule
    concludes.  They are proved in PCUICValidityDecl.v, PCUICValidityCtor.v,
    PCUICValidityProj.v and PCUICValidityCase.v. *)

Context (hConst : forall Γ cst u decl,
            wf_local Σ Γ -> declared_constant Σ cst decl ->
            consistent_instance_ext Σ decl.(cst_universes) u ->
            isType Σ Γ decl.(cst_type)@[u]).

Context (hInd : forall Γ ind u mdecl idecl,
            wf_local Σ Γ -> declared_inductive Σ ind mdecl idecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) u ->
            isType Σ Γ idecl.(ind_type)@[u]).

Context (hCtor : forall Γ ind i u mdecl idecl cdecl,
            wf_local Σ Γ -> declared_constructor Σ (ind, i) mdecl idecl cdecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) u ->
            isType Σ Γ (type_of_constructor mdecl cdecl (ind, i) u)).

(** [tCase] and [tProj] are taken at the HEAD rather than rule by rule, because
    their rules carry a dozen premises apiece and the assembly does not look at
    any of them: it only has to hand the derivation back.  The two files that
    discharge these do state them rule by rule. *)
Context (hCase : forall Γ ci p c brs T,
            Σ ;;; Γ |- tCase ci p c brs : T -> isType Σ Γ T).

Context (hProj : forall Γ pr c T,
            Σ ;;; Γ |- tProj pr c : T -> isType Σ Γ T).

Theorem validity_global_of : validity_global Σ.
Proof using wfΣ hConst hInd hCtor hCase hProj.
  intros Γ t T ht. induction ht; cbn; try discriminate; intros hg.
  - (* type_Const *) eapply hConst; eassumption.
  - (* type_Ind *) eapply hInd; eassumption.
  - (* type_Construct *) eapply hCtor; eassumption.
  - (* type_Case *) eapply hCase. eapply type_Case; eassumption.
  - (* type_Proj *) eapply hProj. eapply type_Proj; eassumption.
  - (* type_Cumul: the conclusion type is typed at a sort by the rule's own
       premise, so there is nothing to recurse on *)
    now eapply has_sort_isType.
Qed.

(** Validity proper, for this environment. *)
Theorem validity_full {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using wfΣ hConst hInd hCtor hCase hProj.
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
Context (hConst : forall (Σ : global_env_ext), wf Σ -> forall Γ cst u decl,
            wf_local Σ Γ -> declared_constant Σ cst decl ->
            consistent_instance_ext Σ decl.(cst_universes) u ->
            isType Σ Γ decl.(cst_type)@[u])
        (hInd : forall (Σ : global_env_ext), wf Σ -> forall Γ ind u mdecl idecl,
            wf_local Σ Γ -> declared_inductive Σ ind mdecl idecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) u ->
            isType Σ Γ idecl.(ind_type)@[u])
        (hCtor : forall (Σ : global_env_ext), wf Σ -> forall Γ ind i u mdecl idecl cdecl,
            wf_local Σ Γ -> declared_constructor Σ (ind, i) mdecl idecl cdecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) u ->
            isType Σ Γ (type_of_constructor mdecl cdecl (ind, i) u))
        (hCase : forall (Σ : global_env_ext), wf Σ -> forall Γ ci p c brs T,
            Σ ;;; Γ |- tCase ci p c brs : T -> isType Σ Γ T)
        (hProj : forall (Σ : global_env_ext), wf Σ -> forall Γ pr c T,
            Σ ;;; Γ |- tProj pr c : T -> isType Σ Γ T).

Lemma validity_any {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} :
  Σ ;;; Γ |- t : T -> isType Σ Γ T.
Proof using hConst hInd hCtor hCase hProj.
  eapply (validity_full (wfΣ := wfΣ));
    [ exact (hConst Σ wfΣ) | exact (hInd Σ wfΣ) | exact (hCtor Σ wfΣ)
    | exact (hCase Σ wfΣ) | exact (hProj Σ wfΣ) ].
Qed.

Theorem validity_env_full :
  env_prop (fun Σ Γ t T => isType Σ Γ T)
    (fun Σ Γ j => lift_sorting (fun _ T => isType Σ Γ T) (fun _ s => wf_sort Σ s) j)
    (fun Σ Γ => wf_local Σ Γ).
Proof using hConst hInd hCtor hCase hProj.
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

