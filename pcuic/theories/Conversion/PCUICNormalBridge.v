(* Distributed under the terms of the MIT license. *)
(** * The active and legacy weak-head presentations

    This optional diagnostic bridge is not used by the active correctness
    proofs. The relations differ in their relevance guards and in the
    treatment of irrelevant matches and recursive arguments.

    Active case selection reads [ind_relevance] from [ci_ind]; recursive
    argument selection reads the inductive in the fixpoint's declared
    telescope. The legacy relevant iota rule instead carries semantic
    relevance. The raw active rule has no typed parameter/index spine from
    which to reconstruct that certificate, so its legacy embedding is an
    explicit additional premise below. The active soundness proof does have
    the spine, from [type_Case], and proves the bridge in
    PCUICNormalCaseRelevance without any such premise.

    One further embedding remains explicit: neutral fixpoints with an
    irrelevant recursive declaration, where the legacy rule asks for a normal
    form and a typing certificate for the recursive argument and the active
    rule reads the relevance off the declared telescope alone.

    The three case embeddings that used to be explicit here, successful
    deep-test iota at an arbitrary proof scrutinee, failed deep-test matches
    and empty irrelevant matches, are now matched by legacy constructors:
    [wh_iota_irrel], [whne_tCase_irrel] and [whne_tCase_empty] were rebuilt
    on [irrelevant_case_data] and the deep test.

    Consequently neither an embedding of the normalization assumptions nor
    equivalence of the two notions of weak-head normal form is claimed.
    [DeepNormalizationIn] supplies active typed normalization certificates;
    the legacy accessibility assumption concerns a different relation.
    Nothing is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICReduction PCUICNormalLegacy PCUICNormal.

Set Default Goal Selector "!".

(** The legacy reading of a judgment of the new presentation, on the weak head
    fragment, and the unit type elsewhere: the motive [normalization_boundary]
    of Conversion/PCUICNormal.v already uses. *)
Definition legacy_of {cf : checker_flags} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => PCUICNormalLegacy.whred1 Σ Γ t u
  | nj_whne Γ t => PCUICNormalLegacy.whne Σ Γ t
  | nj_whnf Γ t => PCUICNormalLegacy.whnf Σ Γ t
  | _ => unit
  end.

Section Bridge.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The two embeddings not supplied by matching constructors. *)

Definition legacy_iota_rel : Type :=
  forall Γ ci k u args p brs br indices,
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) k u) args)
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    PCUICNormalLegacy.whred1 Σ Γ
      (tCase ci p (mkApps (tConstruct ci.(ci_ind) k u) args) brs)
      (iota_red ci.(ci_npar) p args br).


Definition legacy_whne_fix_irrel : Type :=
  forall Γ mfix idx args narg fn a,
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    fix_relevance Σ mfix idx = Some Irrelevant ->
    PCUICNormalLegacy.whne Σ Γ (mkApps (tFix mfix idx) args).

(** ** The remaining rules embed directly

    One induction over the whole of [normal_derivation], with the motive above
    returning [unit] outside the weak head fragment, so the sixty odd rules of
    the deep layers cost one [exact tt] each. *)
Theorem normal_derivation_legacy
  (h0 : legacy_iota_rel) (h2 : legacy_whne_fix_irrel) {j} :
  normal_derivation Σ j -> legacy_of Σ j.
Proof using Type.
  induction 1; cbn in *; try exact tt.
  all: try solve [econstructor; eauto].
  - eapply h0; eassumption.
  - eapply h2; eassumption.
Qed.

End Bridge.
