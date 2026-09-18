(* Distributed under the terms of the MIT license. *)
(** Reductions inside evaluation positions.

   When a term is stuck on an eliminator, the steps the machine takes inside
   the principal position are collected into a reduction of that position,
   whose size is bounded by the size of the whole reduction. The closure
   lemma ([COMPLETENESS_PLAN.md], section 3.2) applies its induction
   hypothesis to the collected reduction. This file treats the function
   position of an application. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalReduction PCUICNormalDet PCUICNormalSize.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AppPosition.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** What the function position looks like once the application no longer
    steps through it: an abstraction, a fixpoint applied to the arguments
    before its recursive one, or the function of a weak-head normal
    application. *)
Variant app_head (Γ : context) (F A W : term) : Type :=
| ah_lambda na B b : F = tLambda na B b -> app_head Γ F A W
| ah_fix mfix idx args narg fn :
    F = mkApps (tFix mfix idx) args -> unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg -> app_head Γ F A W
| ah_stuck : W = tApp F A -> app_head Γ F A W.

Lemma red_app_inv {Γ F A W} (R : normal_derivation Σ (nj_red Γ (tApp F A) W)) :
  ∑ F0 (RF : normal_derivation Σ (nj_red Γ F F0))
      (R2 : normal_derivation Σ (nj_red Γ (tApp F0 A) W)),
    (nd_size RF + nd_size R2 <= S (nd_size R)) × app_head Γ F0 A W.
Proof using Type.
  remember (nj_red Γ (tApp F A) W) as j eqn:ej. revert F ej.
  induction R; intros F0 ej; noconf ej.
  - exists F0, (dn_red_refl Σ Γ F0), (dn_red_refl Σ Γ (tApp F0 A)).
    split; [cbn; lia|now apply ah_stuck].
  - clear IHR1. depelim R1.
    + exists (tLambda na A0 b), (dn_red_refl Σ Γ _),
        (dn_red_step Σ Γ _ _ W (dn_beta Σ Γ na A0 b A) R2).
      split; [simpl; apply Nat.le_refl|]. eapply ah_lambda. reflexivity.
    + exists (mkApps (tFix mfix idx) args), (dn_red_refl Σ Γ _),
        (dn_red_step Σ Γ _ _ W (dn_fix Σ Γ mfix idx args A narg fn Targ e e0 e1 e2 t i) R2).
      split; [simpl; apply Nat.le_refl|]. eapply ah_fix; [reflexivity|exact e|exact e0].
    + exists (mkApps (tFix mfix idx) args), (dn_red_refl Σ Γ _),
        (dn_red_step Σ Γ _ _ W (dn_fix_arg Σ Γ mfix idx args A a' narg fn Targ e e0 t e1 R1) R2).
      split; [simpl; apply Nat.le_refl|]. eapply ah_fix; [reflexivity|exact e|exact e0].
    + destruct (IHR2 f' eq_refl) as (F1 & RF & R3 & hs & hh).
      exists F1, (dn_red_step Σ Γ F0 f' F1 R1 RF), R3. split; [simpl in hs |- *; lia|exact hh].
Qed.

End AppPosition.
