(* Distributed under the terms of the MIT license. *)
(** Certified exposure of local definition aliases, bounded by the context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst
  PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch PCUICPositivityPreservation.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition local_reference (t : term) : bool :=
  match t with tRel _ => true | _ => false end.
Definition local_definition_pending (Γ : context) (t : term) : bool :=
  match t with
  | tRel n => match nth_error Γ n with
              | Some d => match d.(decl_body) with Some _ => true | None => false end
              | None => false end
  | _ => false end.
Lemma local_definition_head_nonrel fuel Γ t (notrel : local_reference t = false) :
  local_definition_head fuel Γ t = t.
Proof. destruct fuel; destruct t; cbn in notrel; try discriminate; reflexivity. Qed.
Lemma local_reference_lift t n k : local_reference (lift n k t) = local_reference t.
Proof.
  destruct t; cbn [lift local_reference]; try reflexivity.
Qed.
Lemma local_definition_head_ready_rel fuel Γ n (bound : #|Γ| <= n + fuel) :
  local_definition_pending Γ (local_definition_head fuel Γ (tRel n)) = false.
Proof.
  induction fuel as [|fuel ih] in n, bound |- *.
  - cbn [local_definition_head local_definition_pending].
    assert (missing : nth_error Γ n = None) by (apply nth_error_None; lia).
    now rw missing.
  - cbn [local_definition_head].
    destruct (nth_error Γ n) as [d|] eqn:lookup.
    + destruct d.(decl_body) as [b|] eqn:body.
      * destruct b; try solve [rw local_definition_head_nonrel; reflexivity].
        cbn [lift0 lift]. assert (above : (0 <=? n0) = true) by (apply Nat.leb_le; lia).
        rw above. apply ih. lia.
      * cbn [local_definition_pending]. now rw lookup body.
    + cbn [local_definition_pending]. now rw lookup.
Qed.
Lemma local_definition_head_ready Γ t :
  local_definition_pending Γ (local_definition_head (S #|Γ|) Γ t) = false.
Proof.
  destruct t; try solve [rw local_definition_head_nonrel; reflexivity].
  apply local_definition_head_ready_rel. lia.
Qed.
Lemma local_definition_head_fixed fuel Γ t
    (ready : local_definition_pending Γ t = false) :
  local_definition_head fuel Γ t = t.
Proof.
  destruct fuel; [reflexivity|]. destruct t; cbn [local_definition_head]; try reflexivity.
  cbn [local_definition_pending] in ready.
  destruct (nth_error Γ n) as [d|]; [|reflexivity].
  destruct (decl_body d); [discriminate ready|reflexivity].
Qed.

Lemma local_definition_head_compose fuel more Γ t :
  local_definition_head (fuel + more) Γ t =
  local_definition_head more Γ (local_definition_head fuel Γ t).
Proof.
  induction fuel as [|fuel ih] in t |- *; [reflexivity|].
  rw Nat.add_succ_l. destruct t; cbn [local_definition_head];
    try solve [rw !local_definition_head_nonrel; reflexivity].
  destruct (nth_error Γ n) as [d|] eqn:lookup.
  - destruct d.(decl_body) as [b|] eqn:body; [exact (ih _)|].
    symmetry. apply local_definition_head_fixed.
    cbn [local_definition_pending]. now rw lookup body.
  - symmetry. apply local_definition_head_fixed.
    cbn [local_definition_pending]. now rw lookup.
Qed.

Theorem local_definition_head_saturated fuel Γ t (enough : S #|Γ| <= fuel) :
  local_definition_head fuel Γ t = local_definition_head (S #|Γ|) Γ t.
Proof.
  replace fuel with (S #|Γ| + (fuel - S #|Γ|))%nat by lia.
  rw local_definition_head_compose.
  apply local_definition_head_fixed. exact (local_definition_head_ready Γ t).
Qed.

Theorem local_definition_head_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) (inj : Property1 Σ) fuel Γ t A (typed : typing Σ Γ t A) :
  typing Σ Γ (local_definition_head fuel Γ t) A *
    cumulSpec0 typing Σ Γ Conv t (local_definition_head fuel Γ t) A.
Proof.
  exact (ComputationalComparison.comp_whred_comparison_sound w inj
    (local_definition_head_reduction fuel Γ t) typed).
Qed.

Theorem reduced_principal_type_reading {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : ∥ wf Σ ∥) (inj : ∥ Property1 Σ ∥) Γ t A
    (typed : ∥ typing Σ Γ t A ∥) :
  principal_type Σ Γ (local_definition_head (S #|Γ|) Γ t) =
    Some (reduced_principal_type w inj Γ t A typed).π1.
Proof.
  change (principal_type Σ Γ (local_definition_head (S #|Γ|) Γ t) =
    Some (definition_principal_type Σ Γ t A)).
  unfold definition_principal_type.
  destruct (principal_type Σ Γ (local_definition_head (S #|Γ|) Γ t))
    as [B|] eqn:reading; [reflexivity|].
  destruct w as [w]. destruct inj as [inj]. destruct typed as [typed].
  destruct (principal_type_complete w (local_definition_head_sound w inj
    (S #|Γ|) Γ t A typed).1) as [B [found principal]].
  rw reading in found. discriminate found.
Qed.
Lemma local_definition_head_absent fuel kn Γ t
    (bodies : forall n d b, nth_error Γ n = Some d -> decl_body d = Some b -> no_ind_occ kn b)
    (absent : no_ind_occ kn t) :
  no_ind_occ kn (local_definition_head fuel Γ t).
Proof.
  induction fuel as [|fuel ih] in t, absent |- *; [exact absent|].
  destruct t; cbn [local_definition_head]; try exact absent.
  destruct (nth_error Γ n) as [d|] eqn:lookup; [|exact absent].
  destruct d.(decl_body) as [b|] eqn:body; [|exact absent].
  apply ih. rw no_ind_occ_lift. exact (bodies n d b lookup body).
Qed.
