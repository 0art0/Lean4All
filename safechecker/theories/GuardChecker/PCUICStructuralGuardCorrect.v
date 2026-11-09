(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICSigmaCalculus PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs
     PCUICFixShapeAlpha PCUICFixShapeInst PCUICFixShapeUnivSubst PCUICFixShapeRenameInd.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.
Import FixShape.

(** * The structural guard satisfies the laws

    [structural_guard_checker] ([PCUICStructuralGuard.v]) satisfies
    [GuardCheckerCorrect] for every [checker_flags]; its obligations satisfy
    [GuardObligationsCorrect].  The laws are proved in
    [PCUICGuardCorrectProofs.v], [PCUICFixShapeAlpha.v], [PCUICFixShapeInst.v]
    and [PCUICFixShapeUnivSubst.v]. *)

#[local] Existing Instance structural_guard_checker.

Section Obligations.
Context {cf : checker_flags}.

(** Typed obligations are those of a block whose annotations pass the
    check, whose obligations commute with the operations. *)
Lemma structural_obligations_eq (Σ Σ' : global_env_ext) Γ mfix mfix' (f : fix_obligation -> fix_obligation) :
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
  (forall obs, fix_obligations Σ.1 mfix = Some obs -> fix_obligations Σ'.1 mfix' = Some (map f obs)) ->
  guard_obligations Σ' mfix' = map f (guard_obligations Σ mfix).
Proof.
  intros hty h. destruct (typed_obligations_real Σ Γ mfix (fun ob h => fst h) hty) as [obs e].
  rw !structural_obligations_spec /fix_obligation_list (h _ e) e //.
Qed.

(** Raising a definition ([up_def]) lifts its whole type at the root. The
    shape reads types through [strip_up] at every product it crosses and at
    the domain it stops at, and [sorted_prods] does too, so the root lift is
    invisible: the shape, hence the obligations, do not change. *)
Lemma def_shape_up lk s d :
  def_shape_lk lk (up_def s d) = def_shape_lk lk d.
Proof.
  destruct d as [na ty body r so]. unfold def_shape_lk, up_def; cbn [dtype rarg dbody].
  destruct r; reflexivity.
Qed.

Lemma fix_obligation_list_raise (Σ : global_env) mfix mfix' :
  raised_mfix mfix mfix' -> fix_obligation_list Σ mfix' = fix_obligation_list Σ mfix.
Proof.
  intros h.
  assert (hs : map (def_shape Σ) mfix' = map (def_shape Σ) mfix).
  { induction h as [|d d' l l' hd _ IH]; cbn; [reflexivity|]. f_equal; [|exact IH].
    destruct hd as [-> | [s' ->]]; [reflexivity|]. exact (def_shape_up _ _ _). }
  assert (hl : #|mfix'| = #|mfix|) by (symmetry; exact (Forall2_length h)).
  unfold fix_obligation_list, fix_obligations, fix_obligations_lk.
  unfold def_shape in hs. rewrite hs hl. reflexivity.
Qed.

Lemma structural_guard_obligations_correct : GuardObligationsCorrect.
Proof.
  constructor.
  - intros Σ Σ' Γ mfix hag h. apply (structural_obligations_lookups Σ Σ' Γ mfix); [|exact h].
    intros kn m hl _. rw /lookup_ind hl (hag _ _ hl) //.
  - intros Σ kn md Γ mfix _ h.
    exact (structural_obligations_lookups (arities_env Σ kn md) Σ Γ mfix (answers_alike_arities Σ kn md) h).
  - intros Σ kn md md' Γ mfix h.
    exact (structural_obligations_lookups (arities_env Σ kn md) (arities_env Σ kn md') Γ mfix
             (answers_alike_arities_swap Σ kn md md') h).
  - intros Σ Γ mfix u univs _ hty. apply (structural_obligations_eq Σ (Σ.1, univs) Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_lk_si _ mfix u obs e).
  - intros pc Σ wfΣ Γ mfix σ _ hty. apply (structural_obligations_eq Σ Σ Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_inst (wfΣ := wfΣ) mfix σ obs e).
  - intros pc Σ wfΣ Γ mfix f _ hty. rw rename_mfix_inst.
    apply (structural_obligations_eq Σ Σ Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_inst (wfΣ := wfΣ) mfix (ren f) obs e).
  - intros Σ Γ mfix mfix' _ h. rw !structural_obligations_spec.
    exact (fix_obligation_list_raise Σ mfix mfix' h).
  - (* Renaming global inductives: the obligations are the renamed ones, or
       the source has the untypable [annotation_mismatch]. *)
    intros F Σ Σ' φ Γ mfix hag _ hty. have [hi _ _] := hag.
    rw !structural_obligations_spec /FixShape.fix_obligation_list in hty |- *. cbn in hty |- *.
    destruct (FixShape.fix_obligations Σ mfix) as [obs|] eqn:e.
    + rw (fix_obligations_rename F hi Σ Σ' mfix obs hag e) //.
    + inversion hty as [|? ? [ht _] _]. destruct (typing_annotation_mismatch ht).
Qed.

End Obligations.

Lemma structural_guard_checker_correct {cf : checker_flags} : GuardCheckerCorrect.
Proof.
  constructor.
  - constructor.
    + exact (structural_term_reannotation Fix).
    + exact (structural_environment_reannotation Fix).
    + intros Σ Γ mfix mfix' idx he h.
      apply structural_guard_spec in h. apply structural_guard_spec. cbn in *.
      rw -(skeleton_accepted_upto_names Σ.1 mfix mfix' idx he) //.
    + exact (structural_guard_extends Fix).
    + exact (structural_guard_complete Fix).
    + intros cf' Σ Γ Γ' mfix _. exact (guard_local_context Fix Σ Γ Γ' mfix).
    + intros cf' Σ Γ mfix u univs _ h.
      exact (structural_fix_guard_subst_instance Σ Γ mfix u univs h).
    + intros cf' pc Σ wfΣ Γ Δ mfix σ _ h. exact (structural_fix_guard_inst Σ Γ Δ mfix σ h).
    + intros cf' pc P Σ wfΣ Γ Δ mfix f _ h; rw rename_mfix_inst.
      exact (structural_fix_guard_inst Σ Δ Γ mfix (ren f) h).
    + intros F Σ Σ' φ Γ mfix hag h. have [hi _ _] := hag.
      apply structural_guard_spec in h. apply structural_guard_spec. cbn in *.
      exact (skeleton_accepted_rename F hi Σ Σ' mfix hag h).
  - (* No block of cofixpoints is guarded. *)
    constructor; intros;
      match goal with h : guard CoFix _ _ _ |- _ => destruct (structural_cofix_guard_false _ _ _ h) end.
  - exact structural_guard_obligations_correct.
Qed.

(** The guard and its laws as instances, for the files about this guard (the
    set model, examples, extraction).  Neither is global: the code generic in
    the guard must not resolve an open guard to this one. *)
Module StructuralGuardInstances.
  #[export] Existing Instances structural_guard_checker structural_guard_checker_correct.
End StructuralGuardInstances.
