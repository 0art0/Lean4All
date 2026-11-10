(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Export PCUICFixShape.

(** * The guard condition

    This file is REVIEW SURFACE: it is the definition of the guard condition
    the typing rules [type_Fix] and [type_CoFix] use.  Its correctness
    properties are [PCUICGuardSpecification.GuardCheckerCorrect], proved in
    [PCUICStructuralGuardCorrect.v].

    A block of fixpoints is guarded when its annotation skeleton has the
    shape of a recursor's minor premises, which [PCUICFixShape.v] defines
    ([skeleton_accepted]): every recursive call can be replaced by an
    induction hypothesis.  [fix_obligation_list] says which branches the
    typing rule must then check; it reads the annotations, and a block whose
    annotations do not fit its shape has the single obligation
    [annotation_mismatch], which no derivation satisfies.  A block whose
    annotations pass the check is guarded
    ([PCUICFixShapeSkeletonCheck.fix_obligations_skeleton]), so [type_Fix]
    accepts the blocks whose annotations pass the check and whose obligations
    are typed, as when the guard was the check on the annotations.
    Cofixpoints are rejected.

    The guard reads neither the local context nor any universe, sort or type
    annotation nor any binder name, so it accepts alpha-equivalent blocks
    alike ([PCUICFixShapeAlpha.skeleton_accepted_upto_names]), and it reads
    the global environment only to look up the skeleton of the inductive
    block a fixpoint recurses on.

    ** The instance

    The kernel reads the guard through the class [GuardChecker]
    ([PCUICCumulativitySpec.v]); [structural_guard_checker] is this guard
    with its obligations.  Each obligation [ob] asks for
    [Γ |- ob_lambda ob : ob_pi ob] and [Γ |- ob_pi ob : tSort (ob_pi_sort ob)]
    ([PCUICFixObligation.on_obligation]).  The structural guard is seen
    through [GuardSig] only, and its two [*_spec] axioms say what [Guard]
    computes; proofs reach them through [structural_guard_spec] and
    [structural_obligations_spec].  The guard is sealed because it is a
    proposition that no typing proof should unfold, and deciding it stays
    executable ([structural_guard_dec] computes on [GuardDef.structural_guard]);
    the obligations are data that the checkers produce and [vm_compute] must
    reduce, so the instance uses the executable [fix_obligation_list] rather
    than the sealed [Guard.obligations].  The instance satisfies the laws of
    [PCUICGuardSpecification.GuardCheckerCorrect]
    ([PCUICStructuralGuardCorrect.structural_guard_checker_correct]).  The
    safechecker validates [guard_obligations] and decides the guard with
    [structural_guard_dec]. *)

Module GuardDef.

Definition structural_guard (b : FixCoFix) (Σ : global_env) (mfix : mfixpoint) : bool :=
  match b with
  | Fix => FixShape.skeleton_accepted Σ mfix
  | CoFix => false
  end.

End GuardDef.

(** The kernel sees the guard through this signature only, so that no proof
    about typing can depend on how it is computed.  [obligations Σ mfix]
    are the obligations [type_Fix] asks for a guarded block [mfix]; they do
    not depend on the local context, which only the judgements read. *)
Module Type GuardSig.
  Parameter guard : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop.
  Parameter obligations : global_env_ext -> mfixpoint -> list fix_obligation.
  Axiom guard_spec : forall b Σ Γ mfix,
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
  Axiom obligations_spec : forall (Σ : global_env_ext) mfix,
    obligations Σ mfix = FixShape.fix_obligation_list Σ mfix.
End GuardSig.

Module Guard : GuardSig.
  Definition guard b (Σ : global_env_ext) (Γ : context) mfix :=
    GuardDef.structural_guard b Σ.1 mfix = true.
  Definition obligations (Σ : global_env_ext) mfix :=
    FixShape.fix_obligation_list Σ mfix.
  Lemma guard_spec b Σ Γ mfix :
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
  Proof. reflexivity. Qed.
  Lemma obligations_spec (Σ : global_env_ext) mfix :
    obligations Σ mfix = FixShape.fix_obligation_list Σ mfix.
  Proof. reflexivity. Qed.
End Guard.

Definition structural_guard_dec b Σ Γ mfix :
  {Guard.guard b Σ Γ mfix} + {~ Guard.guard b Σ Γ mfix} :=
  match GuardDef.structural_guard b Σ.1 mfix as g
    return GuardDef.structural_guard b Σ.1 mfix = g -> _ with
  | true => fun e => left (proj2 (Guard.guard_spec b Σ Γ mfix) e)
  | false => fun e => right (fun h =>
      diff_false_true (eq_trans (eq_sym e) (proj1 (Guard.guard_spec b Σ Γ mfix) h)))
  end eq_refl.

(** ** The guard checker *)

(* The obligations are the executable [fix_obligation_list] rather than the
   sealed [Guard.obligations], so that [vm_compute] can run the checker on
   concrete blocks. *)
Definition structural_guard_checker : GuardChecker :=
  {| guard := Guard.guard ;
     guard_obligations := fun Σ mfix => FixShape.fix_obligation_list Σ mfix |}.

Lemma structural_guard_spec b Σ Γ mfix :
  @guard structural_guard_checker b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
Proof. exact (Guard.guard_spec b Σ Γ mfix). Qed.

Lemma structural_obligations_spec (Σ : global_env_ext) mfix :
  @guard_obligations structural_guard_checker Σ mfix = FixShape.fix_obligation_list Σ mfix.
Proof. reflexivity. Qed.

(* Keep [simpl] from unfolding the instance in some hypotheses and not
   others. *)
Arguments structural_guard_checker : simpl never.
