(* Distributed under the terms of the MIT license. *)
(** Context weakening for typing and typed conversion, derived from renaming.
   [cumulSpec0_wf_local] recovers the source context's well-formedness from
   the conversion derivation. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosed
  PCUICSigmaCalculus PCUICRenameDef PCUICRenameConv PCUICRenameTyp PCUICOnFreeVars
  PCUICClosedConv PCUICClosedTyp PCUICWeakeningConv.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Implicit Types cf : checker_flags.

Open Scope sigma_scope.

Set Default Goal Selector "!".
Generalizable Variables Σ Γ t T.

(* ========================================================================= *)
(** * Weakening for typing                                                   *)
(* ========================================================================= *)

Lemma weakening_wf_local {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ''} :
  wf_local Σ (Γ ,,, Γ') ->
  wf_local Σ (Γ ,,, Γ'') ->
  wf_local Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ').
Proof.
  intros wfΓ' wfΓ''.
  eapply All_local_env_app_inv in wfΓ' as [_ XΓ'].
  apply All_local_env_app => //.
  rw /lift_context.
  apply All_local_env_fold.
  eapply (All_local_env_impl_ind XΓ').
  intros Δ j IH H; simpl.
  eapply lift_typing_f_impl with (1 := H) => //.
  intros t T Ht.
  rw -/(lift_context #|Γ''| 0 Δ) Nat.add_0_r !lift_rename.
  eapply (typing_rename_P (P := xpredT)); [|exact Ht].
  split.
  - apply All_local_env_app; auto. apply All_local_env_fold, IH.
  - apply weakening_renaming_P.
Qed.

Lemma weakening_wf_local_eq {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ'' n} :
  wf_local Σ (Γ ,,, Γ') ->
  wf_local Σ (Γ ,,, Γ'') ->
  n = #|Γ''| ->
  wf_local Σ (Γ ,,, Γ'' ,,, lift_context n 0 Γ').
Proof.
  intros ? ? ->; now apply weakening_wf_local.
Qed.

Lemma weakening_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ''} {t T} :
  wf_local Σ (Γ ,,, Γ'') ->
  Σ ;;; Γ ,,, Γ' |- t : T ->
  Σ ;;; Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ' |- lift #|Γ''| #|Γ'| t : lift #|Γ''| #|Γ'| T.
Proof.
  intros wfext Ht.
  rw !lift_rename.
  eapply (typing_rename_P (P := xpredT)); [|exact Ht].
  split.
  - eapply weakening_wf_local; [|exact wfext].
    now eapply typing_wf_local.
  - apply weakening_renaming_P.
Qed.

Lemma weakening_rename_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ''} {t T} :
  wf_local Σ (Γ ,,, Γ'') ->
  Σ ;;; Γ ,,, Γ' |- t : T ->
  Σ ;;; Γ ,,, Γ'' ,,, rename_context (lift_renaming #|Γ''| 0) Γ' |-
    rename (lift_renaming #|Γ''| #|Γ'|) t :
    rename (lift_renaming #|Γ''| #|Γ'|) T.
Proof.
  intros wfext Ht.
  rw rename_context_lift_context -!lift_rename.
  now eapply weakening_typing.
Qed.

Lemma weakening {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ Γ' (t : term) T :
  wf Σ.1 -> wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ ,,, Γ' |- lift0 #|Γ'| t : lift0 #|Γ'| T.
Proof.
  intros HΣ HΓΓ' H.
  eapply (weakening_typing (Γ' := [])); eauto.
Qed.

(** Variant with more freedom on the length to apply it in backward-chainings. *)
Lemma weakening_length {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ Γ' t T n :
  wf Σ.1 ->
  n = #|Γ'| ->
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ ,,, Γ' |- (lift0 n) t : (lift0 n) T.
Proof. intros wfΣ ->; now apply weakening. Qed.

Lemma weakening_gen : forall (cf : checker_flags) (gc : GuardChecker) (gcc : PCUICGuardSpecification.GuardCheckerCorrect) (Σ : global_env_ext)
  (Γ Γ' : context) (t T : term) n, n = #|Γ'| ->
  wf Σ ->
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ |- t : T -> Σ ;;; Γ ,,, Γ' |- (lift0 n) t : (lift0 n) T.
Proof.
  intros; subst n; now apply weakening.
Qed.

Lemma weaken_wf_local {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Δ} Γ :
  wf_local Σ Γ ->
  wf_local Σ Δ -> wf_local Σ (Γ ,,, Δ).
Proof.
  intros wfΓ wfΔ.
  generalize (weakening_wf_local (Σ := Σ) (Γ := []) (Γ'' := Γ) (Γ' := Δ)) => /=.
  rw !app_context_nil_l.
  move/(_ wfΔ wfΓ).
  rw closed_ctx_lift //.
  now eapply closed_wf_local.
Qed.

Lemma weaken_ctx {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} Δ :
  wf_local Σ Δ ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Δ ,,, Γ |- t : T.
Proof.
  intros wfΔ ty.
  epose proof (weakening_typing (Σ := Σ) (Γ := []) (Γ' := Γ) (Γ'' := Δ)) as X.
  rw !app_context_nil_l in X.
  forward X by assumption.
  specialize (X ty).
  eapply typecheck_closed in ty as [_ [clΓ [clt clT]%andb_and]]; auto.
  rw !lift_closed // in X.
  now rw closed_ctx_lift in X.
Qed.

(** Convenience lemma when going through instantiation for renaming.
    Δ is arbitrary here, it does not have to be the weakening of some other
    context.  [PCUICSubslet.subslet_well_subst] is exactly what this unblocks. *)
Lemma shift_typing {cf} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T n Δ} :
  Σ ;;; Γ |- t : T ->
  wf_local Σ (Γ ,,, Δ) ->
  n = #|Δ| ->
  Σ ;;; Γ ,,, Δ |- t.[↑^n] : T.[↑^n].
Proof.
  intros ht hΔ ->.
  eapply meta_conv_all. 3-4:now rw -rename_inst -lift0_rename.
  2:reflexivity.
  eapply weakening_gen => //.
Qed.

(* ========================================================================= *)
(** * Weakening of the judgements attached to a local context                *)
(* ========================================================================= *)

Lemma lift_typing_weakening {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ Γ' j :
  wf Σ.1 -> wf_local Σ (Γ ,,, Γ') ->
  lift_typing typing Σ Γ j ->
  lift_typing typing Σ (Γ ,,, Γ') (judgment_map (lift0 #|Γ'|) j).
Proof.
  intros wfΣ wfΓ Hj.
  apply lift_typing_f_impl with (1 := Hj) => // t T.
  now apply weakening.
Qed.

Lemma lift_typing_weakening_skipn {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {n Γ j}
  (isdecl : n <= #|Γ|) :
  wf Σ -> wf_local Σ Γ ->
  lift_typing typing Σ (skipn n Γ) j ->
  lift_typing typing Σ Γ (judgment_map (lift0 n) j).
Proof.
  intros wfΣ wfΓ wfty. rewrite <- (firstn_skipn n Γ) in wfΓ |- *.
  assert (n = #|firstn n Γ|).
  { rw firstn_length_le; auto with arith. }
  rw {3}H.
  now eapply lift_typing_weakening in wfty.
Qed.

(** A declaration found by [nth_error] is well-typed in the full context
    after lifting past itself and the preceding declarations. *)
Lemma All_local_env_nth_error_weaken {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {Γ n decl} :
  wf Σ -> wf_local Σ Γ ->
  nth_error Γ n = Some decl ->
  (* [wf_local] types a declaration AT the sort it records, and lifting keeps
     that sort *)
  lift_typing typing Σ Γ
    (j_decl_s (map_decl (lift0 (S n)) decl) (Some decl.(decl_sort))).
Proof.
  intros hΣ hΓ e.
  eapply All_local_env_nth_error in e as hj; tea.
  apply nth_error_Some_length in e.
  now apply lift_typing_weakening_skipn in hj.
Qed.

(* ========================================================================= *)
(** * Weakening for typed conversion                                         *)
(* ========================================================================= *)

Lemma lift_typing_wf_local {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ j} :
  lift_typing0 (@typing cf gc Σ Γ) j -> wf_local Σ Γ.
Proof.
  intros (_ & s & Hs & _). now eapply typing_wf_local.
Qed.

(** Every rule of [cumulSpec0] carries, in the context of its conclusion,
    something that already implies the context is well formed: an explicit
    [All_local_env (lift_typing1 (typing Σ)) Γ], or a [typing] premise, or a
    [lift_typing] premise, or a [cumulSpec0] premise in the same context whose
    induction hypothesis supplies it.  This is what lets
    [weakening_cumulSpec0] below build the [renaming] (which carries
    [wf_local] of its target) without assuming [wf_local Σ (Γ ,,, Γ')]. *)
Lemma cumulSpec0_wf_local {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ pb t u A} :
  @cumulSpec0 cf gc typing Σ Γ pb t u A -> wf_local Σ Γ.
Proof.
  induction 1.
  all: try assumption.
  all: try (now eapply typing_wf_local; eassumption).
  all: try (now eapply lift_typing_wf_local; eassumption).
Qed.

(** The conversion companion of [weakening_typing].  It has no upstream
    analogue: upstream weakens the untyped cumulativity relation instead. *)
Lemma weakening_cumulSpec0 {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ Γ' Γ'' pb M N A} :
  wf_local Σ (Γ ,,, Γ'') -> is_closed_context (Γ ,,, Γ') ->
  (* [Σ ;;; Γ ,,, Γ' ⊢ M ≤s[pb] N : A], with the [typing] parameter of
     [cumulSpec0] spelled out, as the notation leaves it to inference. *)
  @cumulSpec0 cf gc typing Σ (Γ ,,, Γ') pb M N A ->
  @cumulSpec0 cf gc typing Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ') pb
    (lift #|Γ''| #|Γ'| M) (lift #|Γ''| #|Γ'| N) (lift #|Γ''| #|Γ'| A).
Proof.
  intros wfext hcl h.
  rw !lift_rename.
  eapply (cumulSpec0_rename (P := xpredT)); [|exact hcl|exact h].
  split.
  - eapply weakening_wf_local; [|exact wfext].
    now eapply cumulSpec0_wf_local.
  - apply weakening_renaming_P.
Qed.

Corollary weakening_cumulSpec0_0 {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ Γ' pb M N A} :
  wf_local Σ (Γ ,,, Γ') -> is_closed_context Γ ->
  @cumulSpec0 cf gc typing Σ Γ pb M N A ->
  @cumulSpec0 cf gc typing Σ (Γ ,,, Γ') pb
    (lift0 #|Γ'| M) (lift0 #|Γ'| N) (lift0 #|Γ'| A).
Proof.
  intros wfΓ' hcl h.
  exact (weakening_cumulSpec0 (Γ' := []) (Γ'' := Γ') wfΓ' hcl h).
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".

Open Scope sigma_scope.
