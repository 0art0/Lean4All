(* Distributed under the terms of the MIT license. *)
(** * Weakening of the local context, for typing and for typed conversion.

    Port of upstream [Typing/PCUICWeakeningTyp.v].  Everything here is a
    corollary of [Typing/PCUICRenameTyp.v] and of the single syntactic fact
    [Conversion/PCUICWeakeningConv.weakening_renaming].

    Two things are specific to this fork.

    - [weakening_cumulSpec0] has no upstream analogue: upstream weakens the
      *untyped* cumulativity relation, which this branch does not have.  It is
      the exact conversion companion of [weakening_typing] and comes out of
      [cumulSpec0_rename] the same way.

    - [cumulSpec0_wf_local].  [renaming] carries [wf_local] of the *target*
      context, so weakening a conversion derivation living in [Γ ,,, Γ']
      requires [wf_local Σ (Γ ,,, Γ')], which the statement of
      [weakening_cumulSpec0] does not assume.  It does not have to: the
      judgement itself supplies it.  Every rule of [cumulSpec0] carries, in the
      context of its conclusion, either [All_local_env (lift_typing1 (typing
      Σ)) Γ], or a [typing] / [lift_typing] premise, or a [cumulSpec0] premise
      whose induction hypothesis gives it.  This is the same observation the
      header of [PCUICCumulTyping.v] records when it explains why [wf_local Σ
      Γ] is not among the hypotheses of [cumulSpec0_typing]; here it is turned
      into a lemma. *)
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

Implicit Types cf : checker_flags.

Open Scope sigma_scope.

Set Default Goal Selector "!".
Generalizable Variables Σ Γ t T.

(* ========================================================================= *)
(** * Weakening for typing                                                   *)
(* ========================================================================= *)

Lemma weakening_wf_local {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ''} :
  wf_local Σ (Γ ,,, Γ') ->
  wf_local Σ (Γ ,,, Γ'') ->
  wf_local Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ').
Proof.
  intros wfΓ' wfΓ''.
  eapply All_local_env_app_inv in wfΓ' as [_ XΓ'].
  apply All_local_env_app => //.
  rewrite /lift_context.
  apply All_local_env_fold.
  eapply (All_local_env_impl_ind XΓ').
  intros Δ j IH H; simpl.
  eapply lift_typing_f_impl with (1 := H) => //.
  intros t T Ht.
  rewrite -/(lift_context #|Γ''| 0 Δ) Nat.add_0_r !lift_rename.
  eapply (typing_rename_P (P := xpredT)); [|exact Ht].
  split.
  - apply All_local_env_app; auto. apply All_local_env_fold, IH.
  - apply weakening_renaming_P.
Qed.

Lemma weakening_wf_local_eq {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ'' n} :
  wf_local Σ (Γ ,,, Γ') ->
  wf_local Σ (Γ ,,, Γ'') ->
  n = #|Γ''| ->
  wf_local Σ (Γ ,,, Γ'' ,,, lift_context n 0 Γ').
Proof.
  intros ? ? ->; now apply weakening_wf_local.
Qed.

Lemma weakening_typing {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ''} {t T} :
  wf_local Σ (Γ ,,, Γ'') ->
  Σ ;;; Γ ,,, Γ' |- t : T ->
  Σ ;;; Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ' |- lift #|Γ''| #|Γ'| t : lift #|Γ''| #|Γ'| T.
Proof.
  intros wfext Ht.
  rewrite !lift_rename.
  eapply (typing_rename_P (P := xpredT)); [|exact Ht].
  split.
  - eapply weakening_wf_local; [|exact wfext].
    now eapply typing_wf_local.
  - apply weakening_renaming_P.
Qed.

Lemma weakening_rename_typing {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ''} {t T} :
  wf_local Σ (Γ ,,, Γ'') ->
  Σ ;;; Γ ,,, Γ' |- t : T ->
  Σ ;;; Γ ,,, Γ'' ,,, rename_context (lift_renaming #|Γ''| 0) Γ' |-
    rename (lift_renaming #|Γ''| #|Γ'|) t :
    rename (lift_renaming #|Γ''| #|Γ'|) T.
Proof.
  intros wfext Ht.
  rewrite rename_context_lift_context -!lift_rename.
  now eapply weakening_typing.
Qed.

Lemma weakening {cf : checker_flags} Σ Γ Γ' (t : term) T :
  wf Σ.1 -> wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ ,,, Γ' |- lift0 #|Γ'| t : lift0 #|Γ'| T.
Proof.
  intros HΣ HΓΓ' H.
  eapply (weakening_typing (Γ' := [])); eauto.
Qed.

(** Variant with more freedom on the length to apply it in backward-chainings. *)
Lemma weakening_length {cf : checker_flags} Σ Γ Γ' t T n :
  wf Σ.1 ->
  n = #|Γ'| ->
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ ,,, Γ' |- (lift0 n) t : (lift0 n) T.
Proof. intros wfΣ ->; now apply weakening. Qed.

Lemma weakening_gen : forall (cf : checker_flags) (Σ : global_env_ext)
  (Γ Γ' : context) (t T : term) n, n = #|Γ'| ->
  wf Σ ->
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ |- t : T -> Σ ;;; Γ ,,, Γ' |- (lift0 n) t : (lift0 n) T.
Proof.
  intros; subst n; now apply weakening.
Qed.

Lemma weaken_wf_local {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Δ} Γ :
  wf_local Σ Γ ->
  wf_local Σ Δ -> wf_local Σ (Γ ,,, Δ).
Proof.
  intros wfΓ wfΔ.
  generalize (weakening_wf_local (Σ := Σ) (Γ := []) (Γ'' := Γ) (Γ' := Δ)) => /=.
  rewrite !app_context_nil_l.
  move/(_ wfΔ wfΓ).
  rewrite closed_ctx_lift //.
  now eapply closed_wf_local.
Qed.

Lemma weaken_ctx {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T} Δ :
  wf_local Σ Δ ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Δ ,,, Γ |- t : T.
Proof.
  intros wfΔ ty.
  epose proof (weakening_typing (Σ := Σ) (Γ := []) (Γ' := Γ) (Γ'' := Δ)) as X.
  rewrite !app_context_nil_l in X.
  forward X by assumption.
  specialize (X ty).
  eapply typecheck_closed in ty as [_ [clΓ [clt clT]%andb_and]]; auto.
  rewrite !lift_closed // in X.
  now rewrite closed_ctx_lift in X.
Qed.

(** Convenience lemma when going through instantiation for renaming.
    Δ is arbitrary here, it does not have to be the weakening of some other
    context.  [PCUICSubslet.subslet_well_subst] is exactly what this unblocks. *)
Lemma shift_typing {cf} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T n Δ} :
  Σ ;;; Γ |- t : T ->
  wf_local Σ (Γ ,,, Δ) ->
  n = #|Δ| ->
  Σ ;;; Γ ,,, Δ |- t.[↑^n] : T.[↑^n].
Proof.
  intros ht hΔ ->.
  eapply meta_conv_all. 3-4:now rewrite -rename_inst -lift0_rename.
  2:reflexivity.
  eapply weakening_gen => //.
Qed.

(* ========================================================================= *)
(** * Weakening of the judgements attached to a local context                *)
(* ========================================================================= *)

Lemma lift_typing_weakening {cf : checker_flags} Σ Γ Γ' j :
  wf Σ.1 -> wf_local Σ (Γ ,,, Γ') ->
  lift_typing typing Σ Γ j ->
  lift_typing typing Σ (Γ ,,, Γ') (judgment_map (lift0 #|Γ'|) j).
Proof.
  intros wfΣ wfΓ Hj.
  apply lift_typing_f_impl with (1 := Hj) => // t T.
  now apply weakening.
Qed.

Lemma lift_typing_weaken_ctx {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} Γ Δ j :
  wf_local Σ Δ ->
  lift_typing typing Σ Γ j ->
  lift_typing typing Σ (Δ ,,, Γ) j.
Proof.
  intros wfΔ Hj.
  apply lift_typing_impl with (1 := Hj) => t T.
  now apply weaken_ctx.
Qed.

Lemma lift_typing_weakening_skipn {cf : checker_flags} {Σ : global_env_ext} {n Γ j}
  (isdecl : n <= #|Γ|) :
  wf Σ -> wf_local Σ Γ ->
  lift_typing typing Σ (skipn n Γ) j ->
  lift_typing typing Σ Γ (judgment_map (lift0 n) j).
Proof.
  intros wfΣ wfΓ wfty. rewrite <- (firstn_skipn n Γ) in wfΓ |- *.
  assert (n = #|firstn n Γ|).
  { rewrite firstn_length_le; auto with arith. }
  rewrite {3}H.
  now eapply lift_typing_weakening in wfty.
Qed.

(** The shape needed to close the right half of [cumul_rel] in
    [PCUICCumulTyping.v]: the declaration found at index [n] of a well-formed
    context is well-typed *in that context*, after the [lift0 (S n)] that
    [nth_error] leaves implicit. *)
Lemma All_local_env_nth_error_weaken {cf : checker_flags} {Σ : global_env_ext} {Γ n decl} :
  wf Σ -> wf_local Σ Γ ->
  nth_error Γ n = Some decl ->
  lift_typing typing Σ Γ (j_decl (map_decl (lift0 (S n)) decl)).
Proof.
  intros hΣ hΓ e.
  eapply All_local_env_nth_error in e as hj; tea.
  apply nth_error_Some_length in e.
  now apply lift_typing_weakening_skipn in hj.
Qed.

Lemma isType_lift {cf : checker_flags} {Σ : global_env_ext} {n Γ ty}
  (isdecl : n <= #|Γ|) :
  wf Σ -> wf_local Σ Γ ->
  isType Σ (skipn n Γ) ty ->
  isType Σ Γ (lift0 n ty).
Proof.
  now apply @lift_typing_weakening_skipn with (j := Typ _).
Qed.

Lemma isTypeRel_lift {cf : checker_flags} {Σ : global_env_ext} {n Γ ty r}
  (isdecl : n <= #|Γ|) :
  wf Σ -> wf_local Σ Γ ->
  isTypeRel Σ (skipn n Γ) ty r ->
  isTypeRel Σ Γ (lift0 n ty) r.
Proof.
  now apply @lift_typing_weakening_skipn with (j := TypRel _ _).
Qed.

(* ========================================================================= *)
(** * Weakening for typed conversion                                         *)
(* ========================================================================= *)

Lemma lift_typing_wf_local {cf : checker_flags} {Σ : global_env_ext} {Γ j} :
  lift_typing0 (@typing cf Σ Γ) j -> wf_local Σ Γ.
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
Lemma cumulSpec0_wf_local {cf : checker_flags} {Σ : global_env_ext} {Γ pb t u A} :
  @cumulSpec0 cf typing Σ Γ pb t u A -> wf_local Σ Γ.
Proof.
  induction 1.
  all: try assumption.
  all: try (now eapply typing_wf_local; eassumption).
  all: try (now eapply lift_typing_wf_local; eassumption).
Qed.

(** The conversion companion of [weakening_typing].  It has no upstream
    analogue: upstream weakens the untyped cumulativity relation instead. *)
Lemma weakening_cumulSpec0 {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ Γ' Γ'' pb M N A} :
  wf_local Σ (Γ ,,, Γ'') -> is_closed_context (Γ ,,, Γ') ->
  (* [Σ ;;; Γ ,,, Γ' ⊢ M ≤s[pb] N : A], with the [typing] parameter of
     [cumulSpec0] spelled out, as the notation leaves it to inference. *)
  @cumulSpec0 cf typing Σ (Γ ,,, Γ') pb M N A ->
  @cumulSpec0 cf typing Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ') pb
    (lift #|Γ''| #|Γ'| M) (lift #|Γ''| #|Γ'| N) (lift #|Γ''| #|Γ'| A).
Proof.
  intros wfext hcl h.
  rewrite !lift_rename.
  eapply (cumulSpec0_rename (P := xpredT)); [|exact hcl|exact h].
  split.
  - eapply weakening_wf_local; [|exact wfext].
    now eapply cumulSpec0_wf_local.
  - apply weakening_renaming_P.
Qed.

Corollary weakening_cumulSpec0_0 {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ Γ' pb M N A} :
  wf_local Σ (Γ ,,, Γ') -> is_closed_context Γ ->
  @cumulSpec0 cf typing Σ Γ pb M N A ->
  @cumulSpec0 cf typing Σ (Γ ,,, Γ') pb
    (lift0 #|Γ'| M) (lift0 #|Γ'| N) (lift0 #|Γ'| A).
Proof.
  intros wfΓ' hcl h.
  exact (weakening_cumulSpec0 (Γ' := []) (Γ'' := Γ') wfΓ' hcl h).
Qed.
