(* Distributed under the terms of the MIT license. *)
(* Formerly Conversion/PCUICAlgoConvSymFix.v. *)
(** Fixpoint-context lemmas shared with conversion: reading a
   declaration off [fix_context], its assumption count, well-formedness of
   the context from a body judgement, and the cumulativity of two fixpoint
   contexts from the comparison of their declared types. The fixpoint
   symmetry proof this module once assembled from these lemmas was removed
   with the legacy comparison; longer notes:
   [proof-commentary-legacy.md#pcuicalgoconvsymfix]. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGuardCondition
     PCUICCumulTypingCore PCUICWeakeningTyp PCUICContextConversionTyp.
(** [PCUICNormal] first: both it and [PCUICWeakHead] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICWeakHead PCUICSortRelevance PCUICConvCheck PCUICConvCheckProps
     PCUICRecordEta PCUICValidity PCUICValidityFull PCUICConvCheckSound
     PCUICConvStatements PCUICValidityProj PCUICIndSpine.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section FixSymmetry.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* ========================================================================== *)
(** * Reading a fixpoint context                                              *)
(* ========================================================================== *)

(** [fix_context m] is [rev (mapi (fun i d => vass (dname d) (lift0 i (dtype d))) m)],
    so the declaration at DEPTH [n] is the one built from the entry at index
    [#|m| - S n], and it is lifted by exactly that index. *)
Lemma fix_context_nth_error {mfix n} :
  n < #|mfix| ->
  ∑ d, (nth_error mfix (#|mfix| - S n) = Some d)
       × (nth_error (fix_context mfix) n
          = Some (vass d.(dname) (lift0 (#|mfix| - S n) d.(dtype)))).
Proof using Type.
  intro hn. unfold fix_context.
  assert (hlen : #|mapi (fun i d => vass d.(dname) (lift0 i d.(dtype))) mfix|
                 = #|mfix|) by apply mapi_length.
  rw nth_error_rev_inv; [now rw hlen|].
  rw hlen nth_error_mapi.
  destruct (nth_error mfix (#|mfix| - S n)) as [d|] eqn:e.
  - exists d. now split.
  - exfalso. apply nth_error_None in e. lia.
Qed.

(** Every declaration of a fixpoint context is an assumption. *)
Lemma fix_context_assumptions {mfix} :
  All (fun d => decl_body d = None) (fix_context mfix).
Proof using Type.
  unfold fix_context. apply All_rev, All_mapi.
  apply forall_nth_error_Alli. intros i x _. reflexivity.
Qed.

(** Two contexts of assumptions of the same length store the same bodies, so
    (O12)'s third hypothesis is immediate at the two fixpoint contexts. *)
Lemma ctx_bodies_eq_assumptions {Γ Δ Δ'} :
  #|Δ| = #|Δ'| ->
  All (fun d => decl_body d = None) Δ ->
  All (fun d => decl_body d = None) Δ' ->
  ctx_bodies_eq (Γ ,,, Δ) (Γ ,,, Δ').
Proof using Type.
  intros elen aΔ aΔ' i. unfold app_context.
  destruct (Nat.ltb_spec i #|Δ|) as [hi|hi].
  - rw nth_error_app_lt; [exact hi|].
    rw nth_error_app_lt; [lia|].
    destruct (nth_error Δ i) as [d|] eqn:e1;
      [|apply nth_error_None in e1; lia].
    destruct (nth_error Δ' i) as [d'|] eqn:e2;
      [|apply nth_error_None in e2; lia].
    cbn. rw (nth_error_all e1 aΔ) (nth_error_all e2 aΔ'). reflexivity.
  - rw nth_error_app_ge; [exact hi|].
    rw nth_error_app_ge; [lia|].
    now rw elen.
Qed.

Lemma ctx_bodies_eq_fix_context {Γ mfix mfix'} :
  #|mfix| = #|mfix'| ->
  ctx_bodies_eq (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix').
Proof using Type.
  intro e. apply ctx_bodies_eq_assumptions.
  - now rw !fix_context_length.
  - apply fix_context_assumptions.
  - apply fix_context_assumptions.
Qed.

(* ========================================================================== *)
(** * The context relation between two fixpoint contexts                      *)
(* ========================================================================== *)

(** The declaration at depth [n] of [fix_context mfix'] is [lift0 i] of a
    [dtype], with [i] the length of what lies below it, so the comparison of
    the two [dtype]s in [Γ] is transported into place by [cc_lift_cumul], and
    its typing decoration by [cc_lift_typing]. *)
Lemma cumul_ctx_fix_context {Γ mfix mfix'} :
  wf_local Σ Γ ->
  wf_local Σ (Γ ,,, fix_context mfix') ->
  All2 (fun dn dold =>
          (∑ s, (Σ ;;; Γ ⊢ dn.(dtype) ≤S[Cumul] dold.(dtype) : tSort s)
                × (Σ ;;; Γ |- dold.(dtype) : tSort s))
          × eq_binder_annot dn.(dname) dold.(dname)) mfix' mfix ->
  cumul_ctx Σ (Γ ,,, fix_context mfix') (Γ ,,, fix_context mfix).
Proof using wfΣ.
  intros wfΓ wfx' hall.
  assert (elen : #|mfix'| = #|mfix|) by exact (All2_length hall).
  apply All2_fold_app; [exact (cumul_ctx_pb_refl wfΓ)|].
  apply All2_fold_from_nth_error; [now rw !fix_context_length|].
  intros n x1 x2 hn e1 e2.
  rw fix_context_length in hn.
  destruct (fix_context_nth_error (mfix := mfix') hn) as (dn & hd1 & he1).
  destruct (fix_context_nth_error (mfix := mfix) (n := n)) as (dold & hd2 & he2);
    [lia|].
  rw he1 in e1. noconf e1.
  rw he2 in e2. noconf e2.
  destruct (All2_nth_error_Some _ _ hall hd1) as (dold' & hd2' & hpay).
  rw -elen in hd2. rw hd2 in hd2'. noconf hd2'.
  destruct hpay as ((s & hcum & hty) & hna).
  (* the two lengths below the declaration coincide, and dropping them from
     the target context leaves [Γ] *)
  set (i := #|mfix'| - S n) in *.
  assert (wfΔ : wf_local Σ (Γ ,,, skipn (S n) (fix_context mfix')))
    by (eapply All_local_env_app_skipn; exact wfx').
  assert (hlenΔ : #|skipn (S n) (fix_context mfix')| = i)
    by (rw length_skipn fix_context_length; reflexivity).
  assert (hskip : skipn i (Γ ,,, skipn (S n) (fix_context mfix')) = Γ)
    by (apply skipn_all_app_eq; now rw hlenΔ).
  unfold All_over.
  apply (all_decls_alpha_vass (s := s)); [exact hna|].
  split.
  - assert (X := cc_lift_cumul (Γ' := Γ ,,, skipn (S n) (fix_context mfix'))
                   (n := i) (pb := Cumul) wfΔ ltac:(rw length_app; lia)
                   ltac:(rw hskip; exact hcum)).
    cbn in X. rw -elen. exact X.
  - assert (X := cc_lift_typing (Γ' := Γ ,,, skipn (S n) (fix_context mfix'))
                   (n := i) wfΔ ltac:(rw length_app; lia)
                   ltac:(rw hskip; exact hty)).
    cbn in X. rw -elen. exact X.
Qed.

(** The fixpoint context of the right-hand mfixpoint is well formed: the rule
    carries the body judgements at [mfix'], and [nth_error] makes [mfix']
    non-empty. *)
Lemma wf_local_fix_context_of_body {Γ mfix idx d} :
  nth_error mfix idx = Some d ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_local Σ (Γ ,,, fix_context mfix).
Proof using Type.
  intros hnth hb.
  pose proof (hd := nth_error_all hnth hb).
  unfold on_def_body in hd. destruct hd as [_ (sx & hs & _)].
  exact (typing_wf_local hs).
Qed.

End FixSymmetry.
