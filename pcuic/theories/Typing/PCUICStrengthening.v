(* Distributed under the terms of the MIT license. *)
(** Strengthening for typing and typed conversion, the first layer: the
    variables to be removed are REPLACED by a well-typed instance, so no
    confluence, normalization or injectivity is needed.

    A derivation of [Σ ;;; Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ |- lift #|Δ| #|Ξ| t : T]
    may go through types and middle terms that mention [Δ]
    ([type_Conv], [conv_Trans]); they are cleaned by substituting a typed
    instance [σ] of [Δ] for its variables.  [σ] may live in an extended
    context [Γ ,,, Θ], so the same lemma replaces the declarations [Δ] by
    [Θ]: strengthening proper is [Θ := []].  The type obtained is
    [subst σ #|Ξ| T] up to the weakening by [Θ], and it is the expected one
    when [T] is itself a lift.  See [pcuic/STRENGTHENING_DESIGN.md]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosedTyp PCUICWeakeningTyp
  PCUICSubslet PCUICSubstitution.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** ** Syntactic commutations of contexts *)

Lemma lift_context_permute p n (Ξ : context) :
  lift_context p n (lift_context n 0 Ξ) = lift_context n 0 (lift_context p 0 Ξ).
Proof.
  induction Ξ as [|d Ξ IH]; [reflexivity|].
  change (d :: Ξ) with (Ξ ,, d).
  rw !lift_context_snoc IH !lift_context_length !Nat.add_0_r.
  f_equal. rw /lift_decl !compose_map_decl.
  apply map_decl_ext => M.
  now rw (permute_lift M p #|Ξ| n #|Ξ|).
Qed.

Lemma subst_context_lift_context_cancel s n (Ξ : context) :
  n = #|s| -> subst_context s 0 (lift_context n 0 Ξ) = Ξ.
Proof.
  intros ->. induction Ξ as [|d Ξ IH]; [reflexivity|].
  change (d :: Ξ) with (Ξ ,, d).
  rw lift_context_snoc subst_context_snoc0 IH lift_context_length
    Nat.add_0_r.
  f_equal. rw /lift_decl /subst_decl compose_map_decl.
  destruct d as [na [b|] ty sd]; rw /map_decl /=; f_equal;
    try f_equal; now apply simpl_subst_k.
Qed.

(** The term of the conclusion: weakening by [Θ] and then substituting [σ]
    for [Δ] gives back [t] weakened by [Θ]. *)
Lemma subst_lift_replace s nΘ nΔ nΞ t :
  nΔ = #|s| ->
  subst s nΞ (lift nΘ (nΞ + nΔ) (lift nΔ nΞ t)) = lift nΘ nΞ t.
Proof.
  intros e.
  rw -(permute_lift t nΘ nΞ nΔ nΞ) //.
  now apply simpl_subst_k.
Qed.

Lemma context_replace s nΘ (Δ Ξ : context) :
  #|Δ| = #|s| ->
  subst_context s 0 (lift_context nΘ #|Δ| (lift_context #|Δ| 0 Ξ)) =
  lift_context nΘ 0 Ξ.
Proof.
  intros e. rw lift_context_permute.
  now apply subst_context_lift_context_cancel.
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section Strengthening.

Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The weakened source context, split as the substitution lemma reads it. *)
Lemma weaken_replace_context (Γ Θ Δ Ξ : context) :
  Γ ,,, Θ ,,, lift_context #|Θ| 0 (Δ ,,, lift_context #|Δ| 0 Ξ) =
  Γ ,,, Θ ,,, lift_context #|Θ| 0 Δ ,,,
    lift_context #|Θ| #|lift_context #|Θ| 0 Δ| (lift_context #|Δ| 0 Ξ).
Proof.
  rw lift_context_app Nat.add_0_r app_context_assoc lift_context_length.
  reflexivity.
Qed.

(** ** Replacing declarations by a typed instance *)

Lemma wf_local_replace_context {Γ Θ Δ Ξ s} :
  wf_local Σ (Γ ,,, Θ) ->
  subslet Σ (Γ ,,, Θ) s (lift_context #|Θ| 0 Δ) ->
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) ->
  wf_local Σ (Γ ,,, Θ ,,, lift_context #|Θ| 0 Ξ).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΘ hs wf.
  pose proof (subslet_length hs) as e. rw lift_context_length in e.
  rw -app_context_assoc in wf.
  pose proof (w := weakening_wf_local (Γ' := Δ ,,, lift_context #|Δ| 0 Ξ) wf wfΘ).
  rw weaken_replace_context in w.
  pose proof (h := substitution_wf_local hs w).
  rw lift_context_length in h.
  now rw context_replace in h.
Qed.

Theorem typing_replace_context {Γ Θ Δ Ξ s t T} :
  wf_local Σ (Γ ,,, Θ) ->
  subslet Σ (Γ ,,, Θ) s (lift_context #|Θ| 0 Δ) ->
  Σ ;;; Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ |- lift #|Δ| #|Ξ| t : T ->
  Σ ;;; Γ ,,, Θ ,,, lift_context #|Θ| 0 Ξ
    |- lift #|Θ| #|Ξ| t : subst s #|Ξ| (lift #|Θ| (#|Ξ| + #|Δ|) T).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΘ hs ht.
  pose proof (subslet_length hs) as e. rw lift_context_length in e.
  rw -app_context_assoc in ht.
  pose proof (w := weakening_typing (Γ' := Δ ,,, lift_context #|Δ| 0 Ξ) wfΘ ht).
  rw weaken_replace_context in w.
  pose proof (h := substitution hs w).
  rw !lift_context_length app_context_length lift_context_length in h.
  rw context_replace // in h.
  now rw subst_lift_replace in h.
Qed.

Corollary typing_replace_context_lift {Γ Θ Δ Ξ s t T} :
  wf_local Σ (Γ ,,, Θ) ->
  subslet Σ (Γ ,,, Θ) s (lift_context #|Θ| 0 Δ) ->
  Σ ;;; Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ |- lift #|Δ| #|Ξ| t : lift #|Δ| #|Ξ| T ->
  Σ ;;; Γ ,,, Θ ,,, lift_context #|Θ| 0 Ξ |- lift #|Θ| #|Ξ| t : lift #|Θ| #|Ξ| T.
Proof using wfΣ gc gcc positivity_stable.
  intros wfΘ hs ht.
  pose proof (subslet_length hs) as e. rw lift_context_length in e.
  pose proof (h := typing_replace_context wfΘ hs ht).
  now rw subst_lift_replace in h.
Qed.

Theorem convSpec0_replace_context {Γ Θ Δ Ξ s a b A} :
  wf_local Σ (Γ ,,, Θ) ->
  subslet Σ (Γ ,,, Θ) s (lift_context #|Θ| 0 Δ) ->
  @convSpec0 cf gc typing Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ)
    (lift #|Δ| #|Ξ| a) (lift #|Δ| #|Ξ| b) A ->
  @convSpec0 cf gc typing Σ (Γ ,,, Θ ,,, lift_context #|Θ| 0 Ξ)
    (lift #|Θ| #|Ξ| a) (lift #|Θ| #|Ξ| b)
    (subst s #|Ξ| (lift #|Θ| (#|Ξ| + #|Δ|) A)).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΘ hs hc.
  pose proof (subslet_length hs) as e. rw lift_context_length in e.
  pose proof (wf := convSpec0_wf_local hc).
  rw -app_context_assoc in hc wf.
  pose proof (w := weakening_convSpec0 (Γ' := Δ ,,, lift_context #|Δ| 0 Ξ) wfΘ
    (wf_local_closed_context wf) hc).
  pose proof (wfw := weakening_wf_local (Γ' := Δ ,,, lift_context #|Δ| 0 Ξ) wf wfΘ).
  rw weaken_replace_context in w wfw.
  pose proof (h := substitution_convSpec0 hs wfw w).
  rw !lift_context_length app_context_length lift_context_length in h.
  rw context_replace // in h.
  now rw !subst_lift_replace in h.
Qed.

Corollary convSpec0_replace_context_lift {Γ Θ Δ Ξ s a b A} :
  wf_local Σ (Γ ,,, Θ) ->
  subslet Σ (Γ ,,, Θ) s (lift_context #|Θ| 0 Δ) ->
  @convSpec0 cf gc typing Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ)
    (lift #|Δ| #|Ξ| a) (lift #|Δ| #|Ξ| b) (lift #|Δ| #|Ξ| A) ->
  @convSpec0 cf gc typing Σ (Γ ,,, Θ ,,, lift_context #|Θ| 0 Ξ)
    (lift #|Θ| #|Ξ| a) (lift #|Θ| #|Ξ| b) (lift #|Θ| #|Ξ| A).
Proof using wfΣ gc gcc positivity_stable.
  intros wfΘ hs hc.
  pose proof (subslet_length hs) as e. rw lift_context_length in e.
  pose proof (h := convSpec0_replace_context wfΘ hs hc).
  now rw subst_lift_replace in h.
Qed.

(** ** Strengthening proper: [Θ := []] *)

Corollary wf_local_strengthening_subst {Γ Δ Ξ s} :
  subslet Σ Γ s Δ ->
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) ->
  wf_local Σ (Γ ,,, Ξ).
Proof using wfΣ gc gcc positivity_stable.
  intros hs wf.
  assert (wfΓ : wf_local Σ Γ).
  { apply All_local_env_app_inv in wf as [wf' _].
    now apply All_local_env_app_inv in wf' as [? _]. }
  rw -(lift0_context 0 Δ) in hs.
  pose proof (h := wf_local_replace_context (Θ := []) wfΓ hs wf).
  now rw lift0_context in h.
Qed.

Theorem typing_strengthening_subst {Γ Δ Ξ s t T} :
  subslet Σ Γ s Δ ->
  Σ ;;; Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ |- lift #|Δ| #|Ξ| t : T ->
  Σ ;;; Γ ,,, Ξ |- t : subst s #|Ξ| T.
Proof using wfΣ gc gcc positivity_stable.
  intros hs ht.
  assert (wfΓ : wf_local Σ Γ).
  { pose proof (wf := typing_wf_local ht).
    apply All_local_env_app_inv in wf as [wf' _].
    now apply All_local_env_app_inv in wf' as [? _]. }
  rw -(lift0_context 0 Δ) in hs.
  pose proof (h := typing_replace_context (Θ := []) wfΓ hs ht).
  now rw lift0_context !lift0_id in h.
Qed.

Corollary typing_strengthening_subst_lift {Γ Δ Ξ s t T} :
  subslet Σ Γ s Δ ->
  Σ ;;; Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ |- lift #|Δ| #|Ξ| t : lift #|Δ| #|Ξ| T ->
  Σ ;;; Γ ,,, Ξ |- t : T.
Proof using wfΣ gc gcc positivity_stable.
  intros hs ht.
  pose proof (e := subslet_length hs).
  pose proof (h := typing_strengthening_subst hs ht).
  now rw simpl_subst_k in h.
Qed.

Theorem convSpec0_strengthening_subst {Γ Δ Ξ s a b A} :
  subslet Σ Γ s Δ ->
  @convSpec0 cf gc typing Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ)
    (lift #|Δ| #|Ξ| a) (lift #|Δ| #|Ξ| b) A ->
  @convSpec0 cf gc typing Σ (Γ ,,, Ξ) a b (subst s #|Ξ| A).
Proof using wfΣ gc gcc positivity_stable.
  intros hs hc.
  assert (wfΓ : wf_local Σ Γ).
  { pose proof (wf := convSpec0_wf_local hc).
    apply All_local_env_app_inv in wf as [wf' _].
    now apply All_local_env_app_inv in wf' as [? _]. }
  rw -(lift0_context 0 Δ) in hs.
  pose proof (h := convSpec0_replace_context (Θ := []) wfΓ hs hc).
  now rw lift0_context !lift0_id in h.
Qed.

Corollary convSpec0_strengthening_subst_lift {Γ Δ Ξ s a b A} :
  subslet Σ Γ s Δ ->
  @convSpec0 cf gc typing Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ)
    (lift #|Δ| #|Ξ| a) (lift #|Δ| #|Ξ| b) (lift #|Δ| #|Ξ| A) ->
  @convSpec0 cf gc typing Σ (Γ ,,, Ξ) a b A.
Proof using wfΣ gc gcc positivity_stable.
  intros hs hc.
  pose proof (e := subslet_length hs).
  pose proof (h := convSpec0_strengthening_subst hs hc).
  now rw simpl_subst_k in h.
Qed.

End Strengthening.
End AbstractPositivity.
