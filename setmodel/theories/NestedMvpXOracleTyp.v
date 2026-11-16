(* Distributed under the terms of the MIT license. *)
(** * Run 44 (B'): typing of an argument accepted by the open-argument oracle

    The oracle of [NestedMvpXOracle.v] types the lowered argument in the
    compact context of the usable domains.  Here the argument itself is
    typed in any context that types the variables of these domains: the
    compact context is closed, so the typing is weakened to the context of
    the field and the variables are substituted back. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses PCUICClosed PCUICWeakeningTyp PCUICSubstitution PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpXOracle.

(** ** From the compact context to the context of the field *)
Section Subst.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma mvp_xo_subslet_closed Γ (l : list term) (ps : context) :
  All2 (fun a p => p.(decl_body) = None × closedn 0 p.(decl_type) × Σ ;;; Γ |- a : p.(decl_type)) l ps ->
  subslet Σ Γ l ps.
Proof.
  induction 1 as [|a p l ps [hb [hc ha]] _ IH]; [constructor|].
  destruct p as [na [bd|] ty sp]; cbn in hb, hc, ha; [discriminate|].
  constructor; [exact IH|]. now rewrite subst_closedn.
Qed.

Lemma mvp_xo_rels_len n k : #|mvp_xo_rels n k| = k.
Proof. induction k in n |- *; cbn; [reflexivity|]. by rewrite IHk. Qed.

Lemma mvp_xo_closed_ctx (Γ0 : context) : (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) -> closedn_ctx 0 Γ0.
Proof.
  induction Γ0 as [|d Γ0 IH]; [reflexivity|]. intros h. rewrite closedn_ctx_cons.
  rewrite IH; [intros d' hd'; exact (h d' (or_intror hd'))|].
  destruct (h d (or_introl eq_refl)) as [hc hb]. rewrite /test_decl hb /=.
  exact (closed_upwards (0 + #|Γ0|) hc ltac:(lia)).
Qed.

Lemma mvp_xo_subslet Γ (Γ0 : context) : forall n,
  (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) ->
  (forall i d, nth_error Γ0 i = Some d -> Σ ;;; Γ |- tRel (n + i) : d.(decl_type)) ->
  subslet Σ Γ (mvp_xo_rels n #|Γ0|) Γ0.
Proof.
  intros n hc hr. apply mvp_xo_subslet_closed.
  induction Γ0 as [|d Γ0 IH] in n, hc, hr |- *; cbn; [constructor|].
  constructor.
  - destruct (hc d (or_introl eq_refl)) as [h1 h2]. repeat split; [exact h2|exact h1|].
    have := hr 0 d eq_refl. by rewrite Nat.add_0_r.
  - apply IH; [intros d' hd'; exact (hc d' (or_intror hd'))|].
    intros i d' hn. have := hr (S i) d' hn. by rewrite Nat.add_succ_r.
Qed.

Lemma mvp_xo_subst_typed Γ (Γ0 : context) n x0 A :
  Σ ;;; Γ0 |- x0 : A -> closedn #|Γ0| x0 -> closedn 0 A ->
  (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) ->
  wf_local Σ Γ ->
  (forall i d, nth_error Γ0 i = Some d -> Σ ;;; Γ |- tRel (n + i) : d.(decl_type)) ->
  Σ ;;; Γ |- subst (mvp_xo_rels n #|Γ0|) 0 x0 : A.
Proof.
  intros tx hcx hcA hc hw hr.
  have hw' : wf_local Σ ([] ,,, Γ) by rewrite app_context_nil_l.
  have tx' : Σ ;;; [] ,,, Γ0 |- x0 : A by rewrite app_context_nil_l.
  have h6 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := []) (Γ' := Γ0) (Γ'' := Γ) hw' tx'.
  rewrite app_context_nil_l (lift_closed _ _ _ hcx) (lift_closed _ _ _ (closed_upwards #|Γ0| hcA ltac:(lia)))
    (closed_ctx_lift _ _ _ (mvp_xo_closed_ctx Γ0 hc)) in h6.
  have hsub := mvp_xo_subslet Γ Γ0 n hc hr.
  have h := substitution (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := Γ) (Γ' := Γ0) (Δ := []) hsub h6.
  have h' := h pst. cbn in h'. rewrite (subst_closedn _ _ A hcA) in h'. exact h'.
Qed.
End Subst.
