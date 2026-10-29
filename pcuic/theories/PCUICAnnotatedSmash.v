(* Distributed under the terms of the MIT license. *)
(** Eliminating local definitions from annotated telescopes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICSubslet PCUICSubstitution
  PCUICWeakeningTyp PCUICContextSubst PCUICClosedTyp PCUICClosed
  PCUICUnivSubst PCUICUnivSubstitutionConv PCUICSubstCongr PCUICInstDef PCUICInstTyp PCUICSigmaCalculus PCUICProofSubstitution.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Default Goal Selector "!".

Lemma annotated_smash_instance u (Δ Γ : context) :
  subst_instance u (smash_context Δ Γ) =
  smash_context (subst_instance u Δ) (subst_instance u Γ).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in Δ |- *; [reflexivity| |].
  - change ((smash_context (subst_context [b] 0 Δ) Γ)@[u] =
      smash_context (subst_context [b@[u]] 0 Δ@[u]) Γ@[u]).
    rw ih subst_instance_subst_context. reflexivity.
  - change ((smash_context (Δ ++ [vass na sd A]) Γ)@[u] =
      smash_context (Δ@[u] ++ [vass na (subst_instance_sort u sd) A@[u]]) Γ@[u]).
    rw ih subst_instance_app_ctx. reflexivity.
Qed.

Lemma annotated_smash_app Γ Δ :
  smash_context [] (Γ ,,, Δ) =
  smash_context [] Γ ,,, expand_lets_ctx Γ (smash_context [] Δ).
Proof.
  rw smash_context_app smash_context_acc /expand_lets_ctx /expand_lets_k_ctx.
  reflexivity.
Qed.

Lemma annotated_subst_insert c s k t :
  subst (c :: s) k (lift 1 k t) = subst s k t.
Proof.
  change (c :: s) with ([c] ++ s).
  rw subst_app_decomp /=. rw simpl_subst_k; [reflexivity|reflexivity].
Qed.

Section Smash.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma annotated_wf_smash_gen {Γ Δ Δ'} :
  wf_local Σ (Δ' ,,, Γ) -> wf_local_rel Σ (Δ' ,,, Γ) Δ ->
  wf_local_rel Σ Δ' (smash_context Δ Γ).
Proof using wfΣ gc gcc positivity_stable.
  induction Γ as [|[na [b|] A sd] Γ ih] in Δ |- *; intros hw hΔ; cbn; [exact hΔ| |].
  - pose proof (hj := (All_local_env_tip hw).2).
    apply ih; [exact (All_local_env_tip hw).1|].
    apply All_local_env_fold, All_local_env_impl with (1 := hΔ).
    intros Ξ j ht. eapply lift_typing_f_impl with (1 := ht); [|reflexivity].
    intros t T h. rw Nat.add_0_r.
    eapply (substitution (Γ' := [vdef na sd b A]) (s := [b])); [|exact h].
    rw -{1}(subst_empty 0 b). constructor; [constructor|].
    rw !subst_empty. exact (unlift_TermTyp hj).
  - apply ih; [exact (All_local_env_tip hw).1|].
    eapply All_local_env_app; [|].
    + constructor; [constructor|exact (All_local_env_tip hw).2].
    + eapply All_local_env_impl; [exact hΔ|].
      intros Ξ j ht. now rw app_context_assoc.
Qed.

Lemma annotated_wf_smash {Γ Δ} :
  wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, smash_context [] Δ).
Proof using wfΣ gc gcc positivity_stable.
  intro hw. apply All_local_env_app; [exact (All_local_env_app_inv hw).1|].
  eapply annotated_wf_smash_gen; [exact hw|constructor].
Qed.

Lemma annotated_subslet_smash {Γ Δ args s} :
  context_subst Δ args s -> subslet Σ Γ s Δ ->
  subslet Σ Γ (List.rev args) (smash_context [] Δ).
Proof using Type.
  intro hc. induction hc; intro hs; depelim hs.
  - constructor.
  - cbn [smash_context]. rw smash_context_acc.
    rw rev_app_distr. cbn [List.rev app].
    rw /subst_context /lift_context !fold_context_k_snoc0 /snoc /= /map_decl /=.
    constructor; [now apply IHhc|].
    rw -(context_subst_subst_expand_lets _ _ _ _ 0 hc). assumption.
  - cbn [smash_context]. now apply IHhc.
Qed.

Lemma annotated_conv_subslet_smash {Γ Δ args args' s s'} :
  context_subst Δ args s -> context_subst Δ args' s' ->
  conv_subslet (Σ := Σ) Γ s s' Δ ->
  conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args') (smash_context [] Δ).
Proof using Type.
  intro hc. induction hc in args', s' |- *; intros hc' hs; depelim hc'; depelim hs.
  - constructor.
  - cbn [smash_context]. rw smash_context_acc !rev_app_distr.
    cbn [List.rev app].
    rw /subst_context /lift_context !fold_context_k_snoc0 /snoc /= /map_decl /=.
    constructor.
    + eapply IHhc; eassumption.
    + rw -(context_subst_subst_expand_lets _ _ _ _ 0 hc). assumption.
    + rw -(context_subst_subst_expand_lets _ _ _ _ 0 hc'). assumption.
    + rw -(context_subst_subst_expand_lets _ _ _ _ 0 hc). assumption.
  - cbn [smash_context]. eapply IHhc; eassumption.
Qed.

(** [smash_context_acc] at a single assumption in the accumulator.  Stating it
    this way keeps the rewrite terminating: the general equation reintroduces
    [smash_context] on its right, so a repeated rewrite with it loops, while
    this one's right side has no assumption left in the accumulator. *)
Lemma smash_context_acc_vass (Ξ : context) (na : aname) sT T :
  smash_context [vass na sT T] Ξ =
  subst_context (extended_subst Ξ 0) 0
    (lift_context (context_assumptions Ξ) #|Ξ| [vass na sT T]) ++
  smash_context [] Ξ.
Proof. apply smash_context_acc. Qed.

(** The same at TWO contexts, which is the shape a declared context
    instantiated at two universe instances has: the two smashed contexts are
    not one context, so the relation has to be [conv_subslet2] rather than
    [conv_subslet].  The two walks are peeled together; a let contributes no
    argument on either side, since the two contexts have the same shape. *)
Lemma annotated_conv_subslet2_smash {Γ Δ Δ' args args' s s'} :
  context_subst Δ args s -> context_subst Δ' args' s' ->
  conv_subslet2 (Σ := Σ) Γ s s' Δ Δ' ->
  conv_subslet2 (Σ := Σ) Γ (List.rev args) (List.rev args')
    (smash_context [] Δ) (smash_context [] Δ').
Proof using Type.
  intro hc. induction hc in Δ', args', s' |- *; intros hc' hs;
    depelim hc'; depelim hs.
  - constructor.
  - cbn [smash_context]. rw !smash_context_acc_vass !rev_app_distr.
    cbn [List.rev app].
    rw /subst_context /lift_context !fold_context_k_snoc0 /snoc /= /map_decl /=.
    eapply conv_subslet2_ass.
    + eapply IHhc; eassumption.
    + rw -(context_subst_subst_expand_lets _ _ _ _ 0 hc). assumption.
    + rw -(context_subst_subst_expand_lets _ _ _ _ 0 hc'). assumption.
    + rw -(context_subst_subst_expand_lets _ _ _ _ 0 hc). assumption.
  - cbn [smash_context]. eapply IHhc; eassumption.
Qed.

End Smash.

End AbstractPositivity.

Set Default Goal Selector "!".
