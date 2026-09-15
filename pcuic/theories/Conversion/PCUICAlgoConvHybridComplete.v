(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICLiftSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICValidity PCUICSubstitution
  PCUICAlgoConv PCUICAlgoConvSound
  PCUICAlgoConvHybrid PCUICAlgoConvHybridSound PCUICAlgoConvHybridCase PCUICNormal.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Initial completeness clauses for the hybrid relation. These are not yet
    a proof of [cumulSpec0 -> hybrid_conv_check]: general reflexivity,
    transitivity, type transport and congruence completeness remain open.
    In particular no legacy completeness or normalization theorem is used. *)
Section CompletenessClauses.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma hybrid_whnf_check Γ pb t u A s :
  typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  whnf Σ Γ A -> whnf Σ Γ t -> whnf Σ Γ u ->
  hybrid_conv_whnf Σ Γ pb t u A -> hybrid_conv_check Σ Γ pb t u A.
Proof.
  intros hA ht hu wA wt wu hc.
  eapply hcc_red with (B := A) (t' := t) (u' := u) (s := s);
    try eassumption; now apply hred_refl.
Qed.

(** The declarative proof-irrelevance clause is available before reducing
    either proof or its type. No deep-normalization witness is needed. *)
Lemma hybrid_complete_PI Γ pb t u A :
  typing Σ Γ t A -> typing Σ Γ u A -> is_irrelevant typing Σ Γ A ->
  hybrid_conv_check Σ Γ pb t u A.
Proof. exact (hcc_irrel Σ Γ pb t u A). Qed.

(** Function eta at weak-head normal forms still compares fresh-variable
    applications using the ordinary checking judgment. *)
Lemma hybrid_complete_eta_fun_whnf Γ pb na t u A B s :
  typing Σ Γ (tProd na A B) (tSort s) ->
  lift_typing typing Σ Γ (j_vass na A) ->
  typing Σ Γ t (tProd na A B) -> typing Σ Γ u (tProd na A B) ->
  whnf Σ Γ t -> whnf Σ Γ u ->
  hybrid_conv_check Σ (Γ ,, vass na A) Conv
    (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 u) (tRel 0)) B ->
  hybrid_conv_check Σ Γ pb t u (tProd na A B).
Proof.
  intros hP hj ht hu wt wu hc.
  eapply hybrid_whnf_check; try eassumption.
  - apply dn_whnf_prod.
  - now apply hcd_eta_fun.
Qed.

(** A typed weak-head sequence can be re-indexed using declarative
    cumulativity. The raw steps themselves do not inspect this annotation. *)
Lemma hybrid_red_change_type Γ A B t u s :
  hybrid_red_typed Σ Γ A t u -> typing Σ Γ B (tSort s) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
  hybrid_red_typed Σ Γ B t u.
Proof.
  intros r hB hAB. induction r.
  - apply hred_refl. now eapply type_Cumul.
  - eapply hred_step; [now eapply type_Cumul|eassumption|assumption].
Qed.

(** A sort has no raw step, independently of the deep tests in matches. *)
Lemma hybrid_red_sort_inv Γ A s T :
  hybrid_red_typed Σ Γ A (tSort s) T -> T = tSort s.
Proof.
  intro h. depelim h.
  - reflexivity.
  - match goal with r : whred1 _ _ (tSort _) _ |- _ => unfold whred1 in r; depelim r end.
Qed.

(** At a literal sort, expansion does not need raw-step soundness: the
    expected type cannot change during checking. This is enough to discharge
    the zeta comparison carried by a telescope's let step. *)
Lemma hybrid_expand_left_at_sort Γ pb t t' u s :
  hybrid_red_typed Σ Γ (tSort s) t t' ->
  hybrid_conv_check Σ Γ pb t' u (tSort s) ->
  hybrid_conv_check Σ Γ pb t u (tSort s).
Proof.
  intros r hc. depelim hc.
  - apply hcc_irrel; [exact (hybrid_red_source _ _ _ _ _ r)|assumption|assumption].
  - pose proof (hybrid_red_sort_inv _ _ _ _ h) as eB. subst B.
    match goal with cmp : hybrid_conv_whnf _ _ _ ?v ?w _ |- _ =>
      eapply hcc_red with (B := tSort s) (t' := v) (u' := w)
    end; try eassumption.
    eapply hybrid_red_trans; eassumption.
Qed.

Context {wfΣ : wf Σ}.

Lemma hybrid_spine_let Γ na b B U s args args' T :
  lift_typing typing Σ Γ (j_vdef na b B) ->
  typing Σ (Γ ,, vdef na b B) U (tSort s) ->
  hybrid_conv_check Σ Γ Conv (U {0 := b}) (U {0 := b}) (tSort s) ->
  conv_spine (fun Δ t u A => hybrid_conv_check Σ Δ Conv t u A)
    (typing Σ) Γ (U {0 := b}) args args' T ->
  conv_spine (fun Δ t u A => hybrid_conv_check Σ Δ Conv t u A)
    (typing Σ) Γ (tLetIn na b B U) args args' T.
Proof.
  intros hj hU hrefl hsp.
  pose proof (substitution_let hU) as hsub.
  eapply cs_let; [|exact hsub|exact hsp].
  eapply hybrid_expand_left_at_sort; [|exact hrefl].
  eapply hred_step; [exact (type_LetIn_sort hj hU)|apply dn_zeta|].
  now apply hred_refl.
Qed.

Context (hHead : HybridHeadSound Σ).

(** Closure under expansion needs soundness only for the reduction of the
    expected type, to re-index the prefixed term reduction at its WHNF. *)
Lemma hybrid_expand_left Γ pb t t' u A :
  hybrid_red_typed Σ Γ A t t' -> hybrid_conv_check Σ Γ pb t' u A ->
  hybrid_conv_check Σ Γ pb t u A.
Proof.
  intros r hc. destruct hc as
    [t' u A ht hu hi|t' u A B v w s hA rA wB rt wv ru ww hc].
  - apply hcc_irrel; [exact (hybrid_red_source _ _ _ _ _ r)|exact hu|exact hi].
  - eapply hcc_red with (B := B) (t' := v) (u' := w) (s := s); try eassumption.
    eapply hybrid_red_trans; [|exact rt].
    eapply hybrid_red_change_type; [exact r|exact (hybrid_red_target _ _ _ _ _ rA)|].
    apply spec_conv_pb. exact (hybrid_red_spec hHead _ _ _ _ rA).
Qed.

Lemma hybrid_expand_right Γ pb t u u' A :
  hybrid_red_typed Σ Γ A u u' -> hybrid_conv_check Σ Γ pb t u' A ->
  hybrid_conv_check Σ Γ pb t u A.
Proof.
  intros r hc. destruct hc as
    [t u' A ht hu hi|t u' A B v w s hA rA wB rt wv ru ww hc].
  - apply hcc_irrel; [exact ht|exact (hybrid_red_source _ _ _ _ _ r)|exact hi].
  - eapply hcc_red with (B := B) (t' := v) (u' := w) (s := s); try eassumption.
    eapply hybrid_red_trans; [|exact ru].
    eapply hybrid_red_change_type; [exact r|exact (hybrid_red_target _ _ _ _ _ rA)|].
    apply spec_conv_pb. exact (hybrid_red_spec hHead _ _ _ _ rA).
Qed.

(** Completeness of the irrelevant-iota reduction clause: a declarative
    guard enables the operational step; a comparison of the reduct extends
    to a comparison of the match. The typing of the reduct is explicit until
    subject reduction for this new strategy is established. *)
Lemma hybrid_complete_iota_irrel
    (hDeep : DeepTypeComparisonComplete Σ) Γ pb ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr u :
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  irrelevant_case_guard d ->
  typing Σ Γ (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c) ->
  hybrid_conv_check Σ Γ pb (ic_reduct d) u
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c) ->
  hybrid_conv_check Σ Γ pb (tCase ci p c brs) u
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c).
Proof.
  intros hl hr hg ht hc. eapply hybrid_expand_left; [|exact hc].
  eapply hred_step; [exact d.(ic_case_typing)| |now apply hred_refl].
  exact (hybrid_irrel_step_of_spec d hDeep nl nr hl hr hg).
Qed.
End CompletenessClauses.
