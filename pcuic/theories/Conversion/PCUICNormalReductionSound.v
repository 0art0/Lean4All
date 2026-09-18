(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICValidityFull PCUICConvCheckSound
  PCUICNormalSound PCUICNormalReduction PCUICNormal.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Derive Signature for normal_derivation.

(** A normalized inhabitant either is a proof, or supplies a certified
    weak-head reduct at its original expected type. The conversion in the
    certificate comes from deep normalization, not raw-step soundness. *)
Definition term_head_certificate {cf : checker_flags} Σ Γ t A : Type :=
  is_irrelevant typing Σ Γ A +
  (∑ v, whred Σ Γ t v * whnf Σ Γ v * cumulSpec0 typing Σ Γ Conv t v A).

Section Certificates.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma deep_normal_term_certificate Γ t n A nA s :
  deep_normal Σ Γ t n A nA s -> term_head_certificate Σ Γ t A.
Proof.
  unfold deep_normal. intro h. depelim h.
  - left. exists sProp. split; [|reflexivity].
    exact (deep_type_typing _ _ _ _ _ h).
  - right. depelim h1. depelim h2.
    exists t'. split; [split; eassumption|].
    eapply cumul_Cumul; [eassumption|eassumption|].
    now apply spec_sym_pb.
Qed.

Definition normalize_term_with_certificate {norm : DeepNormalizationIn Σ}
    Γ t A (ht : typing Σ Γ t A) : term_head_certificate Σ Γ t A.
Proof.
  destruct (validity_sort_full ht) as [s hA].
  destruct (deep_normalization_in Γ t A s ht hA) as [nA [n hn]].
  exact (deep_normal_term_certificate _ _ _ _ _ _ hn).
Defined.
End Certificates.

(** Concatenation of raw reductions is structural: no typing or conversion
    theorem is needed. *)
Lemma normal_derivation_red_trans {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) :
  normal_red_property (fun Γ t u => forall v,
    whred Σ Γ u v -> whred Σ Γ t v) j.
Proof.
  induction h; cbn [normal_red_property] in *; try exact tt.
  - intros v hv. exact hv.
  - intros w hw. exact (dn_red_step Σ Γ t u w h1 (IHh2 w hw)).
Qed.

Lemma deep_whred_trans {cf : checker_flags} {Σ Γ t u v} :
  whred Σ Γ t u -> whred Σ Γ u v -> whred Σ Γ t v.
Proof. exact (fun h => normal_derivation_red_trans _ _ h v). Qed.

(** Both endpoints are typed by the caller. Normalization and weak-head
    uniqueness then justify the whole raw sequence, without subject
    reduction or soundness of each individual raw step. *)
Theorem deep_whred_typed_sound {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ}
    (hTest : IrrelevantCaseTestConsistent Σ) Γ t u A :
  typing Σ Γ t A -> typing Σ Γ u A -> whred Σ Γ t u ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu hr.
  destruct (normalize_term_with_certificate Γ t A ht) as [hi|[v [[rv wv] cv]]].
  - now apply cumul_PI.
  - destruct (normalize_term_with_certificate Γ u A hu) as [hi|[w [[rw ww] cw]]].
    + now apply cumul_PI.
    + pose proof (deep_whnf_unique hTest rv wv (deep_whred_trans hr rw) ww) as e.
      subst w. eapply cumul_Trans; [exact (typing_closed_context ht)|exact cv|].
      now apply cumul_Sym.
Qed.
