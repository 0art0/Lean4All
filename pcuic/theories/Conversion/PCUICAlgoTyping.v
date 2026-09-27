(* Distributed under the terms of the MIT license. *)
(** Canonical typing for the fully annotated syntax. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICConversionChain PCUICAnnotatedTypingUnique.

Set Default Goal Selector "!".

(** An algorithmic typing derivation is a declarative derivation whose result
    is the type fixed by the subject's annotations and declaration lookups.
    In particular, it contains no trailing use of [type_Cumul]. *)
Record algo_typing {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (t A : term) : Type := {
  algo_typing_derivation : typing Σ Γ t A;
  algo_typing_head : head_type Σ Γ t A
}.

Arguments algo_typing_derivation {cf Σ Γ t A} _.
Arguments algo_typing_head {cf Σ Γ t A} _.

(** Strip the (possibly empty) suffix of cumulative typing rules.  All other
    typing rules already conclude with the type stored in the annotated node. *)
Lemma typing_to_algo {cf : checker_flags} {Σ : global_env_ext} {Γ t T} :
  typing Σ Γ t T ->
  ∑ A, algo_typing Σ Γ t A * Chain Σ Γ A T.
Proof.
  intro h. induction h.
  all: try solve [
    eexists; split;
      [constructor; [econstructor; eassumption|econstructor; eassumption]
      |constructor]].
  - pose proof c0 as hc. destruct c0.
    eexists. split.
    + constructor; [econstructor; eassumption|econstructor; eassumption].
    + constructor.
  - destruct IHh1 as [A0 [ha ch]].
    exists A0. split; [exact ha|].
    eapply chain_snoc; [exact ch|]. eexists. exact c.
Defined.

Theorem algo_typing_sound {cf : checker_flags} {Σ : global_env_ext} {Γ t A} :
  algo_typing Σ Γ t A -> typing Σ Γ t A.
Proof. exact algo_typing_derivation. Qed.

Theorem algo_typing_complete {cf : checker_flags} {Σ : global_env_ext}
    {Γ t T} (h : typing Σ Γ t T) :
  ∑ A, algo_typing Σ Γ t A * Chain Σ Γ A T.
Proof. exact (typing_to_algo h). Qed.

(** Algorithmic types are literally unique, rather than merely convertible. *)
Theorem algo_typing_unique {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ t A B} :
  algo_typing Σ Γ t A -> algo_typing Σ Γ t B -> A = B.
Proof.
  intros hA hB.
  exact (head_type_unique wfΣ hA.(algo_typing_head) hB.(algo_typing_head)).
Qed.

(** Every declarative type can be recovered from the algorithmic one by the
    typed heterogeneous path accumulated while stripping cumulativity. *)
Corollary algo_typing_complete_path {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ t T} (h : typing Σ Γ t T) :
  ∑ A, algo_typing Σ Γ t A * typed_cumul_path Σ Γ A T.
Proof.
  destruct (typing_to_algo h) as [A [ha ch]].
  exists A. split; [exact ha|].
  exists ch. exact (chain_target_sortings_of wfΣ ch).
Qed.
