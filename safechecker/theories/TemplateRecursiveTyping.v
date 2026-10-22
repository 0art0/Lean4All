(* Distributed under the terms of the MIT license. *)
(** * Typing certificates for reconstructed recursive blocks *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICLiftSubst
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma recursive_context_cons Γ k d ds :
  Γ ,,, fix_context_gen k (d :: ds) =
    (Γ ,, vass d.(dname) d.(dsort) (lift0 k d.(dtype))) ,,, fix_context_gen (S k) ds.
Proof. unfold app_context, fix_context_gen. cbn. now rw -app_assoc. Qed.

Definition recursive_types_split {A : Type} {P : A -> Type} d ds (typed : All P (d :: ds)) :
  P d * All P ds.
Proof. depelim typed. split; assumption. Defined.

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A recovered declaration certificate can be weakened into the recursive
    context without revalidating its type annotations. *)
Definition recursive_declaration_type {Γ d}
    (typed : on_def_type (lift_typing1 (typing Σ)) Γ d) :
  typing Σ Γ d.(dtype) (tSort d.(dsort)).
Proof. destruct typed as [_ [s [sorted [equal relevance]]]]. cbn in equal. subst s. exact sorted. Defined.

Definition recursive_declaration_relevance {Γ d}
    (typed : on_def_type (lift_typing1 (typing Σ)) Γ d) :
  isSortRel d.(dsort) d.(dname).(binder_relevance).
Proof.
  destruct typed as [_ [s [sorted [equal relevance]]]]. cbn in equal, relevance.
  subst s. exact relevance.
Defined.

Definition recursive_lifted_type {Γ Ξ d} (hwΞ : wf_local Σ (Γ ,,, Ξ))
    (typed : on_def_type (lift_typing1 (typing Σ)) Γ d) :
  typing Σ (Γ ,,, Ξ) (lift0 #|Ξ| d.(dtype)) (tSort d.(dsort)).
Proof.
  exact (weakening_typing (wfΣ := wfΣ) (Γ' := []) hwΞ (recursive_declaration_type typed)).
Defined.

Definition recursive_context_certificate Γ ds
    (typed : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (hwΓ : wf_local Σ Γ) : wf_local Σ (Γ ,,, fix_context ds).
Proof.
  assert (build : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
    wf_local Σ (Γ ,,, Ξ ,,, fix_context_gen #|Ξ| ds)).
  { induction typed as [|d ds typed tail ih]; intros Ξ hwΞ.
    - exact hwΞ.
    - rw recursive_context_cons.
      change (wf_local Σ (Γ ,,, (vass d.(dname) d.(dsort) (lift0 #|Ξ| d.(dtype)) :: Ξ)
        ,,, fix_context_gen #|vass d.(dname) d.(dsort) (lift0 #|Ξ| d.(dtype)) :: Ξ| ds)).
      apply ih. apply localenv_cons_abs; [exact hwΞ|].
      exact (recovered_assumption (recursive_lifted_type hwΞ typed) (recursive_declaration_relevance typed)). }
  exact (build [] hwΓ).
Defined.
End Certificates.

Definition recursive_signature (d d' : def sort term) : Type :=
  (d.(dname) = d'.(dname)) * ((d.(dtype) = d'.(dtype)) * (d.(dsort) = d'.(dsort))).

Lemma recursive_signature_context ds ds' (same : All2 recursive_signature ds ds') :
  fix_context ds = fix_context ds'.
Proof.
  assert (contexts : forall k, fix_context_gen k ds = fix_context_gen k ds').
  { induction same as [|d d' ds ds' [names [types sorts]] tail ih]; intro k; [reflexivity|].
    unfold fix_context_gen in *. cbn. rw ih names types sorts. reflexivity. }
  exact (contexts 0).
Qed.
