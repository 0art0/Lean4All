(* Distributed under the terms of the MIT license. *)
(** Lifting certified head accessibility to erased states. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ErasedHeads.
Context {cf : checker_flags} (Σ : global_env_ext) (Γ : context) (A : term).

(** The witness is logical. The represented state contains only Template syntax. *)
Record template_typed_head : Type := {
 template_head_term : Ast.term;
 template_head_source : ∥ ∑ t, typing Σ Γ t A * (trans t = template_head_term) ∥
}.

(** A raw step must work for every well-typed annotation of its source.
    This permits the source annotation to change between successive steps. *)
Definition template_erased_head_step (next current : template_typed_head) : Prop :=
 forall t, typing Σ Γ t A -> trans t = current.(template_head_term) ->
 ∥ ∑ u, TypingCertificates.whred1 Σ Γ t u * typing Σ Γ u A *
   (trans u = next.(template_head_term)) ∥.

Lemma template_erased_head_accessible t
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 forall current, typing Σ Γ t A -> trans t = current.(template_head_term) ->
 Acc template_erased_head_step current.
Proof.
 induction accessible as [t earlier ih]. intros current typed erased.
 constructor. intros next step.
 destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
 exact (ih u (inhabits reduction) next typed_u erased_u).
Qed.

Theorem template_erased_head_well_founded (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false) :
 well_founded template_erased_head_step.
Proof.
 intros current. destruct current.(template_head_source) as [[t [typed erased]]].
 exact (template_erased_head_accessible t
   (certified_normal_weak_head_accessible wfΣ hNorm hInj typed sorted nonproof)
   current typed erased).
Qed.

Corollary template_erased_head_no_fixed_point (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false) current :
 ~ template_erased_head_step current current.
Proof.
 pose proof (accessible := template_erased_head_well_founded wfΣ hNorm hInj s sorted nonproof current).
 intro step. induction accessible as [current earlier ih]. exact (ih current step step).
Qed.


Corollary template_erased_head_no_return (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 next current (same : next.(template_head_term) = current.(template_head_term)) :
 ~ template_erased_head_step next current.
Proof.
 intro step. apply (template_erased_head_no_fixed_point wfΣ hNorm hInj s sorted nonproof current).
 intros t typed erased. destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
 sq. exists u. split; [exact (reduction, typed_u)|]. now rw -same.
Qed.


(** Recursive inspection can require the head of a proof subterm. Its parent
    certificate supplies accessibility even though proof erasure alone does not. *)
Record template_supported_head : Type := {
 template_supported_term : Ast.term;
 template_supported_source : ∥ ∑ t, typing Σ Γ t A * (trans t = template_supported_term) *
   Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t ∥
}.

Definition template_supported_head_step (next current : template_supported_head) : Prop :=
 forall t, typing Σ Γ t A -> trans t = current.(template_supported_term) ->
 ∥ ∑ u, TypingCertificates.whred1 Σ Γ t u * typing Σ Γ u A *
   (trans u = next.(template_supported_term)) ∥.

Lemma template_supported_head_accessible t
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 forall current, typing Σ Γ t A -> trans t = current.(template_supported_term) ->
 Acc template_supported_head_step current.
Proof.
 induction accessible as [t earlier ih]. intros current typed erased.
 constructor. intros next step.
 destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
 exact (ih u (inhabits reduction) next typed_u erased_u).
Qed.

Theorem template_supported_head_well_founded : well_founded template_supported_head_step.
Proof.
 intros current. destruct current.(template_supported_source) as [[t [[typed erased] accessible]]].
 exact (template_supported_head_accessible t accessible current typed erased).
Qed.

Definition template_supported_head_of_accessible t (typed : typing Σ Γ t A)
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 template_supported_head :=
 {| template_supported_term := trans t; template_supported_source := sq (t; ((typed, eq_refl), accessible)) |}.

Definition template_supported_head_of_certificate (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 t u (typed : typing Σ Γ t A) (reduction : TypingCertificates.whred Σ Γ t u)
 (normal : TypingCertificates.whnf Σ Γ u) : template_supported_head :=
 template_supported_head_of_accessible t typed
   (certified_derivation_weak_head_accessible wfΣ hNorm hInj _ reduction normal).

Lemma template_supported_head_no_fixed_point current : ~ template_supported_head_step current current.
Proof.
 pose proof (accessible := template_supported_head_well_founded current).
 intro loop. induction accessible as [current earlier ih]. exact (ih current loop loop).
Qed.

Corollary template_supported_head_no_return next current
 (same : next.(template_supported_term) = current.(template_supported_term)) :
 ~ template_supported_head_step next current.
Proof.
 assert (self : template_supported_head_step next current -> template_supported_head_step current current).
 { intros step t typed erased. destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
   sq. exists u. split; [exact (reduction, typed_u)|]. now rw -same. }
 intro step. exact (template_supported_head_no_fixed_point current (self step)).
Qed.
End ErasedHeads.
