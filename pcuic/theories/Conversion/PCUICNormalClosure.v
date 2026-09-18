(* Distributed under the terms of the MIT license. *)
(** Related closures.

   The completeness of the deep comparator is proved without a logical
   relation: the finite normalization derivations that [DeepNormalizationIn]
   provides are the well-founded structure. This file defines the syntactic
   relation the closure lemma of [COMPLETENESS_PLAN.md] (section 3) is about.

   Two terms are RELATED CLOSURES when they are instances [g.[σ]] and
   [g'.[σ']] of two open terms whose deep normal forms are equal for the
   comparator, under two substitutions that are pointwise related closures.
   Applications of related closures are related, which avoids merging the
   source contexts of a neutral head and of its arguments. The relation is
   finite data. It contains equality of normal forms (take the identity
   substitutions), it is symmetric, and it is closed under further
   instantiation by construction; none of this inverts a declarative
   conversion. The two sides live in their own contexts, since going under a
   binder produces [Δ ,, vass na A.[σ]] on one side and
   [Δ' ,, vass na' A'.[σ']] on the other. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICInstConv PCUICInstTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalInst.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section Closures.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Two open terms, each in its own context, with deep normal forms that the
    comparator identifies: as relevant terms at types whose normal forms it
    also identifies, as types, or as neutrals (the function of a neutral
    application is normalized as a neutral, not as an eta-long term). Proofs
    are not sources: their normal form only records their proposition, and
    they are related by a separate clause (milestone D). *)
Variant nf_related (Ξ Ξ' : context) (g g' : term) : Type :=
| nfr_term A A' n n' nA nA' s s' :
    Sort.is_prop s = false -> Sort.is_prop s' = false ->
    deep_normal Σ Ξ g n A nA s -> deep_normal Σ Ξ' g' n' A' nA' s' ->
    normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nA nA' = true ->
    nf_related Ξ Ξ' g g'
| nfr_type n n' s s' :
    deep_type Σ Ξ g n s -> deep_type Σ Ξ' g' n' s' ->
    normal_form_eqb Σ n n' = true ->
    nf_related Ξ Ξ' g g'
| nfr_neutral n n' A A' s s' :
    normal_derivation Σ (nj_neutral Ξ g n A s) ->
    normal_derivation Σ (nj_neutral Ξ' g' n' A' s') ->
    normal_form_eqb Σ n n' = true ->
    nf_related Ξ Ξ' g g'.

(** A proof: a term of a type that is a proposition. *)
Definition proof_at (Δ : context) (p : term) : Type :=
  ∑ P, typing Σ Δ p P × typing Σ Δ P (tSort sProp).

(** Related closures, between terms of [Δ] and terms of [Δ']. Proofs are
    related to proofs: a proof is never reduced by a derivation and its normal
    form only records its proposition, which the typing context of the proof
    relates. *)
Inductive clos_rel (Δ Δ' : context) : term -> term -> Type :=
| cr_rel i : clos_rel Δ Δ' (tRel i) (tRel i)
| cr_clos Ξ Ξ' g g' σ σ' :
    #|Ξ| = #|Ξ'| ->
    nf_related Ξ Ξ' g g' ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' ->
    (forall x, clos_rel Δ Δ' (σ x) (σ' x)) ->
    clos_rel Δ Δ' g.[σ] g'.[σ']
| cr_app f f' a a' :
    clos_rel Δ Δ' f f' -> clos_rel Δ Δ' a a' -> clos_rel Δ Δ' (tApp f a) (tApp f' a')
| cr_proof p p' : proof_at Δ p -> proof_at Δ' p' -> clos_rel Δ Δ' p p'.

(** Pointwise related substitutions. Entries beyond the source contexts are
    irrelevant; asking for all of them keeps the lemmas free of bounds, and the
    identity, the shifts, liftings and extensions all satisfy it. *)
Definition clos_sub (Δ Δ' : context) (σ σ' : nat -> term) : Type :=
  forall x, clos_rel Δ Δ' (σ x) (σ' x).

Lemma nf_related_sym {Ξ Ξ' g g'} : nf_related Ξ Ξ' g g' -> nf_related Ξ' Ξ g' g.
Proof using Type.
  intros [A A' n n' nA nA' s s' p p' h h' e eA|n n' s s' h h' e|n n' A A' s s' h h' e].
  - eapply nfr_term; [exact p'|exact p|exact h'|exact h| |]; now rw normal_form_eqb_sym.
  - eapply nfr_type; [exact h'|exact h|]; now rw normal_form_eqb_sym.
  - eapply nfr_neutral; [exact h'|exact h|]; now rw normal_form_eqb_sym.
Qed.

Lemma clos_rel_sym {Δ Δ' t t'} : clos_rel Δ Δ' t t' -> clos_rel Δ' Δ t' t.
Proof using Type.
  induction 1 as [i|Ξ Ξ' g g' σ σ' el hn hσ hσ' hs IH|f f' a a' hf IHf ha IHa|p p' hp hp'].
  - apply cr_rel.
  - apply (cr_clos Δ' Δ Ξ' Ξ g' g σ' σ (eq_sym el) (nf_related_sym hn) hσ' hσ).
    intro x. apply IH.
  - now apply cr_app.
  - now apply cr_proof.
Qed.

(** The identity substitutions are related. *)
Lemma clos_sub_ids Δ Δ' : clos_sub Δ Δ' ids ids.
Proof using Type. intro x. apply cr_rel. Qed.

End Closures.

Section ClosureInst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Related closures are closed under related instantiation. *)
Lemma clos_rel_inst {Δ2 Δ2' Δ Δ' ρ ρ' t t'} :
  wf_local Σ Δ -> wf_local Σ Δ' ->
  Σ ;;; Δ ⊢ ρ : Δ2 -> Σ ;;; Δ' ⊢ ρ' : Δ2' -> clos_sub Σ Δ Δ' ρ ρ' ->
  clos_rel Σ Δ2 Δ2' t t' -> clos_rel Σ Δ Δ' t.[ρ] t'.[ρ'].
Proof using wfΣ.
  intros w w' hρ hρ' hs h.
  induction h as [i|Ξ Ξ' g g' σ σ' el hn hσ hσ' he IH|f f' a a' hf IHf ha IHa|p p' hp hp'].
  - exact (hs i).
  - rw !inst_assoc.
    exact (cr_clos Σ Δ Δ' Ξ Ξ' g g' _ _ el hn
      (well_subst_compose w hσ hρ) (well_subst_compose w' hσ' hρ') IH).
  - cbn. now apply cr_app.
  - apply cr_proof.
    + destruct hp as (P & h & hP). exists P.[ρ].
      split; [exact (type_inst w hρ h)|exact (type_inst w hρ hP)].
    + destruct hp' as (P & h & hP). exists P.[ρ'].
      split; [exact (type_inst w' hρ' h)|exact (type_inst w' hρ' hP)].
Qed.

(** An equal normal form, as a closure under the identity. *)
Lemma clos_rel_of_nf {Δ Δ' g g'} :
  #|Δ| = #|Δ'| -> nf_related Σ Δ Δ' g g' ->
  Σ ;;; Δ ⊢ ids : Δ -> Σ ;;; Δ' ⊢ ids : Δ' -> clos_rel Σ Δ Δ' g g'.
Proof using Type.
  intros el hn hi hi'.
  pose proof (cr_clos Σ Δ Δ' Δ Δ' g g' ids ids el hn hi hi' (clos_sub_ids Σ Δ Δ')) as h.
  now rw !subst_ids in h.
Qed.

(** Extension by a related pair. *)
Lemma clos_sub_cons {Δ Δ' a a' σ σ'} :
  clos_rel Σ Δ Δ' a a' -> clos_sub Σ Δ Δ' σ σ' -> clos_sub Σ Δ Δ' (a ⋅ σ) (a' ⋅ σ').
Proof using Type. intros ha hs [|x]; [exact ha|exact (hs x)]. Qed.

(** Weakening by one declaration, as a typed substitution. *)
Lemma well_subst_shift {Δ d} : wf_local Σ (Δ ,, d) -> Σ ;;; Δ ,, d ⊢ ↑ : Δ.
Proof using Type.
  intro w. split.
  - intros x decl hn. unfold shift. eapply meta_conv.
    + eapply type_Rel; [exact w|]. cbn. exact hn.
    + now sigma.
  - intros x decl hn b hb. left. exists (S x), decl. unfold shift.
    repeat split; [exact hn| |].
    + rw hb. cbn. f_equal. rw rename_inst. apply inst_ext. now sigma.
    + rw rename_inst. apply inst_ext. now sigma.
Qed.

Lemma clos_rel_shift {Δ Δ' d d' t t'} :
  wf_local Σ (Δ ,, d) -> wf_local Σ (Δ' ,, d') ->
  clos_rel Σ Δ Δ' t t' -> clos_rel Σ (Δ ,, d) (Δ' ,, d') t.[↑] t'.[↑].
Proof using wfΣ.
  intros w w'. apply (clos_rel_inst w w' (well_subst_shift w) (well_subst_shift w')).
  intro x. apply cr_rel.
Qed.

(** Lifting under a pair of binders. *)
Lemma clos_sub_up {Δ Δ' d d' σ σ'} :
  wf_local Σ (Δ ,, d) -> wf_local Σ (Δ' ,, d') ->
  clos_sub Σ Δ Δ' σ σ' -> clos_sub Σ (Δ ,, d) (Δ' ,, d') (⇑ σ) (⇑ σ').
Proof using wfΣ.
  intros w w' hs [|x]; [apply cr_rel|].
  unfold up, subst_compose. cbn. exact (clos_rel_shift w w' (hs x)).
Qed.

End ClosureInst.
