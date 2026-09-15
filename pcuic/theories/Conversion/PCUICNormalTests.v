(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst
  PCUICCumulativitySpec PCUICTyping PCUICNormal.

(** Regression examples for the new presentation. The match examples are
    parameterized by typed singleton-case data and deep type derivations: they
    test the local decision without postulating a normalization instance or
    assuming the deferred soundness/completeness theorem. *)

Definition example_left := nfProd Relevant (nfRel 0) (nfRel 1).
Definition example_right := nfProd Relevant (nfRel 0) (nfRel 2).

Example comparison_looks_under_products phi :
  normal_form_eqb phi example_left example_right = false.
Proof. reflexivity. Qed.

Example comparison_retains_relevance phi :
  normal_form_eqb phi (nfProd Relevant (nfRel 0) (nfRel 1))
    (nfProd Irrelevant (nfRel 0) (nfRel 1)) = false.
Proof. reflexivity. Qed.

Example proof_markers_retain_propositions phi :
  normal_form_eqb phi (nfProof example_left) (nfProof example_right) = false.
Proof. reflexivity. Qed.

Example universe_equality_uses_constraints phi u v :
  eq_universe phi u v ->
  normal_form_eqb phi (nfUniverse u) (nfUniverse v) = true.
Proof. intro h. now apply normal_universe_eqb_spec. Qed.

Example prop_and_type_are_distinct phi u :
  normal_form_eqb phi (nfSort sProp) (nfSort (sType u)) = false.
Proof. reflexivity. Qed.

Section MatchExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {brs : list (branch term)}.

(** A proof variable is no longer sufficient to block an irrelevant case. *)
Example case_on_proof_variable_computes
    (d : irrelevant_case_data Σ Γ ci p (tRel 0) brs) n
    (hl : deep_type Σ (ic_context d) (ic_left d) n d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) n d.(ic_sort)) :
  whred1 Σ Γ (tCase ci p (tRel 0) brs) (ic_reduct d).
Proof. exact (irrelevant_case_equal d hl hr). Qed.

Definition outcome_reduces {c} {d : irrelevant_case_data Σ Γ ci p c brs}
    {nl nr} (o : irrelevant_case_outcome d nl nr) : bool :=
  match o with
  | case_reduces _ _ => true
  | case_stuck _ _ => false
  end.

Example equal_forms_select_reduction c (d : irrelevant_case_data Σ Γ ci p c brs)
    (hl : deep_type Σ (ic_context d) (ic_left d) example_left d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) example_left d.(ic_sort)) :
  outcome_reduces (decide_irrelevant_case d hl hr) = true.
Proof. reflexivity. Qed.

(** The heads agree, but the codomains differ. No premise asks whether the
    proof scrutinee is itself neutral or reducible. *)
Example different_forms_select_stuck c (d : irrelevant_case_data Σ Γ ci p c brs)
    (hl : deep_type Σ (ic_context d) (ic_left d) example_left d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) example_right d.(ic_sort)) :
  outcome_reduces (decide_irrelevant_case d hl hr) = false.
Proof. reflexivity. Qed.

Example different_forms_make_case_whnf c (d : irrelevant_case_data Σ Γ ci p c brs)
    (hl : deep_type Σ (ic_context d) (ic_left d) example_left d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) example_right d.(ic_sort)) :
  whnf Σ Γ (tCase ci p c brs).
Proof. exact (irrelevant_case_different d hl hr eq_refl). Qed.

(** Ordinary neutral matches keep their rule with an explicit relevance
    premise, so this rule cannot be used just from a neutral proof. *)
Example relevant_neutral_case c T :
  typing Σ Γ c T -> is_relevant typing Σ Γ T -> whne Σ Γ c ->
  whnf Σ Γ (tCase ci p c brs).
Proof.
  intros hc hT hn. apply dn_whnf_ne.
  exact (dn_whne_case Σ Γ ci p c brs T hc hT hn).
Qed.
End MatchExamples.

Section ProofErasure.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** Even a syntactic beta-redex proof is erased without reducing its body.
    Only its proposition must have a deep normal form. *)
Example beta_redex_proof_is_erased na A b a P nP :
  typing Σ Γ (tApp (tLambda na A b) a) P ->
  deep_type Σ Γ P nP sProp ->
  deep_normal Σ Γ (tApp (tLambda na A b) a) (nfProof nP) P nP sProp.
Proof. intros ht hP. exact (dn_normal_irrel Σ Γ _ P nP ht hP). Qed.

Example two_proofs_have_the_same_form t u P nP :
  typing Σ Γ t P -> typing Σ Γ u P ->
  deep_type Σ Γ P nP sProp ->
  (deep_normal Σ Γ t (nfProof nP) P nP sProp * deep_normal Σ Γ u (nfProof nP) P nP sProp)%type.
Proof.
  intros ht hu hP. split; now apply dn_normal_irrel.
Qed.
End ProofErasure.

Section NormalizedTypeBoundary.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** The type output is threaded through both reductions in [NormTm]. *)
Example boundary_survives_reduction t t' A A' n nA s
    (hA : normal_derivation Σ (nj_red_type Γ A A' s))
    (ht : normal_derivation Σ (nj_red_term Γ t t' A' s))
    (hn : deep_normal_whnf Σ Γ t' n A' nA s)
    (hs : Sort.is_prop s = false) :
  deep_type Σ Γ A nA s.
Proof.
  exact (deep_normal_boundary Σ Γ t n A nA s
    (dn_normal_red Σ Γ t A t' A' s n nA hA ht hn hs)).
Qed.

(** The eta body's expected normal type is the same [nB] used in the
    resulting product normal form, including for dependent codomains. *)
Example eta_has_product_boundary na f A B s1 s2 S nA nB nf
    (hf : typing Σ Γ f (tProd na A B))
    (hPi : typing Σ Γ (tProd na A B) (tSort S))
    (hA : deep_type Σ Γ A nA s1)
    (hB : deep_type Σ (Γ ,, vass na A) B nB s2)
    (hbody : deep_normal Σ (Γ ,, vass na A)
      (tApp (lift0 1 f) (tRel 0)) nf B nB s2) :
  deep_type_whnf Σ Γ (tProd na A B) (nfProd na.(binder_relevance) nA nB) S.
Proof.
  exact (deep_normal_whnf_boundary Σ Γ f (nfLambda na.(binder_relevance) nA nB nf)
    (tProd na A B) (nfProd na.(binder_relevance) nA nB) S
    (dn_normal_fun Σ Γ na f A B s1 s2 S nA nB nf hf hPi hA hB hbody)).
Qed.

(** A neutral at a type with no eta rule still needs its expected type
    deeply normalized; weak-head normality alone no longer suffices. *)
Example neutral_has_deep_type_boundary t A n nA s
    (hA : deep_type_whnf Σ Γ A nA s)
    (hprod : match A with tProd _ _ _ => False | _ => True end)
    (hrecord : forall i u args mdecl idecl, A = mkApps (tInd i u) args ->
      declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = [])
    (ht : normal_derivation Σ (nj_neutral Γ t n A s)) :
  deep_type_whnf Σ Γ A nA s.
Proof.
  exact (deep_normal_whnf_boundary Σ Γ t n A nA s
    (dn_normal_neutral Σ Γ t A n nA s hA hprod hrecord ht)).
Qed.

Example erased_proof_has_proposition_boundary t P nP
    (ht : typing Σ Γ t P) (hP : deep_type Σ Γ P nP sProp) :
  deep_type Σ Γ P nP sProp.
Proof.
  exact (deep_normal_boundary Σ Γ t (nfProof nP) P nP sProp
    (dn_normal_irrel Σ Γ t P nP ht hP)).
Qed.

(** Distinguish the normal form of a sort from that of its expected type.
    The typing premises permit any ambient environment with these sortings. *)
Example sort_normalization_keeps_both_levels s
    (hs : typing Σ Γ (tSort s) (tSort (Sort.super s)))
    (hS : typing Σ Γ (tSort (Sort.super s)) (tSort (Sort.super (Sort.super s)))) :
  deep_normal Σ Γ (tSort s) (nfSort s)
    (tSort (Sort.super s)) (nfSort (Sort.super s)) (Sort.super (Sort.super s)).
Proof.
  eapply dn_normal_red with (t' := tSort s) (A' := tSort (Sort.super s)).
  - apply dn_red_type; [exact hS | apply dn_red_refl | apply dn_whnf_sort |].
    now apply cumul_spec_refl.
  - apply dn_red_term; [exact hS | exact hs | apply dn_red_refl | apply dn_whnf_sort |].
    now apply cumul_spec_refl.
  - now apply dn_normal_sort.
  - destruct s; reflexivity.
Qed.
End NormalizedTypeBoundary.
