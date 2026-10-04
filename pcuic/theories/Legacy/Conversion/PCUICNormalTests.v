(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst
  PCUICCumulativitySpec PCUICTyping PCUICNormalInjectivity
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormal PCUICNormalDet.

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
  normal_form_eqb phi (nfSort sSProp) (nfSort (sType u)) = false.
Proof. reflexivity. Qed.

Section MatchExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {brs : list (branch term)}.

(** A proof variable is not sufficient to block an irrelevant case. *)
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
  typing Σ Γ c T -> inductive_relevance Σ ci.(ci_ind) = Some Relevant -> whne Σ Γ c ->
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
  deep_type Σ Γ P nP sSProp ->
  deep_normal Σ Γ (tApp (tLambda na A b) a) (nfProof nP) P nP sSProp.
Proof. intros ht hP. exact (dn_normal_irrel Σ Γ _ P nP ht hP). Qed.

Example two_proofs_have_the_same_form t u P nP :
  typing Σ Γ t P -> typing Σ Γ u P ->
  deep_type Σ Γ P nP sSProp ->
  (deep_normal Σ Γ t (nfProof nP) P nP sSProp * deep_normal Σ Γ u (nfProof nP) P nP sSProp)%type.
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
    (hs : Sort.is_sprop s = false) :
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
    (hS : normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true)
    (hA : deep_type Σ Γ A nA s1)
    (hB : deep_type Σ (Γ ,, vass na A) B nB s2)
    (hbody : deep_normal Σ (Γ ,, vass na A)
      (tApp (lift0 1 f) (tRel 0)) nf B nB s2) :
  deep_type_whnf Σ Γ (tProd na A B) (nfProd na.(binder_relevance) nA nB) S.
Proof.
  exact (deep_normal_whnf_boundary Σ Γ f (nfLambda na.(binder_relevance) nA nB nf)
    (tProd na A B) (nfProd na.(binder_relevance) nA nB) S
    (dn_normal_fun Σ Γ na f A B s1 s2 S nA nB nf hf hPi hS hA hB hbody)).
Qed.

(** A neutral at a type with no eta rule still needs its expected type
    deeply normalized; weak-head normality alone does not suffice. The
    neutral itself carries its inferred type, whose normal form is compared
    with the expected one. *)
Example neutral_has_deep_type_boundary t A n nA s A' nA' s'
    (htyp : typing Σ Γ t A)
    (hA : deep_type_whnf Σ Γ A nA s)
    (hprod : match A with tProd _ _ _ => False | _ => True end)
    (hrecord : forall i u args mdecl idecl, A = mkApps (tInd i u) args ->
      declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = [])
    (ht : normal_derivation Σ (nj_neutral Γ t n A' s'))
    (hA' : deep_type Σ Γ A' nA' s')
    (he : normal_form_eqb Σ nA nA' = true) :
  deep_type_whnf Σ Γ A nA s.
Proof.
  exact (deep_normal_whnf_boundary Σ Γ t n A nA s
    (dn_normal_neutral Σ Γ t A n nA s A' nA' s' htyp hA hprod hrecord ht hA' he)).
Qed.

Example erased_proof_has_proposition_boundary t P nP
    (ht : typing Σ Γ t P) (hP : deep_type Σ Γ P nP sSProp) :
  deep_type Σ Γ P nP sSProp.
Proof.
  exact (deep_normal_boundary Σ Γ t (nfProof nP) P nP sSProp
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
  - eapply dn_normal_sort; [exact hs| |apply normal_sort_eqb_refl].
    eapply dn_type_sort; [exact hS|apply normal_sort_eqb_refl].
  - destruct s; reflexivity.
Qed.
End NormalizedTypeBoundary.

Section ActiveInjectivityInterface.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** The neutral agreement includes the new blocked proof matches, even
    with a reducible proof scrutinee. No legacy neutrality proof is needed. *)
Example agreement_accepts_blocked_beta_proof ci p brs na A b a s
    (d : irrelevant_case_data Σ Γ ci p (tApp (tLambda na A b) a) brs)
    (hl : deep_type Σ (ic_context d) (ic_left d) example_left d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) example_right d.(ic_sort)) :
  typing Σ Γ (tCase ci p (tApp (tLambda na A b) a) brs) (tSort s) ->
  deep_type_ctor_agree Σ Γ Conv
    (tCase ci p (tApp (tLambda na A b) a) brs)
    (tCase ci p (tApp (tLambda na A b) a) brs).
Proof.
  intro ht. eapply dtca_ne with (s := s).
  - eapply dn_whne_case_irrel; [exact hl|exact hr|reflexivity].
  - eapply dn_whne_case_irrel; [exact hl|exact hr|reflexivity].
  - (* the agreement's neutral case is sorted, and the two sides are the same
       term, typed by the hypothesis *)
    exact (ht, (ht, cumul_Refl typing Σ Γ Conv _ _ ht)).
Qed.

Example active_agreement_separates_product_and_sort pb na A B s :
  deep_type_ctor_agree Σ Γ pb (tProd na A B) (tSort s) -> False.
Proof.
  intro h. destruct (deep_product_agreement_left h)
    as [na' [A' [B' [[[e _] _] _]]]]. discriminate e.
Qed.
End ActiveInjectivityInterface.

(** A changed universe expression below a binder preserves a negative
    comparison, provided the constraints identify the two expressions. *)
Example equivalent_universe_preserves_failed_test phi u v other :
  eq_universe phi u v ->
  normal_form_eqb phi (nfProd Relevant (nfUniverse u) (nfRel 0)) other = false ->
  normal_form_eqb phi (nfProd Relevant (nfUniverse v) (nfRel 0)) other = false.
Proof.
  intros huv hf.
  assert (he : normal_form_eqb phi
    (nfProd Relevant (nfUniverse u) (nfRel 0))
    (nfProd Relevant (nfUniverse v) (nfRel 0)) = true).
  { cbn. now rewrite (proj2 (normal_universe_eqb_spec phi u v) huv). }
  pose proof (normal_form_eqb_compat phi _ _ other other he
    (normal_form_eqb_refl phi other)) as e.
  congruence.
Qed.

Section ReductionProperties.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}.

(** Different deep witnesses and sorting data can enable the same match.
    The resulting term is independent of those choices, without assuming
    that the two pairs of normal forms are equivalent. *)
Example repeated_successful_match_has_same_reduct ci p c brs
    (d d' : irrelevant_case_data Σ Γ ci p c brs) n n'
    (hl : deep_type Σ (ic_context d) (ic_left d) n (ic_sort d))
    (hr : deep_type Σ (ic_context d) (ic_right d) n (ic_sort d))
    (hl' : deep_type Σ (ic_context d') (ic_left d') n' (ic_sort d'))
    (hr' : deep_type Σ (ic_context d') (ic_right d') n' (ic_sort d')) :
  (whred1 Σ Γ (tCase ci p c brs) (ic_reduct d) *
   whred1 Σ Γ (tCase ci p c brs) (ic_reduct d') *
   (ic_reduct d = ic_reduct d'))%type.
Proof.
  split; [split|].
  - exact (irrelevant_case_equal d hl hr).
  - exact (irrelevant_case_equal d' hl' hr').
  - exact (irrelevant_case_reduct_unique d d').
Qed.

(** An irrelevant recursive argument can be a beta redex. The whole fix
    application is stuck even though its argument steps. No consistency
    assumption for deep tests is used here. *)
Example fix_on_beta_proof_cannot_step
    mfix idx args narg fn na A b a :
  unfold_fix mfix idx = Some (narg, fn) ->
  nth_error args narg = Some (tApp (tLambda na A b) a) ->
  fix_relevance Σ mfix idx = Some Irrelevant ->
  (whred1 Σ Γ (tApp (tLambda na A b) a) (b {0 := a}) *
    (forall v, whred1 Σ Γ (mkApps (tFix mfix idx) args) v -> False))%type.
Proof.
  intros hu hn hi. split.
  - apply dn_beta.
  - intros v r. exact (deep_whred1_tFix_irrel hu hn hi r).
Qed.

(** The new no-step theorem covers blocked matches whose proof scrutinee
    reduces. This is precisely a case the legacy theorem cannot justify. *)
Example blocked_beta_proof_cannot_step ci p brs na A b a
    (d : irrelevant_case_data Σ Γ ci p (tApp (tLambda na A b) a) brs)
    (hl : deep_type Σ (ic_context d) (ic_left d) example_left (ic_sort d))
    (hr : deep_type Σ (ic_context d) (ic_right d) example_right (ic_sort d)) :
  (whred1 Σ Γ (tApp (tLambda na A b) a) (b {0 := a}) *
    (forall v, whred1 Σ Γ (tCase ci p (tApp (tLambda na A b) a) brs) v -> False))%type.
Proof.
  split; [apply dn_beta|].
  intros v r. exact (deep_whnf_nostep irrelevant_case_test_consistent
    (irrelevant_case_different d hl hr eq_refl) r).
Qed.
End ReductionProperties.

Section DeclarationRelevance.
(** The recursive argument is the second assumption, after a let-bound
    type alias. [rarg] counts arguments, not context entries. Its inductive
    can differ from the first argument's, and the function's own relevance
    is deliberately arbitrary. *)
Definition fix_with_type_alias (first recursive : inductive) (r : relevance) : mfixpoint term :=
  let na := {| binder_name := nAnon; binder_relevance := Relevant |} in
  [{| dname := {| binder_name := nAnon; binder_relevance := r |};
      dtype := tProd na (tInd first [])
        (tLetIn na (tInd recursive []) (tSort sSProp)
          (tProd na (tRel 0) (tSort sSProp)));
      dbody := tRel 0;
      rarg := 1 |}].

Example recursive_inductive_expands_let_alias first recursive r :
  fix_recursive_inductive (fix_with_type_alias first recursive r) 0 = Some recursive.
Proof. reflexivity. Qed.

Example recursive_relevance_uses_argument_declaration Σ first recursive r :
  fix_relevance Σ (fix_with_type_alias first recursive r) 0 =
    inductive_relevance Σ recursive.
Proof. reflexivity. Qed.

Example missing_fixpoint_has_no_relevance Σ first recursive r :
  fix_relevance Σ (fix_with_type_alias first recursive r) 1 = None.
Proof. reflexivity. Qed.

(** Both successful irrelevant iota and blocked irrelevant matches use the
    same lookup, even when their result is relevant. No assumption about
    relevance uniqueness of scrutinee typings is involved. *)
Example irrelevant_match_excludes_relevant_guard {cf : checker_flags}
    Σ Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) :
  inductive_relevance Σ ci.(ci_ind) <> Some Relevant.
Proof. rewrite (ic_relevance d). discriminate. Qed.
End DeclarationRelevance.
