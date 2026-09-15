(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICLiftSubst
  PCUICCumulativitySpec PCUICTyping PCUICNormal PCUICNormalSound PCUICNormalHeadSound
  PCUICAlgoConvHybrid.

Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The two open bridges between deep type normalization and declarative
    conversion. They concern only the type comparison used by irrelevant
    iota, not hybrid algorithmic conversion. Neither is postulated globally.
    Existence of normalization witnesses alone does not establish them. *)
Definition DeepTypeComparisonSound {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B nA nB s,
    deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
    normal_form_eqb Σ nA nB = true ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s).

Definition DeepTypeComparisonComplete {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B nA nB s,
    deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
    normal_form_eqb Σ nA nB = true.

(** The predicate and branch typing premises of [cumul_iota_irrel]. Keeping
    them explicit avoids assuming an inversion/validity theorem for the
    case typing stored in [d]. This record contains no conversion test. *)
Record irrelevant_case_spec_data {cf : checker_flags} {Σ : global_env_ext}
    {Γ : context} {ci : case_info} {p : predicate term} {c : term}
    {brs : list (branch term)} (d : irrelevant_case_data Σ Γ ci p c brs)
    (ps : sort) : Type := {
  ics_predicate : typing Σ
    (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
    p.(preturn) (tSort ps);
  ics_side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p ps d.(ic_mdecl) d.(ic_idecl) d.(ic_indices)
    (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p);
  ics_branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p ps d.(ic_mdecl) d.(ic_idecl)
    (case_predicate_term ci d.(ic_mdecl) d.(ic_idecl) p) brs
}.

Section CaseComparison.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {c : term} {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).

Definition irrelevant_case_guard : Type :=
  cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d)
    (tSort d.(ic_sort)).

(** The projection-based reduct and result type agree with the declarative
    rule, including the branch-context lift. *)
Lemma hybrid_iota_irrel_spec_guard ps
    (hcase : irrelevant_case_spec_data d ps) :
  irrelevant_case_guard ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c).
Proof.
  intro hg. destruct hcase as [hp hs hb].
  eapply cumul_iota_irrel with (ps := ps) (s := d.(ic_sort)).
  - exact d.(ic_declared).
  - exact d.(ic_elimination).
  - exact d.(ic_scrutinee).
  - exact d.(ic_irrelevant).
  - exact hp.
  - exact hs.
  - exact hb.
  - rewrite d.(ic_one_constructor). reflexivity.
  - exact (f_equal (fun bs => nth_error bs 0) d.(ic_one_branch)).
  - exact hg.
Qed.

(** General positive local soundness, conditional on deep comparison. *)
Lemma hybrid_iota_irrel_spec
    (hDeep : DeepTypeComparisonSound Σ) ps
    (hcase : irrelevant_case_spec_data d ps) nl nr :
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_form_eqb Σ nl nr = true ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c).
Proof.
  intros hl hr he. apply (hybrid_iota_irrel_spec_guard ps hcase).
  exact (hDeep _ _ _ _ _ _ hl hr he).
Qed.

(** For sort/variable normal forms, the bridge is proved. Neither general
    deep-comparison soundness nor head-step soundness is a premise here. *)
Lemma hybrid_iota_irrel_atomic_spec {wfΣ : wf Σ} ps
    (hcase : irrelevant_case_spec_data d ps) nl nr a b :
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_atom nl = Some a -> normal_atom nr = Some b ->
  normal_form_eqb Σ nl nr = true ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c).
Proof.
  intros hl hr ea eb he. apply (hybrid_iota_irrel_spec_guard ps hcase).
  exact (deep_type_atomic_comparison_sound _ _ _ _ _ _ _ _ hl hr ea eb he).
Qed.

(** The proved guard fragment now includes opaque constants and unapplied
    inductive heads, with universe-equivalent instances. *)
Lemma hybrid_iota_irrel_head_spec {wfΣ : wf Σ} ps
    (hcase : irrelevant_case_spec_data d ps) nl nr a b :
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_head_atom nl = Some a -> normal_head_atom nr = Some b ->
  normal_form_eqb Σ nl nr = true ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c).
Proof.
  intros hl hr ea eb he. apply (hybrid_iota_irrel_spec_guard ps hcase).
  exact (deep_type_head_comparison_sound _ _ _ _ _ _ _ _ hl hr ea eb he).
Qed.

(** Negative local soundness uses COMPLETENESS of deep comparison. It does
    not claim that all normalization witnesses are unique or that every
    other operational step is impossible. *)
Lemma hybrid_irrel_guard_false (hDeep : DeepTypeComparisonComplete Σ) nl nr :
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_form_eqb Σ nl nr = false -> irrelevant_case_guard -> False.
Proof.
  intros hl hr he hg.
  pose proof (hDeep _ _ _ _ _ _ hl hr hg) as ht.
  rewrite he in ht. discriminate.
Qed.

(** Completeness of the local operational test. *)
Lemma hybrid_irrel_step_of_spec (hDeep : DeepTypeComparisonComplete Σ) nl nr :
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  irrelevant_case_guard -> PCUICNormal.whred1 Σ Γ (tCase ci p c brs) (ic_reduct d).
Proof.
  intros hl hr hg. eapply dn_iota_irrel; [exact hl|exact hr|].
  exact (hDeep _ _ _ _ _ _ hl hr hg).
Qed.

(** A decision for the declarative guard, conditional on the two bridges
    above and supplied finite normalizations. This is not yet a total
    conversion checker for arbitrary well-typed terms. *)
Definition decide_irrelevant_case_guard
    (hSound : DeepTypeComparisonSound Σ)
    (hComplete : DeepTypeComparisonComplete Σ) nl nr
    (hl : deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort)) :
    irrelevant_case_guard + (irrelevant_case_guard -> False).
Proof.
  destruct (normal_form_eqb Σ nl nr) eqn:he.
  - left. exact (hSound _ _ _ _ _ _ hl hr he).
  - right. exact (hybrid_irrel_guard_false hComplete nl nr hl hr he).
Defined.
End CaseComparison.
