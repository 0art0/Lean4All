(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICCumulTypingCore PCUICWfUniverses
  PCUICNormalCaseRelevance PCUICNormalConversionTests PCUICNormalCaseConversionTests PCUICNormalSound
  PCUICNormalReduction PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Regression tests for the fixpoint/application partition. The former
    counterexample's collected spine still normalizes, while an ordinary
    [nfApp] output is excluded for every fixpoint spine and assigned type. *)
Section FixSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.
Context {wfΣ : wf Σ}.

Lemma fix_application_normal_form mfix idx decl na A s sA S a nA narg nds :
  wf_local Σ Γ -> wf_sort Σ s ->
  nth_error mfix idx = Some decl -> decl.(dtype) = tProd na A (tSort s) ->
  typing Σ Γ (tFix mfix idx) (tProd na A (tSort s)) ->
  typing Σ Γ (tProd na A (tSort s)) (tSort S) ->
  whne Σ Γ (tApp (tFix mfix idx) a) ->
  normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds) ->
  deep_normal Σ Γ a narg A nA sA ->
  deep_type Σ (Γ ,, vass na A) (tSort s) (nfSort s) (Sort.super s) ->
  deep_type_whnf Σ Γ (tApp (tFix mfix idx) a)
    (nfFix idx nds (nfCons (nfArg na.(binder_relevance) nA (nfSort s) narg) nfNil)) s.
Proof.
  intros wfΓ ws hd ed hf hF wa hm ha hs.
  pose proof (normal_derivation_source_typing _ ha) as harg.
  pose proof (type_App Σ Γ _ na A (tSort s) S a hF hf harg) as ht.
  assert (hSort : typing Σ Γ (tSort s) (tSort (Sort.super s)))
    by now apply type_Sort.
  eapply dn_type_neutral with (S := Sort.super s); [exact ht|exact wa| |apply normal_sort_eqb_refl].
  change (normal_derivation Σ (nj_neutral Γ
    (mkApps (tFix mfix idx) [a]) (nfFix idx nds (nfCons (nfArg na.(binder_relevance) nA (nfSort s) narg) nfNil))
    (tSort s) (Sort.super s))).
  eapply dn_neutral_fix; [exact hd|exact ht|exact hSort|exact wa|exact hm|].
  rw ed. eapply dn_spine_cons; [exact ha|exact hs|apply dn_spine_nil].
Qed.
End FixSpine.

Lemma fix_neutral_application_form_impossible {cf : checker_flags}
    Σ Γ mfix idx args nf nA nB na A s :
  normal_derivation Σ (nj_neutral Γ (mkApps (tFix mfix idx) args)
    (nfApp nf nA nB na) A s) -> False.
Proof.
  intro h. destruct (deep_neutral_fix_form Σ Γ mfix idx args _ A s h)
    as [nds [ns e]]. discriminate e.
Qed.

Lemma fix_type_application_form_impossible {cf : checker_flags}
    Σ Γ mfix idx args nf nA nB na s :
  deep_type_whnf Σ Γ (mkApps (tFix mfix idx) args) (nfApp nf nA nB na) s -> False.
Proof.
  intro h. destruct (deep_type_whnf_fix_form Σ Γ mfix idx args _ s h)
    as [nds [ns e]]. discriminate e.
Qed.

(** An ordinary nonrecursive fixpoint, structurally recursive on ProofUnit:
      fix f (p : ProofUnit) : Prop := ProofUnit.
    A well-formed global definition of this term supplies its typing without
    making an extra assumption about the abstract guard-checker interface. *)
Definition overlap_unit kn := tInd (consistency_unit_ind kn) [].
Definition overlap_function_type kn :=
  tProd consistency_unit_binder (overlap_unit kn) (tSort sSProp).
Definition overlap_function_body kn :=
  tLambda consistency_unit_binder (overlap_unit kn) (overlap_unit kn).
Definition overlap_def kn : def term :=
  {| dname := ambiguity_binder; dtype := overlap_function_type kn;
     dbody := overlap_function_body kn; rarg := 0 |}.
Definition overlap_constant kn : constant_body :=
  {| cst_type := overlap_function_type kn;
     cst_body := Some (tFix [overlap_def kn] 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant |}.
Definition overlap_application kn :=
  tApp (tFix [overlap_def kn] 0) (tConstruct (consistency_unit_ind kn) 0 []).
Definition overlap_unit_form kn := nfInd (consistency_unit_ind kn) nfNil nfNil.
Definition overlap_argument_form kn := nfProof (overlap_unit_form kn).
Definition overlap_fix_form kn nds :=
  nfFix 0 nds (nfCons (nfArg Irrelevant (overlap_unit_form kn) (nfSort sSProp) (overlap_argument_form kn)) nfNil).
Definition overlap_app_form kn nds := nfApp (nfFix 0 nds nfNil)
  (overlap_unit_form kn) (nfSort sSProp) (overlap_argument_form kn).

Section Concrete.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn fn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context (hfn : declared_constant Σ fn (overlap_constant kn)).
Context {Γ : context} (wfΓ : wf_local Σ Γ).

Local Lemma overlap_unit_typing : typing Σ Γ (overlap_unit kn) (tSort sSProp).
Proof. exact (type_Ind Σ Γ _ [] _ _ wfΓ hd eq_refl). Qed.

Local Lemma overlap_argument_typing :
  typing Σ Γ (tConstruct (consistency_unit_ind kn) 0 []) (overlap_unit kn).
Proof.
  refine (type_Construct Σ Γ _ 0 [] consistency_unit_decl consistency_unit_body
    consistency_unit_ctor wfΓ _ eq_refl). exact (conj hd eq_refl).
Qed.

Local Lemma overlap_unit_normal :
  deep_type Σ Γ (overlap_unit kn) (overlap_unit_form kn) sSProp.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [exact overlap_unit_typing|apply dn_red_refl| |].
    + exact (dn_whnf_ind Σ Γ (consistency_unit_ind kn) [] []).
    + exact (cumul_Refl typing Σ Γ Conv _ _ overlap_unit_typing).
  - change (deep_type_whnf Σ Γ (mkApps (tInd (consistency_unit_ind kn) []) [])
      (nfInd (consistency_unit_ind kn) (normal_instance []) nfNil) sSProp).
    eapply dn_type_ind; [exact hd|exact overlap_unit_typing|apply normal_sort_eqb_refl|apply dn_spine_nil].
Qed.

Local Lemma overlap_unit_context :
  wf_local Σ (Γ ,, vass consistency_unit_binder (overlap_unit kn)).
Proof.
  constructor; [exact wfΓ|].
  exact (tt, existT _ sSProp (overlap_unit_typing, conj I eq_refl)).
Qed.

Local Lemma overlap_function_sorting :
  typing Σ Γ (overlap_function_type kn) (tSort (Sort.super sSProp)).
Proof.
  apply (type_Prod Σ Γ consistency_unit_binder (overlap_unit kn) (tSort sSProp)
    sSProp (Sort.super sSProp)).
  - exact (tt, existT _ sSProp (overlap_unit_typing, conj eq_refl eq_refl)).
  - exact (type_Sort Σ _ sSProp overlap_unit_context I).
Qed.

Local Lemma overlap_function_typing :
  typing Σ Γ (tFix [overlap_def kn] 0) (overlap_function_type kn).
Proof.
  exact (declared_constant_body_typing (u := []) wfΓ hfn eq_refl eq_refl).
Qed.

Local Lemma overlap_application_typing :
  typing Σ Γ (overlap_application kn) (tSort sSProp).
Proof.
  exact (type_App Σ Γ _ consistency_unit_binder (overlap_unit kn) (tSort sSProp)
    (Sort.super sSProp) _ overlap_function_sorting overlap_function_typing overlap_argument_typing).
Qed.

Local Lemma overlap_application_neutral : whne Σ Γ (overlap_application kn).
Proof.
  change (whne Σ Γ (mkApps (tFix [overlap_def kn] 0)
    [tConstruct (consistency_unit_ind kn) 0 []])).
  eapply dn_whne_fix_irrel; [reflexivity|reflexivity|].
  change (inductive_relevance Σ (consistency_unit_ind kn) = Some Irrelevant).
  exact (inductive_relevance_declared hd).
Qed.

End Concrete.

(** The old alternative is impossible even for full type normalization:
    the irrelevant fixpoint cannot first reduce to some different head. *)
Lemma overlap_type_app_form_impossible {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} {kn : kername} (hd : declared_inductive Σ (consistency_unit_ind kn)
      consistency_unit_decl consistency_unit_body) Γ nds s :
  deep_type Σ Γ (overlap_application kn) (overlap_app_form kn nds) s -> False.
Proof.
  unfold deep_type. intro h. depelim h.
  match goal with r : normal_derivation _ (nj_red_type _ _ _ _) |- _ => depelim r end.
  match goal with r : normal_derivation _ (nj_red _ _ _) |- _ => depelim r end.
  - eapply (fix_type_application_form_impossible Σ Γ [overlap_def kn] 0
      [tConstruct (consistency_unit_ind kn) 0 []]); eassumption.
  - eapply (deep_whred1_tFix_irrel (mfix := [overlap_def kn]) (idx := 0)
      (args := [tConstruct (consistency_unit_ind kn) 0 []]) (narg := 0)).
    + reflexivity.
    + reflexivity.
    + exact (inductive_relevance_declared hd).
    + eassumption.
Qed.

Definition overlap_function_type_form kn :=
  nfProd Irrelevant (overlap_unit_form kn) (nfSort sSProp).
Definition overlap_function_body_form kn :=
  nfLambda Irrelevant (overlap_unit_form kn) (nfSort sSProp) (overlap_unit_form kn).

Section FiniteWitnesses.
Context {cf : checker_flags} {Σ : global_env_ext} {kn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context {Γ : context} (wfΓ : wf_local Σ Γ).

Local Lemma overlap_prop_normal :
  deep_type Σ Γ (tSort sSProp) (nfSort sSProp) (Sort.super sSProp).
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [now apply type_Sort|apply dn_red_refl|apply dn_whnf_sort|].
    apply cumul_Refl. now apply type_Sort.
  - eapply dn_type_sort; [now apply type_Sort|apply normal_sort_eqb_refl].
Qed.

Local Lemma overlap_body_typing :
  typing Σ Γ (overlap_function_body kn) (overlap_function_type kn).
Proof.
  apply type_Lambda.
  - exact (tt, existT _ sSProp (overlap_unit_typing hd wfΓ, conj I eq_refl)).
  - exact (overlap_unit_typing hd (overlap_unit_context hd wfΓ)).
Qed.

Local Lemma overlap_beta_normal a : typing Σ Γ a (overlap_unit kn) ->
  deep_normal Σ Γ (tApp (overlap_function_body kn) a) (overlap_unit_form kn)
    (tSort sSProp) (nfSort sSProp) (Sort.super sSProp).
Proof.
  intro ha.
  pose proof (overlap_unit_context hd wfΓ) as wfA.
  assert (hj : lift_typing typing Σ Γ (j_vass consistency_unit_binder (overlap_unit kn)))
    by exact (tt, existT _ sSProp (overlap_unit_typing hd wfΓ, conj I eq_refl)).
  assert (hProp : typing Σ Γ (tSort sSProp) (tSort (Sort.super sSProp)))
    by now apply type_Sort.
  assert (hb : typing Σ (Γ ,, vass consistency_unit_binder (overlap_unit kn))
    (overlap_unit kn) (tSort sSProp)) by exact (overlap_unit_typing hd wfA).
  assert (hbty : typing Σ (Γ ,, vass consistency_unit_binder (overlap_unit kn))
    (tSort sSProp) (tSort (Sort.super sSProp))) by now apply type_Sort.
  eapply dn_normal_red with (A' := tSort sSProp) (t' := overlap_unit kn).
  - apply dn_red_type; [exact hProp|apply dn_red_refl|apply dn_whnf_sort|].
    now apply cumul_Refl.
  - apply dn_red_term.
    + exact hProp.
    + exact (type_App Σ Γ _ consistency_unit_binder _ (tSort sSProp)
        (Sort.super sSProp) _ (overlap_function_sorting hd wfΓ) overlap_body_typing ha).
    + eapply dn_red_step; [apply dn_beta|apply dn_red_refl].
    + exact (dn_whnf_ind Σ Γ (consistency_unit_ind kn) [] []).
    + exact (cumul_beta typing Σ Γ Conv consistency_unit_binder _ _ a
        (tSort sSProp) (Sort.super sSProp) hj hb hbty ha).
  - change (deep_normal_whnf Σ Γ (mkApps (tInd (consistency_unit_ind kn) []) [])
      (nfInd (consistency_unit_ind kn) (normal_instance []) nfNil)
      (tSort sSProp) (nfSort sSProp) (Sort.super sSProp)).
    eapply dn_normal_ind; [exact hd|exact (overlap_unit_typing hd wfΓ)| | |].
    + eapply dn_type_sort; [exact hProp|apply normal_sort_eqb_refl].
    + apply normal_sort_eqb_refl.
    + apply dn_spine_nil.
  - reflexivity.
Qed.
End FiniteWitnesses.

Section FiniteBody.
Context {cf : checker_flags} {Σ : global_env_ext} {kn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context {Γ : context} (wfΓ : wf_local Σ Γ).

Local Lemma overlap_body_normal :
  deep_normal Σ Γ (overlap_function_body kn) (overlap_function_body_form kn)
    (overlap_function_type kn) (overlap_function_type_form kn) (Sort.super sSProp).
Proof.
  pose proof (overlap_unit_context hd wfΓ) as wfA.
  pose proof (overlap_function_sorting hd wfΓ) as hF.
  pose proof (overlap_body_typing hd wfΓ) as hf.
  eapply dn_normal_red with (A' := overlap_function_type kn) (t' := overlap_function_body kn).
  - apply dn_red_type; [exact hF|apply dn_red_refl|apply dn_whnf_prod|].
    now apply cumul_Refl.
  - apply dn_red_term; [exact hF|exact hf|apply dn_red_refl|apply dn_whnf_lambda|].
    now apply cumul_Refl.
  - unfold overlap_function_body_form, overlap_function_type_form, overlap_function_type.
    eapply dn_normal_fun with (na := consistency_unit_binder)
      (s1 := sSProp) (s2 := Sort.super sSProp).
    + exact hf.
    + exact hF.
    + apply normal_sort_eqb_refl.
    + exact (overlap_unit_normal hd wfΓ).
    + exact (overlap_prop_normal wfA).
    + change (deep_normal Σ (Γ ,, vass consistency_unit_binder (overlap_unit kn))
        (tApp (overlap_function_body kn) (tRel 0)) (overlap_unit_form kn)
        (tSort sSProp) (nfSort sSProp) (Sort.super sSProp)).
      apply (overlap_beta_normal hd wfA).
      exact (type_Rel Σ _ 0 (vass consistency_unit_binder (overlap_unit kn)) wfA eq_refl).
  - reflexivity.
Qed.
End FiniteBody.

Section NormalizationWitnesses.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn fn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context (hfn : declared_constant Σ fn (overlap_constant kn)).
Context {Γ : context} (wfΓ : wf_local Σ Γ).

Lemma overlap_mfix_normal :
  ∑ nds, normal_derivation Σ
    (nj_mfix Γ (fix_context [overlap_def kn]) [overlap_def kn] nds).
Proof.
  assert (wfF : wf_local Σ (Γ ,,, fix_context [overlap_def kn])).
  { change (wf_local Σ (Γ ,, vass ambiguity_binder (overlap_function_type kn))).
    constructor; [exact wfΓ|].
    exact (tt, existT _ (Sort.super sSProp)
      (overlap_function_sorting hd wfΓ, conj I eq_refl)). }
  exists (nfCons (nfMfix Relevant 0 (overlap_function_type_form kn)
    (overlap_function_body_form kn)) nfNil).
  eapply dn_mfix_cons with (s := Sort.super sSProp).
  - exact (deep_normal_boundary Σ _ _ _ _ _ _ (overlap_body_normal hd wfΓ)).
  - exact (overlap_body_normal hd wfF).
  - apply dn_mfix_nil.
Qed.

Theorem overlap_type_normal_form :
  ∑ nds,
    deep_type_whnf Σ Γ (overlap_application kn) (overlap_fix_form kn nds) sSProp.
Proof.
  destruct overlap_mfix_normal as [nds hm]. exists nds.
  eapply (fix_application_normal_form [overlap_def kn] 0 (overlap_def kn)
    consistency_unit_binder (overlap_unit kn) sSProp sSProp (Sort.super sSProp)
    (tConstruct (consistency_unit_ind kn) 0 []) (overlap_unit_form kn)
    (overlap_argument_form kn) nds).
  - exact wfΓ.
  - exact I.
  - reflexivity.
  - reflexivity.
  - exact (overlap_function_typing hfn wfΓ).
  - exact (overlap_function_sorting hd wfΓ).
  - exact (overlap_application_neutral hd).
  - exact hm.
  - apply dn_normal_irrel.
    + exact (overlap_argument_typing hd wfΓ).
    + exact (overlap_unit_normal hd wfΓ).
  - apply overlap_prop_normal. constructor; [exact wfΓ|].
    exact (tt, existT _ sSProp (overlap_unit_typing hd wfΓ, conj I eq_refl)).
Qed.
End NormalizationWitnesses.

Definition overlap_motive kn :=
  tProd consistency_unit_binder (overlap_application kn) (tSort sSProp).
Definition overlap_branch kn :=
  tLambda consistency_unit_binder (overlap_application kn) (overlap_unit kn).
Definition overlap_case kn :=
  tCase (consistency_unit_case kn (Sort.super sSProp))
    (consistency_unit_pred kn (overlap_motive kn))
    (tConstruct (consistency_unit_ind kn) 0 []) [mk_branch [] (overlap_branch kn)].

Section CaseRegression.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn fn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context (hfn : declared_constant Σ fn (overlap_constant kn)).

(** The former counterexample still reduces using the retained [nfFix]
    normalization. All typing and normalization witnesses are explicit. *)
Theorem irrelevant_case_fix_regression :
  whred1 Σ [] (overlap_case kn) (overlap_branch kn).
Proof.
  pose (wfΓ := (localenv_nil : wf_local Σ [])).
  destruct (overlap_type_normal_form hd hfn wfΓ) as [nds nf].
  pose proof (overlap_application_typing hd hfn wfΓ) as hA.
  assert (hj : lift_typing typing Σ []
    (j_vass_s consistency_unit_binder (overlap_application kn) sSProp)).
  { exact (tt, existT _ sSProp (hA, conj eq_refl eq_refl)). }
  assert (wfA : wf_local Σ [vass consistency_unit_binder (overlap_application kn)]).
  { constructor; [exact wfΓ|]. exact (tt, existT _ sSProp (hA, conj I eq_refl)). }
  pose proof (type_Sort Σ _ sSProp wfA I) as hProp.
  assert (hP : typing Σ [] (overlap_motive kn) (tSort (Sort.super sSProp))).
  { exact (type_Prod Σ [] consistency_unit_binder _ _ sSProp (Sort.super sSProp) hj hProp). }
  assert (hb : typing Σ [] (overlap_branch kn) (overlap_motive kn)).
  { apply type_Lambda.
    - exact (tt, existT _ sSProp (hA, conj I eq_refl)).
    - exact (overlap_unit_typing hd wfA). }
  assert (nProp : deep_type Σ [vass consistency_unit_binder (overlap_application kn)]
    (tSort sSProp) (nfSort sSProp) (Sort.super sSProp)).
  { eapply dn_type_red.
    - apply dn_red_type; [exact hProp|apply dn_red_refl|apply dn_whnf_sort|].
      exact (cumul_Refl typing Σ _ Conv _ _ hProp).
    - exact (dn_type_sort Σ _ _ _ hProp (normal_sort_eqb_refl _ _)). }
  assert (nfA : deep_type Σ [] (overlap_application kn) (overlap_fix_form kn nds) sSProp).
  { eapply dn_type_red; [|exact nf].
    apply dn_red_type; [exact hA|apply dn_red_refl| |].
    - apply dn_whnf_ne. exact (overlap_application_neutral hd).
    - now apply cumul_Refl. }
  pose (nfP := nfProd Irrelevant (overlap_fix_form kn nds) (nfSort sSProp)).
  assert (nPf : deep_type_whnf Σ [] (overlap_motive kn) nfP (Sort.super sSProp)).
  { exact (dn_type_prod Σ [] consistency_unit_binder _ _ sSProp (Sort.super sSProp)
      (Sort.super sSProp) _ _ hP (normal_sort_eqb_refl _ _) nfA nProp). }
  pose (d := consistency_unit_data hd wfΓ (overlap_motive kn) (Sort.super sSProp)
    (overlap_branch kn) hP hb).
  pose proof (consistency_unit_guard_reduction hd wfΓ _ _ hP
    (dn_whnf_prod Σ [] consistency_unit_binder _ _)) as r.
  assert (hl : deep_type Σ (ic_context d) (ic_left d) nfP (ic_sort d)).
  { rw /d consistency_unit_data_left. eapply dn_type_red; [exact r|exact nPf]. }
  assert (hr : deep_type Σ (ic_context d) (ic_right d) nfP (ic_sort d)).
  { rw /d consistency_unit_data_right. eapply dn_type_red; [exact r|exact nPf]. }
  pose proof (dn_iota_irrel Σ [] _ _ _ _ d _ _ hl hr
    (normal_form_eqb_refl Σ nfP)) as step.
  change (whred1 Σ [] (overlap_case kn)
    (subst0 [] (subst0 [] (overlap_branch kn)))) in step.
  rw !subst_empty in step. exact step.
Qed.
End CaseRegression.
