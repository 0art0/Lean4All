(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICWeakeningTyp PCUICWfUniverses PCUICClosedTyp
  PCUICNormalCaseConversionTests PCUICNormalInjectivity PCUICNormalSound
  PCUICNormalReduction PCUICNormal PCUICNormalFormEquality PCUICAlgoConvHybridCase.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
(** Constructor injectivity rules out unequal deep normal forms of the same
    type in an environment containing the ordinary [ProofUnit] declaration.
    The proof uses a constant-motive case as a type-level discriminator.
    It does not assume normalization or local test consistency.

    These are partial results towards [IrrelevantCaseTestConsistent]. The
    final lemmas still restrict the compared left types (or indices) to be
    identical. General index transport and removal of the distinguished
    singleton declaration remain open. *)
Section SingletonSeparation.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context {Γ : context} (wfΓ : wf_local Σ Γ).
Local Lemma consistency_unit_spec_data T S b hT hb :
  irrelevant_case_spec_data (consistency_unit_data hd wfΓ T S b hT hb) S.
Proof.
  let ht := eval hnf in (ic_case_typing (consistency_unit_data hd wfΓ T S b hT hb)) in
  lazymatch ht with
  | @type_Case _ _ _ _ _ _ _ _ _ _ _ _ ?hp _ ?hs ?hb =>
    constructor; [exact hp | exact hs | exact hb]
  end.
Qed.

Lemma consistency_unit_spec T S b (hT : typing Σ Γ T (tSort S)) (hb : typing Σ Γ b T) :
  cumulSpec0 typing Σ Γ Conv
    (tCase (consistency_unit_case kn S) (consistency_unit_pred kn T)
      (tConstruct (consistency_unit_ind kn) 0 []) [mk_branch [] b]) b T.
Proof.
  pose (d := consistency_unit_data hd wfΓ T S b hT hb).
  assert (hg : irrelevant_case_guard d).
  { unfold irrelevant_case_guard.
    rewrite /d consistency_unit_data_left consistency_unit_data_right.
    apply cumul_Refl. exact (consistency_unit_guard_typing hd wfΓ T S hT).1. }
  pose proof (hybrid_iota_irrel_spec_guard d S (consistency_unit_spec_data T S b hT hb) hg) as hc.
  assert (er : ic_reduct d = b).
  { unfold d, ic_reduct. cbn. rewrite ?lift0_id ?subst_empty. reflexivity. }
  rewrite er in hc.
  unfold case_result_type, case_predicate_term in hc.
  cbn in hc.
  eapply cumul_Cumul; [exact hc|exact hT|].
  exact (consistency_unit_guard_typing hd wfΓ T S hT).2.
Qed.

(** If [A] is inhabited, use the constant motive [A -> Type₁], with
    branch [fun _ => Prop], then apply the case to an inhabitant of [A].
    Unequal forms of [A] make this a neutral type, while declarative iota
    and beta equate it to [Prop]. Constructor injectivity forbids that. *)
Lemma deep_type_unique_inhabited_with_unit (hInj : DeepTypeCtorInjStatement Σ)
    A a n n' s s' :
  typing Σ Γ a A -> deep_type Σ Γ A n s -> deep_type Σ Γ A n' s' ->
  normal_form_eqb Σ n n' = true.
Proof.
  intros ha hn hn'.
  destruct (normal_form_eqb Σ n n') eqn:en; [reflexivity|].
  exfalso.
  pose proof (deep_type_typing _ _ _ _ _ hn) as hA.
  pose (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}).
  assert (hj : lift_typing typing Σ Γ (j_vass_s na A s)).
  { exact (tt, existT _ s (hA, conj eq_refl eq_refl)). }
  assert (hj' : lift_typing typing Σ Γ (j_vass na A)).
  { exact (tt, existT _ s (hA, conj I eq_refl)). }
  assert (wfA : wf_local Σ (Γ ,, vass na A)) by (constructor; assumption).
  pose (T := tProd na A (tSort (Sort.super sProp))).
  pose (S := Sort.sort_of_product s (Sort.super (Sort.super sProp))).
  assert (hs : typing Σ (Γ ,, vass na A) (tSort sProp) (tSort (Sort.super sProp)))
    by (apply type_Sort; [exact wfA|exact I]).
  assert (hss : typing Σ (Γ ,, vass na A)
      (tSort (Sort.super sProp)) (tSort (Sort.super (Sort.super sProp))))
    by (apply type_Sort; [exact wfA|now apply wf_sort_super]).
  assert (hT : typing Σ Γ T (tSort S)) by (exact (type_Prod Σ Γ na A _ _ _ hj hss)).
  pose (b := tLambda na A (tSort sProp)).
  assert (hb : typing Σ Γ b T) by (exact (type_Lambda Σ Γ na A _ _ hj' hs)).
  assert (ns : deep_type Σ (Γ ,, vass na A) (tSort (Sort.super sProp))
      (nfSort (Sort.super sProp)) (Sort.super (Sort.super sProp))).
  { eapply dn_type_red; [|now apply dn_type_sort].
    apply dn_red_type; [exact hss|apply dn_red_refl|apply dn_whnf_sort|now apply cumul_Refl]. }
  pose (nf := nfProd (relevance_of_sort s) n (nfSort (Sort.super sProp))).
  pose (nf' := nfProd (relevance_of_sort s) n' (nfSort (Sort.super sProp))).
  assert (nT : deep_type_whnf Σ Γ T nf S)
    by (eapply dn_type_prod; [exact hT|exact hn|exact ns]).
  assert (nT' : deep_type_whnf Σ Γ T nf' S)
    by (eapply dn_type_prod; [exact hT|exact hn'|exact ns]).
  pose (d := consistency_unit_data hd wfΓ T S b hT hb).
  pose proof (consistency_unit_guard_reduction hd wfΓ T S hT (dn_whnf_prod Σ Γ na A _)) as red.
  assert (nl : deep_type Σ (ic_context d) (ic_left d) nf S).
  { rewrite /d consistency_unit_data_left. eapply dn_type_red; [exact red|exact nT]. }
  assert (nr : deep_type Σ (ic_context d) (ic_right d) nf' S).
  { rewrite /d consistency_unit_data_right. eapply dn_type_red; [exact red|exact nT']. }
  assert (ne : normal_form_eqb Σ nf nf' = false).
  { unfold nf, nf'. cbn [normal_form_eqb]. rewrite en andb_false_r. reflexivity. }
  pose (tm := tCase (consistency_unit_case kn S) (consistency_unit_pred kn T)
    (tConstruct (consistency_unit_ind kn) 0 []) [mk_branch [] b]).
  assert (wn : whne Σ Γ tm) by (exact (dn_whne_case_irrel Σ Γ _ _ _ _ d _ _ nl nr ne)).
  pose proof (consistency_unit_spec T S b hT hb) as cs.
  assert (ht : typing Σ Γ tm T).
  { eapply type_Cumul; [exact (ic_case_typing d)|exact hT|].
    exact (consistency_unit_guard_typing hd wfΓ T S hT).2. }
  assert (happ : typing Σ Γ (tApp tm a) (tSort (Sort.super sProp)))
    by (exact (type_App Σ Γ tm na A _ S a hT ht ha)).
  assert (wapp : whne Σ Γ (tApp tm a)) by (apply dn_whne_app; [exact wn|reflexivity]).
  assert (ce : cumulSpec0 typing Σ Γ Conv (tApp tm a) (tSort sProp)
      (tSort (Sort.super sProp))).
  { eapply cumul_Trans; [exact (typing_closed_context ha)| |].
    - exact (cumul_App typing Σ Γ Conv tm b a a na A _ S hT cs
        (cumul_Refl typing Σ Γ Conv _ _ ha)).
    - exact (cumul_beta typing Σ Γ Conv na A (tSort sProp) a
        (tSort (Sort.super sProp)) (Sort.super (Sort.super sProp)) hj' hs hss ha). }
  pose proof (hInj Γ Conv (tSort sProp) (tApp tm a)
    (Sort.super sProp) (Sort.super sProp) (Sort.super sProp)
    (dn_whnf_sort Σ Γ sProp) (dn_whnf_ne Σ Γ _ wapp)
    (type_Sort Σ Γ sProp wfΓ I) happ (cumul_Sym typing Σ Γ Conv _ _ _ ce)) as ag.
  dependent destruction ag.
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - now eapply deep_whne_not_sort.
Qed.

(** Any [A] embeds in the inhabited type [A -> Prop]: its inhabitant
    returns [ProofUnit]. Thus no inhabitant of [A] is required. The sort
    annotations of the two normalization derivations may differ. *)
Theorem deep_type_unique_with_unit (hInj : DeepTypeCtorInjStatement Σ)
    A n n' s s' :
  deep_type Σ Γ A n s -> deep_type Σ Γ A n' s' ->
  normal_form_eqb Σ n n' = true.
Proof.
  intros hn hn'.
  pose proof (deep_type_typing _ _ _ _ _ hn) as hA.
  pose (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}).
  assert (hj : lift_typing typing Σ Γ (j_vass_s na A s)).
  { exact (tt, existT _ s (hA, conj eq_refl eq_refl)). }
  assert (hj' : lift_typing typing Σ Γ (j_vass na A)).
  { exact (tt, existT _ s (hA, conj I eq_refl)). }
  assert (wfA : wf_local Σ (Γ ,, vass na A)) by (constructor; assumption).
  pose (T := tProd na A (tSort sProp)).
  pose (S := Sort.sort_of_product s (Sort.super sProp)).
  assert (hs : typing Σ (Γ ,, vass na A) (tSort sProp) (tSort (Sort.super sProp)))
    by (apply type_Sort; [exact wfA|exact I]).
  assert (hT : typing Σ Γ T (tSort S)) by (exact (type_Prod Σ Γ na A _ _ _ hj hs)).
  pose (b := tLambda na A (tInd (consistency_unit_ind kn) [])).
  assert (hb : typing Σ Γ b T).
  { apply type_Lambda; [exact hj'|]. exact (type_Ind Σ _ _ [] _ _ wfA hd eq_refl). }
  assert (ns : deep_type Σ (Γ ,, vass na A) (tSort sProp)
      (nfSort sProp) (Sort.super sProp)).
  { eapply dn_type_red; [|now apply dn_type_sort].
    apply dn_red_type; [exact hs|apply dn_red_refl|apply dn_whnf_sort|now apply cumul_Refl]. }
  pose (nf := nfProd (relevance_of_sort s) n (nfSort sProp)).
  pose (nf' := nfProd (relevance_of_sort s) n' (nfSort sProp)).
  assert (nT : deep_type_whnf Σ Γ T nf S)
    by (eapply dn_type_prod; [exact hT|exact hn|exact ns]).
  assert (nT' : deep_type_whnf Σ Γ T nf' S)
    by (eapply dn_type_prod; [exact hT|exact hn'|exact ns]).
  assert (r : normal_derivation Σ (nj_red_type Γ T T S)).
  { apply dn_red_type; [exact hT|apply dn_red_refl|apply dn_whnf_prod|now apply cumul_Refl]. }
  pose proof (deep_type_unique_inhabited_with_unit hInj T b nf nf' S S hb
    (dn_type_red Σ Γ T T nf S r nT) (dn_type_red Σ Γ T T nf' S r nT')) as e.
  unfold nf, nf' in e. cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e _]. now apply andb_true_iff in e as [_ e].
Qed.
End SingletonSeparation.



Section CaseConsistency.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context (hInj : DeepTypeCtorInjStatement Σ).

(** No choice of sorting or normalization witnesses changes the test when
    the instantiated left type is fixed. The right type and branch context
    are already fixed by the declaration and case syntax. *)
Theorem irrelevant_case_test_consistent_same_left Γ ci p c brs
    (d d' : irrelevant_case_data Σ Γ ci p c brs) nl nr nl' nr' :
  ic_left d = ic_left d' ->
  deep_type Σ (ic_context d) (ic_left d) nl (ic_sort d) ->
  deep_type Σ (ic_context d) (ic_right d) nr (ic_sort d) ->
  deep_type Σ (ic_context d') (ic_left d') nl' (ic_sort d') ->
  deep_type Σ (ic_context d') (ic_right d') nr' (ic_sort d') ->
  normal_form_eqb Σ nl nr = normal_form_eqb Σ nl' nr'.
Proof.
  intros el hl hr hl' hr'.
  pose proof (irrelevant_case_context_unique d d') as ec.
  pose proof (irrelevant_case_right_unique d d') as er.
  rewrite -ec -el in hl'. rewrite -ec -er in hr'.
  apply normal_form_eqb_compat.
  - exact (deep_type_unique_with_unit hd (ic_context_wf d) hInj _ _ _ _ _ hl hl').
  - exact (deep_type_unique_with_unit hd (ic_context_wf d) hInj _ _ _ _ _ hr hr').
Qed.

Corollary irrelevant_case_test_consistent_same_indices Γ ci p c brs
    (d d' : irrelevant_case_data Σ Γ ci p c brs) nl nr nl' nr' :
  ic_indices d = ic_indices d' ->
  deep_type Σ (ic_context d) (ic_left d) nl (ic_sort d) ->
  deep_type Σ (ic_context d) (ic_right d) nr (ic_sort d) ->
  deep_type Σ (ic_context d') (ic_left d') nl' (ic_sort d') ->
  deep_type Σ (ic_context d') (ic_right d') nr' (ic_sort d') ->
  normal_form_eqb Σ nl nr = normal_form_eqb Σ nl' nr'.
Proof.
  intro ei. apply irrelevant_case_test_consistent_same_left.
  now apply irrelevant_case_left_unique.
Qed.
End CaseConsistency.
