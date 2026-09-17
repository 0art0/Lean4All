(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICWeakeningTyp PCUICWfUniverses PCUICClosedTyp
  PCUICNormalCaseConversionTests PCUICNormalInjectivity PCUICNormalSound
  PCUICNormalReduction PCUICNormal PCUICNormalFormEquality PCUICAlgoConvHybridCase
  PCUICNormalDet.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
(** Use a constant-motive match on [ProofUnit] to separate conflicting deep
   forms by constructor injectivity. These lemmas require that distinguished
   declaration; [PCUICCaseDiscriminator] develops the construction for an
   arbitrary irrelevant singleton scrutinee. Longer notes:
   [proof-commentary.md#pcuicnormalcaseconsistency]. *)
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
  intros. eapply deep_type_unique; eassumption.
Qed.

(** Any [A] embeds in the inhabited type [A -> Prop]: its inhabitant
    returns [ProofUnit]. Thus no inhabitant of [A] is required. The sort
    annotations of the two normalization derivations may differ. *)
Theorem deep_type_unique_with_unit (hInj : DeepTypeCtorInjStatement Σ)
    A n n' s s' :
  deep_type Σ Γ A n s -> deep_type Σ Γ A n' s' ->
  normal_form_eqb Σ n n' = true.
Proof.
  intros. eapply deep_type_unique; eassumption.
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
  - exact (deep_type_unique hl hl').1.
  - exact (deep_type_unique hr hr').1.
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
