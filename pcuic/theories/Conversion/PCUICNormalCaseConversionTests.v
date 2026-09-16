(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICEquality
  PCUICWeakeningTyp PCUICWfUniverses PCUICAlgoConvSound
  PCUICNormalCaseRelevance PCUICNormalConversionTests PCUICNormalSound
  PCUICNormalReduction PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** A nullary singleton in the proof-irrelevant universe. The surrounding
    environment is required to declare this ordinary inductive. *)
Definition consistency_unit_ctor : constructor_body :=
  {| cstr_name := "proof_tt"; cstr_args := []; cstr_indices := [];
     cstr_type := tRel 0; cstr_arity := 0 |}.
Definition consistency_unit_body : one_inductive_body :=
  {| ind_name := "ProofUnit"; ind_indices := []; ind_sort := sProp;
     ind_type := tSort sProp; ind_kelim := IntoAny;
     ind_ctors := [consistency_unit_ctor]; ind_projs := [];
     ind_relevance := Irrelevant |}.
Definition consistency_unit_decl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_params := [];
     ind_bodies := [consistency_unit_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.
Definition consistency_unit_ind kn : inductive :=
  {| inductive_mind := kn; inductive_ind := 0 |}.
Definition consistency_unit_binder : aname :=
  {| binder_name := nNamed "ProofUnit"; binder_relevance := Irrelevant |}.
Definition consistency_unit_pred kn T :=
  mk_predicate [] []
    [vass consistency_unit_binder (tInd (consistency_unit_ind kn) [])] (lift0 1 T).
Definition consistency_unit_case kn (S : sort) :=
  mk_case_info (consistency_unit_ind kn) 0 (relevance_of_sort S).
Definition consistency_unit_guard kn T :=
  tApp (tLambda consistency_unit_binder (tInd (consistency_unit_ind kn) []) (lift0 1 T))
    (tConstruct (consistency_unit_ind kn) 0 []).

Section Singleton.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn : kername}.
Context (hd : declared_inductive Σ (consistency_unit_ind kn)
  consistency_unit_decl consistency_unit_body).
Context {Γ : context} (wfΓ : wf_local Σ Γ).

Local Lemma unit_sorted : typing Σ Γ (tInd (consistency_unit_ind kn) []) (tSort sProp).
Proof. exact (type_Ind Σ Γ _ [] _ _ wfΓ hd eq_refl). Qed.

Local Lemma unit_inhabited :
  typing Σ Γ (tConstruct (consistency_unit_ind kn) 0 []) (tInd (consistency_unit_ind kn) []).
Proof.
  refine (type_Construct Σ Γ _ 0 [] consistency_unit_decl consistency_unit_body
    consistency_unit_ctor wfΓ _ eq_refl).
  exact (conj hd eq_refl).
Qed.

Local Lemma unit_binder :
  lift_typing typing Σ Γ (j_vass consistency_unit_binder (tInd (consistency_unit_ind kn) [])).
Proof. exact (tt, existT _ sProp (unit_sorted, conj I eq_refl)). Qed.

Local Lemma unit_context :
  wf_local Σ (Γ ,, vass consistency_unit_binder (tInd (consistency_unit_ind kn) [])).
Proof. constructor; [exact wfΓ|exact unit_binder]. Qed.

Lemma consistency_unit_guard_typing T S (hT : typing Σ Γ T (tSort S)) :
  typing Σ Γ (consistency_unit_guard kn T) (tSort S) *
    cumulSpec0 typing Σ Γ Conv (consistency_unit_guard kn T) T (tSort S).
Proof.
  pose proof (weakening Σ Γ [vass consistency_unit_binder (tInd (consistency_unit_ind kn) [])]
    _ _ wfΣ unit_context hT) as hbody.
  change (typing Σ (Γ ,, vass consistency_unit_binder (tInd (consistency_unit_ind kn) []))
    (lift0 1 T) (tSort S)) in hbody.
  assert (hS : typing Σ (Γ ,, vass consistency_unit_binder (tInd (consistency_unit_ind kn) []))
    (tSort S) (tSort (Sort.super S))).
  { apply type_Sort; [exact unit_context|exact (typing_wf_sort wfΣ hT)]. }
  assert (hPi : typing Σ Γ
    (tProd consistency_unit_binder (tInd (consistency_unit_ind kn) []) (tSort S))
    (tSort (Sort.sort_of_product sProp (Sort.super S)))).
  { apply type_Prod; [|exact hS]. exact (tt, existT _ sProp (unit_sorted, conj eq_refl eq_refl)). }
  split.
  - exact (type_App Σ Γ _ consistency_unit_binder _ (tSort S) _ _ hPi
      (type_Lambda Σ Γ _ _ _ _ unit_binder hbody) unit_inhabited).
  - pose proof (cumul_beta typing Σ Γ Conv consistency_unit_binder
      (tInd (consistency_unit_ind kn) []) (lift0 1 T) (tConstruct (consistency_unit_ind kn) 0 [])
      (tSort S) (Sort.super S) unit_binder hbody hS unit_inhabited) as h.
    rewrite /subst1 (simpl_subst _ _ 0 0 (Nat.le_refl 0)) lift0_id in h. exact h.
Qed.

Definition consistency_unit_data T S b
    (hT : typing Σ Γ T (tSort S)) (hb : typing Σ Γ b T) :
  irrelevant_case_data Σ Γ (consistency_unit_case kn S) (consistency_unit_pred kn T)
    (tConstruct (consistency_unit_ind kn) 0 []) [mk_branch [] b].
Proof.
  pose proof (consistency_unit_guard_typing T S hT).1 as hg.
  pose proof (consistency_unit_guard_typing T S hT).2 as cg.
  assert (hbody : typing Σ (Γ ,, vass consistency_unit_binder (tInd (consistency_unit_ind kn) []))
    (lift0 1 T) (tSort S)).
  { exact (weakening Σ Γ [vass consistency_unit_binder (tInd (consistency_unit_ind kn) [])]
      _ _ wfΣ unit_context hT). }
  assert (hb' : typing Σ Γ b (consistency_unit_guard kn T)).
  { eapply type_Cumul; [exact hb|exact hg|now apply spec_sym_pb]. }
  assert (hs : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ (consistency_unit_case kn S) (consistency_unit_pred kn T) S
    consistency_unit_decl consistency_unit_body []
    [vass consistency_unit_binder (tInd (consistency_unit_ind kn) [])]).
  { constructor.
    - reflexivity.
    - split; [reflexivity|]. constructor; [reflexivity|constructor].
    - reflexivity.
    - exact unit_context.
    - reflexivity.
    - destruct S; reflexivity.
    - reflexivity.
    - constructor.
    - reflexivity.
    - reflexivity. }
  assert (hbr : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ (consistency_unit_case kn S) (consistency_unit_pred kn T) S
    consistency_unit_decl consistency_unit_body
    (tLambda consistency_unit_binder (tInd (consistency_unit_ind kn) []) (lift0 1 T))
    [mk_branch [] b]).
  { constructor.
    - constructor; constructor.
    - constructor; [|constructor]. split; [reflexivity|].
      change (wf_local Σ Γ * (typing Σ Γ b
        (tApp (lift0 0 (tLambda consistency_unit_binder
          (tInd (consistency_unit_ind kn) []) (lift0 1 T)))
          (tConstruct (consistency_unit_ind kn) 0 [])) *
        typing Σ Γ (tApp (lift0 0 (tLambda consistency_unit_binder
          (tInd (consistency_unit_ind kn) []) (lift0 1 T)))
          (tConstruct (consistency_unit_ind kn) 0 [])) (tSort S))).
      rewrite lift0_id.
      exact (wfΓ, (hb', hg)). }
  refine (@Build_irrelevant_case_data cf Σ Γ (consistency_unit_case kn S)
    (consistency_unit_pred kn T) (tConstruct (consistency_unit_ind kn) 0 [])
    [mk_branch [] b] consistency_unit_decl consistency_unit_body consistency_unit_ctor
    [] (mk_branch [] b) S hd (inductive_relevance_declared hd) _ unit_inhabited
    (existT _ sProp (unit_sorted, eq_refl)) eq_refl eq_refl _ wfΓ _ _).
  - intros []; reflexivity.
  - eapply type_Case; [exact hd|exact hbody|exact unit_inhabited|exact hs|exact hbr].
  - change (typing Σ Γ (lift0 0 (consistency_unit_guard kn T)) (tSort S)).
    now rewrite lift0_id.
  - change (typing Σ Γ (tApp (lift0 0 (tLambda consistency_unit_binder
      (tInd (consistency_unit_ind kn) []) (lift0 1 T)))
      (tConstruct (consistency_unit_ind kn) 0 [])) (tSort S)).
    now rewrite lift0_id.
Defined.

Lemma consistency_unit_guard_reduction T S (hT : typing Σ Γ T (tSort S)) :
  whnf Σ Γ T ->
  normal_derivation Σ (nj_red_type Γ (consistency_unit_guard kn T) T S).
Proof.
  intro wT. destruct (consistency_unit_guard_typing T S hT) as [hg cg].
  apply dn_red_type; [exact hg| |exact wT|exact cg].
  pose proof (dn_beta Σ Γ consistency_unit_binder (tInd (consistency_unit_ind kn) [])
    (lift0 1 T) (tConstruct (consistency_unit_ind kn) 0 [])) as step.
  rewrite /subst1 (simpl_subst _ _ 0 0 (Nat.le_refl 0)) lift0_id in step.
  eapply dn_red_step; [exact step|apply dn_red_refl].
Qed.

Lemma consistency_unit_data_left T S b hT hb :
  ic_left (consistency_unit_data T S b hT hb) = consistency_unit_guard kn T.
Proof.
  change (lift0 0 (consistency_unit_guard kn T) = consistency_unit_guard kn T).
  apply lift0_id.
Qed.

Lemma consistency_unit_data_right T S b hT hb :
  ic_right (consistency_unit_data T S b hT hb) = consistency_unit_guard kn T.
Proof.
  change (tApp (lift0 0 (tLambda consistency_unit_binder
    (tInd (consistency_unit_ind kn) []) (lift0 1 T)))
    (tConstruct (consistency_unit_ind kn) 0 []) = consistency_unit_guard kn T).
  now rewrite lift0_id.
Qed.

(** In a context containing [P : Prop] and [F : Prop -> Type lo], use the
    constant motive [forall _ : F P, Prop] and branch [fun _ : F P => P].
    Conversion of [F] preserves the compared annotations, so the test
    accepts even when their universe expressions differ syntactically. *)
Theorem irrelevant_case_conversion_regression_in (lo hi : Universe.t) f p :
  wf_sort Σ (sType lo) -> wf_sort Σ (sType hi) ->
  eq_sort Σ (sType lo) (sType hi) ->
  typing Σ Γ (tRel f) (ambiguity_family_type (sType lo)) ->
  typing Σ Γ (tRel p) (tSort sProp) ->
  whne Σ Γ (tRel f) -> whne Σ Γ (tRel p) ->
  let PS := Sort.sort_of_product (sType lo) (Sort.super sProp) in
  let T := ambiguity_type f p in
  let b := tLambda ambiguity_binder (tApp (tRel f) (tRel p)) (tRel (S p)) in
  whred1 Σ Γ (tCase (consistency_unit_case kn PS) (consistency_unit_pred kn T)
    (tConstruct (consistency_unit_ind kn) 0 []) [mk_branch [] b]) b.
Proof.
  intros wl wh le hf hp wf wp.
  pose (PS := Sort.sort_of_product (sType lo) (Sort.super sProp)).
  destruct (ambiguity_product_normal_forms wfΓ lo hi f p wl wh le hf hp wf wp)
    as [nl nh].
  pose proof (normal_derivation_type_sorting Σ _ nl) as hT.
  pose proof (deep_type_typing _ _ _ _ _
    (ambiguity_application_normal wfΓ f p (sType lo) wl hf hp wf wp)) as hApp.
  assert (hj : lift_typing typing Σ Γ
    (j_vass ambiguity_binder (tApp (tRel f) (tRel p)))).
  { exact (tt, existT _ (sType lo) (hApp, conj I eq_refl)). }
  assert (wfP : wf_local Σ (Γ ,, vass ambiguity_binder (tApp (tRel f) (tRel p))))
    by (constructor; [exact wfΓ|exact hj]).
  pose (b := tLambda ambiguity_binder (tApp (tRel f) (tRel p)) (tRel (S p))).
  assert (hb : typing Σ Γ b (ambiguity_type f p)).
  { apply type_Lambda; [exact hj|].
    exact (weakening Σ Γ [vass ambiguity_binder (tApp (tRel f) (tRel p))]
      _ _ wfΣ wfP hp). }
  pose (d := consistency_unit_data (ambiguity_type f p) PS b hT hb).
  assert (r : normal_derivation Σ
    (nj_red_type Γ (consistency_unit_guard kn (ambiguity_type f p))
      (ambiguity_type f p) PS)).
  { apply consistency_unit_guard_reduction; [exact hT|apply dn_whnf_prod]. }
  assert (hl : deep_type Σ (ic_context d) (ic_left d)
    (ambiguity_form f p (sType lo)) PS).
  { rewrite /d consistency_unit_data_left. eapply dn_type_red; [exact r|exact nl]. }
  assert (hr : deep_type Σ (ic_context d) (ic_right d)
    (ambiguity_form f p (sType hi)) PS).
  { rewrite /d consistency_unit_data_right. eapply dn_type_red; [exact r|exact nh]. }
  pose proof (dn_iota_irrel Σ Γ _ _ _ _ d _ _ hl hr
    (ambiguity_forms_equal Σ f p _ _ le)) as step.
  change (whred1 Σ Γ (tCase (consistency_unit_case kn PS)
    (consistency_unit_pred kn (ambiguity_type f p))
    (tConstruct (consistency_unit_ind kn) 0 []) [mk_branch [] b])
    (subst0 [] (subst0 [] b))) in step.
  rewrite !subst_empty in step. exact step.
Qed.
End Singleton.

(** Close the local typing and neutrality premises with the ordinary
    two-variable context [P : Prop, F : Prop -> Type lo]. Only the global
    singleton declaration and equal universe expressions remain. *)
Theorem irrelevant_case_conversion_regression
    {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn : kername}
    (hd : declared_inductive Σ (consistency_unit_ind kn)
      consistency_unit_decl consistency_unit_body) (lo hi : Universe.t) :
  wf_sort Σ (sType lo) -> wf_sort Σ (sType hi) ->
  eq_sort Σ (sType lo) (sType hi) ->
  let Γ := [vass ambiguity_binder (ambiguity_family_type (sType lo));
    vass ambiguity_binder (tSort sProp)] in
  let PS := Sort.sort_of_product (sType lo) (Sort.super sProp) in
  let T := ambiguity_type 0 1 in
  let b := tLambda ambiguity_binder (tApp (tRel 0) (tRel 1)) (tRel 2) in
  whred1 Σ Γ (tCase (consistency_unit_case kn PS) (consistency_unit_pred kn T)
    (tConstruct (consistency_unit_ind kn) 0 []) [mk_branch [] b]) b.
Proof.
  intros wl wh le.
  pose (ΓP := [vass ambiguity_binder (tSort sProp)]).
  assert (wfP : wf_local Σ ΓP).
  { constructor; [constructor|].
    exact (tt, existT _ (Sort.super sProp)
      (type_Sort Σ [] sProp localenv_nil I, conj I eq_refl)). }
  pose (ΓF := vass ambiguity_binder (ambiguity_family_type (sType lo)) :: ΓP).
  assert (wfF : wf_local Σ ΓF).
  { constructor; [exact wfP|].
    exact (tt, existT _ (Sort.sort_of_product (Sort.super sProp) (Sort.super (sType lo)))
      (ambiguity_family_sorted wfP (sType lo) wl, conj I eq_refl)). }
  assert (hf : typing Σ ΓF (tRel 0) (ambiguity_family_type (sType lo))).
  { exact (type_Rel Σ ΓF 0 (vass ambiguity_binder (ambiguity_family_type (sType lo)))
      wfF eq_refl). }
  assert (hp : typing Σ ΓF (tRel 1) (tSort sProp)).
  { exact (type_Rel Σ ΓF 1 (vass ambiguity_binder (tSort sProp)) wfF eq_refl). }
  eapply (irrelevant_case_conversion_regression_in hd wfF lo hi 0 1);
    [exact wl|exact wh|exact le|exact hf|exact hp| |];
    apply dn_whne_rel; reflexivity.
Qed.
