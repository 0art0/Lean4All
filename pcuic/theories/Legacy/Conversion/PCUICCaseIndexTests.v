(* Distributed under the terms of the MIT license. *)
(** Case congruence compares the full parameter-and-index argument list.
    This regression uses an ordinary empty family indexed by a type. It
    constructs case congruence when the indices are convertible and rejects
    the old unchecked [Prop] / [Prop -> Prop] predicate pair at the family's
    index type. Property 1 is the only metatheory hypothesis in the negative
    test; endpoint typing and binary normalization are not assumed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICWfUniverses
  PCUICUnivSubst PCUICCumulTypingCore.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalInjectivity.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module CaseIndexTests.

Definition idx_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition idx_sort := Sort.super sSProp.
Definition idx_family_body : one_inductive_body :=
  {| ind_name := "IndexTest"; ind_indices := [vass idx_na (tSort idx_sort)];
     ind_sort := idx_sort; ind_type := tProd idx_na (tSort idx_sort) (tSort idx_sort);
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition idx_family_decl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_params := [];
     ind_bodies := [idx_family_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition idx_ind kn := mkInd kn 0.
Definition idx_pred kn X := mk_predicate [] [X] []
  (ind_predicate_context (idx_ind kn) idx_family_decl idx_family_body) (tSort sSProp).
Definition idx_case kn := mk_case_info (idx_ind kn) 0 Relevant.
Definition idx_other := tProd idx_na (tSort sSProp) (tSort sSProp).

Section IndexedCases.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {kn : kername}.
Context (hd : declared_inductive Σ (idx_ind kn) idx_family_decl idx_family_body).

Local Lemma idx_context Γ A s (hw : wf_local Σ Γ) (hA : typing Σ Γ A (tSort s))
    (hr : relevance_of_sort s = Relevant) : wf_local Σ (Γ ,, vass idx_na A).
Proof.
  constructor; [exact hw|]. exact (tt, (s; (hA, conj I hr))).
Qed.

Local Lemma idx_family_sorted Γ (hw : wf_local Σ Γ) X :
  typing Σ Γ X (tSort idx_sort) ->
  typing Σ Γ (tApp (tInd (idx_ind kn) []) X) (tSort idx_sort).
Proof.
  intro hx.
  assert (hU : typing Σ Γ (tSort idx_sort) (tSort (Sort.super idx_sort)))
    by (apply type_Sort; [exact hw|now apply wf_sort_super]).
  assert (hw' : wf_local Σ (Γ ,, vass idx_na (tSort idx_sort)))
    by exact (idx_context _ _ _ hw hU eq_refl).
  eapply (type_App Σ Γ _ idx_na (tSort idx_sort) (tSort idx_sort)
    (Sort.sort_of_product (Sort.super idx_sort) (Sort.super idx_sort)) X).
  - apply type_Prod; [|apply type_Sort; [exact hw'|now apply wf_sort_super]].
    exact (tt, (Sort.super idx_sort; (hU, conj eq_refl eq_refl))).
  - pose proof (hi := type_Ind Σ Γ (idx_ind kn) [] idx_family_decl idx_family_body hw hd eq_refl).
    rw (closedu_subst_instance [] (ind_type idx_family_body) eq_refl) in hi. exact hi.
  - exact hx.
Qed.

Local Lemma idx_pred_context Γ (hw : wf_local Σ Γ) X :
  wf_local Σ (Γ ,,, case_predicate_context (idx_ind kn) idx_family_decl idx_family_body (idx_pred kn X)).
Proof.
  cbv [case_predicate_context case_predicate_context_gen pre_case_predicate_context_gen
    inst_case_context ind_predicate_context expand_lets_ctx expand_lets_k_ctx
    idx_pred idx_family_decl idx_family_body].
  cbn. rw !lift0_context !subst0_context.
  cbv [set_binder_name map_decl decl_type decl_name decl_body vass].

  change (wf_local Σ ((Γ ,, vass idx_na ((tSort idx_sort)@[[]])) ,,
    vass {| binder_name := nNamed "IndexTest"; binder_relevance := Relevant |}
      (tApp (tInd (idx_ind kn) []) (tRel 0)))).
  rw (closedu_subst_instance [] (tSort idx_sort) eq_refl).
  assert (hU : typing Σ Γ (tSort idx_sort) (tSort (Sort.super idx_sort)))
    by (apply type_Sort; [exact hw|now apply wf_sort_super]).
  pose proof (hw' := idx_context _ _ _ hw hU eq_refl).
  pose proof (hX := type_Rel Σ _ 0 (vass idx_na (tSort idx_sort)) hw' eq_refl).
  pose proof (hF := idx_family_sorted _ hw' _ hX).
  constructor; [exact hw'|]. exact (tt, (idx_sort; (hF, conj I eq_refl))).
Qed.

Local Lemma idx_side Γ (hw : wf_local Σ Γ) X
    (hx : typing Σ Γ X (tSort idx_sort)) :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ (idx_case kn)
    (idx_pred kn X) idx_sort idx_family_decl idx_family_body [X]
    (case_predicate_context (idx_ind kn) idx_family_decl idx_family_body (idx_pred kn X)).
Proof.
  constructor.
  - reflexivity.
  - split; [reflexivity|]. repeat constructor.
  - reflexivity.
  - exact (idx_pred_context Γ hw X).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (ctx_inst (typing Σ) Γ [X] [vass idx_na ((tSort idx_sort)@[[]])]).
    rw (closedu_subst_instance [] (tSort idx_sort) eq_refl).
    constructor; [exact hx|constructor].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Local Lemma idx_inst_context X :
  inst_case_predicate_context (idx_pred kn X) =
  case_predicate_context (idx_ind kn) idx_family_decl idx_family_body (idx_pred kn X).
Proof.
  cbv [inst_case_predicate_context case_predicate_context case_predicate_context_gen
    pre_case_predicate_context_gen idx_pred idx_family_decl idx_family_body
    ind_predicate_context expand_lets_ctx expand_lets_k_ctx].
  cbn. rw !lift0_context !subst0_context.
  cbv [inst_case_context]. cbn. rw !subst0_context.
  reflexivity.
Qed.

(** Both parameter and index positions are compared at explicit types. *)
Lemma case_indices_congruence Γ (hw : wf_local Σ Γ) X Y c
    (hX : typing Σ Γ X (tSort idx_sort))
    (hY : typing Σ Γ Y (tSort idx_sort))
    (hXY : cumulSpec0 typing Σ Γ Conv X Y (tSort idx_sort))
    (hc : typing Σ Γ c (tApp (tInd (idx_ind kn) []) X)) :
  cumulSpec0 typing Σ Γ Conv
    (tCase (idx_case kn) (idx_pred kn X) c [])
    (tCase (idx_case kn) (idx_pred kn Y) c [])
    (mkApps (it_mkLambda_or_LetIn
      (case_predicate_context (idx_ind kn) idx_family_decl idx_family_body (idx_pred kn X))
      (tSort sSProp)) [X; c]).
Proof.
  refine (@cumul_Case cf typing Σ Γ Conv (idx_case kn) (idx_pred kn X)
    (idx_pred kn Y) idx_sort idx_sort c c [] [] []
    [X] [Y] idx_family_decl idx_family_body _ _ _ _ _ _ _ _ _ _).
  - exact hd.
  - apply type_Sort; [exact (idx_pred_context Γ hw X)|exact I].
  - exact (idx_side Γ hw X hX).
  - constructor; constructor.
  - apply type_Sort; [exact (idx_pred_context Γ hw Y)|exact I].
  - exact (idx_side Γ hw Y hY).
  - constructor; constructor.
  - split.
    { (* the walk down the declared telescope: one index, at its declared
         type, and nothing left over *)
      cbv [idx_family_decl idx_family_body idx_pred].
      cbn. cbv [map_decl]. cbn.
      rw (Universes.closedu_subst_instance_level_expr [] LevelExpr.type1 eq_refl).
      apply cumul_ctx_inst_ass; [exact hXY|constructor]. }
    split; [constructor|]. split; [reflexivity|].
    apply cumul_Refl. apply type_Sort; [|exact I].
    rw idx_inst_context. exact (idx_pred_context Γ hw X).
  - exact (@cumul_Refl cf typing Σ Γ Conv _ _ hc).
  - constructor.
Qed.

Local Lemma idx_prop_sorted Γ (hw : wf_local Σ Γ) :
  typing Σ Γ (tSort sSProp) (tSort idx_sort).
Proof. apply type_Sort; [exact hw|exact I]. Qed.

Local Lemma idx_other_sorted Γ (hw : wf_local Σ Γ) :
  typing Σ Γ idx_other (tSort idx_sort).
Proof.
  pose proof (hX := idx_prop_sorted Γ hw).
  pose proof (hw' := idx_context _ _ _ hw hX eq_refl).
  pose proof (hY := idx_prop_sorted _ hw').
  pose proof (hp := type_Prod Σ Γ idx_na _ _ idx_sort idx_sort
    (tt, (idx_sort; (hX, conj eq_refl eq_refl))) hY).
  rw sort_of_product_idem in hp. exact hp.
Qed.

(** A beta-convertible index remains admissible even when its syntax differs. *)
Definition idx_beta :=
  tApp (tLambda idx_na (tSort idx_sort) (tRel 0)) (tSort sSProp).

Lemma beta_index_conversion Γ (hw : wf_local Σ Γ) :
  typing Σ Γ idx_beta (tSort idx_sort) ×
  cumulSpec0 typing Σ Γ Conv (tSort sSProp) idx_beta (tSort idx_sort).
Proof.
  assert (hU : typing Σ Γ (tSort idx_sort) (tSort (Sort.super idx_sort)))
    by (apply type_Sort; [exact hw|now apply wf_sort_super]).
  pose proof (hj := (tt, (Sort.super idx_sort; (hU, conj I eq_refl)))
    : lift_typing typing Σ Γ (j_vass idx_na (tSort idx_sort))).
  pose proof (hw' := idx_context _ _ _ hw hU eq_refl).
  pose proof (hb := type_Rel Σ _ 0 (vass idx_na (tSort idx_sort)) hw' eq_refl).
  assert (hB : typing Σ (Γ ,, vass idx_na (tSort idx_sort))
    (tSort idx_sort) (tSort (Sort.super idx_sort)))
    by (apply type_Sort; [exact hw'|now apply wf_sort_super]).
  pose proof (ha := idx_prop_sorted Γ hw).
  split.
  - unfold idx_beta. eapply (type_App Σ Γ _ idx_na (tSort idx_sort) (tSort idx_sort)
      (Sort.sort_of_product (Sort.super idx_sort) (Sort.super idx_sort)) (tSort sSProp)).
    + apply type_Prod; [|exact hB].
      exact (tt, (Sort.super idx_sort; (hU, conj eq_refl eq_refl))).
    + apply type_Lambda; [exact hj|exact hb].
    + exact ha.
  - apply cumul_Sym. exact (cumul_beta typing Σ Γ Conv idx_na _ _ _ _ _ hj hb hB ha).
Qed.

Lemma case_indices_beta Γ (hw : wf_local Σ Γ) c
    (hc : typing Σ Γ c (tApp (tInd (idx_ind kn) []) (tSort sSProp))) :
  cumulSpec0 typing Σ Γ Conv
    (tCase (idx_case kn) (idx_pred kn (tSort sSProp)) c [])
    (tCase (idx_case kn) (idx_pred kn idx_beta) c [])
    (mkApps (it_mkLambda_or_LetIn
      (case_predicate_context (idx_ind kn) idx_family_decl idx_family_body
        (idx_pred kn (tSort sSProp))) (tSort sSProp)) [tSort sSProp; c]).
Proof.
  destruct (beta_index_conversion Γ hw) as [hy hxy].
  exact (case_indices_congruence Γ hw _ _ c (idx_prop_sorted Γ hw) hy hxy hc).
Qed.

Context (hInj : DeepTypeCtorInjStatement Σ).

(** Regression for the formerly unchecked change [Prop] -> [Prop -> Prop]. *)
Lemma incompatible_indices Γ (hw : wf_local Σ Γ) :
  cumulSpec0 typing Σ Γ Conv (tSort sSProp) idx_other (tSort idx_sort) -> False.
Proof.
  intro hxy.
  pose proof (hyx := @cumul_Sym cf typing Σ Γ Conv _ _ _ hxy).
  pose proof (ag := hInj Γ Conv _ _ idx_sort idx_sort idx_sort
    (dn_whnf_prod Σ Γ _ _ _) (dn_whnf_sort Σ Γ _)
    (idx_other_sorted Γ hw) (idx_prop_sorted Γ hw) hyx).
  destruct (deep_product_agreement_left ag) as [na [A [B [[[e _] _] _]]]].
  discriminate e.
Qed.

Lemma case_predicate_checks_indices Γ (hw : wf_local Σ Γ) :
  cumul_predicate (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_universe Σ Conv) Γ (idx_pred kn (tSort sSProp))
    (idx_pred kn idx_other)
    (List.rev ((ind_params idx_family_decl ,,, ind_indices idx_family_body)@[[]]))
    idx_sort -> False.
Proof.
  intros [hargs _].
  cbv [idx_family_decl idx_family_body idx_pred] in hargs.
  cbn in hargs. cbv [map_decl] in hargs. cbn in hargs.
  rw (Universes.closedu_subst_instance_level_expr [] LevelExpr.type1 eq_refl) in hargs.
  depelim hargs. eapply incompatible_indices; eassumption.
Qed.

End IndexedCases.
End CaseIndexTests.
