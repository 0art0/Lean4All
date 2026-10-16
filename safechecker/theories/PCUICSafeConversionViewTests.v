(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes BasicAst
  UnivConstraintType uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView.
Set Default Goal Selector "!".

Definition view_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition view_identity := tLambda view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0).
Definition view_beta := tApp view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) view_identity (tRel 0).
Definition view_zeta := tLetIn view_name Sort.type1
  (tRel 0) (tSort Sort.type0) (tRel 0) (tSort Sort.type0).

Fixpoint view_nested_lets (n : nat) : term :=
  match n with
  | 0 => tSort Sort.type0
  | S n => tLetIn view_name (Sort.super Sort.type1) (tSort Sort.type0)
      (tSort Sort.type1) (view_nested_lets n) (tSort Sort.type1)
  end.

Fixpoint view_nested_products (n : nat) (leaf : term) : term :=
  match n with
  | 0 => leaf
  | S n => tProd view_name Sort.type1 Sort.type1
      (tSort Sort.type0) (view_nested_products n leaf)
  end.

Fixpoint view_small_products (n index : nat) : term :=
  match n with
  | 0 => tRel index
  | S n => tProd view_name Sort.type0 Sort.type0 (tRel index)
      (view_small_products n (S index))
  end.

Definition view_duplicating_type_at (binder : aname) (index : nat) :=
  tLetIn view_name Sort.type1 (view_small_products 16 index) (tSort Sort.type0)
    (tProd binder Sort.type0 Sort.type0 (tRel 0) (tRel 1)) (tSort Sort.type0).

Definition view_duplicating_type binder := view_duplicating_type_at binder 0.

Section ComputationalViews.
Context {cf : checker_flags} {Σ : global_env_ext}.
Definition head_target Γ t := option_map (fun r => r.π1) (shallow_head_step (Σ := Σ) Γ t).
Example beta_head_target Γ : head_target Γ view_beta = Some (tRel 0).
Proof. reflexivity. Qed.

Example zeta_head_target Γ : head_target Γ view_zeta = Some (tRel 0).
Proof. reflexivity. Qed.

Example lambda_body_is_not_normalized Γ :
  head_target Γ (tLambda view_name Sort.type1 Sort.type1
    (tSort Sort.type0) (tSort Sort.type0) view_beta) = None.
Proof. reflexivity. Qed.

Example stuck_application_argument_is_not_normalized :
  head_target [] (tApp view_name Sort.type1 Sort.type1
    (tSort Sort.type0) (tSort Sort.type0) (tRel 0) view_beta) = None.
Proof. reflexivity. Qed.

Example step_inside_application_head Γ :
  head_target Γ (tApp view_name Sort.type1 Sort.type1
    (tSort Sort.type0) (tSort Sort.type0)
    (tLetIn view_name Sort.type1 view_identity (tSort Sort.type0)
      (tRel 0) (tSort Sort.type0)) (tRel 0)) = Some view_beta.
Proof. reflexivity. Qed.

Example step_inside_projection_scrutinee Γ p :
  head_target Γ (tProj p [] [] Sort.type0 view_zeta) =
    Some (tProj p [] [] Sort.type0 (tRel 0)).
Proof. reflexivity. Qed.

Example step_through_nested_spine Γ p :
  head_target Γ
    (tApp view_name Sort.type1 Sort.type1
      (tSort Sort.type0) (tSort Sort.type0)
      (tProj p [] [] Sort.type0 view_zeta) (tRel 0)) =
    Some (tApp view_name Sort.type1 Sort.type1
      (tSort Sort.type0) (tSort Sort.type0)
      (tProj p [] [] Sort.type0 (tRel 0)) (tRel 0)).
Proof. reflexivity. Qed.

Example local_definition_head_target :
  head_target [vdef view_name Sort.type1 (tSort Sort.type0) (tSort Sort.type1)]
    (tRel 0) = Some (tSort Sort.type0).
Proof. reflexivity. Qed.
End ComputationalViews.

Section FastBranches.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
(** An arbitrary backend stays unevaluated in these tests. *)
Context (normalize : normalization_function (Σ := Σ)).
Context {Γ : context} {A : term}.

Example identical_redex_skips_normalization {s}
    (ht hu : ∥ typing Σ Γ view_beta A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. apply isconv_term_view_reflexive. Qed.

Example sprop_proofs_skip_normalization {t u}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. apply isconv_term_view_proof. Qed.

Example beta_left_skips_normalization
    (ht : ∥ typing Σ Γ view_beta A ∥) (hu : ∥ typing Σ Γ (tRel 0) A ∥)
    (hAs : ∥ typing Σ Γ A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example unbounded_beta_left_skips_normalization
    (ht : ∥ typing Σ [vass view_name Sort.type1 (tSort Sort.type0)] view_beta A ∥)
    (hu : ∥ typing Σ [vass view_name Sort.type1 (tSort Sort.type0)] (tRel 0) A ∥)
    (hAs : ∥ typing Σ [vass view_name Sort.type1 (tSort Sort.type0)]
      A (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example twelve_zeta_steps_skip_normalization
    (ht : ∥ typing Σ [] (view_nested_lets 12) (tSort Sort.type1) ∥)
    (hu : ∥ typing Σ [] (tSort Sort.type0) (tSort Sort.type1) ∥)
    (hAs : ∥ typing Σ [] (tSort Sort.type1)
      (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example two_head_steps_skip_normalization
    (ht : ∥ typing Σ Γ
      (tLetIn view_name Sort.type1 view_beta (tSort Sort.type0)
        (tRel 0) (tSort Sort.type0)) A ∥)
    (hu : ∥ typing Σ Γ (tRel 0) A ∥)
    (hAs : ∥ typing Σ Γ A (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example beta_right_skips_normalization
    (ht : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) (tRel 0) A ∥)
    (hu : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) view_beta A ∥)
    (hAs : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example zeta_left_skips_normalization
    (ht : ∥ typing Σ Γ view_zeta A ∥) (hu : ∥ typing Σ Γ (tRel 0) A ∥)
    (hAs : ∥ typing Σ Γ A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End FastBranches.

Section SortComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥).
Example sort_comparison_uses_universe_constraints {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥)
    (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (equal : normal_sort_eqb Σ sl sr = true) :
  option_map (fun _ => true) (check_sort_conversion wfΣ hInj ht hu) = Some true.
Proof.
  revert equal. unfold check_sort_conversion.
  generalize (sort_conversion wfΣ hInj ht hu).
  generalize (normal_sort_eqb Σ sl sr).
  intros b certify equal. destruct b; [reflexivity|discriminate].
Qed.
Example sort_comparison_returns_the_universe_decision {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥) :
  conversion_answer (compare_sort_conversion wfΣ hInj ht hu) = normal_sort_eqb Σ sl sr.
Proof.
  unfold compare_sort_conversion.
  generalize (sort_conversion wfΣ hInj ht hu).
  generalize (sort_conversion_universe_agreement wfΣ hInj ht hu).
  generalize (normal_sort_eqb Σ sl sr).
  intros b certify_no certify_yes. destruct b; reflexivity.
Qed.
End SortComparison.

Section SortComparisonWithoutFallback.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : normalization_function (Σ := Σ)).

Example sort_heads_ignore_assigned_type_and_normalizer {Γ sl sr A s}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) =
  normal_sort_eqb Σ sl sr.
Proof.
  unfold isconv_term_view, isconv_term_view_using.
  destruct (eq_dec (tSort sl) (tSort sr)) as [same|different].
  - injection same as ->. cbn [conversion_answer]. symmetry. apply normal_sort_eqb_refl.
  - apply sort_comparison_returns_the_universe_decision.
Qed.
End SortComparisonWithoutFallback.

(** An environment whose only content is its universes. Two views read the
    environment: the congruence decides whether two equal sorts are equal
    MODULO the ambient constraints and whether each is well formed in them,
    and record eta looks the type's inductive up. An abstract environment
    leaves both stuck, so the examples that reach either one fix this. *)
Definition view_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty; declarations := [];
     retroknowledge := Retroknowledge.empty |}.

(** A propositional type that is neither a product nor a declared record, so
    that neither eta view claims the pair. *)
Definition view_prop_type := tInd
  {| inductive_mind := (MPfile [], "ViewProp"); inductive_ind := 0 |} [] [].

Section RelevanceViews.
Context {cf : checker_flags} {Σ : global_env_ext} {A : term}.
Example prop_proofs_do_not_use_irrelevance
    (hAs : ∥ typing view_env [] view_prop_type (tSort sProp) ∥) :
  conversion_viewc hAs (tRel 0) (tRel 1) = ViewDeep.
Proof. reflexivity. Qed.

Example sprop_view_uses_irrelevance
    (hAs : ∥ typing Σ [] A (tSort sSProp) ∥) :
  (match conversion_viewc hAs (tRel 0) (tRel 1) with
   | ViewProof _ => true
   | _ => false end) = true.
Proof. reflexivity. Qed.
End RelevanceViews.

(** * Descending views

    These tests pass an ARBITRARY normalizer, as the ones above do, so a
    [true] answer is a proof that no normal form was built. Before the
    congruence and eta views, every pair below reached the deep checker. *)

Definition view_other_name := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.

(** Two applications that differ only in a stored binder name. The congruence
    compares the annotations, and [cumul_App] asks of the names only that
    their relevances agree. *)
Definition view_app_left := tApp view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel 1).
Definition view_app_right := tApp view_other_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel 1).

(** Two products differing only in a stored binder name, and the sort they
    live at. *)
Definition view_prod_left := tProd view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0).
Definition view_prod_right := tProd view_other_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0).
Definition view_prod_sort :=
  tSort (Sort.sort_of_product Sort.type1 Sort.type1).

Definition view_duplicating_function (binder : aname) :=
  tLambda view_name Sort.type1 (Sort.super Sort.type1)
    (tSort Sort.type0) (tSort Sort.type1)
    (tLetIn view_name (Sort.super Sort.type1)
      (view_nested_products 16 (tSort Sort.type0)) (tSort Sort.type1)
      (tProd binder Sort.type1 Sort.type1 (tRel 0) (tRel 1))
      (tSort Sort.type1)).

Definition view_duplicating_function_type :=
  tProd view_name Sort.type1 (Sort.super Sort.type1)
    (tSort Sort.type0) (tSort Sort.type1).

Definition view_duplicating_function_sort :=
  Sort.sort_of_product Sort.type1 (Sort.super Sort.type1).
Definition view_function_alias_context :=
  [vdef view_name (Sort.super view_duplicating_function_sort)
    view_duplicating_function_type (tSort view_duplicating_function_sort)].

(** A context in which both are stuck: the head is a variable without a body,
    so no shallow step applies and the pair reaches the congruence. *)
Definition view_app_context : context :=
  [vass view_name Sort.type1
     (tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0));
   vass view_name Sort.type1 (tSort Sort.type0)].

(** The eta expansion of a variable, as the rule writes it. Both the domain
    and the codomain are closed, so the rule's lifts are the identity. *)
Definition view_eta_domain := tSort Sort.type0.
Definition view_eta_type := tProd view_name Sort.type1 Sort.type1
  view_eta_domain (tSort Sort.type0).

Definition view_higher_function_type :=
  tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_eta_type.

Definition view_nested_neutral_application binder :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_eta_type
      (tRel 0) (view_duplicating_type_at binder 1)) (tRel 1).

Definition view_higher_function_context :=
  [vass view_name Sort.type1 view_higher_function_type;
   vass view_name Sort.type1 (tSort Sort.type0)].
Definition view_eta_expanded := tLambda view_name Sort.type1 Sort.type1
  view_eta_domain (tSort Sort.type0)
  (tApp view_name Sort.type1 Sort.type1 (lift0 1 view_eta_domain)
    (lift 1 1 (tSort Sort.type0)) (lift0 1 (tRel 0)) (tRel 0)).

(** A projection of a constructor of the projection's own inductive. The field
    sits past the parameters, so the node selects [tRel 1] out of the
    constructor's arguments. *)
Definition view_record_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewRecord"); inductive_ind := 0 |}.
Definition view_projection : projection := mkProjection view_record_ind 1 0.
Definition view_proj_redex := tProj view_projection [] [tSort Sort.type0] Sort.type0
  (tConstruct view_record_ind 0 [] [tSort Sort.type0; tRel 1]).

(** Eta needs nothing of the environment: the branch is taken on the shape of
    the TYPE alone, and the two expansions meet after one beta step. *)
Section EtaBranch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Context (normalize : normalization_function (Σ := Σ)).

Example distinct_neutral_functions_do_not_eta :
  match eta_view (Σ := Σ) [] view_eta_type (tRel 0) (tRel 1) with
  | ViewDeep => true
  | _ => false
  end = true.
Proof. reflexivity. Qed.

(** The projection reduces to the field, which is the right-hand side, and the
    arbitrary [normalize] is never run. Nothing of the environment is needed:
    the inductive is matched against the projection's own, the field is
    selected by its index, and two empty instances compare equal. *)
Example projection_iota_skips_normalization {A}
    (ht : ∥ typing Σ view_app_context view_proj_redex A ∥)
    (hu : ∥ typing Σ view_app_context (tRel 1) A ∥)
    (hAs : ∥ typing Σ view_app_context A (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example projection_iota_in_application_head_skips_normalization
    (ht : ∥ typing Σ [vass view_name Sort.type1 (tSort Sort.type0)]
      (tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
        (tProj view_projection [] [view_eta_type] Sort.type1
          (tConstruct view_record_ind 0 [] [view_eta_type; view_identity]))
        (tRel 0)) (tSort Sort.type0) ∥)
    (hu : ∥ typing Σ [vass view_name Sort.type1 (tSort Sort.type0)]
      (tRel 0) (tSort Sort.type0) ∥)
    (hAs : ∥ typing Σ [vass view_name Sort.type1 (tSort Sort.type0)]
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** At a product type, a variable against its own eta expansion. The view
    expands both sides under the binder, the right expansion's application is
    a redex, and after it the two sides are identical, so the arbitrary
    [normalize] is never run. *)
Example function_eta_skips_normalization
    (ht : ∥ typing Σ [vass view_name Sort.type1 view_eta_type] (tRel 0) view_eta_type ∥)
    (hu : ∥ typing Σ [vass view_name Sort.type1 view_eta_type]
      view_eta_expanded view_eta_type ∥)
    (hAs : ∥ typing Σ [vass view_name Sort.type1 view_eta_type]
      view_eta_type (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End EtaBranch.

(** A one-field record, declared by hand. Only the lookup, the constructor
    count, the eta flag and the projection list are read by the view, so the
    declaration need not be well formed; the typings are hypotheses, as in
    every example here. The field's sort is [sProp] so that instantiating it
    at the empty instance is syntactically itself. *)
Definition view_record_field_body : projection_body :=
  {| proj_name := "field"; proj_relevance := Relevant;
     proj_type := tSort Sort.type0; proj_sort := Sort.type1 |}.
Definition view_record_constructor : constructor_body :=
  {| cstr_name := "mk";
     cstr_args := [vass view_name Sort.type1 (tSort Sort.type0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tInd view_record_ind [] []);
     cstr_arity := 1 |}.
Definition view_record_body : one_inductive_body :=
  {| ind_name := "ViewRecord"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [view_record_constructor];
     ind_projs := [view_record_field_body]; ind_relevance := Relevant |}.

(** A one parameter inductive, for the argument walk. Only its parameter
    context is read, since the telescope of a saturated node is computed from
    it; the block declares no constructor. *)
Definition view_box_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewBox"); inductive_ind := 0 |}.
Definition view_box_body : one_inductive_body :=
  {| ind_name := "ViewBox"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition view_box_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1;
     ind_params := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_box_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** An inductive with two parameters whose SECOND type mentions the first, so
    that substituting two different first arguments leaves two different
    telescope tails. This is the case the one sided walk declined. *)
Definition view_dep_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewDep"); inductive_ind := 0 |}.
Definition view_dep_body : one_inductive_body :=
  {| ind_name := "ViewDep"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd view_name Sort.type0 Sort.type1 (tRel 0) (tSort Sort.type1));
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition view_dep_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2;
     ind_params := [vass view_name Sort.type0 (tRel 0);
                    vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_dep_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** An INDEXED inductive with no constructor, so that a predicate has indices
    to differ in and no branch to be typed. *)
Definition view_idx_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewIdx"); inductive_ind := 0 |}.
Definition view_idx_body : one_inductive_body :=
  {| ind_name := "ViewIdx";
     ind_indices := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition view_idx_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_params := [];
     ind_bodies := [view_idx_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** A one parameter inductive WITH a constructor, so that one match has both a
    parameter to differ in and a branch to walk. *)
Definition view_cell_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewCell"); inductive_ind := 0 |}.
Definition view_cell_constructor : constructor_body :=
  {| cstr_name := "cell";
     cstr_args := [vass view_name Sort.type1 (tRel 0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd view_name Sort.type1 Sort.type1 (tRel 0)
         (tInd view_cell_ind [] [tRel 1]));
     cstr_arity := 1 |}.
Definition view_cell_body : one_inductive_body :=
  {| ind_name := "ViewCell"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := [view_cell_constructor]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition view_cell_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1;
     ind_params := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_cell_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** A record WITH a parameter, so that a projection node carries a parameter
    list for the walk to compare. Eta holds of it: one constructor, no
    indices, and as many projections as the constructor has assumptions. *)
Definition view_par_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewParRecord"); inductive_ind := 0 |}.
Definition view_par_field_body : projection_body :=
  {| proj_name := "parfield"; proj_relevance := Relevant;
     proj_type := tRel 0; proj_sort := Sort.type0 |}.
Definition view_par_constructor : constructor_body :=
  {| cstr_name := "parmk";
     cstr_args := [vass view_name Sort.type0 (tRel 0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd view_name Sort.type0 Sort.type1 (tRel 0)
         (tInd view_par_ind [] [tRel 1]));
     cstr_arity := 1 |}.
Definition view_par_body : one_inductive_body :=
  {| ind_name := "ViewParRecord"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := [view_par_constructor];
     ind_projs := [view_par_field_body]; ind_relevance := Relevant |}.
Definition view_par_block : mutual_inductive_body :=
  {| ind_finite := BiFinite; ind_npars := 1;
     ind_params := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_par_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

Definition view_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := [(view_box_ind.(inductive_mind),
       InductiveDecl view_box_block);
       (view_dep_ind.(inductive_mind), InductiveDecl view_dep_block);
       (view_idx_ind.(inductive_mind), InductiveDecl view_idx_block);
       (view_record_ind.(inductive_mind),
       InductiveDecl {| ind_finite := BiFinite; ind_npars := 0; ind_params := [];
         ind_bodies := [view_record_body]; ind_universes := Monomorphic_ctx;
         ind_variance := None |});
       (view_cell_ind.(inductive_mind), InductiveDecl view_cell_block);
       (view_par_ind.(inductive_mind), InductiveDecl view_par_block)];
     retroknowledge := Retroknowledge.empty |}.

Definition view_record_type := tInd view_record_ind [] [].
Definition view_record_context : context :=
  [vass view_name Sort.type1 view_record_type].
(** The projection node exactly as the view builds it: at the declaration's
    parameter count, the type's instance and the type's parameters. *)
Definition view_record_proj (x : term) :=
  tProj (mkProjection view_record_ind 0 0) [] []
    (subst_instance [] view_record_field_body.(proj_sort)) x.
(** A record variable written out as its own eta expansion. *)
Definition view_record_value :=
  tConstruct view_record_ind 0 [] [view_record_proj (tRel 0)].

Section RecordBranch.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_record_env ∥) (hInj : ∥ Property1 view_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_record_env ∥).
Context (normalize : normalization_function (Σ := view_record_env)).

(** A record variable against its own expansion. The view descends into the
    one field, where the right side is a projection of a constructor, so the
    field reduces to the left side and the two meet. Eta for records, the
    projection's iota and reflexivity, with no normal form built. *)
Example record_eta_skips_normalization
    (ht : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context
      view_record_value view_record_type ∥)
    (hAs : ∥ typing view_record_env view_record_context
      view_record_type (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
(** Two saturated inductive nodes of the same block, whose one argument
    differs by a beta step. The view walks the declared telescope and compares
    the arguments at the parameter's own type, so the step settles the pair and
    the arbitrary [normalize] is never run. This is the case the ViewDeep
    measurement named. *)
Example inductive_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [view_beta]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tRel 0]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** The checker entry point performs the same descent after weak-head
    normalization.  Its backend is abstract, so this equation can compute only
    when congruence and the beta step settle the comparison. *)
Example normalized_view_descends_into_inductive_argument {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [view_beta]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tRel 0]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example normalized_view_iterates_head_steps_inside_argument
    (ht : ∥ typing view_record_env []
      (tInd view_box_ind [] [view_nested_lets 12]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env []
      (tInd view_box_ind [] [tSort Sort.type0]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env []
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** The argument grows during zeta reduction. It is selected before reduction
    from the inductive node's retained argument walk. *)
Example retained_inductive_argument_handles_growth
    (ht : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_name]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_other_name]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two saturated nodes of the same inductive whose arguments are distinct
    inductive types. The argument walk refutes that pair by the type former
    agreement, and the inverse of the walk carries the refutation back to the
    two nodes, so the arbitrary [normalize] is never run even though the
    answer is a rejection. *)
Example inductive_arguments_rejected_without_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_record_ind [] []]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_box_ind [] [tInd view_record_ind [] []]])
      (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ (tSort Sort.type1)
      (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_inductive_arguments_rejected_without_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_record_ind [] []]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_box_ind [] [tInd view_record_ind [] []]])
      (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ (tSort Sort.type1)
      (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_inductive_arguments_at_type_alias {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_record_ind [] []]) (tLetIn view_name (Sort.super (Sort.super Sort.type1))
        (tSort Sort.type1) (tSort (Sort.super Sort.type1))
        (tRel 0) (tSort (Sort.super Sort.type1))) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_box_ind [] [tInd view_record_ind [] []]])
      (tLetIn view_name (Sort.super (Sort.super Sort.type1))
        (tSort Sort.type1) (tSort (Sort.super Sort.type1))
        (tRel 0) (tSort (Sort.super Sort.type1))) ∥)
    (hAs : ∥ typing view_record_env Γ (tLetIn view_name (Sort.super (Sort.super Sort.type1))
        (tSort Sort.type1) (tSort (Sort.super Sort.type1))
        (tRel 0) (tSort (Sort.super Sort.type1)))
      (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

(** A step inside a match's scrutinee, which is what exposes its iota. The
    environment is read for the lookup and the relevance, so this example
    fixes one; the branches and the predicate are untouched. *)
Definition view_case_info : case_info :=
  {| ci_ind := view_box_ind; ci_npar := 1; ci_relevance := Relevant |}.
Definition view_case_predicate : predicate term :=
  {| pparams := [tSort Sort.type0]; pindices := []; psort := Sort.type1;
     puinst := []; pcontext := []; preturn := tSort Sort.type0 |}.
Example case_scrutinee_step :
  option_map (fun r => r.π1)
    (shallow_head_step (Σ := view_record_env) view_app_context
      (tCase view_case_info view_case_predicate view_beta [])) =
  Some (tCase view_case_info view_case_predicate (tRel 0) []).
Proof. reflexivity. Qed.

(** Two saturated constructor nodes of the same constructor, whose one
    argument differs by a beta step. At a record type this also exercises the
    eta gate: two constructors need no expansion, since the congruence
    compares their fields directly. *)
Example constructor_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [view_beta]) view_record_type ∥)
    (hu : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [tRel 0]) view_record_type ∥)
    (hAs : ∥ typing view_record_env Γ
      view_record_type (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two matches agreeing on predicate and branches, whose scrutinees are
    STUCK applications differing in one argument. The scrutinee step cannot
    help here, so the match congruence descends to the scrutinees and the
    application congruence descends from there to the argument, where a beta
    step settles it. Nothing is normalized. *)
Definition view_case_scrutinee (a : term) :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0)
    (tInd view_box_ind [] [tSort Sort.type0]) (tRel 0) a.
Example case_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee view_beta) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (tRel 0)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two projections of the same field whose scrutinees are stuck applications
    differing in one argument. The projection congruence walks the stored
    parameters, which this record has none of, and descends to the scrutinees;
    the application congruence takes it from there. *)
Definition view_record_scrutinee (a : term) :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_record_type
    (tRel 0) a.
Definition view_proj_node (c : term) :=
  tProj (mkProjection view_record_ind 0 0) [] [] Sort.type1 c.

(** The scrutinee's argument expands beyond the surrounding projection.
    Neutral comparison retains the scrutinee certificate rather than trying
    record eta on its common type. *)
Example retained_projection_handles_growing_argument
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_name 1))) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_other_name 1))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example retained_record_fields_handle_growth
    (ht : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tConstruct view_record_ind 0 [] [view_duplicating_type view_name])
      view_record_type ∥)
    (hu : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tConstruct view_record_ind 0 [] [view_duplicating_type view_other_name])
      view_record_type ∥)
    (hAs : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      view_record_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example projection_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee view_beta)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee (tRel 0))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two occurrences of one polymorphic constant at instances that are NOT
    syntactically equal but are identified by the ambient constraints. This is
    the only congruence whose instance comparison is the semantic one, so the
    environment has to carry a constraint for it to decide: syntactically
    equal instances would make the two terms equal and reflexivity would
    settle them before any view is consulted. *)
Definition view_level_a : Level.t := Level.level "viewa".
Definition view_level_b : Level.t := Level.level "viewb".
Definition view_univ_a : Universe.t := Universe.make (LevelExpr.make view_level_a).
Definition view_univ_b : Universe.t := Universe.make (LevelExpr.make view_level_b).
Definition view_const_kn : kername := (MPfile [], "ViewConstant").
Definition view_const_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b],
       constraints_of_list
         [(view_univ_a, ConstraintType.Eq, view_univ_b)]);
     declarations := [(view_const_kn,
       ConstantDecl {| cst_type := tSort Sort.type0; cst_body := None;
         cst_universes := Polymorphic_ctx ([nNamed "u"],
           UnivConstraintSet.empty);
         cst_relevance := Relevant |})];
     retroknowledge := Retroknowledge.empty |}.

(** The instance names differ, but the environment equates them. These
    declarations' argument telescopes do not mention the universe variable,
    so both instantiated telescopes remain literally equal. *)
Definition view_instance_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b],
       constraints_of_list [(view_univ_a, ConstraintType.Eq, view_univ_b)]);
     declarations :=
       [(view_box_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := Finite; ind_npars := 1;
              ind_params := view_box_block.(ind_params);
              ind_bodies := [view_box_body];
              ind_universes := Polymorphic_ctx ([nNamed "u"],
                UnivConstraintSet.empty); ind_variance := None |});
        (view_record_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := BiFinite; ind_npars := 0; ind_params := [];
              ind_bodies := [view_record_body];
              ind_universes := Polymorphic_ctx ([nNamed "u"],
                UnivConstraintSet.empty); ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.

Example inductive_instance_constraints_keep_congruence :
  match congruence_ind (Σ := view_instance_env) [] (tSort Sort.type1)
    view_box_ind [view_univ_a] [] view_box_ind [view_univ_b] [] with
  | ViewInd _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false
  end = true.
Proof. reflexivity. Qed.

Example constructor_instance_constraints_keep_congruence :
  match congruence_construct (Σ := view_instance_env) [] view_record_type
    view_record_ind 0 [view_univ_a] []
    view_record_ind 0 [view_univ_b] [] with
  | ViewConstruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false
  end = true.
Proof. reflexivity. Qed.

Example constant_congruence_skips_normalization
    (wfK : ∥ wf view_const_env ∥) (hInjK : ∥ Property1 view_const_env ∥)
    (hNormK : ∥ TypingCertificates.DeepNormalizationIn view_const_env ∥)
    (hComparisonK : ∥ DeclarativeComparisonInjectivity view_const_env ∥)
    (normalizeK : normalization_function (Σ := view_const_env)) {Γ}
    (ht : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_a])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_b])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_const_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfK hInjK hNormK hComparisonK normalizeK ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two blocks of definitions agreeing on every field but the bodies, whose
    one body differs by a beta step. The block's context is the same on both
    sides, so the walk compares the bodies and nothing else. *)
Definition view_fix_block (body : term) : mfixpoint :=
  [{| dname := view_name; dtype := tSort Sort.type0; dbody := body;
      rarg := 0; dsort := Sort.type1 |}].

Example fix_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tFix (view_fix_block view_beta) 0) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env Γ
      (tFix (view_fix_block (tRel 0)) 0) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example cofix_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tCoFix (view_fix_block view_beta) 0) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env Γ
      (tCoFix (view_fix_block (tRel 0)) 0) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** The fallback's success-only block adapters use the same traversals. *)
Example structural_fix_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tFix (view_fix_block view_beta) 0) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env Γ
      (tFix (view_fix_block (tRel 0)) 0) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize Γ _ _ _ _ ht hu hAs) = true.
Proof. reflexivity. Qed.

Example structural_cofix_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tCoFix (view_fix_block view_beta) 0) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env Γ
      (tCoFix (view_fix_block (tRel 0)) 0) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize Γ _ _ _ _ ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two lets whose DEFINITION differs, by a beta step, whose body MENTIONS the
    bound variable. The congruence compares the definition ONCE, where the
    zeta step the reduction view would otherwise take copies it into every
    occurrence and the comparison then meets it once per copy. *)
Definition view_let (definition : term) : term :=
  tLetIn view_name Sort.type1 definition (tSort Sort.type0)
    (tRel 0) (tSort Sort.type0).
Example letin_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_let view_beta) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_let (tRel 0)) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** A let whose body does NOT mention the bound variable is left to the step,
    which deletes the definition instead of comparing it. *)
Example unused_letin_takes_the_step
    (ht : ∥ typing view_record_env view_app_context
      (tLetIn view_name Sort.type1 view_beta (tSort Sort.type0)
        (tSort Sort.type0) (tSort Sort.type1)) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tLetIn view_name Sort.type1 (tRel 0) (tSort Sort.type0)
        (tSort Sort.type0) (tSort Sort.type1)) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two blocks whose declared TYPES differ, by a beta step, and whose bodies
    differ too. A body is checked under the block's own types, lifted, so the
    two blocks' CONTEXTS differ as well: the types' comparisons are what
    relates them, and each body is then read in the left block's context and
    at the left definition's type. The context is fixed here because the
    comparison's own type reduces to a variable, and the driver reads the
    context to know that a variable headed type does not reduce further. *)
Definition view_fix_typed_block (ty body : term) : mfixpoint :=
  [{| dname := view_name; dtype := ty; dbody := body;
      rarg := 0; dsort := Sort.type0 |}].

Example fix_type_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tFix (view_fix_typed_block view_beta view_beta) 0) view_beta ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tFix (view_fix_typed_block (tRel 0) (tRel 0)) 0) view_beta ∥)
    (hAs : ∥ typing view_record_env view_app_context
      view_beta (tSort Sort.type0) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example cofix_type_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCoFix (view_fix_typed_block view_beta view_beta) 0) view_beta ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCoFix (view_fix_typed_block (tRel 0) (tRel 0)) 0) view_beta ∥)
    (hAs : ∥ typing view_record_env view_app_context
      view_beta (tSort Sort.type0) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two saturated nodes of a DEPENDENT inductive whose first arguments differ
    by a beta step. The second parameter's type is the first argument, so the
    two substitutions leave different telescope tails and the walk has to carry
    the relation between them rather than ask for them to agree. *)
Example dependent_arguments_skip_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [view_beta; tRel 1]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [tRel 0; tRel 1]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two matches agreeing on the scrutinee, the predicate and the branch
    CONTEXTS, whose one branch body differs by a beta step. A branch's type
    reads its context and the predicate and not its body, so the walk compares
    the bodies where they stand. *)
Definition view_case_record_info : case_info :=
  {| ci_ind := view_record_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition view_case_record_predicate : predicate term :=
  {| pparams := []; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := []; preturn := tSort Sort.type0 |}.
Definition view_branch (body : term) : branch term :=
  {| bcontext := []; bbody := body |}.
Example branch_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two matches whose PREDICATES differ, in the one field a branch's type does
    not read: the indices. The walk over the parameters and indices compares
    them, and the right scrutinee is moved to the left's type along that walk,
    since the scrutinee's type carries the indices. *)
Definition view_idx_info : case_info :=
  {| ci_ind := view_idx_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition view_idx_pred (ix : term) : predicate term :=
  {| pparams := []; pindices := [ix]; psort := Sort.type1; puinst := [];
     pcontext := []; preturn := tSort Sort.type0 |}.
Example indices_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two matches whose predicates differ in their PARAMETERS and whose branch
    BODIES differ too. The branch types are related only because the return
    reads nothing of the predicate's context: the substituted return cannot
    see which spine was substituted, so the parameters' difference never
    leaves the spine. The predicate's context has the scrutinee in it, so the
    check on the return is not vacuous. *)
Definition view_cell_info : case_info :=
  {| ci_ind := view_cell_ind; ci_npar := 1; ci_relevance := Relevant |}.
Definition view_cell_pred (a : term) : predicate term :=
  {| pparams := [a]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_cell_ind [] [tRel 0])];
     preturn := tSort Sort.type0 |}.
Example frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two projections of the same field whose nodes carry distinct PARAMETERS.
    The agreement for a projection head carries the walk over those
    parameters, so the walk's refutation travels back to the two nodes. The
    comparison sits at a nonrecord inductive, which is positive; the record
    the projections observe is not, which is why the refutation is read at the
    whole observation rather than at its scrutinee. *)
Definition view_par_proj (pars : list term) (x : term) :=
  tProj (mkProjection view_par_ind 1 0) [] pars Sort.type0 x.
Definition view_boxed_record :=
  tInd view_box_ind [] [tInd view_record_ind [] []].

Example projection_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_par_proj [tInd view_record_ind [] []] (tRel 0))
      view_boxed_record ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
    (hAs : ∥ typing view_record_env view_app_context view_boxed_record
      (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_projection_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_par_proj [tInd view_record_ind [] []] (tRel 0))
      view_boxed_record ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
    (hAs : ∥ typing view_record_env view_app_context view_boxed_record
      (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

(** Two matches whose predicates' PARAMETERS are distinct inductive types.
    The parameter walk refutes that pair, and the predicate relation a
    convertible pair of matches has carries the walk, so the refutation
    travels back to the two matches. *)
Example case_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tInd view_record_ind [] []))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info
        (view_cell_pred (tInd view_box_ind [] [tInd view_record_ind [] []]))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_case_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tInd view_record_ind [] []))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info
        (view_cell_pred (tInd view_box_ind [] [tInd view_record_ind [] []]))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

Example structural_case_parameters_and_branches_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tInd view_record_ind [] []))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info
        (view_cell_pred (tInd view_box_ind [] [tInd view_record_ind [] []]))
        (tRel 0) [view_branch (tRel 1)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = false.
Proof. reflexivity. Qed.

(** The same, with a DEPENDENT return: the return READS the predicate's
    context, so nothing makes the two branch types the same term and they are
    related only through the relation between the two spines, which the
    injectivity the view assumes reads off the two constructor nodes' own
    conclusions. *)
Definition view_cell_dep_pred (a : term) : predicate term :=
  {| pparams := [a]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_cell_ind [] [tRel 0])];
     preturn := tInd view_cell_ind [] [tRel 0] |}.
Example dependent_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tInd view_cell_ind [] [tRel 0]) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two matches whose predicates differ in their PARAMETERS, by a beta step.
    The parameters build the predicate's CONTEXT, so the two contexts are no
    longer the same term: the walk over the parameters and indices relates
    them, the returns are compared in the left one, and the branches are
    asked to be the same list, since a branch's type reads the parameters
    too. *)
Definition view_box_info : case_info :=
  {| ci_ind := view_box_ind; ci_npar := 1; ci_relevance := Relevant |}.
Definition view_box_pred (a : term) : predicate term :=
  {| pparams := [a]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := []; preturn := tSort Sort.type0 |}.
Example frame_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two matches whose predicates differ in their RETURN, by a beta step. The
    return is the one field of a predicate that reaches a branch's type
    through the MOTIVE, so the two branch types are no longer the same term:
    the walk compares the returns in the predicate's own context and retypes
    the right branch's body at the left's type across that conversion. *)
Definition view_case_return_predicate (r : term) : predicate term :=
  {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
     pcontext := []; preturn := r |}.
Example return_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate view_beta)
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate (tRel 0))
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hAs : ∥ typing view_record_env view_app_context
      view_beta (tSort Sort.type0) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two STUCK record values do not expand: they convert exactly when their
    fields do, which is what one deep check on the pair decides, where
    expanding would spend one per field. *)
Example stuck_records_do_not_expand
    (hAs : ∥ typing view_record_env view_record_context
      view_record_type (tSort Sort.type1) ∥) :
  conversion_viewc hAs (tRel 0) (tRel 1) = ViewDeep.
Proof. reflexivity. Qed.
(** These cases remain stuck while their recursively compared components grow
    under zeta. An arbitrary backend must remain unevaluated. *)
Definition view_case_function_context : context :=
  [vass view_name Sort.type1
     (tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tInd view_box_ind [] [tSort Sort.type0]));
   vass view_name Sort.type1 (tSort Sort.type0)].

Example retained_case_scrutinee_handles_growth
    (ht : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_name 1)) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_other_name 1)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_function_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_case_parameter_context : context :=
  [vass view_name Sort.type1
     (tInd view_box_ind [] [view_duplicating_type view_name]);
   vass view_name Sort.type1 (tSort Sort.type0)].

Example retained_case_parameter_handles_growth
    (ht : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_other_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_parameter_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_case_body_context : context :=
  [vass view_name Sort.type1 (tInd view_cell_ind [] [tSort Sort.type0]);
   vass view_name Sort.type1 (tSort Sort.type0)].
Definition view_case_field_branch (body : term) : branch term :=
  {| bcontext := [vass view_name Sort.type1 (tRel 0)]; bbody := body |}.

Example retained_case_branch_handles_growth
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_case_function_type :=
  tProd view_name Sort.type1 Sort.type1
    (view_nested_products 16 (tSort Sort.type0))
    (view_nested_products 16 (tSort Sort.type0)).
Definition view_case_return_context : context :=
  [vass view_name Sort.type1 (tInd view_cell_ind [] [tSort Sort.type0]);
   vass view_name Sort.type1 view_case_function_type].
Definition view_case_growing_predicate binder : predicate term :=
  {| pparams := [tSort Sort.type0]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_cell_ind [] [tRel 0])];
     preturn := tLetIn view_name (Sort.super Sort.type1)
       (view_nested_products 16 (tSort Sort.type0)) (tSort Sort.type1)
       (tProd binder Sort.type1 Sort.type1 (tRel 0) (tRel 1)) (tSort Sort.type1) |}.

Example retained_case_return_handles_growth
    (ht : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hu : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_other_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hAs : ∥ typing view_record_env view_case_return_context
      view_case_function_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_recursive_domain := tInd view_cell_ind [] [tSort Sort.type0].
Definition view_fix_growth_type := tProd view_name Sort.type1 Sort.type1
  view_recursive_domain (tSort Sort.type0).
Definition view_fix_growth_block binder : mfixpoint :=
  [{| dname := view_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (view_duplicating_type_at binder 2) |}].

(** Eta produces a blocked recursive application. The block's body then grows
    under zeta, so its retained mfix premise is needed for descent. *)
Example retained_fix_body_handles_growth
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_name) 0) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_other_name) 0) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_fix_argument_context : context :=
  [vass view_name Sort.type1
     (tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_recursive_domain);
   vass view_name Sort.type1 (tSort Sort.type0)].
Definition view_fix_constant_block : mfixpoint :=
  [{| dname := view_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (tRel 3) |}].
Definition view_fix_growing_argument binder :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_recursive_domain
    (tRel 0) (view_duplicating_type_at binder 1).
Definition view_fix_applied binder :=
  tApp view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
    (tFix view_fix_constant_block 0) (view_fix_growing_argument binder).

Example retained_fix_spine_argument_handles_growth
    (ht : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_name) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_other_name) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_fix_argument_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Exercise the tail of the retained mfix walk and a nonzero selected index.
    The first definition is identical; only the second body needs reduction. *)
Definition view_mutual_fix_block binder : mfixpoint :=
  [{| dname := view_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (tRel 3) |};
   {| dname := view_other_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (view_duplicating_type_at binder 3) |}].

Example retained_mutual_fix_second_body_skips_normalization
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_name) 1) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_other_name) 1) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Parameters and branch bodies change together. Both sides contain redexes,
    and the branch type includes a motive application that must be exposed. *)
Example retained_case_parameter_and_branch_reduce_together
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

End RecordBranch.

(** A record whose second field has the first field as its type. Comparing a
    value with its eta expansion must move that dependent type across the
    comparison of the first projections. *)
Definition view_dependent_record_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewDependentRecord"); inductive_ind := 0 |}.
Definition view_dependent_record_projection0 (c : term) : term :=
  tProj (mkProjection view_dependent_record_ind 0 0) [] [] Sort.type1 c.
Definition view_dependent_record_projection1 (c : term) : term :=
  tProj (mkProjection view_dependent_record_ind 0 1) [] [] Sort.type0 c.
Definition view_dependent_record_constructor : constructor_body :=
  {| cstr_name := "mkDependent";
     cstr_args :=
       [vass view_name Sort.type0 (tRel 0);
        vass view_name Sort.type1 (tSort Sort.type0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type0 (tSort Sort.type0)
       (tProd view_name Sort.type0 Sort.type1 (tRel 0)
         (tInd view_dependent_record_ind [] []));
     cstr_arity := 2 |}.
Definition view_dependent_record_body : one_inductive_body :=
  {| ind_name := "ViewDependentRecord"; ind_indices := [];
     ind_sort := Sort.type1; ind_type := tSort Sort.type1;
     ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny;
     ind_ctors := [view_dependent_record_constructor];
     ind_projs :=
       [{| proj_name := "first"; proj_relevance := Relevant;
           proj_type := tSort Sort.type0; proj_sort := Sort.type1 |};
        {| proj_name := "second"; proj_relevance := Relevant;
           proj_type := view_dependent_record_projection0 (tRel 0);
           proj_sort := Sort.type0 |}];
     ind_relevance := Relevant |}.
Definition view_dependent_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(view_dependent_record_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := BiFinite; ind_npars := 0; ind_params := [];
              ind_bodies := [view_dependent_record_body];
              ind_universes := Monomorphic_ctx; ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.
Definition view_dependent_record_type :=
  tInd view_dependent_record_ind [] [].
Definition view_dependent_record_value :=
  tConstruct view_dependent_record_ind 0 []
    [view_dependent_record_projection0 (tRel 0);
     view_dependent_record_projection1 (tRel 0)].

Section DependentRecordBranch.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_dependent_record_env ∥)
  (hInj : ∥ Property1 view_dependent_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_dependent_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_dependent_record_env ∥)
  (normalize : normalization_function (Σ := view_dependent_record_env)).
Example dependent_record_eta_skips_normalization
    (ht : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      (tRel 0) view_dependent_record_type ∥)
    (hu : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_value view_dependent_record_type ∥)
    (hAs : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_type (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End DependentRecordBranch.

Definition view_empty_record_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewEmptyRecord"); inductive_ind := 0 |}.
Definition view_empty_record_constructor : constructor_body :=
  {| cstr_name := "empty"; cstr_args := []; cstr_indices := [];
     cstr_type := tInd view_empty_record_ind [] []; cstr_arity := 0 |}.
Definition view_empty_record_body : one_inductive_body :=
  {| ind_name := "ViewEmptyRecord"; ind_indices := [];
     ind_sort := Sort.type1; ind_type := tSort Sort.type1;
     ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [view_empty_record_constructor];
     ind_projs := []; ind_relevance := Relevant |}.
Definition view_empty_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(view_empty_record_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := BiFinite; ind_npars := 0; ind_params := [];
              ind_bodies := [view_empty_record_body];
              ind_universes := Monomorphic_ctx; ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.
Definition view_empty_record_type := tInd view_empty_record_ind [] [].

Section EmptyRecordBranch.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_empty_record_env ∥)
  (hInj : ∥ Property1 view_empty_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_empty_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_empty_record_env ∥)
  (normalize : normalization_function (Σ := view_empty_record_env)).
Example empty_record_stuck_values_skip_normalization
    (ht : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 0) view_empty_record_type ∥)
    (hu : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 1) view_empty_record_type ∥)
    (hAs : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      view_empty_record_type (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example structural_empty_record_stuck_values_skip_normalization
    (ht : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 0) view_empty_record_type ∥)
    (hu : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 1) view_empty_record_type ∥)
    (hAs : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      view_empty_record_type (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Distinct neutral functions returning an empty record are convertible by
    eta. Comparing their heads directly would incorrectly reject them. *)
Definition view_empty_record_function_type :=
  tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_empty_record_type.
Definition view_empty_record_function_context : context :=
  [vass view_name Sort.type1 view_empty_record_function_type;
   vass view_name Sort.type1 view_empty_record_function_type].

Example neutral_functions_to_empty_record_skip_normalization
    (ht : ∥ typing view_empty_record_env view_empty_record_function_context
      (tRel 0) view_empty_record_function_type ∥)
    (hu : ∥ typing view_empty_record_env view_empty_record_function_context
      (tRel 1) view_empty_record_function_type ∥)
    (hAs : ∥ typing view_empty_record_env view_empty_record_function_context
      view_empty_record_function_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

End EmptyRecordBranch.

Section CongruenceBranch.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_env ∥) (hInj : ∥ Property1 view_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_env ∥).
Context (normalize : normalization_function (Σ := view_env)).

(** Two products that differ only in a stored binder name, which is the pair a
    checker meets most often: comparing a function's domain against its
    argument's type is a conversion between two TYPES. No context is needed,
    since no component's head is a variable. *)
Example product_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_env Γ view_prod_left view_prod_sort ∥)
    (hu : ∥ typing view_env Γ view_prod_right view_prod_sort ∥)
    (hAs : ∥ typing view_env Γ view_prod_sort
      (tSort (Sort.super (Sort.sort_of_product Sort.type1 Sort.type1))) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Thirty-two congruence calls followed by forty head contractions,
    with the abstract deep-normalization backend left unevaluated. *)
Example nested_congruence_and_head_steps_skip_normalization
    (ht : ∥ typing view_env []
      (view_nested_products 32 (view_nested_lets 40)) view_prod_sort ∥)
    (hu : ∥ typing view_env []
      (view_nested_products 32 (tSort Sort.type0)) view_prod_sort ∥)
    (hAs : ∥ typing view_env [] view_prod_sort
      (tSort (Sort.super (Sort.sort_of_product Sort.type1 Sort.type1))) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Zeta duplicates a large type in both eta bodies, making the exposed pair
    larger than the original pair. Retained certificate descent still selects
    those bodies; the arbitrary deep backend remains unevaluated. *)
Example retained_eta_handles_growing_bodies
    (ht : ∥ typing view_env [] (view_duplicating_function view_name)
      view_duplicating_function_type ∥)
    (hu : ∥ typing view_env [] (view_duplicating_function view_other_name)
      view_duplicating_function_type ∥)
    (hAs : ∥ typing view_env [] view_duplicating_function_type
      (tSort (Sort.sort_of_product Sort.type1 (Sort.super Sort.type1))) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Type aliases must keep the retained eta route: its growing bodies need
    certificate descent after the alias has been exposed. *)
Example retained_eta_at_local_type_alias
    (ht : ∥ typing view_env view_function_alias_context
      (view_duplicating_function view_name) (tRel 0) ∥)
    (hu : ∥ typing view_env view_function_alias_context
      (view_duplicating_function view_other_name) (tRel 0) ∥)
    (hAs : ∥ typing view_env view_function_alias_context
      (tRel 0) (tSort view_duplicating_function_sort) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example retained_product_domain_handles_growth
    (ht : ∥ typing view_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tProd view_name Sort.type0 Sort.type0
        (view_duplicating_type view_name) (tRel 1)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tProd view_name Sort.type0 Sort.type0
        (view_duplicating_type view_other_name) (tRel 1)) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Comparison of the inner head retains a neutral certificate instead of
    eta-expanding it at its product type. Its argument then grows under zeta. *)
Example retained_neutral_head_handles_growing_argument
    (ht : ∥ typing view_env view_higher_function_context
      (view_nested_neutral_application view_name) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_env view_higher_function_context
      (view_nested_neutral_application view_other_name) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_env view_higher_function_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two stuck applications with the same head: the view descends into the
    four components instead of normalizing. Each component here is reflexive. *)
Example application_congruence_skips_normalization
    (ht : ∥ typing view_env view_app_context view_app_left (tSort Sort.type0) ∥)
    (hu : ∥ typing view_env view_app_context view_app_right (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End CongruenceBranch.

(** Empty SProp elimination remains neutral without inspecting the proof
    scrutinee. Its scrutinees compare through proof irrelevance. *)
Definition view_empty_sprop_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewEmptySProp"); inductive_ind := 0 |}.
Definition view_empty_sprop_body : one_inductive_body :=
  {| ind_name := "ViewEmptySProp"; ind_indices := []; ind_sort := sSProp;
     ind_type := tSort sSProp; ind_type_sort := Sort.super sSProp;
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := [];
     ind_relevance := Irrelevant |}.
Definition view_empty_sprop_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := [(view_empty_sprop_ind.(inductive_mind),
       InductiveDecl {| ind_finite := Finite; ind_npars := 0; ind_params := [];
         ind_bodies := [view_empty_sprop_body]; ind_universes := Monomorphic_ctx;
         ind_variance := None |})]; retroknowledge := Retroknowledge.empty |}.
Definition view_empty_sprop_type := tInd view_empty_sprop_ind [] [].
Definition view_empty_sprop_context : context :=
  [vass {| binder_name := nAnon; binder_relevance := Irrelevant |} sSProp view_empty_sprop_type;
   vass {| binder_name := nAnon; binder_relevance := Irrelevant |} sSProp view_empty_sprop_type].
Definition view_empty_sprop_case (c : term) :=
  tCase {| ci_ind := view_empty_sprop_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; psort := Sort.type1; puinst := [];
       pcontext := []; preturn := tSort Sort.type0 |} c [].

Section EmptySPropCases.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_empty_sprop_env ∥) (hInj : ∥ Property1 view_empty_sprop_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_empty_sprop_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_empty_sprop_env ∥)
  (normalize : normalization_function (Σ := view_empty_sprop_env)).

Example retained_empty_sprop_case_skips_normalization
    (ht : ∥ typing view_empty_sprop_env view_empty_sprop_context
      (view_empty_sprop_case (tRel 0)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_empty_sprop_env view_empty_sprop_context
      (view_empty_sprop_case (tRel 1)) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_empty_sprop_env view_empty_sprop_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example structural_retained_empty_sprop_case_skips_normalization
    (ht : ∥ typing view_empty_sprop_env view_empty_sprop_context
      (view_empty_sprop_case (tRel 0)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_empty_sprop_env view_empty_sprop_context
      (view_empty_sprop_case (tRel 1)) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_empty_sprop_env view_empty_sprop_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hAs) = true.
Proof. reflexivity. Qed.
End EmptySPropCases.

(** A nonrecord coinductive with one field, for opaque cofixpoint comparison. *)
Definition view_coind : inductive :=
  {| inductive_mind := (MPfile [], "ViewCoind"); inductive_ind := 0 |}.
Definition view_coind_type := tInd view_coind [] [].
Definition view_coind_constructor : constructor_body :=
  {| cstr_name := "mkCoind";
     cstr_args := [vass view_name Sort.type1 (tSort Sort.type0)]; cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type;
     cstr_arity := 1 |}.
Definition view_coind_body : one_inductive_body :=
  {| ind_name := "ViewCoind"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [view_coind_constructor]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition view_coind_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := [(view_coind.(inductive_mind),
       InductiveDecl {| ind_finite := CoFinite; ind_npars := 0; ind_params := [];
         ind_bodies := [view_coind_body]; ind_universes := Monomorphic_ctx;
         ind_variance := None |})]; retroknowledge := Retroknowledge.empty |}.
Definition view_cofix_type := tProd view_name Sort.type1 Sort.type1
  (tSort Sort.type0) view_coind_type.
Definition view_cofix_growth_block binder : mfixpoint :=
  [{| dname := view_name; dtype := view_cofix_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
        (tConstruct view_coind 0 [] [view_duplicating_type binder]) |}].

Section OpaqueCoFixComparison.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_coind_env ∥) (hInj : ∥ Property1 view_coind_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_coind_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_coind_env ∥)
  (normalize : normalization_function (Σ := view_coind_env)).

Example retained_nonrecord_constructor_field_handles_growth
    (ht : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tConstruct view_coind 0 [] [view_duplicating_type view_name]) view_coind_type ∥)
    (hu : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tConstruct view_coind 0 [] [view_duplicating_type view_other_name]) view_coind_type ∥)
    (hAs : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_coind_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example retained_cofix_body_handles_growth
    (ht : ∥ typing view_coind_env [] (tCoFix (view_cofix_growth_block view_name) 0) view_cofix_type ∥)
    (hu : ∥ typing view_coind_env [] (tCoFix (view_cofix_growth_block view_other_name) 0) view_cofix_type ∥)
    (hAs : ∥ typing view_coind_env [] view_cofix_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_mutual_cofix_block binder : mfixpoint :=
  [{| dname := view_name; dtype := view_cofix_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
        (tConstruct view_coind 0 [] [tRel 0]) |};
   {| dname := view_other_name; dtype := view_cofix_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
        (tConstruct view_coind 0 [] [view_duplicating_type binder]) |}].

Example retained_mutual_cofix_second_body_skips_normalization
    (ht : ∥ typing view_coind_env [] (tCoFix (view_mutual_cofix_block view_name) 1)
      view_cofix_type ∥)
    (hu : ∥ typing view_coind_env [] (tCoFix (view_mutual_cofix_block view_other_name) 1)
      view_cofix_type ∥)
    (hAs : ∥ typing view_coind_env [] view_cofix_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_cofix_applied body_binder arg_binder :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
    (tCoFix (view_cofix_growth_block body_binder) 0)
    (view_duplicating_type arg_binder).

Example retained_cofix_spine_argument_handles_growth
    (ht : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (view_cofix_applied view_name view_name) view_coind_type ∥)
    (hu : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (view_cofix_applied view_name view_other_name) view_coind_type ∥)
    (hAs : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_coind_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example retained_cofix_body_and_argument_reduce_together
    (ht : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (view_cofix_applied view_name view_name) view_coind_type ∥)
    (hu : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (view_cofix_applied view_other_name view_other_name) view_coind_type ∥)
    (hAs : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_coind_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Compare a redex against its result in the reverse direction inside an
    opaque cofixpoint's spine; this is not a reflexive comparison of heads. *)
Example retained_cofix_spine_reduces_right_argument
    (ht : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
        (tCoFix (view_cofix_growth_block view_name) 0) (tRel 0)) view_coind_type ∥)
    (hu : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
        (tCoFix (view_cofix_growth_block view_name) 0) view_beta) view_coind_type ∥)
    (hAs : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_coind_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_cofix_two_argument_type :=
  tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_cofix_type.
Definition view_cofix_two_argument_block : mfixpoint :=
  [{| dname := view_name; dtype := view_cofix_two_argument_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_cofix_type
        (tLambda view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
          (tConstruct view_coind 0 [] [tRel 0])) |}].
Definition view_cofix_two_arguments binder :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
    (tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_cofix_type
      (tCoFix view_cofix_two_argument_block 0) (view_duplicating_type binder))
    (view_duplicating_type binder).

(** Both the outer argument and the argument of the structural prefix grow. *)
Example retained_cofix_two_argument_spine_skips_normalization
    (ht : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (view_cofix_two_arguments view_name) view_coind_type ∥)
    (hu : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (view_cofix_two_arguments view_other_name) view_coind_type ∥)
    (hAs : ∥ typing view_coind_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_coind_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Definition view_cofix_zeta_type :=
  tLetIn view_name Sort.type1 (tSort Sort.type0) (tSort Sort.type1)
    (lift0 1 view_cofix_type) (tSort Sort.type1).
Definition view_cofix_retyped_block : mfixpoint :=
  [{| dname := view_name; dtype := view_cofix_zeta_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_coind_type
        (tConstruct view_coind 0 [] [view_duplicating_type view_other_name]) |}].

(** The declaration type reduces in the first pass; the body reduces in the
    second pass, after transport to the other block's recursive context. *)
Example retained_cofix_declared_type_and_body_reduce_together
    (ht : ∥ typing view_coind_env [] (tCoFix (view_cofix_growth_block view_name) 0)
      view_cofix_type ∥)
    (hu : ∥ typing view_coind_env [] (tCoFix view_cofix_retyped_block 0)
      view_cofix_type ∥)
    (hAs : ∥ typing view_coind_env [] view_cofix_type (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

End OpaqueCoFixComparison.

(** * Computational head recognition boundaries

    These tests distinguish recognition failure from a conversion rejection.
    [None] asks the caller to use its complete fallback. *)
Section RetainedHeadRecognition.
Context {cf : checker_flags}
  (wf_empty : ∥ wf view_env ∥) (inj_empty : ∥ Property1 view_env ∥)
  (norm_empty : ∥ TypingCertificates.DeepNormalizationIn view_env ∥)
  (cmp_empty : ∥ DeclarativeComparisonInjectivity view_env ∥)
  (wf_record : ∥ wf view_record_env ∥) (inj_record : ∥ Property1 view_record_env ∥)
  (norm_record : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (cmp_record : ∥ DeclarativeComparisonInjectivity view_record_env ∥)
  (wf_sprop : ∥ wf view_empty_sprop_env ∥) (inj_sprop : ∥ Property1 view_empty_sprop_env ∥)
  (norm_sprop : ∥ TypingCertificates.DeepNormalizationIn view_empty_sprop_env ∥)
  (cmp_sprop : ∥ DeclarativeComparisonInjectivity view_empty_sprop_env ∥).

Example retained_head_accepts_assumption :
  option_map (fun _ => true) (retained_neutral_head wf_empty inj_empty
    norm_empty cmp_empty
    [vass view_name Sort.type1 (tSort Sort.type0)] (tRel 0)) = Some true.
Proof. reflexivity. Qed.

Example retained_head_rejects_local_definition :
  option_map (fun _ => true) (retained_neutral_head wf_empty inj_empty
    norm_empty cmp_empty
    [vdef view_name Sort.type1 (tSort Sort.type0) (tSort Sort.type1)] (tRel 0)) = None.
Proof. reflexivity. Qed.

Example retained_head_rejects_beta_redex :
  option_map (fun _ => true) (retained_neutral_head wf_empty inj_empty
    norm_empty cmp_empty
    view_app_context view_beta) = None.
Proof. reflexivity. Qed.

Example retained_fix_head_accepts_unsaturated_block :
  option_map (fun _ => true) (computational_fix_head wf_record inj_record
    norm_record cmp_record
    [] (tFix (view_fix_growth_block view_name) 0)) = Some true.
Proof. reflexivity. Qed.

Example retained_fix_head_accepts_neutral_recursive_argument :
  option_map (fun _ => true) (computational_fix_head wf_record inj_record
    norm_record cmp_record
    view_fix_argument_context (view_fix_applied view_name)) = Some true.
Proof. reflexivity. Qed.

Example retained_fix_head_rejects_constructor_recursive_argument :
  option_map (fun _ => true) (computational_fix_head wf_record inj_record
    norm_record cmp_record []
    (tApp view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
      (tFix view_fix_constant_block 0)
      (tConstruct view_cell_ind 0 [] [tSort Sort.type0; tSort Sort.type0]))) = None.
Proof. reflexivity. Qed.

Example retained_fix_head_defers_nested_blocked_fix :
  option_map (fun _ => true) (computational_fix_head wf_record inj_record
    norm_record cmp_record
    view_fix_argument_context
    (tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
      (tFix view_fix_constant_block 0) (view_fix_applied view_name))) = None.
Proof. reflexivity. Qed.

Example retained_cofix_head_accepts_application :
  option_map (fun _ => true) (retained_cofix_head (Σ := view_coind_env) []
    (view_cofix_applied view_name view_name)) = Some true.
Proof. reflexivity. Qed.

Example retained_cofix_head_rejects_fixpoint :
  option_map (fun _ => true) (retained_cofix_head (Σ := view_record_env) []
    (tFix (view_fix_growth_block view_name) 0)) = None.
Proof. reflexivity. Qed.

Example retained_case_head_accepts_empty_sprop :
  option_map (fun _ => true) (retained_neutral_head wf_sprop inj_sprop
    norm_sprop cmp_sprop
    view_empty_sprop_context (view_empty_sprop_case (tRel 0))) = Some true.
Proof. reflexivity. Qed.
End RetainedHeadRecognition.

(** * A type head the driver does not dispatch on

    A type whose head is a variable is not a sort, not a product, not an
    inductive, and not a visible type redex either. Congruence there is still
    the retained congruence, because the order it decreases is the left term's
    certificate rather than anything about the type. *)
Definition view_stuck_type := tApp view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel 1).

Section StuckTypeHead.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_env ∥) (hInj : ∥ Property1 view_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_env ∥).
Context (normalize : normalization_function (Σ := view_env)).

(** Two stuck applications differing in a stored binder name. Every child is a
    subterm, so this one is settled even by the structural driver's size. *)
Example stuck_type_head_shrinking_congruence
    (ht : ∥ typing view_env view_app_context view_app_left view_stuck_type ∥)
    (hu : ∥ typing view_env view_app_context view_app_right view_stuck_type ∥)
    (hAs : ∥ typing view_env view_app_context view_stuck_type
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** The same pair as the growing argument test above, moved to a variable
    headed type: the argument's reduct is larger than the node it sits in, so
    a syntax size cannot carry this descent and the retained premises must. *)
Example stuck_type_head_growing_argument
    (ht : ∥ typing view_env view_higher_function_context
      (view_nested_neutral_application view_name) view_stuck_type ∥)
    (hu : ∥ typing view_env view_higher_function_context
      (view_nested_neutral_application view_other_name) view_stuck_type ∥)
    (hAs : ∥ typing view_env view_higher_function_context view_stuck_type
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison
    normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End StuckTypeHead.

(** A transparent type alias and a record storing that type. These aliases
    lead to eta bodies whose reductions grow, exercising retained descent. *)
Definition view_function_alias_kn : kername := (MPfile [], "ViewFunctionAlias").
Definition view_type_record_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewTypeRecord"); inductive_ind := 0 |}.
Definition view_type_record_sort := Sort.super view_duplicating_function_sort.
Definition view_type_record_body : one_inductive_body :=
  {| ind_name := "ViewTypeRecord"; ind_indices := []; ind_sort := view_type_record_sort;
     ind_type := tSort view_type_record_sort;
     ind_type_sort := Sort.super view_type_record_sort; ind_kelim := Some IntoAny;
     ind_ctors := [{| cstr_name := "mk";
       cstr_args := [vass view_name view_type_record_sort (tSort view_duplicating_function_sort)];
       cstr_indices := []; cstr_arity := 1;
       cstr_type := tProd view_name view_type_record_sort view_type_record_sort
         (tSort view_duplicating_function_sort) (tInd view_type_record_ind [] []) |}];
     ind_projs := [{| proj_name := "type"; proj_relevance := Relevant;
       proj_type := tSort view_duplicating_function_sort; proj_sort := view_type_record_sort |}];
     ind_relevance := Relevant |}.
Definition view_type_alias_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(view_function_alias_kn, ConstantDecl
         {| cst_type := tSort view_duplicating_function_sort;
            cst_body := Some view_duplicating_function_type;
            cst_universes := Monomorphic_ctx; cst_relevance := Relevant |});
        (view_type_record_ind.(inductive_mind), InductiveDecl
         {| ind_finite := Finite; ind_npars := 0; ind_params := [];
            ind_bodies := [view_type_record_body]; ind_universes := Monomorphic_ctx;
            ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.
Definition view_projected_function_type :=
  tProj (mkProjection view_type_record_ind 0 0) [] [] view_type_record_sort
    (tConstruct view_type_record_ind 0 [] [view_duplicating_function_type]).
Definition view_function_alias_chain_context :=
  [vdef view_name view_type_record_sort (tConst view_function_alias_kn [])
    (tSort view_duplicating_function_sort)].

Section RetainedTypeAliases.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_type_alias_env ∥) (hInj : ∥ Property1 view_type_alias_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_type_alias_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_type_alias_env ∥)
  (normalize : normalization_function (Σ := view_type_alias_env)).

Example retained_eta_at_constant_type_alias
    (ht : ∥ typing view_type_alias_env [] (view_duplicating_function view_name)
      (tConst view_function_alias_kn []) ∥)
    (hu : ∥ typing view_type_alias_env [] (view_duplicating_function view_other_name)
      (tConst view_function_alias_kn []) ∥)
    (hAs : ∥ typing view_type_alias_env [] (tConst view_function_alias_kn [])
      (tSort view_duplicating_function_sort) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example retained_eta_at_projected_type_alias
    (ht : ∥ typing view_type_alias_env [] (view_duplicating_function view_name)
      view_projected_function_type ∥)
    (hu : ∥ typing view_type_alias_env [] (view_duplicating_function view_other_name)
      view_projected_function_type ∥)
    (hAs : ∥ typing view_type_alias_env [] view_projected_function_type
      (tSort view_duplicating_function_sort) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example retained_eta_at_local_then_constant_type_alias
    (ht : ∥ typing view_type_alias_env view_function_alias_chain_context
      (view_duplicating_function view_name) (tRel 0) ∥)
    (hu : ∥ typing view_type_alias_env view_function_alias_chain_context
      (view_duplicating_function view_other_name) (tRel 0) ∥)
    (hAs : ∥ typing view_type_alias_env view_function_alias_chain_context
      (tRel 0) (tSort view_duplicating_function_sort) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End RetainedTypeAliases.

(** Record eta in the normalizer-free attempt. No normalization function is in
    scope here. *)
Section AttemptRecordEta.
Context {cf : checker_flags}
  (wfΣ : ∥ wf view_record_env ∥) (hInj : ∥ Property1 view_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_record_env ∥).

Definition attempt_record_answer {Γ t u} (ht : ∥ typing view_record_env Γ t view_record_type ∥)
    (hu : ∥ typing view_record_env Γ u view_record_type ∥)
    (hs : ∥ typing view_record_env Γ view_record_type (tSort Sort.type1) ∥) :=
  option_map conversion_answer
    (try_isconv_term_view_congruence wfΣ hInj hNorm hComparison Γ t u
      view_record_type Sort.type1 ht hu hs).

Definition attempt_record_of (field : term) := tConstruct view_record_ind 0 [] [field].

(** A record variable against its own eta expansion. *)
Example attempt_record_eta_accepts
    (ht : ∥ typing view_record_env view_record_context view_record_value view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hs : ∥ typing view_record_env view_record_context view_record_type (tSort Sort.type1) ∥) :
  attempt_record_answer ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_record_eta_accepts_on_the_right
    (ht : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context view_record_value view_record_type ∥)
    (hs : ∥ typing view_record_env view_record_context view_record_type (tSort Sort.type1) ∥) :
  attempt_record_answer ht hu hs = Some true.
Proof. reflexivity. Qed.

(** Two records whose fields are distinct inductive types: the field is
    refuted by type no-confusion, and the refutation is carried back through
    record eta. *)
Example attempt_record_field_refuted
    (ht : ∥ typing view_record_env [] (attempt_record_of view_record_type) view_record_type ∥)
    (hu : ∥ typing view_record_env []
      (attempt_record_of (tInd view_box_ind [] [view_record_type])) view_record_type ∥)
    (hs : ∥ typing view_record_env [] view_record_type (tSort Sort.type1) ∥) :
  attempt_record_answer ht hu hs = Some false.
Proof. reflexivity. Qed.

(** A variable against a constructor whose field is a type former. The field
    of the variable is a stuck projection, a neutral TYPE, and at a sort a
    neutral type never converts to an inductive: the agreement Property1 gives
    relates a neutral only to a neutral. So the attempt refutes the pair. *)
Example attempt_record_field_against_projection_refuted
    (ht : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context
      (attempt_record_of view_record_type) view_record_type ∥)
    (hs : ∥ typing view_record_env view_record_context view_record_type (tSort Sort.type1) ∥) :
  attempt_record_answer ht hu hs = Some false.
Proof. reflexivity. Qed.
End AttemptRecordEta.
