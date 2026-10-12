(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison 0 normalize ht hu hAs) = true.
Proof. apply isconv_term_view_reflexive. Qed.

Example sprop_proofs_skip_normalization {t u}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 0 normalize ht hu hAs) = true.
Proof. apply isconv_view_at_proof. Qed.

Example beta_left_skips_normalization
    (ht : ∥ typing Σ Γ view_beta A ∥) (hu : ∥ typing Σ Γ (tRel 0) A ∥)
    (hAs : ∥ typing Σ Γ A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example beta_right_skips_normalization
    (ht : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) (tRel 0) A ∥)
    (hu : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) view_beta A ∥)
    (hAs : ∥ typing Σ (vass view_name Sort.type1 (tSort Sort.type0) :: Γ) A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

Example zeta_left_skips_normalization
    (ht : ∥ typing Σ Γ view_zeta A ∥) (hu : ∥ typing Σ Γ (tRel 0) A ∥)
    (hAs : ∥ typing Σ Γ A (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End FastBranches.

Section SortComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥).
Example sort_comparison_uses_universe_constraints {Γ sl sr}
    (ht : ∥ typing Σ Γ (tSort sl) (tSort (Sort.super sr)) ∥)
    (hu : ∥ typing Σ Γ (tSort sr) (tSort (Sort.super sr)) ∥)
    (equal : normal_sort_eqb Σ sl sr = true) :
  option_map (fun _ => true) (check_sort_conversion wfΣ hInj ht hu) = Some true.
Proof.
  revert equal. unfold check_sort_conversion.
  destruct (eq_dec (tSort (Sort.super sr)) (tSort (Sort.super sr))) as [same|different].
  - generalize (sort_conversion wfΣ hInj ht hu same).
    generalize (normal_sort_eqb Σ sl sr).
    intros b certify equal. destruct b; [reflexivity|discriminate].
  - intro equal. exfalso. apply different. reflexivity.
Qed.
End SortComparison.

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

(** The projection reduces to the field, which is the right-hand side, and the
    arbitrary [normalize] is never run. Nothing of the environment is needed:
    the inductive is matched against the projection's own, the field is
    selected by its index, and two empty instances compare equal. *)
Example projection_iota_skips_normalization {A}
    (ht : ∥ typing Σ view_app_context view_proj_redex A ∥)
    (hu : ∥ typing Σ view_app_context (tRel 1) A ∥)
    (hAs : ∥ typing Σ view_app_context A (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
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
    (isconv_view_at wfΣ hInj hNorm hComparison 2 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End EtaBranch.

(** A one-field record, declared by hand. Only the lookup, the constructor
    count, the eta flag and the projection list are read by the view, so the
    declaration need not be well formed; the typings are hypotheses, as in
    every example here. The field's sort is [sProp] so that instantiating it
    at the empty instance is syntactically itself. *)
Definition view_record_field_body : projection_body :=
  {| proj_name := "field"; proj_relevance := Relevant;
     proj_type := tSort Sort.type0; proj_sort := sProp |}.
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
Definition view_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := [(view_record_ind.(inductive_mind),
       InductiveDecl {| ind_finite := BiFinite; ind_npars := 0; ind_params := [];
         ind_bodies := [view_record_body]; ind_universes := Monomorphic_ctx;
         ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.

Definition view_record_type := tInd view_record_ind [] [].
Definition view_record_context : context :=
  [vass view_name Sort.type1 view_record_type].
(** The projection node exactly as the view builds it: at the declaration's
    parameter count, the type's instance and the type's parameters. *)
Definition view_record_proj (x : term) :=
  tProj (mkProjection view_record_ind 0 0) [] [] sProp x.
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
    (isconv_view_at wfΣ hInj hNorm hComparison 2 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
(** Two STUCK record values do not expand: they convert exactly when their
    fields do, which is what one deep check on the pair decides, where
    expanding would spend one per field. *)
Example stuck_records_do_not_expand
    (hAs : ∥ typing view_record_env view_record_context
      view_record_type (tSort Sort.type1) ∥) :
  conversion_viewc hAs (tRel 0) (tRel 1) = ViewDeep.
Proof. reflexivity. Qed.
End RecordBranch.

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
    (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.

(** Two stuck applications with the same head: the view descends into the
    four components instead of normalizing. Each component here is reflexive,
    so one unit of budget settles the node. *)
Example application_congruence_skips_normalization
    (ht : ∥ typing view_env view_app_context view_app_left (tSort Sort.type0) ∥)
    (hu : ∥ typing view_env view_app_context view_app_right (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer
    (isconv_view_at wfΣ hInj hNorm hComparison 1 normalize ht hu hAs) = true.
Proof. reflexivity. Qed.
End CongruenceBranch.
