(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSize.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Set Default Goal Selector "!".
Local Open Scope string_scope.

Definition component_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition component_bool : inductive := {| inductive_mind := (MPfile [], "ComponentBool"); inductive_ind := 0 |}.
Definition component_indexed : inductive := {| inductive_mind := (MPfile [], "ComponentIndexed"); inductive_ind := 0 |}.
Definition component_B := tInd component_bool [] [].
Definition component_I b := tInd component_indexed [] [b].
Definition component_false := tConstruct component_bool 0 [] [].
Definition component_true := tConstruct component_bool 1 [] [].
Definition component_bool_ctor name : constructor_body :=
  {| cstr_name := name; cstr_args := []; cstr_indices := []; cstr_type := component_B; cstr_arity := 0 |}.
Definition component_block body : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_params := []; ind_bodies := [body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
(** A parameter changes the instantiated field context of each branch. *)
Definition component_param : inductive :=
  {| inductive_mind := (MPfile [], "ComponentParam"); inductive_ind := 0 |}.
Definition component_P A := tInd component_param [] [A].
Definition component_param_ctor name : constructor_body :=
  {| cstr_name := name; cstr_args := [vass component_name Sort.type0 (tRel 0)];
     cstr_indices := []; cstr_arity := 1;
     cstr_type := tProd component_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd component_name Sort.type0 Sort.type1 (tRel 0) (component_P (tRel 1))) |}.
Definition component_param_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1;
     ind_params := [vass component_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [{| ind_name := "ComponentParam"; ind_indices := []; ind_sort := Sort.type1;
       ind_type := tProd component_name Sort.type1 (Sort.super Sort.type1)
         (tSort Sort.type0) (tSort Sort.type1);
       ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
       ind_ctors := [component_param_ctor "left"; component_param_ctor "right"];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition component_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(component_param.(inductive_mind), InductiveDecl component_param_block);
        (component_indexed.(inductive_mind), InductiveDecl (component_block
         {| ind_name := "ComponentIndexed"; ind_indices := [vass component_name Sort.type0 component_B];
            ind_sort := Sort.type0;
            ind_type := tProd component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0);
            ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
            ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}));
        (component_bool.(inductive_mind), InductiveDecl (component_block
         {| ind_name := "ComponentBool"; ind_indices := []; ind_sort := Sort.type0;
            ind_type := tSort Sort.type0; ind_type_sort := Sort.type1;
            ind_kelim := Some IntoAny;
            ind_ctors := [component_bool_ctor "false"; component_bool_ctor "true"];
            ind_projs := []; ind_relevance := Relevant |}))];
     retroknowledge := Retroknowledge.empty |}.
Definition component_info : case_info :=
  {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition component_predicate r s : predicate term :=
  {| pparams := []; pindices := []; puinst := [];
     pcontext := [vass component_name Sort.type0 component_B]; preturn := r; psort := s |}.
Definition component_branch b : branch term := {| bcontext := []; bbody := b |}.
Definition component_case r s c f t := tCase component_info (component_predicate r s) c
  [component_branch f; component_branch t].
Definition component_function_type := tProd component_name Sort.type0 Sort.type0 component_B component_B.
Definition component_identity := tLambda component_name Sort.type0 Sort.type0 component_B component_B (tRel 0).

(** A single neutral polymorphic head has two different application domains.
    Its spine shape agrees, so head disagreement cannot decide this pair. *)
Definition component_domain_result := tProd component_name Sort.type0 Sort.type0 (tRel 0) component_B.
Definition component_domain_head_type :=
  tProd component_name Sort.type1 Sort.type0 (tSort Sort.type0) component_domain_result.
Definition component_domain_context := [vass component_name Sort.type1 component_domain_head_type].
Definition component_domain_head A :=
  tApp component_name Sort.type1 Sort.type0 (tSort Sort.type0) component_domain_result (tRel 0) A.
Definition component_domain_left := tApp component_name Sort.type0 Sort.type0 component_B component_B
  (component_domain_head component_B) component_true.
Definition component_domain_right := tApp component_name Sort.type0 Sort.type0 component_function_type component_B
  (component_domain_head component_function_type) component_identity.

(** Two motives agree when instantiated at the actual scrutinee, while their
    open returns are different: [I self] versus [I c]. *)
Definition component_dependent_function := tProd component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0)).
Definition component_return_context :=
  [vass component_name Sort.type0 component_B; vass component_name Sort.type0 component_dependent_function].
Definition component_dependent_apply b :=
  tApp component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0)) (tRel 1) b.
Definition component_return_left := component_case (component_I (tRel 0)) Sort.type0 (tRel 0)
  (component_dependent_apply component_false) (component_dependent_apply component_true).
Definition component_return_right := component_case (component_I (tRel 1)) Sort.type0 (tRel 0)
  (component_dependent_apply (tRel 0)) (component_dependent_apply (tRel 0)).
Definition component_value_context := [vass component_name Sort.type0 component_B].
Definition component_value_case c last :=
  component_case component_B Sort.type0 c component_false last.

(** Codomains differ under their binder, but both return Bool at [true].
    The codomain refutation itself comes from comparing case branches. *)
Definition component_type_case (bad : bool) b := component_case (tSort Sort.type0) Sort.type1 b
  (if bad then component_function_type else component_B) component_B.
Definition component_family_type := tProd component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0).
Definition component_family bad := tLambda component_name Sort.type0 Sort.type1 component_B
  (tSort Sort.type0) (component_type_case bad (tRel 0)).
Definition component_family_apply f b :=
  tApp component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0) f b.
Definition component_codomain_result := tProd component_name Sort.type0 Sort.type0 component_B
  (component_family_apply (tRel 1) (tRel 0)).
Definition component_codomain_head_type := tProd component_name Sort.type1 Sort.type0
  component_family_type component_codomain_result.
Definition component_codomain_context := [vass component_name Sort.type1 component_codomain_head_type].
Definition component_codomain_head bad := tApp component_name Sort.type1 Sort.type0
  component_family_type component_codomain_result (tRel 0) (component_family bad).
Definition component_codomain_application bad := tApp component_name Sort.type0 Sort.type0
  component_B (component_type_case bad (tRel 0)) (component_codomain_head bad) component_true.

Definition component_zeta_B := tLetIn component_name Sort.type1 component_B
  (tSort Sort.type0) (tRel 0) (tSort Sort.type0).
Definition component_param_context := [vass component_name Sort.type1 (component_P component_B)].
Definition component_param_case A last :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [A]; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := component_B |}
    (tRel 0)
    [{| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := component_false |};
     {| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := last |}].

Definition component_product_sort_alias :=
  tLetIn component_name (Sort.super Sort.type1) (tSort Sort.type0)
    (tSort Sort.type1) (tRel 0) (tSort Sort.type1).
Definition component_product_domain :=
  tProd component_name Sort.type0 Sort.type0 component_function_type component_B.
Definition component_product_codomain :=
  tProd component_name Sort.type0 Sort.type0 component_B component_function_type.
Definition component_product_dependent b :=
  tProd component_name Sort.type0 Sort.type0 component_B (component_I b).

Definition component_param_iota :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [component_B]; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := component_B |}
    (tConstruct component_param 0 [] [component_B; component_true])
    [{| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := tRel 0 |};
     {| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := tRel 0 |}].

Definition component_iota_function :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (component_case component_function_type Sort.type0 component_true
      component_identity component_identity) component_true.

Fixpoint component_nested_iota n :=
  match n with
  | 0 => component_true
  | S n => component_value_case (component_nested_iota n) component_true
  end.

Section Refutations.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥)
  (normalize : normalization_function (Σ := component_env)).

Local Definition component_compare : typed_view_comparator (Σ := component_env) :=
  fun Γ t u A s ht hu hs => isconv_term_view wfΣ hInj hNorm hComparison ht hu hs.
Local Definition component_deep : typed_view_comparator (Σ := component_env) :=
  fun Γ t u A s ht hu hs => isconv_term wfΣ hInj hNorm hComparison normalize ht hu hs.

Example application_domain_refutation
    (ht : ∥ typing component_env component_domain_context component_domain_left component_B ∥)
    (hu : ∥ typing component_env component_domain_context component_domain_right component_B ∥)
    (hs : ∥ typing component_env component_domain_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_application_domain_refutation
    (ht : ∥ typing component_env component_domain_context component_domain_left component_B ∥)
    (hu : ∥ typing component_env component_domain_context component_domain_right component_B ∥)
    (hs : ∥ typing component_env component_domain_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example later_case_branch_refutation
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_later_case_branch_refutation
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison component_compare component_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example application_codomain_refutation
    (ht : ∥ typing component_env component_codomain_context (component_codomain_application false) component_B ∥)
    (hu : ∥ typing component_env component_codomain_context (component_codomain_application true) component_B ∥)
    (hs : ∥ typing component_env component_codomain_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_application_codomain_refutation
    (ht : ∥ typing component_env component_codomain_context (component_codomain_application false) component_B ∥)
    (hu : ∥ typing component_env component_codomain_context (component_codomain_application true) component_B ∥)
    (hs : ∥ typing component_env component_codomain_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison component_compare component_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example parameterized_later_branch_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_true) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (component_param_case component_zeta_B component_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_parameterized_later_branch_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_true) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (component_param_case component_zeta_B component_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison component_compare component_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example branch_refutation_preserves_case_inputs
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some
     (PCUICToTemplate.trans (component_value_case (tRel 0) component_true),
      PCUICToTemplate.trans (component_value_case (tRel 0) component_false)).
Proof. reflexivity. Qed.

Example branch_refutation_computes_in_vm
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

(** Beta reduction must run before annotation disagreement can refute an application. *)
Definition component_constant A := tLambda component_name Sort.type0 Sort.type0 A component_B component_true.
Definition component_reducible_left := tApp component_name Sort.type0 Sort.type0 component_B component_B
  (component_constant component_B) component_false.
Definition component_reducible_right := tApp component_name Sort.type0 Sort.type0 component_function_type component_B
  (component_constant component_function_type) component_identity.

Example reducing_applications_with_different_domains_convert
    (ht : ∥ typing component_env [] component_reducible_left component_B ∥)
    (hu : ∥ typing component_env [] component_reducible_right component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example constructor_case_is_not_neutral :
  retained_neutral_head wfΣ hInj hNorm hComparison []
    (component_value_case component_false component_true) = None.
Proof. reflexivity. Qed.
(** Product failures must propagate without evaluating the abstract normalizer. *)
Example product_domain_refutation
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_domain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_domain_refutation
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_domain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example product_codomain_refutation
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_codomain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_codomain_refutation
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_codomain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example product_dependent_codomain_refutation
    (ht : ∥ typing component_env component_value_context (component_product_dependent (tRel 0)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env component_value_context (component_product_dependent (tRel 1)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env component_value_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_dependent_codomain_refutation
    (ht : ∥ typing component_env component_value_context (component_product_dependent (tRel 0)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env component_value_context (component_product_dependent (tRel 1)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env component_value_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example product_refutation_preserves_inputs
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_codomain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans component_function_type,
               PCUICToTemplate.trans component_product_codomain).
Proof. reflexivity. Qed.

Example product_refutation_computes_in_vm
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_domain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
Example product_refutation_at_sort_alias
    (ht : ∥ typing component_env [] component_function_type component_product_sort_alias ∥)
    (hu : ∥ typing component_env [] component_product_codomain component_product_sort_alias ∥)
    (hs : ∥ typing component_env [] component_product_sort_alias (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_refutation_at_sort_alias
    (ht : ∥ typing component_env [] component_function_type component_product_sort_alias ∥)
    (hu : ∥ typing component_env [] component_product_codomain component_product_sort_alias ∥)
    (hs : ∥ typing component_env [] component_product_sort_alias (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example relevant_iota_left_skips_normalization
    (ht : ∥ typing component_env []
      (component_value_case component_true component_true) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example relevant_iota_right_skips_normalization
    (ht : ∥ typing component_env [] component_false component_B ∥)
    (hu : ∥ typing component_env []
      (component_value_case component_false component_true) component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example parameterized_iota_substitutes_field
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example iota_in_application_head_skips_normalization
    (ht : ∥ typing component_env [] component_iota_function component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example nested_scrutinee_iota_skips_normalization
    (ht : ∥ typing component_env [] (component_nested_iota 24) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example structural_iota_skips_normalization
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = true.
Proof. reflexivity. Qed.

Example relevant_iota_refutation_preserves_inputs
    (ht : ∥ typing component_env []
      (component_value_case component_true component_false) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans (component_value_case component_true component_false),
               PCUICToTemplate.trans component_true).
Proof. vm_compute. reflexivity. Qed.
End Refutations.

(** Recursive blocks use Bool fields so failed body comparisons have a concrete
    observable difference. All declarations have the same stored sort. *)
Definition component_coind : inductive :=
  {| inductive_mind := (MPfile [], "ComponentCoind"); inductive_ind := 0 |}.
Definition component_C := tInd component_coind [] [].
Definition component_coind_block : mutual_inductive_body :=
  {| ind_finite := CoFinite; ind_npars := 0; ind_params := [];
     ind_bodies := [{| ind_name := "ComponentCoind"; ind_indices := []; ind_sort := Sort.type0;
       ind_type := tSort Sort.type0; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "next"; cstr_args := [vass component_name Sort.type0 component_B];
         cstr_indices := []; cstr_type := tProd component_name Sort.type0 Sort.type0 component_B component_C;
         cstr_arity := 1 |}]; ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition component_recursive_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := (component_coind.(inductive_mind), InductiveDecl component_coind_block) ::
       component_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_next b := tConstruct component_coind 0 [] [b].
Definition component_recursive_def ty body : def sort term :=
  {| dname := component_name; dtype := ty; dsort := Sort.type0; rarg := 0; dbody := body |}.
Definition component_fix_def b := component_recursive_def component_function_type
  (tLambda component_name Sort.type0 Sort.type0 component_B component_B b).
Definition component_fix_block b := [component_fix_def b].
Definition component_mutual_fix_block b := [component_fix_def component_false; component_fix_def b].
Definition component_cofix_def b := component_recursive_def component_C (component_next b).
Definition component_mutual_cofix_block b := [component_cofix_def component_false; component_cofix_def b].
Definition component_fix_apply ds a := tApp component_name Sort.type0 Sort.type0
  component_B component_B (tFix ds 0) a.
Definition component_fix_changed_type :=
  [component_fix_def component_false;
   component_recursive_def component_product_codomain
     (tLambda component_name Sort.type0 Sort.type0 component_B component_function_type component_identity)].
Definition component_cofix_changed_type :=
  [component_cofix_def component_false;
   component_recursive_def (tProd component_name Sort.type0 Sort.type0 component_B component_C)
     (tLambda component_name Sort.type0 Sort.type0 component_B component_C (component_next component_false))].

Definition component_cofix_function_type := tProd component_name Sort.type0 Sort.type0 component_B component_C.
Definition component_cofix_function_block b :=
  [component_recursive_def component_cofix_function_type
    (tLambda component_name Sort.type0 Sort.type0 component_B component_C (component_next b))].
Definition component_cofix_apply b := tApp component_name Sort.type0 Sort.type0 component_B component_C
  (tCoFix (component_cofix_function_block b) 0) component_false.
Definition component_fix_two_type := tProd component_name Sort.type0 Sort.type0 component_B component_function_type.
Definition component_fix_two_block b :=
  [component_recursive_def component_fix_two_type
    (tLambda component_name Sort.type0 Sort.type0 component_B component_function_type
      (tLambda component_name Sort.type0 Sort.type0 component_B component_B b))].
Definition component_fix_two_apply b arg := tApp component_name Sort.type0 Sort.type0 component_B component_B
  (tApp component_name Sort.type0 Sort.type0 component_B component_function_type
    (tFix (component_fix_two_block b) 0) (tRel 0)) arg.

Definition component_zeta_false := tLetIn component_name Sort.type0 component_false component_B
  (tRel 0) component_B.
Definition component_dependent_fix_context :=
  [vass component_name Sort.type0 component_dependent_function;
   vass component_name Sort.type0 component_dependent_function].
Definition component_dependent_fix_block index :=
  [component_recursive_def component_dependent_function
    (tLambda component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0))
      (tApp component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0))
        (tRel index) (tRel 0)))].

Definition component_eta_alias A := tLetIn component_name Sort.type1 A (tSort Sort.type0)
  (tRel 0) (tSort Sort.type0).
Fixpoint component_eta_alias_chain n :=
  match n with
  | 0 => component_B
  | S n => tLetIn component_name Sort.type1 component_B (tSort Sort.type0)
      (lift0 1 (component_eta_alias_chain n)) (tSort Sort.type0)
  end.
Definition component_eta_nested_alias := tProd component_name Sort.type0 Sort.type0 component_B
  (component_eta_alias component_function_type).
Definition component_eta_dependent_alias := tProd component_name Sort.type0 Sort.type0 component_B
  (component_eta_alias (component_I (tRel 0))).
Definition component_eta_local_alias_context :=
  [vdef component_name Sort.type1 component_function_type (tSort Sort.type0)].
Definition component_eta_local_codomain := tProd component_name Sort.type0 Sort.type0 component_B (tRel 1).
Definition component_eta_beta_alias := tApp component_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0)
  (tLambda component_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tProd component_name Sort.type0 Sort.type0 (tRel 0) (tRel 1)))
  (component_eta_alias_chain 24).
Definition component_eta_beta_reduct := tProd component_name Sort.type0 Sort.type0
  (component_eta_alias_chain 24) (component_eta_alias_chain 24).

Definition component_fix_later_block :=
  [{| dname := component_name; dtype := component_fix_two_type; dsort := Sort.type0; rarg := 1;
      dbody := tLambda component_name Sort.type0 Sort.type0 component_B component_function_type
        (tLambda component_name Sort.type0 Sort.type0 component_B component_B (tRel 0)) |}].
Definition component_fix_binary_apply ds first last :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (tApp component_name Sort.type0 Sort.type0 component_B component_function_type (tFix ds 0) first) last.
Definition component_fix_argument_beta :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B component_identity component_true.

Section RecursiveRefutations.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥)
  (normalize : normalization_function (Σ := component_recursive_env)).
Local Definition recursive_compare : typed_view_comparator (Σ := component_recursive_env) :=
  fun Γ t u A s ht hu hs => isconv_term_view wfΣ hInj hNorm hComparison ht hu hs.
Local Definition recursive_deep : typed_view_comparator (Σ := component_recursive_env) :=
  fun Γ t u A s ht hu hs => isconv_term wfΣ hInj hNorm hComparison normalize ht hu hs.

Example retained_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison recursive_compare recursive_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison recursive_compare recursive_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison recursive_compare recursive_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.
Example structural_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.
Example structural_step_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison recursive_compare recursive_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison recursive_compare recursive_deep ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_step_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_step wfΣ hInj hNorm hComparison recursive_compare recursive_deep ht hu hs) = false.
Proof. reflexivity. Qed.
Example reducing_fixpoint_is_not_an_opaque_head
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_mutual_fix_block component_false) component_false) component_B ∥) :
  option_map (fun _ => true) (retained_opaque_head_typed wfΣ hInj hNorm hComparison
    (component_fix_apply (component_mutual_fix_block component_false) component_false) ht) = None.
Proof. reflexivity. Qed.

Example fix_refutation_preserves_spine_inputs
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some
     (PCUICToTemplate.trans (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)),
      PCUICToTemplate.trans (component_fix_apply (component_mutual_fix_block component_true) (tRel 0))).
Proof. reflexivity. Qed.

Example fix_refutation_computes_in_vm
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
Example retained_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_nested_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_false) 0) component_fix_two_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_true) 0) component_fix_two_type ∥)
    (hs : ∥ typing component_recursive_env [] component_fix_two_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_cofix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_false) 0) component_cofix_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_true) 0) component_cofix_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_cofix_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_dependent_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 2) 0) component_dependent_function ∥)
    (hu : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 3) 0) component_dependent_function ∥)
    (hs : ∥ typing component_recursive_env component_dependent_fix_context component_dependent_function (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_mutual_fix_block component_false) 0) component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_mutual_fix_block component_true) 0) component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_mutual_fix_block component_false) 0) component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix component_fix_changed_type 0) component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_accepts_zeta
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_zeta_false) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = true.
Proof. reflexivity. Qed.

Example structural_function_fix_refutation_preserves_inputs
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  (match isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans (tFix (component_fix_block component_false) 0),
               PCUICToTemplate.trans (tFix (component_fix_block component_true) 0)).
Proof. reflexivity. Qed.

Example structural_function_fix_refutation_computes_in_vm
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

Example structural_function_fix_type_alias
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) (component_eta_alias component_function_type) ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0) (component_eta_alias component_function_type) ∥)
    (hs : ∥ typing component_recursive_env [] (component_eta_alias component_function_type) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_nested_function_codomain_alias
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_false) 0) component_eta_nested_alias ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_true) 0) component_eta_nested_alias ∥)
    (hs : ∥ typing component_recursive_env [] component_eta_nested_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_dependent_function_codomain_alias
    (ht : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 2) 0) component_eta_dependent_alias ∥)
    (hu : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 3) 0) component_eta_dependent_alias ∥)
    (hs : ∥ typing component_recursive_env component_dependent_fix_context component_eta_dependent_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_local_type_alias
    (ht : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_block component_false) 0) (tRel 0) ∥)
    (hu : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_block component_true) 0) (tRel 0) ∥)
    (hs : ∥ typing component_recursive_env component_eta_local_alias_context (tRel 0) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_local_codomain_alias
    (ht : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_two_block component_false) 0) component_eta_local_codomain ∥)
    (hu : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_two_block component_true) 0) component_eta_local_codomain ∥)
    (hs : ∥ typing component_recursive_env component_eta_local_alias_context component_eta_local_codomain (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_cofix_type_alias
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_false) 0) (component_eta_alias component_cofix_function_type) ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_true) 0) (component_eta_alias component_cofix_function_type) ∥)
    (hs : ∥ typing component_recursive_env [] (component_eta_alias component_cofix_function_type) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_growing_beta_type_alias
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) component_eta_beta_alias ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0) component_eta_beta_alias ∥)
    (hs : ∥ typing component_recursive_env [] component_eta_beta_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_alias_zeta_acceptance
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) (component_eta_alias component_function_type) ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_zeta_false) 0) (component_eta_alias component_function_type) ∥)
    (hs : ∥ typing component_recursive_env [] (component_eta_alias component_function_type) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = true.
Proof. reflexivity. Qed.

Example beta_type_alias_increases_size :
  Nat.ltb (size component_eta_beta_alias) (size component_eta_beta_reduct) = true.
Proof. reflexivity. Qed.

Example structural_alias_refutation_preserves_inputs
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      (component_eta_alias component_function_type) ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      (component_eta_alias component_function_type) ∥)
    (hs : ∥ typing component_recursive_env [] (component_eta_alias component_function_type) (tSort Sort.type0) ∥) :
  (match isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans (tFix (component_fix_block component_false) 0),
               PCUICToTemplate.trans (tFix (component_fix_block component_true) 0)).
Proof. reflexivity. Qed.

Example structural_growing_beta_alias_computes_in_vm
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) component_eta_beta_alias ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0) component_eta_beta_alias ∥)
    (hs : ∥ typing component_recursive_env [] component_eta_beta_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
Example retained_local_type_alias_preserves_refutation_inputs
    (ht : ∥ typing component_recursive_env component_eta_local_alias_context
      (tFix (component_fix_block component_false) 0) (tRel 0) ∥)
    (hu : ∥ typing component_recursive_env component_eta_local_alias_context
      (tFix (component_fix_block component_true) 0) (tRel 0) ∥)
    (hs : ∥ typing component_recursive_env component_eta_local_alias_context
      (tRel 0) (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans (tFix (component_fix_block component_false) 0),
               PCUICToTemplate.trans (tFix (component_fix_block component_true) 0)).
Proof. reflexivity. Qed.

Example retained_local_codomain_alias_refutation
    (ht : ∥ typing component_recursive_env component_eta_local_alias_context
      (tFix (component_fix_two_block component_false) 0) component_eta_local_codomain ∥)
    (hu : ∥ typing component_recursive_env component_eta_local_alias_context
      (tFix (component_fix_two_block component_true) 0) component_eta_local_codomain ∥)
    (hs : ∥ typing component_recursive_env component_eta_local_alias_context
      component_eta_local_codomain (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

Example retained_case_type_alias_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      (component_type_case true component_false) ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      (component_type_case true component_false) ∥)
    (hs : ∥ typing component_recursive_env [] (component_type_case true component_false)
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.
Example fast_fix_constructor_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_beta_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_nested_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false) component_fix_argument_beta)) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_true component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_later_recursive_argument
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_binary_apply component_fix_later_block (tRel 0) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_preserves_suffix
    (ht : ∥ typing component_recursive_env []
      (component_fix_binary_apply (component_fix_two_block component_false)
        component_fix_argument_beta component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_ignores_unused_definition
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_mutual_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env []
      (component_fix_apply (component_mutual_fix_block component_true) component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example structural_fast_fix_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = true.
Proof. vm_compute. reflexivity. Qed.
End RecursiveRefutations.

(** A coinductive record is observed through projections. Its tail keeps the
    recursion guarded while its head makes unfolding computationally visible. *)
Definition component_observed : inductive :=
  {| inductive_mind := (MPfile [], "ComponentObserved"); inductive_ind := 0 |}.
Definition component_O := tInd component_observed [] [].
Definition component_observed_block : mutual_inductive_body :=
  {| ind_finite := CoFinite; ind_npars := 0; ind_params := [];
     ind_bodies := [{| ind_name := "ComponentObserved"; ind_indices := []; ind_sort := Sort.type0;
       ind_type := tSort Sort.type0; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "next";
         cstr_args := [vass component_name Sort.type0 component_O; vass component_name Sort.type0 component_B];
         cstr_indices := []; cstr_arity := 2;
         cstr_type := tProd component_name Sort.type0 Sort.type0 component_B
           (tProd component_name Sort.type0 Sort.type0 component_O component_O) |}];
       ind_projs := [{| proj_name := "head"; proj_relevance := Relevant;
                       proj_type := component_B; proj_sort := Sort.type0 |};
                     {| proj_name := "tail"; proj_relevance := Relevant;
                       proj_type := component_O; proj_sort := Sort.type0 |}];
       ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition component_observed_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := (component_observed.(inductive_mind), InductiveDecl component_observed_block) ::
       component_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_observed_cofix b :=
  [component_recursive_def component_O (tConstruct component_observed 0 [] [b; tRel 0])].
Definition component_observe c := tProj (mkProjection component_observed 0 0) [] [] Sort.type0 c.
Definition component_observed_function_type :=
  tProd component_name Sort.type0 Sort.type0 component_B component_O.
Definition component_observed_function :=
  [component_recursive_def component_observed_function_type
    (tLambda component_name Sort.type0 Sort.type0 component_B component_O
      (tConstruct component_observed 0 [] [tRel 0; tCoFix (component_observed_cofix component_false) 0]))].
Definition component_observed_apply :=
  tApp component_name Sort.type0 Sort.type0 component_B component_O
    (tCoFix component_observed_function 0) component_true.

Fixpoint component_projection_chain n :=
  match n with
  | 0 => tRel 0
  | S n => tProj (mkProjection component_observed 0 1) [] [] Sort.type0
      (component_projection_chain n)
  end.
Definition component_projection_context := [vass component_name Sort.type0 component_O].

Section ObservedCoFix.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥)
  (normalize : normalization_function (Σ := component_observed_env)).

Example fast_cofix_projection_left
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_cofix_projection_right
    (ht : ∥ typing component_observed_env [] component_true component_B ∥)
    (hu : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_cofix_projection_preserves_arguments
    (ht : ∥ typing component_observed_env [] (component_observe component_observed_apply) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. vm_compute. reflexivity. Qed.

Example fast_cofix_projection_in_case_scrutinee
    (ht : ∥ typing component_observed_env []
      (component_value_case (component_observe component_observed_apply) component_true) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_cofix_projection_refutation_preserves_inputs
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_false) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans (component_observe (tCoFix (component_observed_cofix component_false) 0)),
               PCUICToTemplate.trans component_true).
Proof. reflexivity. Qed.

Example bare_cofix_has_no_head_step :
  option_map (fun _ => true) (recursive_computational_head_step (Σ := component_observed_env) []
    (tCoFix (component_observed_cofix component_true) 0)) = None.
Proof. reflexivity. Qed.

Example case_does_not_unfold_cofix :
  option_map (fun _ => true) (recursive_computational_head_step (Σ := component_observed_env) []
    (tCase {| ci_ind := component_observed; ci_npar := 0; ci_relevance := Relevant |}
      {| pparams := []; pindices := []; puinst := []; psort := Sort.type0;
         pcontext := [vass component_name Sort.type0 component_O]; preturn := component_B |}
      (tCoFix (component_observed_cofix component_true) 0)
      [{| bcontext := [vass component_name Sort.type0 component_O; vass component_name Sort.type0 component_B];
          bbody := tRel 1 |}])) = None.
Proof. reflexivity. Qed.
(** A long stuck spine must decline quickly, with the abstract normalization
    backend left unevaluated. The timeout catches repeated prefix searches. *)
Example long_neutral_projection_head_search
    (typed : ∥ typing component_observed_env component_projection_context
      (component_projection_chain 512) component_O ∥) :
  option_map (fun _ => true) (guarded_head_step wfΣ hInj hNorm hComparison
    _ _ _ typed) = None.
Proof. Timeout 5 vm_compute. reflexivity. Qed.

End ObservedCoFix.

(** Singleton SProp elimination can observe a stuck proof when the branch
    result type agrees with the motive at that proof. *)
Definition component_irrelevant_name : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.
Definition component_sunit : inductive :=
  {| inductive_mind := (MPfile [], "ComponentSUnit"); inductive_ind := 0 |}.
Definition component_U := tInd component_sunit [] [].
Definition component_unit := tConstruct component_sunit 0 [] [].
Definition component_byproof : inductive :=
  {| inductive_mind := (MPfile [], "ComponentByProof"); inductive_ind := 0 |}.
Definition component_ByProof c := tInd component_byproof [] [c].
Definition component_singleton_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(component_byproof.(inductive_mind), InductiveDecl (component_block
          {| ind_name := "ComponentByProof"; ind_indices := [vass component_irrelevant_name sSProp component_U];
             ind_sort := Sort.type0;
             ind_type := tProd component_irrelevant_name sSProp Sort.type1 component_U (tSort Sort.type0);
             ind_type_sort := Sort.type1; ind_kelim := Some IntoAny; ind_ctors := [];
             ind_projs := []; ind_relevance := Relevant |}));
        (component_sunit.(inductive_mind), InductiveDecl (component_block
          {| ind_name := "ComponentSUnit"; ind_indices := []; ind_sort := sSProp;
             ind_type := tSort sSProp; ind_type_sort := Sort.super sSProp; ind_kelim := Some IntoAny;
             ind_ctors := [{| cstr_name := "unit"; cstr_args := []; cstr_indices := [];
               cstr_type := component_U; cstr_arity := 0 |}]; ind_projs := []; ind_relevance := Irrelevant |}))]
       ++ component_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_singleton_case result body :=
  tCase {| ci_ind := component_sunit; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_irrelevant_name sSProp component_U]; preturn := result |}
    (tRel 0) [component_branch body].
Definition component_singleton_context := [vass component_irrelevant_name sSProp component_U].
Definition component_singleton_dependent_context :=
  [vass component_irrelevant_name sSProp component_U;
   vass component_name Sort.type0 (component_ByProof component_unit)].

Definition component_singleton_function_application :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (component_singleton_case component_function_type component_identity) component_true.
Definition component_singleton_type_case :=
  tCase {| ci_ind := component_sunit; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_irrelevant_name sSProp component_U]; preturn := tSort Sort.type0 |}
    (tRel 0) [component_branch component_function_type].
Definition component_zeta_identity :=
  tLambda component_name Sort.type0 Sort.type0 component_B component_B
    (tLetIn component_name Sort.type0 (tRel 0) component_B (tRel 0) component_B).

Section SingletonGuardComparison.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥)
  (normalize : normalization_function (Σ := component_singleton_env)).

Example singleton_reflexive_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

(** The singleton step uses only the supplied recursive requests here. The
    unknown handler remains abstract, so neither a deep normalizer nor another
    complete comparison is available to compute the answer. *)
Context (unhandled : forall q : view_problem (Σ := component_singleton_env), retained_view_result q).

Let head_request (q : view_problem (Σ := component_singleton_env)) : retained_view_result q :=
  match try_isconv_head wfΣ hInj hNorm hComparison
      q.(problem_context) q.(problem_left) q.(problem_right) q.(problem_type) q.(problem_sort)
      q.(problem_left_typed) q.(problem_right_typed) q.(problem_type_sorted) with
  | Some answer => RetainedDecision q answer
  | None => unhandled q
  end.

Example singleton_source_recurses_without_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := component_singleton_case component_B component_false;
    problem_right := component_false; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.

Example singleton_application_spine_uses_recursive_guard
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_singleton_function_application component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := component_singleton_function_application;
    problem_right := component_true; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.

Example singleton_case_spine_uses_recursive_guard
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_value_case (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (component_value_case (component_singleton_case component_B component_true) component_true);
    problem_right := component_true; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.

(** Guards in selected fixpoint arguments use the retained request. The
    abstract handler prevents a fallback to a complete comparison. *)

Example fix_argument_guard_uses_recursive_comparison
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_singleton_case component_B component_false)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (component_fix_apply (component_fix_block component_true)
        (component_singleton_case component_B component_false));
    problem_right := component_true; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.


Example fix_later_argument_guard_uses_recursive_comparison
    (ht : ∥ typing component_singleton_env [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B] component_true component_B ∥)
    (hs : ∥ typing component_singleton_env [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B] component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B];
    problem_left := (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true));
    problem_right := component_true; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.


Example fix_argument_guard_preserves_suffix_without_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_binary_apply (component_fix_two_block component_false)
        (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (component_fix_binary_apply (component_fix_two_block component_false)
        (component_singleton_case component_B component_true) component_true);
    problem_right := component_false; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.


Example nested_fix_argument_guard_uses_recursive_comparison
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true))) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true)));
    problem_right := component_true; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.

(** These calls exercise the paired well-founded driver itself. Its entire
    structural continuation is abstract, so no fallback can compute a verdict. *)
Context (bilateral_finish : typed_view_attempt (Σ := component_singleton_env) ->
  typed_view_comparator (Σ := component_singleton_env)).

Example bilateral_right_guard_recurses_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context (component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context (component_singleton_case component_B component_false) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (component_false); problem_right := (component_singleton_case component_B component_false);
    problem_type := component_B; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.


Example bilateral_both_guards_recurse_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context (component_singleton_case component_B component_zeta_false) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (component_singleton_case component_B component_false); problem_right := (component_singleton_case component_B component_zeta_false);
    problem_type := component_B; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.


Example bilateral_right_fix_argument_recurses_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context (component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context (component_fix_apply (component_fix_block component_true)
        (component_singleton_case component_B component_false)) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (component_true); problem_right := (component_fix_apply (component_fix_block component_true)
        (component_singleton_case component_B component_false));
    problem_type := component_B; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.


Example bilateral_right_later_fix_argument_recurses_without_backend
    (ht : ∥ typing component_singleton_env [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B] (component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B] (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hs : ∥ typing component_singleton_env [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B] component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B];
    problem_left := (component_true); problem_right := (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true));
    problem_type := component_B; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.

Example bilateral_function_body_right_guard_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tLambda component_name Sort.type0 Sort.type0 component_B component_B (component_false)) component_function_type ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (tLambda component_name Sort.type0 Sort.type0 component_B component_B (lift0 1 (component_singleton_case component_B component_false))) component_function_type ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_function_type (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (tLambda component_name Sort.type0 Sort.type0 component_B component_B (component_false));
    problem_right := (tLambda component_name Sort.type0 Sort.type0 component_B component_B (lift0 1 (component_singleton_case component_B component_false)));
    problem_type := component_function_type; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.

Example bilateral_function_body_both_guards_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tLambda component_name Sort.type0 Sort.type0 component_B component_B (lift0 1 (component_singleton_case component_B component_false))) component_function_type ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (tLambda component_name Sort.type0 Sort.type0 component_B component_B (lift0 1 (component_singleton_case component_B component_zeta_false))) component_function_type ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_function_type (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (tLambda component_name Sort.type0 Sort.type0 component_B component_B (lift0 1 (component_singleton_case component_B component_false)));
    problem_right := (tLambda component_name Sort.type0 Sort.type0 component_B component_B (lift0 1 (component_singleton_case component_B component_zeta_false)));
    problem_type := component_function_type; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.

Example bilateral_assigned_type_guard_and_eta_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := component_identity; problem_right := component_zeta_identity;
    problem_type := component_singleton_type_case; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.

Definition component_bilateral_binary_type :=
  tProd component_name Sort.type0 Sort.type0 component_B component_function_type.
Definition component_bilateral_application_context :=
  [vass component_irrelevant_name sSProp component_U;
   vass component_name Sort.type0 component_bilateral_binary_type].
Definition component_bilateral_binary_application first second :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (tApp component_name Sort.type0 Sort.type0 component_B component_function_type (tRel 1) first) second.

Example bilateral_product_codomain_guard_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_B component_function_type) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_B (lift0 1 component_singleton_type_case)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := tProd component_name Sort.type0 Sort.type0 component_B component_function_type;
    problem_right := tProd component_name Sort.type0 Sort.type0 component_B (lift0 1 component_singleton_type_case);
    problem_type := tSort Sort.type0; problem_sort := Sort.type1; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.

Example bilateral_product_domain_guard_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_function_type component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_singleton_type_case component_B) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := tProd component_name Sort.type0 Sort.type0 component_function_type component_B;
    problem_right := tProd component_name Sort.type0 Sort.type0 component_singleton_type_case component_B;
    problem_type := tSort Sort.type0; problem_sort := Sort.type1; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.

Example bilateral_product_domain_refutation_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_function_type component_B) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := tProd component_name Sort.type0 Sort.type0 component_B component_B;
    problem_right := tProd component_name Sort.type0 Sort.type0 component_function_type component_B;
    problem_type := tSort Sort.type0; problem_sort := Sort.type1; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = false.
Proof. reflexivity. Qed.

Example bilateral_application_head_and_argument_guards_without_backend
    (ht : ∥ typing component_singleton_env component_bilateral_application_context
      (component_bilateral_binary_application component_false component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_bilateral_application_context
      (component_bilateral_binary_application (component_singleton_case component_B component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hs : ∥ typing component_singleton_env component_bilateral_application_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_bilateral_application_context;
    problem_left := component_bilateral_binary_application component_false component_true;
    problem_right := component_bilateral_binary_application (component_singleton_case component_B component_false)
      (component_singleton_case component_B component_true);
    problem_type := component_B; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = true.
Proof. reflexivity. Qed.

Example bilateral_application_head_mismatch_without_backend
    (ht : ∥ typing component_singleton_env
      [vass component_name Sort.type0 component_function_type; vass component_name Sort.type0 component_function_type]
      (tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env
      [vass component_name Sort.type0 component_function_type; vass component_name Sort.type0 component_function_type]
      (tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 1) component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env
      [vass component_name Sort.type0 component_function_type; vass component_name Sort.type0 component_function_type]
      component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := [vass component_name Sort.type0 component_function_type;
      vass component_name Sort.type0 component_function_type];
    problem_left := tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 0) component_true;
    problem_right := tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 1) component_true;
    problem_type := component_B; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = false.
Proof. reflexivity. Qed.

Example bilateral_product_codomain_refutation_without_backend
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (tProd component_name Sort.type0 Sort.type0 component_B component_function_type) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := tProd component_name Sort.type0 Sort.type0 component_B component_B;
    problem_right := tProd component_name Sort.type0 Sort.type0 component_B component_function_type;
    problem_type := tSort Sort.type0; problem_sort := Sort.type1; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = false.
Proof. reflexivity. Qed.

Example bilateral_application_argument_refutation_without_backend
    (ht : ∥ typing component_singleton_env component_bilateral_application_context
      (component_bilateral_binary_application component_false component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_bilateral_application_context
      (component_bilateral_binary_application component_true component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env component_bilateral_application_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_bilateral_application_context;
    problem_left := component_bilateral_binary_application component_false component_true;
    problem_right := component_bilateral_binary_application component_true component_true;
    problem_type := component_B; problem_sort := Sort.type0; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |} in
  conversion_answer (solve_bilateral_heads_using wfΣ hInj hNorm hComparison bilateral_finish
    parent eq_refl (view_problem_forest_supported_value wfΣ hInj hNorm hComparison parent eq_refl)
    (fun _ _ _ _ _ _ _ _ => None)) = false.
Proof. reflexivity. Qed.

Example singleton_source_residual_reduces_without_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_zeta_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := component_singleton_case component_B component_zeta_false;
    problem_right := component_false; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_guard_source wfΣ hInj hNorm hComparison parent
      (fun q _ => head_request q) (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.

(** Ordinary source steps expose the singleton before requesting its guard.
    Only the partial guarded-head attempt is available to the recursive call. *)
Let guarded_head_request (q : view_problem (Σ := component_singleton_env)) : retained_view_result q :=
  match try_isconv_term_view wfΣ hInj hNorm hComparison
      q.(problem_context) q.(problem_left) q.(problem_right) q.(problem_type) q.(problem_sort)
      q.(problem_left_typed) q.(problem_right_typed) q.(problem_type_sorted) with
  | Some answer => RetainedDecision q answer
  | None => unhandled q
  end.

Example beta_source_exposes_singleton_without_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tApp component_name Sort.type0 Sort.type0 component_B component_B
        component_identity (component_singleton_case component_B component_false)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (tApp component_name Sort.type0 Sort.type0 component_B component_B
        component_identity (component_singleton_case component_B component_false));
    problem_right := component_false; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_ordinary_source wfΣ hInj hNorm hComparison parent
      (fun q _ => guarded_head_request q)
      (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.

Example zeta_source_exposes_singleton_without_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (tLetIn component_name Sort.type0 component_true component_B
        (lift0 1 (component_singleton_case component_B component_false)) component_B) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := (tLetIn component_name Sort.type0 component_true component_B
        (lift0 1 (component_singleton_case component_B component_false)) component_B);
    problem_right := component_false; problem_type := component_B; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match compare_retained_ordinary_source wfΣ hInj hNorm hComparison parent
      (fun q _ => guarded_head_request q)
      (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some answer => conversion_answer answer
  | None => false
  end = true.
Proof. reflexivity. Qed.

Example singleton_right_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_dependent_guard_uses_proof_irrelevance
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_refutation_preserves_inputs
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans (component_singleton_case component_B component_false),
               PCUICToTemplate.trans component_true).
Proof. vm_compute. reflexivity. Qed.
Example singleton_guard_in_application_head
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_singleton_function_application component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_guard_in_relevant_case_scrutinee
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_value_case (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Context (comparison : typed_view_comparator (Σ := component_singleton_env)).

Example assigned_type_guard_recurses_without_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_singleton_context;
    problem_left := component_identity; problem_right := component_zeta_identity;
    problem_type := component_singleton_type_case; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |} in
  match inspect_retained_type_guard wfΣ hInj hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent
      (fun q lower => solve_retained_view_problem_using wfΣ hInj hNorm hComparison comparison q
        (view_problem_child_supported parent q lower))
      (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some (inl answer) => conversion_answer answer
  | _ => false
  end = true.
Proof. reflexivity. Qed.

Example singleton_assigned_type_exposes_eta
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example guarded_fix_later_recursive_argument
    (ht : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_true component_B ∥)
    (hs : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. vm_compute. reflexivity. Qed.

Example guarded_fix_recursive_argument_preserves_suffix
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_binary_apply (component_fix_two_block component_false)
        (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example nested_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true))) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

End SingletonGuardComparison.

Definition component_eqfalse : inductive :=
  {| inductive_mind := (MPfile [], "ComponentEqFalse"); inductive_ind := 0 |}.
Definition component_EqFalse b := tInd component_eqfalse [] [b].
Definition component_singleton_extra_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(component_eqfalse.(inductive_mind), InductiveDecl (component_block
         {| ind_name := "ComponentEqFalse"; ind_indices := [vass component_name Sort.type0 component_B];
            ind_sort := sSProp;
            ind_type := tProd component_name Sort.type0 (Sort.super sSProp) component_B (tSort sSProp);
            ind_type_sort := Sort.sort_of_product Sort.type0 (Sort.super sSProp);
            ind_kelim := Some IntoAny;
            ind_ctors := [{| cstr_name := "refl"; cstr_args := []; cstr_indices := [component_false];
              cstr_type := component_EqFalse component_false; cstr_arity := 0 |}];
            ind_projs := []; ind_relevance := Irrelevant |}));
        (component_observed.(inductive_mind), InductiveDecl component_observed_block)]
       ++ component_singleton_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_failed_guard_context :=
  [vass component_irrelevant_name sSProp (component_EqFalse component_true);
   vass component_name Sort.type0 (component_I component_false)].
Definition component_failed_guard_case :=
  tCase {| ci_ind := component_eqfalse; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := [component_true]; puinst := []; psort := Sort.type0;
       pcontext := [vass component_irrelevant_name sSProp (component_EqFalse (tRel 0));
                    vass component_name Sort.type0 component_B];
       preturn := component_I (tRel 1) |}
    (tRel 0) [component_branch (tRel 1)].

Definition component_stuck_case body :=
  tCase {| ci_ind := component_eqfalse; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := [component_true]; puinst := []; psort := Sort.type0;
       pcontext := [vass component_irrelevant_name sSProp (component_EqFalse (tRel 0));
                    vass component_name Sort.type0 component_B];
       preturn := component_I (tRel 1) |}
    (tRel 0) [component_branch body].
Definition component_stuck_case_zeta :=
  component_stuck_case (tLetIn component_name Sort.type0 (tRel 1) (component_I component_false)
    (tRel 0) (component_I component_false)).
Definition component_failed_guard_two_values :=
  [vass component_irrelevant_name sSProp (component_EqFalse component_true);
   vass component_name Sort.type0 (component_I component_false);
   vass component_name Sort.type0 (component_I component_false)].

Section SingletonGuardEdges.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥)
  (normalize : normalization_function (Σ := component_singleton_extra_env)).

Example failed_singleton_guard_declines_reduction
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥) :
  option_map (fun _ => true) (guarded_case_head_step wfΣ hInj hNorm hComparison
    _ _ _ ht) = None.
Proof. reflexivity. Qed.

Example singleton_guard_in_projection_scrutinee
    (ht : ∥ typing component_singleton_extra_env component_singleton_context
      (component_observe (component_singleton_case component_O
        (tCoFix (component_observed_cofix component_true) 0))) component_B ∥)
    (hu : ∥ typing component_singleton_extra_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_extra_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.
Example failed_guard_has_certified_neutral_head
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥) :
  option_map (fun _ => true) (guarded_neutral_head_typed wfΣ hInj hNorm hComparison
    component_failed_guard_case ht) = Some true.
Proof. reflexivity. Qed.

Example stuck_singleton_branch_congruence
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_stuck_case_zeta (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_context
      (component_I component_true) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.

Example stuck_singleton_branch_refutation
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 1)) (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 2)) (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_I component_true) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

End SingletonGuardEdges.

(** A rejected recursive guard verdict must suffice for both later head
    tests. The alternative guard handler and comparison backend stay abstract. *)
Section RetainedRejectedGuard.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥)
  (otherwise : typed_view_attempt (Σ := component_singleton_extra_env))
  (complete : typed_view_comparator (Σ := component_singleton_extra_env)).

Example rejected_recursive_guard_is_reused
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_context
      (component_I component_true) (tSort Sort.type0) ∥) :
  let parent := {| problem_context := component_failed_guard_context;
    problem_left := component_failed_guard_case; problem_right := component_failed_guard_case;
    problem_type := component_I component_true; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := ht;
    problem_type_sorted := hs |} in
  match inspect_retained_guard_source wfΣ hInj hNorm hComparison otherwise parent
      (fun q lower => solve_retained_view_problem_using wfΣ hInj hNorm hComparison complete q
        (view_problem_child_supported parent q lower))
      (view_problem_value_supported wfΣ hInj hNorm hComparison parent eq_refl) eq_refl with
  | Some (inr guard) =>
      (option_map (fun _ => true) (guarded_case_head_step_using wfΣ hInj hNorm hComparison guard
         _ _ _ ht),
       option_map (fun _ => true) (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guard
         component_failed_guard_case ht))
  | _ => (Some false, None)
  end = (None, Some true).
Proof. reflexivity. Qed.
End RetainedRejectedGuard.

(** These calls have no computational normalization backend in their context. *)
Fixpoint component_head_beta_chain n :=
  match n with
  | 0 => component_true
  | S n => tApp component_name Sort.type0 Sort.type0 component_B component_B
      component_identity (component_head_beta_chain n)
  end.

Definition component_head_unknown_context :=
  [vass component_name Sort.type0 component_function_type;
   vass component_name Sort.type0 component_B].
Definition component_head_unknown_left :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 0)
    (tLetIn component_name Sort.type0 (tRel 1) component_B (tRel 0) component_B).
Definition component_head_unknown_right :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 0) (tRel 1).

Section HeadComparisonWithoutNormalizer.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).

Example head_comparison_iterates_without_normalizer
    (ht : ∥ typing component_env [] (component_head_beta_chain 32) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  option_map conversion_answer (try_isconv_head wfΣ hInj hNorm hComparison
    [] _ _ _ _ ht hu hs) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example head_comparison_refutes_without_normalizer
    (ht : ∥ typing component_env []
      (tApp component_name Sort.type0 Sort.type0 component_B component_B
        component_identity component_false) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  option_map conversion_answer (try_isconv_head wfΣ hInj hNorm hComparison
    [] _ _ _ _ ht hu hs) = Some false.
Proof. vm_compute. reflexivity. Qed.

Example head_comparison_unknown_is_not_rejection
    (ht : ∥ typing component_env component_head_unknown_context component_head_unknown_left component_B ∥)
    (hu : ∥ typing component_env component_head_unknown_context component_head_unknown_right component_B ∥)
    (hs : ∥ typing component_env component_head_unknown_context component_B (tSort Sort.type0) ∥) :
  option_map conversion_answer (try_isconv_head wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hs) = None.
Proof. reflexivity. Qed.

Example neutral_type_against_sort_without_normalizer
    (ht : ∥ typing component_env [vass component_name (Sort.super Sort.type1) (tSort Sort.type1)]
      (tRel 0) (tSort Sort.type1) ∥)
    (hu : ∥ typing component_env [vass component_name (Sort.super Sort.type1) (tSort Sort.type1)]
      (tSort Sort.type0) (tSort Sort.type1) ∥)
    (hs : ∥ typing component_env [vass component_name (Sort.super Sort.type1) (tSort Sort.type1)]
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  option_map conversion_answer (try_isconv_head wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hs) = Some false.
Proof. vm_compute. reflexivity. Qed.

Example sort_against_neutral_type_without_normalizer
    (ht : ∥ typing component_env [vass component_name (Sort.super Sort.type1) (tSort Sort.type1)]
      (tSort Sort.type0) (tSort Sort.type1) ∥)
    (hu : ∥ typing component_env [vass component_name (Sort.super Sort.type1) (tSort Sort.type1)]
      (tRel 0) (tSort Sort.type1) ∥)
    (hs : ∥ typing component_env [vass component_name (Sort.super Sort.type1) (tSort Sort.type1)]
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  option_map conversion_answer (try_isconv_head wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hs) = Some false.
Proof. vm_compute. reflexivity. Qed.

Example head_comparison_sprop_without_normalizer {Γ t u A}
    (ht : ∥ typing component_env Γ t A ∥) (hu : ∥ typing component_env Γ u A ∥)
    (hs : ∥ typing component_env Γ A (tSort sSProp) ∥) :
  option_map conversion_answer (try_isconv_head wfΣ hInj hNorm hComparison
    Γ t u A sSProp ht hu hs) = Some true.
Proof.
  unfold try_isconv_head, try_isconv_with_heads.
  destruct (Classes.eq_dec t u); reflexivity.
Qed.
End HeadComparisonWithoutNormalizer.

Section GuardedComparisonWithoutNormalizer.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Let guard_compare := try_isconv_head wfΣ hInj hNorm hComparison.
Let compare := try_isconv_term_view wfΣ hInj hNorm hComparison.

Example guarded_application_without_normalizer
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_singleton_function_application component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  option_map conversion_answer (compare _ _ _ _ _ ht hu hs) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example guarded_fix_argument_without_normalizer
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  option_map conversion_answer (compare _ _ _ _ _ ht hu hs) = Some true.
Proof. vm_compute. reflexivity. Qed.
End GuardedComparisonWithoutNormalizer.

Section UndecidedGuardWithoutNormalizer.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥).
Let guard_compare := try_isconv_head wfΣ hInj hNorm hComparison.

Example undecided_guard_does_not_reduce
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥) :
  option_map (fun _ => true) (guarded_case_head_step_using wfΣ hInj hNorm hComparison
    guard_compare _ _ _ ht) = None.
Proof. vm_compute. reflexivity. Qed.

Example undecided_guard_does_not_certify_neutrality
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥) :
  option_map (fun _ => true) (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison
    guard_compare component_failed_guard_case ht) = None.
Proof. vm_compute. reflexivity. Qed.
End UndecidedGuardWithoutNormalizer.

Definition component_abstract_type_context :=
  [vass component_name Sort.type0 (tRel 2);
   vass component_name Sort.type0 (tRel 1);
   vass component_name Sort.type0
     (tProd component_name Sort.type0 Sort.type0 (tRel 0) (tRel 1));
   vass component_name Sort.type1 (tSort Sort.type0)].
Definition component_abstract_type_app arg :=
  tApp component_name Sort.type0 Sort.type0 (tRel 3) (tRel 4) (tRel 2) arg.

Section NeutralAssignedTypeComparison.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).

Example neutral_assigned_type_head_refutation_without_normalizer
    (ht : ∥ typing component_env component_abstract_type_context (tRel 1) (tRel 3) ∥)
    (hu : ∥ typing component_env component_abstract_type_context (tRel 0) (tRel 3) ∥)
    (hs : ∥ typing component_env component_abstract_type_context (tRel 3) (tSort Sort.type0) ∥) :
  option_map conversion_answer (try_isconv_head wfΣ hInj hNorm hComparison
    _ _ _ _ _ ht hu hs) = Some false.
Proof. vm_compute. reflexivity. Qed.

Example neutral_assigned_type_app_refutation_skips_normalizer
    (normalize : normalization_function (Σ := component_env))
    (ht : ∥ typing component_env component_abstract_type_context
      (component_abstract_type_app (tRel 1)) (tRel 3) ∥)
    (hu : ∥ typing component_env component_abstract_type_context
      (component_abstract_type_app (tRel 0)) (tRel 3) ∥)
    (hs : ∥ typing component_env component_abstract_type_context (tRel 3) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
End NeutralAssignedTypeComparison.

(** The inner comparison has a function type. Its head mismatch must be
    retained until the outer application can use neutral injectivity. *)
Definition component_nested_head_type :=
  tProd component_name Sort.type0 Sort.type0 component_B component_function_type.
Definition component_nested_head_context := [vass component_name Sort.type0 component_nested_head_type].
Definition component_nested_head b :=
  tApp component_name Sort.type0 Sort.type0 component_B component_function_type (tRel 0) b.
Definition component_nested_apply b :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (component_nested_head b) component_true.

Section NestedHeadRefutation.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).
Example function_typed_head_mismatch_skips_normalizer
    (normalize : normalization_function (Σ := component_env))
    (ht : ∥ typing component_env component_nested_head_context
      (component_nested_apply component_false) component_B ∥)
    (hu : ∥ typing component_env component_nested_head_context
      (component_nested_apply component_true) component_B ∥)
    (hs : ∥ typing component_env component_nested_head_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
End NestedHeadRefutation.

Definition component_record_head_context :=
  [vass component_name Sort.type0 component_observed_function_type].
Definition component_record_head b :=
  tApp component_name Sort.type0 Sort.type0 component_B component_O (tRel 0) b.

Section RecordHeadRefutation.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥).
Example record_typed_head_mismatch_skips_normalizer
    (normalize : normalization_function (Σ := component_observed_env))
    (ht : ∥ typing component_observed_env component_record_head_context
      (component_observe (component_record_head component_false)) component_B ∥)
    (hu : ∥ typing component_observed_env component_record_head_context
      (component_observe (component_record_head component_true)) component_B ∥)
    (hs : ∥ typing component_observed_env component_record_head_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.
End RecordHeadRefutation.

Section TotalTelescopeComparison.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥)
  (compare : prefix_comparator (Σ := component_env) []).

Example empty_telescope_does_not_call_comparator
    (hwf : ∥ wf_local component_env [] ∥) :
  conversion_answer (isconv_telescope_result wfΣ [] compare [] [] [] hwf
    ltac:(apply sq; constructor) ltac:(apply sq; constructor)) = true.
Proof. reflexivity. Qed.

Example let_only_telescope_does_not_call_comparator
    (hwf : ∥ wf_local component_env
      [vdef component_name Sort.type0 component_true component_B] ∥)
    (hl hr : ∥ ctx_inst (typing component_env) [] []
      [vdef component_name Sort.type0 component_true component_B] ∥) :
  conversion_answer (isconv_telescope_result wfΣ [] compare
    [vdef component_name Sort.type0 component_true component_B] [] [] hwf hl hr) = true.
Proof. reflexivity. Qed.
End TotalTelescopeComparison.

(** A case can be the function head of an application. A differing branch
    then refutes head agreement before the enclosing positive-type decision. *)
Definition component_case_function b :=
  component_case component_function_type Sort.type0 (tRel 0) component_identity
    (tLambda component_name Sort.type0 Sort.type0 component_B component_B b).
Definition component_case_function_apply b :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (component_case_function b) component_true.

Section CaseFunctionHeadRefutation.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).
Example function_typed_case_branch_mismatch_skips_normalizer
    (normalize : normalization_function (Σ := component_env))
    (ht : ∥ typing component_env component_value_context
      (component_case_function_apply component_false) component_B ∥)
    (hu : ∥ typing component_env component_value_context
      (component_case_function_apply component_true) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.
End CaseFunctionHeadRefutation.

Definition component_case_function_on c :=
  component_case component_function_type Sort.type0 c component_identity component_identity.
Definition component_case_function_on_apply c :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (component_case_function_on c) component_true.

Section CaseFunctionHeadComparison.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).
Example function_typed_case_scrutinee_mismatch_skips_normalizer
    (normalize : normalization_function (Σ := component_env))
    (ht : ∥ typing component_env
      [vass component_name Sort.type0 component_B; vass component_name Sort.type0 component_B]
      (component_case_function_on_apply (tRel 0)) component_B ∥)
    (hu : ∥ typing component_env
      [vass component_name Sort.type0 component_B; vass component_name Sort.type0 component_B]
      (component_case_function_on_apply (tRel 1)) component_B ∥)
    (hs : ∥ typing component_env
      [vass component_name Sort.type0 component_B; vass component_name Sort.type0 component_B]
      component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.

Example function_typed_case_branches_reduce_without_normalizer
    (normalize : normalization_function (Σ := component_env))
    (ht : ∥ typing component_env component_value_context
      (component_case_function_apply component_false) component_B ∥)
    (hu : ∥ typing component_env component_value_context
      (component_case_function_apply component_zeta_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = true.
Proof. reflexivity. Qed.
End CaseFunctionHeadComparison.

Definition component_case_record b :=
  component_case component_O Sort.type0 (tRel 0)
    (tConstruct component_observed 0 []
      [component_false; tCoFix (component_observed_cofix component_false) 0])
    (tConstruct component_observed 0 []
      [b; tCoFix (component_observed_cofix component_false) 0]).

Section CaseRecordHeadRefutation.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥).
Example record_typed_case_branch_mismatch_skips_normalizer
    (normalize : normalization_function (Σ := component_observed_env))
    (ht : ∥ typing component_observed_env component_value_context
      (component_observe (component_case_record component_false)) component_B ∥)
    (hu : ∥ typing component_observed_env component_value_context
      (component_observe (component_case_record component_true)) component_B ∥)
    (hs : ∥ typing component_observed_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.
End CaseRecordHeadRefutation.

(** Both recursive arguments are neutral. The annotation mismatch is decided
    before comparing the fixpoint blocks or computing any deep normal form. *)
Definition component_large_fix_domain := component_P component_B.
Definition component_large_fix_type :=
  tProd component_name Sort.type1 Sort.type0 component_large_fix_domain component_B.
Definition component_large_fix_block :=
  [component_recursive_def component_large_fix_type
    (tLambda component_name Sort.type1 Sort.type0 component_large_fix_domain component_B component_false)].
Definition component_mixed_fix_context :=
  [vass component_name Sort.type0 component_B;
   vass component_name Sort.type1 component_large_fix_domain].
Definition component_large_fix_apply :=
  tApp component_name Sort.type1 Sort.type0 component_large_fix_domain component_B
    (tFix component_large_fix_block 0) (tRel 1).

Section ApplicationAnnotationRefutation.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).
Example blocked_fix_annotation_mismatch_skips_normalizer
    (normalize : normalization_function (Σ := component_env))
    (ht : ∥ typing component_env component_mixed_fix_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_env component_mixed_fix_context
      component_large_fix_apply component_B ∥)
    (hs : ∥ typing component_env component_mixed_fix_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hs) = false.
Proof. reflexivity. Qed.
End ApplicationAnnotationRefutation.

(** Product requests retain distinct binder contexts and annotation types.
    The continuation is abstract in these tests. *)
Definition origin_other_name : aname := {| binder_name := nNamed "right"; binder_relevance := Relevant |}.
Definition origin_product_left := tProd component_name Sort.type0 Sort.type0 component_B component_B.
Definition origin_product_right := tProd origin_other_name Sort.type0 Sort.type0 component_zeta_B component_zeta_B.
Definition origin_product_bad := tProd origin_other_name Sort.type0 Sort.type0 component_zeta_B component_function_type.
Definition origin_product_dependent_left := tProd component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0)).
Definition origin_product_dependent_right := tProd origin_other_name Sort.type0 Sort.type0 component_zeta_B
  (tLetIn component_name Sort.type0 (tRel 0) component_B (component_I (tRel 0)) (tSort Sort.type0)).
Definition origin_product_nested_left := tProd component_name Sort.type0 Sort.type0 component_B origin_product_left.
Definition origin_product_nested_right := tProd origin_other_name Sort.type0 Sort.type0 component_zeta_B origin_product_right.
Section OriginsTests.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥)
  (finish : typed_view_attempt (Σ := component_env) -> typed_view_comparator (Σ := component_env)).
Definition compare_origin_test {t u}
    (ht : ∥ typing component_env [] t (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] u (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :=
 let p := {| problem_context := []; problem_left := t; problem_right := u; problem_type := tSort Sort.type0;
   problem_sort := Sort.type1; problem_kind := CompareValue; problem_left_typed := ht;
   problem_right_typed := hu; problem_type_sorted := hs |} in
 let request := {| origin_request := p; request_origin := view_problem_own_origin p |} in
 retained_value_decision p eq_refl (solve_origin_problems_using wfΣ hInj hNorm hComparison finish
   request (origin_forest_supported_value wfΣ hInj hNorm hComparison request eq_refl)
   (fun _ _ _ _ _ _ _ _ => None)).
Example origin_products_both_components_change
    (ht : ∥ typing component_env [] origin_product_left (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] origin_product_right (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
 conversion_answer (compare_origin_test ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_products_dependent_binder
    (ht : ∥ typing component_env [] origin_product_dependent_left (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] origin_product_dependent_right (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
 conversion_answer (compare_origin_test ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_products_nested_binders
    (ht : ∥ typing component_env [] origin_product_nested_left (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] origin_product_nested_right (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
 conversion_answer (compare_origin_test ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_products_refutation
    (ht : ∥ typing component_env [] origin_product_left (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] origin_product_bad (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
 conversion_answer (compare_origin_test ht hu hs) = false.
Proof. reflexivity. Qed.
Context (origin_backend : typed_view_comparator (Σ := component_env)).
Example origin_products_public_entry_skips_backend
    (ht : ∥ typing component_env [] origin_product_dependent_left (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] origin_product_dependent_right (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
 conversion_answer (isconv_term_view_using wfΣ hInj hNorm hComparison origin_backend ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_products_refutation_keeps_inputs
    (ht : ∥ typing component_env [] origin_product_left (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] origin_product_bad (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
 (match compare_origin_test ht hu hs with
  | ConvSuccess _ => None
  | ConvError e _ => Some (e.(error_left), e.(error_right)) end) =
 Some (PCUICToTemplate.trans origin_product_left, PCUICToTemplate.trans origin_product_bad).
Proof. reflexivity. Qed.
End OriginsTests.

Definition origin_application_context := [vass component_name Sort.type0 component_function_type].
Definition origin_application_left := tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 0) component_false.
Definition origin_application_right := tApp origin_other_name Sort.type0 Sort.type0 component_zeta_B component_zeta_B (tRel 0) component_zeta_false.
Definition origin_poly_left := tApp component_name Sort.type0 Sort.type0 component_B component_B (component_domain_head component_B) component_false.
Definition origin_poly_right := tApp origin_other_name Sort.type0 Sort.type0 component_zeta_B component_zeta_B (component_domain_head component_zeta_B) component_zeta_false.
Definition origin_poly_bad := tApp origin_other_name Sort.type0 Sort.type0 component_zeta_B component_zeta_B (component_domain_head component_zeta_B) component_true.
Definition origin_dependent_context := [vass component_name Sort.type0 component_dependent_function].
Definition origin_dependent_left := tApp component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0)) (tRel 0) component_false.
Definition origin_dependent_right := tApp origin_other_name Sort.type0 Sort.type0 component_zeta_B
  (tLetIn component_name Sort.type0 (tRel 0) component_B (component_I (tRel 0)) (tSort Sort.type0))
  (tRel 0) component_zeta_false.
Section OriginApplicationTests.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥)
  (finish : typed_view_attempt (Σ := component_env) -> typed_view_comparator (Σ := component_env)).
Definition compare_origin_application_test {Γ t u A s}
    (ht : ∥ typing component_env Γ t A ∥) (hu : ∥ typing component_env Γ u A ∥)
    (hs : ∥ typing component_env Γ A (tSort s) ∥) :=
 let p := {| problem_context := Γ; problem_left := t; problem_right := u; problem_type := A;
   problem_sort := s; problem_kind := CompareValue; problem_left_typed := ht;
   problem_right_typed := hu; problem_type_sorted := hs |} in
 let request := {| origin_request := p; request_origin := view_problem_own_origin p |} in
 retained_value_decision p eq_refl (solve_origin_problems_using wfΣ hInj hNorm hComparison finish
   request (origin_forest_supported_value wfΣ hInj hNorm hComparison request eq_refl)
   (fun _ _ _ _ _ _ _ _ => None)).
Example origin_application_changed_annotations
    (ht : ∥ typing component_env origin_application_context origin_application_left (component_B) ∥)
    (hu : ∥ typing component_env origin_application_context origin_application_right (component_B) ∥)
    (hs : ∥ typing component_env origin_application_context (component_B) (tSort Sort.type0) ∥) :
 conversion_answer (compare_origin_application_test ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_application_neutral_head_changed_annotations
    (ht : ∥ typing component_env component_domain_context origin_poly_left (component_B) ∥)
    (hu : ∥ typing component_env component_domain_context origin_poly_right (component_B) ∥)
    (hs : ∥ typing component_env component_domain_context (component_B) (tSort Sort.type0) ∥) :
 conversion_answer (compare_origin_application_test ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_application_argument_refutation
    (ht : ∥ typing component_env component_domain_context origin_poly_left (component_B) ∥)
    (hu : ∥ typing component_env component_domain_context origin_poly_bad (component_B) ∥)
    (hs : ∥ typing component_env component_domain_context (component_B) (tSort Sort.type0) ∥) :
 conversion_answer (compare_origin_application_test ht hu hs) = false.
Proof. reflexivity. Qed.
Example origin_application_domain_refutation
    (ht : ∥ typing component_env component_domain_context component_domain_left (component_B) ∥)
    (hu : ∥ typing component_env component_domain_context component_domain_right (component_B) ∥)
    (hs : ∥ typing component_env component_domain_context (component_B) (tSort Sort.type0) ∥) :
 conversion_answer (compare_origin_application_test ht hu hs) = false.
Proof. reflexivity. Qed.
Example origin_application_dependent_codomain
    (ht : ∥ typing component_env origin_dependent_context origin_dependent_left (component_I component_false) ∥)
    (hu : ∥ typing component_env origin_dependent_context origin_dependent_right (component_I component_false) ∥)
    (hs : ∥ typing component_env origin_dependent_context (component_I component_false) (tSort Sort.type0) ∥) :
 conversion_answer (compare_origin_application_test ht hu hs) = true.
Proof. reflexivity. Qed.
End OriginApplicationTests.

Definition origin_guard_context :=
  [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_function_type].
Definition origin_guard_application_left arg :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B (tRel 1) arg.
Definition origin_guard_application_right arg :=
  tApp origin_other_name Sort.type0 Sort.type0 component_zeta_B component_zeta_B (tRel 1) arg.
Definition origin_guard_product_left :=
  tProd component_name Sort.type0 Sort.type0 component_B component_function_type.
Definition origin_guard_product_right :=
  tProd origin_other_name Sort.type0 Sort.type0 component_zeta_B (lift0 1 component_singleton_type_case).
Section OriginGuardTests.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥)
  (finish : typed_view_attempt (Σ := component_singleton_env) -> typed_view_comparator (Σ := component_singleton_env)).
Definition compare_origin_guard_test {Γ t u A s}
    (ht : ∥ typing component_singleton_env Γ t A ∥) (hu : ∥ typing component_singleton_env Γ u A ∥)
    (hs : ∥ typing component_singleton_env Γ A (tSort s) ∥) :=
 let p := {| problem_context := Γ; problem_left := t; problem_right := u; problem_type := A;
   problem_sort := s; problem_kind := CompareValue; problem_left_typed := ht;
   problem_right_typed := hu; problem_type_sorted := hs |} in
 let request := {| origin_request := p; request_origin := view_problem_own_origin p |} in
 retained_value_decision p eq_refl (solve_origin_problems_using wfΣ hInj hNorm hComparison finish
   request (origin_forest_supported_value wfΣ hInj hNorm hComparison request eq_refl)
   (fun _ _ _ _ _ _ _ _ => None)).
Example origin_right_guard_at_original_argument_type
    (ht : ∥ typing component_singleton_env origin_guard_context (origin_guard_application_left component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env origin_guard_context
      (origin_guard_application_right (component_singleton_case component_B component_false)) component_B ∥)
    (hs : ∥ typing component_singleton_env origin_guard_context component_B (tSort Sort.type0) ∥) :
 conversion_answer (compare_origin_guard_test ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_both_guards_at_distinct_argument_types
    (ht : ∥ typing component_singleton_env origin_guard_context
      (origin_guard_application_left (component_singleton_case component_B component_false)) component_B ∥)
    (hu : ∥ typing component_singleton_env origin_guard_context
      (origin_guard_application_right (component_singleton_case component_B component_zeta_false)) component_B ∥)
    (hs : ∥ typing component_singleton_env origin_guard_context component_B (tSort Sort.type0) ∥) :
 conversion_answer (compare_origin_guard_test ht hu hs) = true.
Proof. reflexivity. Qed.
Example origin_right_guard_under_converted_binder
    (ht : ∥ typing component_singleton_env component_singleton_context origin_guard_product_left (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context origin_guard_product_right (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
 conversion_answer (compare_origin_guard_test ht hu hs) = true.
Proof. reflexivity. Qed.
End OriginGuardTests.

(** The attempt-shaped congruence. No normalization function is in scope in
    this section, so every verdict below is reached without one; [None] would
    mean undecided, never a guess. *)
Section AttemptCongruence.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).

Definition attempt_I := tInd component_indexed [] [component_true].
Definition attempt_arrow (A B : term) :=
  tProd component_name Sort.type0 Sort.type0 A B.
Definition attempt_zeta (b : term) :=
  tLetIn component_name Sort.type1 b (tSort Sort.type0) (tRel 0) (tSort Sort.type0).
Definition attempt_zeta_value (b : term) :=
  tLetIn component_name Sort.type0 b component_B (tRel 0) component_B.

Definition attempt_answer {Γ t u} (ht : ∥ typing component_env Γ t (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env Γ u (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :=
  option_map conversion_answer
    (try_isconv_term_view_congruence wfΣ hInj hNorm hComparison Γ t u
      (tSort Sort.type0) Sort.type1 ht hu hs).

Definition attempt_answer_without_congruence {Γ t u}
    (ht : ∥ typing component_env Γ t (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env Γ u (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :=
  option_map conversion_answer
    (try_isconv_term_view wfΣ hInj hNorm hComparison Γ t u
      (tSort Sort.type0) Sort.type1 ht hu hs).

(** Before: the head-shape attempt leaves two products undecided. *)
Example attempt_without_congruence_leaves_products_undecided
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] (attempt_arrow component_B attempt_I) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer_without_congruence ht hu hs = None.
Proof. reflexivity. Qed.

Example attempt_product_codomain_refutation
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] (attempt_arrow component_B attempt_I) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_product_domain_refutation
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] (attempt_arrow attempt_I component_B) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some false.
Proof. reflexivity. Qed.

(** The codomain needs a zeta step, which the component's own head reduction
    takes; this is the over-rejection guard for the family. *)
Example attempt_product_accepts_after_zeta
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] (attempt_arrow component_B (attempt_zeta component_B)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_nested_product_refutation
    (ht : ∥ typing component_env []
      (attempt_arrow component_B (attempt_arrow component_B component_B)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env []
      (attempt_arrow component_B (attempt_arrow component_B attempt_I)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_nested_product_accepts
    (ht : ∥ typing component_env []
      (attempt_arrow component_B (attempt_arrow component_B component_B)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env []
      (attempt_arrow (attempt_zeta component_B) (attempt_arrow component_B (attempt_zeta component_B)))
      (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some true.
Proof. reflexivity. Qed.
(** Products whose stored annotations disagree. The agreement Property1 gives
    for two products carries the binder's relevance and both stored sorts, so
    a mismatch refutes the pair by its heads; before, it reached the deep
    comparator. *)
Definition attempt_irrelevant_name : aname :=
  {| binder_name := nAnon; binder_relevance := Irrelevant |}.

Example attempt_product_relevance_refutation
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env []
      (tProd attempt_irrelevant_name Sort.type0 Sort.type0 component_B component_B)
      (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_product_domain_sort_refutation
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env []
      (tProd component_name Sort.type1 Sort.type0 component_B component_B)
      (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some false.
Proof. reflexivity. Qed.

(** The head-shape attempt alone now decides that pair too, since the
    refutation is a head shape. *)
Example attempt_without_congruence_refutes_mismatched_products
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env []
      (tProd component_name Sort.type1 Sort.type0 component_B component_B)
      (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer_without_congruence ht hu hs = Some false.
Proof. reflexivity. Qed.
(** The bridge from a total attempt to a complete comparator computes on
    the attempt alone: the totality proof is an arbitrary hypothesis here and
    is never inspected where the attempt answers. *)
Example total_comparator_computes_without_its_proof
    (total : attempt_total (try_isconv_term_view_congruence wfΣ hInj hNorm hComparison))
    (ht : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] (attempt_arrow component_B attempt_I) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (total_comparator_of_attempt _ total [] _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.
(** Applications of a variable. [f : B -> B] and [g : B -> B -> B] are
    neutral heads, and [B] is a relevant nonrecord inductive, so the
    comparison type is positive. *)
Definition attempt_app (head arg : term) :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B head arg.
Definition attempt_unary_context := [vass component_name Sort.type0 (attempt_arrow component_B component_B)].
Definition attempt_binary_context :=
  [vass component_name Sort.type0 (attempt_arrow component_B (attempt_arrow component_B component_B))].
Definition attempt_partial (head arg : term) :=
  tApp component_name Sort.type0 Sort.type0 component_B (attempt_arrow component_B component_B) head arg.

Definition attempt_answer_at {Γ t u A s} (ht : ∥ typing component_env Γ t A ∥)
    (hu : ∥ typing component_env Γ u A ∥)
    (hs : ∥ typing component_env Γ A (tSort s) ∥) :=
  option_map conversion_answer
    (try_isconv_term_view_congruence wfΣ hInj hNorm hComparison Γ t u A s ht hu hs).

Example attempt_without_congruence_leaves_applications_undecided
    (ht : ∥ typing component_env attempt_unary_context (attempt_app (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env attempt_unary_context
      (attempt_app (tRel 0) (attempt_zeta_value component_true)) component_B ∥)
    (hs : ∥ typing component_env attempt_unary_context component_B (tSort Sort.type0) ∥) :
  option_map conversion_answer
    (try_isconv_term_view wfΣ hInj hNorm hComparison _ _ _ _ _ ht hu hs) = None.
Proof. reflexivity. Qed.

Example attempt_application_accepts_after_zeta
    (ht : ∥ typing component_env attempt_unary_context (attempt_app (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env attempt_unary_context
      (attempt_app (tRel 0) (attempt_zeta_value component_true)) component_B ∥)
    (hs : ∥ typing component_env attempt_unary_context component_B (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_application_argument_refutation
    (ht : ∥ typing component_env attempt_unary_context (attempt_app (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env attempt_unary_context (attempt_app (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env attempt_unary_context component_B (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

(** Two arguments: the outer argument agrees after a zeta step, the inner one
    is refuted through the head comparison of the outer application. *)
Example attempt_spine_inner_argument_refutation
    (ht : ∥ typing component_env attempt_binary_context
      (attempt_app (attempt_partial (tRel 0) component_true) component_false) component_B ∥)
    (hu : ∥ typing component_env attempt_binary_context
      (attempt_app (attempt_partial (tRel 0) component_false) (attempt_zeta_value component_false)) component_B ∥)
    (hs : ∥ typing component_env attempt_binary_context component_B (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_spine_accepts
    (ht : ∥ typing component_env attempt_binary_context
      (attempt_app (attempt_partial (tRel 0) (attempt_zeta_value component_true)) component_false) component_B ∥)
    (hu : ∥ typing component_env attempt_binary_context
      (attempt_app (attempt_partial (tRel 0) component_true) (attempt_zeta_value component_false)) component_B ∥)
    (hs : ∥ typing component_env attempt_binary_context component_B (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some true.
Proof. reflexivity. Qed.

(** At a product type, eta reaches a positive result type before using the
    refuted argument agreement. Certificate descent permits the expansion. *)
Example attempt_partial_application_refutation_via_eta
    (ht : ∥ typing component_env attempt_binary_context
      (attempt_partial (tRel 0) component_true) (attempt_arrow component_B component_B) ∥)
    (hu : ∥ typing component_env attempt_binary_context
      (attempt_partial (tRel 0) component_false) (attempt_arrow component_B component_B) ∥)
    (hs : ∥ typing component_env attempt_binary_context
      (attempt_arrow component_B component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

(** And acceptance at a product type does not need eta. *)
Example attempt_partial_application_accepts
    (ht : ∥ typing component_env attempt_binary_context
      (attempt_partial (tRel 0) component_true) (attempt_arrow component_B component_B) ∥)
    (hu : ∥ typing component_env attempt_binary_context
      (attempt_partial (tRel 0) (attempt_zeta_value component_true)) (attempt_arrow component_B component_B) ∥)
    (hs : ∥ typing component_env attempt_binary_context
      (attempt_arrow component_B component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some true.
Proof. reflexivity. Qed.
(** An inner application whose stored domain sort differs. The agreement
    compares stored sorts, so the mismatch refutes the inner agreement, which
    refutes the outer one through the head, and the outer type is positive. *)
Definition attempt_partial_at (sA : sort) (head arg : term) :=
  tApp component_name sA Sort.type0 component_B (attempt_arrow component_B component_B) head arg.

Example attempt_spine_annotation_refutation
    (ht : ∥ typing component_env attempt_binary_context
      (attempt_app (attempt_partial_at Sort.type0 (tRel 0) component_true) component_false) component_B ∥)
    (hu : ∥ typing component_env attempt_binary_context
      (attempt_app (attempt_partial_at Sort.type1 (tRel 0) component_true) component_false) component_B ∥)
    (hs : ∥ typing component_env attempt_binary_context component_B (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

(** Three arguments, refuted at the first. *)
Definition attempt_ternary_context :=
  [vass component_name Sort.type0
    (attempt_arrow component_B (attempt_arrow component_B (attempt_arrow component_B component_B)))].
Definition attempt_apply3 (x y z : term) :=
  attempt_app
    (tApp component_name Sort.type0 Sort.type0 component_B (attempt_arrow component_B component_B)
      (tApp component_name Sort.type0 Sort.type0 component_B
        (attempt_arrow component_B (attempt_arrow component_B component_B)) (tRel 0) x) y) z.

Example attempt_three_argument_spine_refutation
    (ht : ∥ typing component_env attempt_ternary_context
      (attempt_apply3 component_true component_false component_false) component_B ∥)
    (hu : ∥ typing component_env attempt_ternary_context
      (attempt_apply3 component_false (attempt_zeta_value component_false) component_false) component_B ∥)
    (hs : ∥ typing component_env attempt_ternary_context component_B (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_three_argument_spine_accepts
    (ht : ∥ typing component_env attempt_ternary_context
      (attempt_apply3 component_true component_false (attempt_zeta_value component_false)) component_B ∥)
    (hu : ∥ typing component_env attempt_ternary_context
      (attempt_apply3 (attempt_zeta_value component_true) component_false component_false) component_B ∥)
    (hs : ∥ typing component_env attempt_ternary_context component_B (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some true.
Proof. reflexivity. Qed.
(** Function eta. [f] and [g] are variables of type [B -> B]. *)
Definition attempt_lambda (body : term) :=
  tLambda component_name Sort.type0 Sort.type0 component_B component_B body.
Definition attempt_two_functions :=
  [vass component_name Sort.type0 (attempt_arrow component_B component_B);
   vass component_name Sort.type0 (attempt_arrow component_B component_B)].

(** [fun x => f x] against [f]: the expansion of the lambda beta reduces to
    the expansion of the variable. *)
Example attempt_eta_expanded_variable_accepts
    (ht : ∥ typing component_env attempt_unary_context
      (attempt_lambda (attempt_app (tRel 1) (tRel 0))) (attempt_arrow component_B component_B) ∥)
    (hu : ∥ typing component_env attempt_unary_context (tRel 0) (attempt_arrow component_B component_B) ∥)
    (hs : ∥ typing component_env attempt_unary_context
      (attempt_arrow component_B component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_eta_accepts_after_zeta
    (ht : ∥ typing component_env attempt_unary_context
      (attempt_lambda (attempt_app (tRel 1) (attempt_zeta_value (tRel 0)))) (attempt_arrow component_B component_B) ∥)
    (hu : ∥ typing component_env attempt_unary_context (tRel 0) (attempt_arrow component_B component_B) ∥)
    (hs : ∥ typing component_env attempt_unary_context
      (attempt_arrow component_B component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_eta_constant_functions_refuted
    (ht : ∥ typing component_env [] (attempt_lambda component_true) (attempt_arrow component_B component_B) ∥)
    (hu : ∥ typing component_env [] (attempt_lambda component_false) (attempt_arrow component_B component_B) ∥)
    (hs : ∥ typing component_env [] (attempt_arrow component_B component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

(** [fun x => g x] against [f]: the bodies are applications of distinct
    variables at a positive type, and that refutation is carried back
    through eta. *)
Example attempt_eta_distinct_variables_refuted
    (ht : ∥ typing component_env attempt_two_functions
      (attempt_lambda (attempt_app (tRel 1) (tRel 0))) (attempt_arrow component_B component_B) ∥)
    (hu : ∥ typing component_env attempt_two_functions (tRel 1) (attempt_arrow component_B component_B) ∥)
    (hs : ∥ typing component_env attempt_two_functions
      (attempt_arrow component_B component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

(** Two functions of two arguments, differing in the second result. *)
Example attempt_eta_curried_refuted
    (ht : ∥ typing component_env []
      (tLambda component_name Sort.type0 Sort.type0 component_B (attempt_arrow component_B component_B)
        (attempt_lambda component_true))
      (attempt_arrow component_B (attempt_arrow component_B component_B)) ∥)
    (hu : ∥ typing component_env []
      (tLambda component_name Sort.type0 Sort.type0 component_B (attempt_arrow component_B component_B)
        (attempt_lambda component_false))
      (attempt_arrow component_B (attempt_arrow component_B component_B)) ∥)
    (hs : ∥ typing component_env []
      (attempt_arrow component_B (attempt_arrow component_B component_B)) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_application_at_type_alias
    (ht : ∥ typing component_env attempt_unary_context
      (attempt_app (tRel 0) component_true) (attempt_zeta component_B) ∥)
    (hu : ∥ typing component_env attempt_unary_context
      (attempt_app (tRel 0) (attempt_zeta_value component_true)) (attempt_zeta component_B) ∥)
    (hs : ∥ typing component_env attempt_unary_context
      (attempt_zeta component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some true.
Proof. reflexivity. Qed.

(** Eta may grow both sources. Comparing application heads in neutral mode
    prevents repeating the same function expansion. *)
Example attempt_eta_distinct_neutral_functions_refuted
    (ht : ∥ typing component_env attempt_two_functions (tRel 0)
      (attempt_arrow component_B component_B) ∥)
    (hu : ∥ typing component_env attempt_two_functions (tRel 1)
      (attempt_arrow component_B component_B) ∥)
    (hs : ∥ typing component_env attempt_two_functions
      (attempt_arrow component_B component_B) (tSort Sort.type0) ∥) :
  attempt_answer_at ht hu hs = Some false.
Proof. reflexivity. Qed.

(** Zeta can duplicate a type larger than the whole unreduced comparison.
    Component recursion must follow certificates, rather than syntax size. *)
Fixpoint attempt_large_type n : term :=
  match n with
  | 0 => component_B
  | S n => attempt_arrow component_B (attempt_large_type n)
  end.
Definition attempt_duplicate_body := attempt_arrow (tRel 0) (tRel 1).
Definition attempt_duplicate_body_zeta := attempt_arrow (tRel 0) (attempt_zeta (tRel 1)).
Definition attempt_duplicate body :=
  tLetIn component_name Sort.type1 (attempt_large_type 20) (tSort Sort.type0)
    body (tSort Sort.type0).
Definition attempt_growing_product body := attempt_arrow component_B (attempt_duplicate body).

Example attempt_accepts_after_component_size_growth
    (ht : ∥ typing component_env [] (attempt_growing_product attempt_duplicate_body) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] (attempt_growing_product attempt_duplicate_body_zeta) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_accepts_after_component_size_growth_reversed
    (ht : ∥ typing component_env [] (attempt_growing_product attempt_duplicate_body_zeta) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] (attempt_growing_product attempt_duplicate_body) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_refutes_after_component_size_growth
    (ht : ∥ typing component_env [] (attempt_growing_product attempt_duplicate_body) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env []
      (attempt_growing_product (attempt_arrow (tRel 0) attempt_I)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_nested_component_size_growth
    (ht : ∥ typing component_env []
      (attempt_arrow component_B (attempt_growing_product attempt_duplicate_body)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env []
      (attempt_arrow component_B (attempt_growing_product attempt_duplicate_body_zeta)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  attempt_answer ht hu hs = Some true.
Proof. reflexivity. Qed.

End AttemptCongruence.
