(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSize.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView.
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
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥)
  (normalize : normalization_function (Σ := component_env)).

Local Definition component_compare : typed_view_comparator (Σ := component_env) :=
  fun Γ t u A s ht hu hs => isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs.
Local Definition component_deep : typed_view_comparator (Σ := component_env) :=
  fun Γ t u A s ht hu hs => isconv_term wfΣ hInj hNorm hComparison normalize ht hu hs.

Example application_domain_refutation
    (ht : ∥ typing component_env component_domain_context component_domain_left component_B ∥)
    (hu : ∥ typing component_env component_domain_context component_domain_right component_B ∥)
    (hs : ∥ typing component_env component_domain_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_application_domain_refutation
    (ht : ∥ typing component_env component_domain_context component_domain_left component_B ∥)
    (hu : ∥ typing component_env component_domain_context component_domain_right component_B ∥)
    (hs : ∥ typing component_env component_domain_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example later_case_branch_refutation
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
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
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs with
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_domain_refutation
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_domain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example product_codomain_refutation
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_codomain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_codomain_refutation
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_codomain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example product_dependent_codomain_refutation
    (ht : ∥ typing component_env component_value_context (component_product_dependent (tRel 0)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env component_value_context (component_product_dependent (tRel 1)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env component_value_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_dependent_codomain_refutation
    (ht : ∥ typing component_env component_value_context (component_product_dependent (tRel 0)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env component_value_context (component_product_dependent (tRel 1)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env component_value_context (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example product_refutation_preserves_inputs
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_codomain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans component_function_type,
               PCUICToTemplate.trans component_product_codomain).
Proof. reflexivity. Qed.

Example product_refutation_computes_in_vm
    (ht : ∥ typing component_env [] component_function_type (tSort Sort.type0) ∥)
    (hu : ∥ typing component_env [] component_product_domain (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
Example product_refutation_at_sort_alias
    (ht : ∥ typing component_env [] component_function_type component_product_sort_alias ∥)
    (hu : ∥ typing component_env [] component_product_codomain component_product_sort_alias ∥)
    (hs : ∥ typing component_env [] component_product_sort_alias (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_product_refutation_at_sort_alias
    (ht : ∥ typing component_env [] component_function_type component_product_sort_alias ∥)
    (hu : ∥ typing component_env [] component_product_codomain component_product_sort_alias ∥)
    (hs : ∥ typing component_env [] component_product_sort_alias (tSort Sort.type1) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example relevant_iota_left_skips_normalization
    (ht : ∥ typing component_env []
      (component_value_case component_true component_true) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example relevant_iota_right_skips_normalization
    (ht : ∥ typing component_env [] component_false component_B ∥)
    (hu : ∥ typing component_env []
      (component_value_case component_false component_true) component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example parameterized_iota_substitutes_field
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example iota_in_application_head_skips_normalization
    (ht : ∥ typing component_env [] component_iota_function component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example nested_scrutinee_iota_skips_normalization
    (ht : ∥ typing component_env [] (component_nested_iota 24) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example structural_iota_skips_normalization
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hs) = true.
Proof. reflexivity. Qed.

Example relevant_iota_refutation_preserves_inputs
    (ht : ∥ typing component_env []
      (component_value_case component_true component_false) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs with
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
Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥)
  (normalize : normalization_function (Σ := component_recursive_env)).
Local Definition recursive_compare : typed_view_comparator (Σ := component_recursive_env) :=
  fun Γ t u A s ht hu hs => isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs.
Local Definition recursive_deep : typed_view_comparator (Σ := component_recursive_env) :=
  fun Γ t u A s ht hu hs => isconv_term wfΣ hInj hNorm hComparison normalize ht hu hs.

Example retained_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.
Example structural_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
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
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs with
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
Example retained_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example retained_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_nested_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_false) 0) component_fix_two_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_true) 0) component_fix_two_type ∥)
    (hs : ∥ typing component_recursive_env [] component_fix_two_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_cofix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_false) 0) component_cofix_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_true) 0) component_cofix_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_cofix_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_dependent_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 2) 0) component_dependent_function ∥)
    (hu : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 3) 0) component_dependent_function ∥)
    (hs : ∥ typing component_recursive_env component_dependent_fix_context component_dependent_function (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_mutual_fix_block component_false) 0) component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_mutual_fix_block component_true) 0) component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_mutual_fix_block component_false) 0) component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix component_fix_changed_type 0) component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_accepts_zeta
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_zeta_false) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = true.
Proof. reflexivity. Qed.

Example structural_function_fix_refutation_preserves_inputs
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  (match isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs with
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
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

Example structural_function_fix_type_alias
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) (component_eta_alias component_function_type) ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0) (component_eta_alias component_function_type) ∥)
    (hs : ∥ typing component_recursive_env [] (component_eta_alias component_function_type) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_nested_function_codomain_alias
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_false) 0) component_eta_nested_alias ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_two_block component_true) 0) component_eta_nested_alias ∥)
    (hs : ∥ typing component_recursive_env [] component_eta_nested_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_dependent_function_codomain_alias
    (ht : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 2) 0) component_eta_dependent_alias ∥)
    (hu : ∥ typing component_recursive_env component_dependent_fix_context (tFix (component_dependent_fix_block 3) 0) component_eta_dependent_alias ∥)
    (hs : ∥ typing component_recursive_env component_dependent_fix_context component_eta_dependent_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_local_type_alias
    (ht : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_block component_false) 0) (tRel 0) ∥)
    (hu : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_block component_true) 0) (tRel 0) ∥)
    (hs : ∥ typing component_recursive_env component_eta_local_alias_context (tRel 0) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_fix_local_codomain_alias
    (ht : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_two_block component_false) 0) component_eta_local_codomain ∥)
    (hu : ∥ typing component_recursive_env component_eta_local_alias_context (tFix (component_fix_two_block component_true) 0) component_eta_local_codomain ∥)
    (hs : ∥ typing component_recursive_env component_eta_local_alias_context component_eta_local_codomain (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_cofix_type_alias
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_false) 0) (component_eta_alias component_cofix_function_type) ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_cofix_function_block component_true) 0) (component_eta_alias component_cofix_function_type) ∥)
    (hs : ∥ typing component_recursive_env [] (component_eta_alias component_cofix_function_type) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_growing_beta_type_alias
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) component_eta_beta_alias ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0) component_eta_beta_alias ∥)
    (hs : ∥ typing component_recursive_env [] component_eta_beta_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. reflexivity. Qed.

Example structural_function_alias_zeta_acceptance
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) (component_eta_alias component_function_type) ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_zeta_false) 0) (component_eta_alias component_function_type) ∥)
    (hs : ∥ typing component_recursive_env [] (component_eta_alias component_function_type) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = true.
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
  (match isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs with
   | ConvSuccess _ => None
   | ConvError e _ => Some (e.(error_left), e.(error_right))
   end) = Some (PCUICToTemplate.trans (tFix (component_fix_block component_false) 0),
               PCUICToTemplate.trans (tFix (component_fix_block component_true) 0)).
Proof. reflexivity. Qed.

Example structural_growing_beta_alias_computes_in_vm
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0) component_eta_beta_alias ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0) component_eta_beta_alias ∥)
    (hs : ∥ typing component_recursive_env [] component_eta_beta_alias (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison normalize _ _ _ _ _ ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.
Example retained_local_type_alias_preserves_refutation_inputs
    (ht : ∥ typing component_recursive_env component_eta_local_alias_context
      (tFix (component_fix_block component_false) 0) (tRel 0) ∥)
    (hu : ∥ typing component_recursive_env component_eta_local_alias_context
      (tFix (component_fix_block component_true) 0) (tRel 0) ∥)
    (hs : ∥ typing component_recursive_env component_eta_local_alias_context
      (tRel 0) (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs with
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

Example retained_case_type_alias_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      (component_type_case true component_false) ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      (component_type_case true component_false) ∥)
    (hs : ∥ typing component_recursive_env [] (component_type_case true component_false)
      (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. reflexivity. Qed.
Example fast_fix_constructor_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_beta_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_nested_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false) component_fix_argument_beta)) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_true component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_later_recursive_argument
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_binary_apply component_fix_later_block (tRel 0) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_preserves_suffix
    (ht : ∥ typing component_recursive_env []
      (component_fix_binary_apply (component_fix_two_block component_false)
        component_fix_argument_beta component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_fix_ignores_unused_definition
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_mutual_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env []
      (component_fix_apply (component_mutual_fix_block component_true) component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example structural_fast_fix_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_view_well_founded wfΣ hInj hNorm hComparison
    normalize _ _ _ _ _ ht hu hs) = true.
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
Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥)
  (normalize : normalization_function (Σ := component_observed_env)).

Example fast_cofix_projection_left
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_cofix_projection_right
    (ht : ∥ typing component_observed_env [] component_true component_B ∥)
    (hu : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_cofix_projection_preserves_arguments
    (ht : ∥ typing component_observed_env [] (component_observe component_observed_apply) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. vm_compute. reflexivity. Qed.

Example fast_cofix_projection_in_case_scrutinee
    (ht : ∥ typing component_observed_env []
      (component_value_case (component_observe component_observed_apply) component_true) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example fast_cofix_projection_refutation_preserves_inputs
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_false) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs with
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
  option_map (fun _ => true) (guarded_head_step wfΣ hInj hNorm hComparison normalize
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
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥)
  (normalize : normalization_function (Σ := component_singleton_env)).

Example singleton_reflexive_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_right_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_dependent_guard_uses_proof_irrelevance
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_refutation_preserves_inputs
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  (match isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs with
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_guard_in_relevant_case_scrutinee
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_value_case (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example singleton_assigned_type_exposes_eta
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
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
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. vm_compute. reflexivity. Qed.

Example guarded_fix_recursive_argument_preserves_suffix
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_binary_apply (component_fix_two_block component_false)
        (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example nested_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true))) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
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
Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥)
  (normalize : normalization_function (Σ := component_singleton_extra_env)).

Example failed_singleton_guard_declines_reduction
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥) :
  option_map (fun _ => true) (guarded_case_head_step wfΣ hInj hNorm hComparison normalize
    _ _ _ ht) = None.
Proof. reflexivity. Qed.

Example singleton_guard_in_projection_scrutinee
    (ht : ∥ typing component_singleton_extra_env component_singleton_context
      (component_observe (component_singleton_case component_O
        (tCoFix (component_observed_cofix component_true) 0))) component_B ∥)
    (hu : ∥ typing component_singleton_extra_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_extra_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.
Example failed_guard_has_certified_neutral_head
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥) :
  option_map (fun _ => true) (guarded_neutral_head_typed wfΣ hInj hNorm hComparison normalize
    component_failed_guard_case ht) = Some true.
Proof. reflexivity. Qed.

Example stuck_singleton_branch_congruence
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_stuck_case_zeta (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_context
      (component_I component_true) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = true.
Proof. reflexivity. Qed.

Example stuck_singleton_branch_refutation
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 1)) (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 2)) (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_I component_true) (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison normalize ht hu hs) = false.
Proof. vm_compute. reflexivity. Qed.

End SingletonGuardEdges.
