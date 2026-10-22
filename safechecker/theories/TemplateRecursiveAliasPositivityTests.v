(* Distributed under the terms of the MIT license. *)
(** Executable recovery and positivity for local recursive aliases.
    Computations use the experimental resources of [TemplateQuoteCheck]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityCheck TemplateAnnotationSearch
  TemplateEnvCheck TemplateQuoteCheck.
From MetaRocq.Template Require Ast.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.

Definition alias_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

Definition recursive_alias_test (cast_value nested negative : bool) : bool * bool :=
  match checked_nat, quoted_nat.2 with
  | Some environment, Ast.tInd ind u =>
    let Σ : global_env_ext := (environment.π1, Monomorphic_ctx) in
    let w := environment.π2.1.1.1 in
    let inj := assumed_injectivity Σ w in
    let norm := assumed_normalization Σ w in
    let comparison := assumed_comparison_injectivity Σ w in
    let guards := res_guard quoted_resources Σ in
    let normalize := principal_head_exposure (Σ := Σ) w inj norm comparison in
    let value := if negative then Ast.tProd alias_name (Ast.tInd ind u) (Ast.tInd ind u)
                 else if cast_value then Ast.tCast (Ast.tInd ind u) Cast (Ast.tSort Sort.type0)
                 else Ast.tInd ind u in
    let body := if nested then Ast.tLetIn alias_name (Ast.tRel 0) (Ast.tSort Sort.type0) (Ast.tRel 0)
                else Ast.tRel 0 in
    let raw := Ast.tLetIn alias_name value (Ast.tSort Sort.type0) body in
    match lookup_inductive Σ ind,
      infer_template (Σ := Σ) w inj norm comparison normalize guards
        1000 [] (sq localenv_nil) raw with
    | Some (md, _), Some inferred =>
      (accepted (check_positive_cstr Σ ind.(inductive_mind) md 50 ind.(inductive_ind) [] inferred.π1),
       accepted (check_positive_arg Σ ind.(inductive_mind) md 50 [] inferred.π1))
    | _, _ => (false, false)
    end
  | _, _ => (false, false)
  end.

Example recursive_alias_is_positive : recursive_alias_test false false false = (true, true).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Example cast_removal_preserves_recursive_alias_positivity :
  recursive_alias_test true false false = (true, true).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Example nested_recursive_aliases_are_positive : recursive_alias_test false true false = (true, true).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** [I -> I] is a constructor telescope, but cannot itself be a strictly
    positive constructor argument because its domain contains [I]. *)
Example recursive_alias_does_not_hide_a_negative_argument :
  recursive_alias_test false false true = (true, false).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** A recursive alias crosses a product binder and another local definition.
    The negative variant puts the alias in the product's domain. *)
Definition recursive_binder_test (negative unused : bool) : bool * bool :=
  match checked_nat, quoted_nat.2 with
  | Some environment, Ast.tInd ind u =>
    let Σ : global_env_ext := (environment.π1, Monomorphic_ctx) in
    let w := environment.π2.1.1.1 in
    let inj := assumed_injectivity Σ w in
    let norm := assumed_normalization Σ w in
    let comparison := assumed_comparison_injectivity Σ w in
    let guards := res_guard quoted_resources Σ in
    let normalize := principal_head_exposure (Σ := Σ) w inj norm comparison in
    let domain := if negative then Ast.tRel 0 else Ast.tSort Sort.type0 in
    let conclusion := if unused then Ast.tSort Sort.type0 else
      Ast.tLetIn alias_name (Ast.tRel 1) (Ast.tSort Sort.type0) (Ast.tRel 0) in
    let body := Ast.tProd alias_name domain conclusion in
    let raw := Ast.tLetIn alias_name (Ast.tInd ind u) (Ast.tSort Sort.type0) body in
    match lookup_inductive Σ ind,
      infer_template (Σ := Σ) w inj norm comparison normalize guards
        1000 [] (sq localenv_nil) raw with
    | Some (md, _), Some inferred =>
      (accepted (check_positive_cstr Σ ind.(inductive_mind) md 50 ind.(inductive_ind) [] inferred.π1),
       accepted (check_positive_arg Σ ind.(inductive_mind) md 50 [] inferred.π1))
    | _, _ => (false, false)
    end
  | _, _ => (false, false)
  end.

Example recursive_alias_through_product_and_let_is_positive :
  recursive_binder_test false false = (true, true).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Example product_domain_still_detects_a_recursive_alias :
  recursive_binder_test true false = (true, false).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** The bound value mentions the recursive block, but the body does not use it. *)
Example unused_recursive_alias_has_a_nonrecursive_positive_body :
  recursive_binder_test false true = (false, true).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

End GuardParameters.
