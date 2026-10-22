(* Distributed under the terms of the MIT license. *)
(** Rebuilt types can have different, convertible annotations. Erasure
    equality alone must not allow incorrect annotations through. These
    computations use the experimental resources of [TemplateQuoteCheck]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICEqualityDec TemplateAnnotationSearch TemplateEnvCheck
  TemplateConstructorCertification PCUICConstructorType TemplateConstructorReadback
  TemplateEnvWalk TemplateQuoteCheck.
From MetaRocq.Template Require Ast.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.

Definition rebuilt_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition rebuilt_sort_alias : term :=
  tLetIn rebuilt_name (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
    (tSort Sort.type1) (tSort (Sort.super Sort.type1)).
Definition rebuilt_type_with_alias : term :=
  tLetIn rebuilt_name (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
    (tRel 0) rebuilt_sort_alias.
Definition rebuilt_type_with_invalid_cache : term :=
  tProd rebuilt_name Sort.sSProp Sort.type1 (tSort Sort.type0) (tSort Sort.type0).

(** Report different annotations, equal erasures, and acceptance. The first
    two components establish the premises of the fallback in both tests. *)
Definition rebuilt_type_test (candidate : term) : bool * bool * bool :=
  match checked_nat with
  | None => (false, false, false)
  | Some environment =>
    let Σ : global_env_ext := (environment.π1, Monomorphic_ctx) in
    let w := environment.π2.1.1.1 in
    let inj := assumed_injectivity Σ w in
    let norm := assumed_normalization Σ w in
    let comparison := assumed_comparison_injectivity Σ w in
    let guards := res_guard quoted_resources Σ in
    let normalize := principal_head_exposure (Σ := Σ) w inj norm comparison in
    let raw := trans candidate in
    match infer_template (Σ := Σ) w inj norm comparison normalize guards
      1000 [] (sq localenv_nil) raw with
    | None => (false, false, false)
    | Some inferred =>
      match expose_sort (Σ := Σ) w normalize inferred with
      | None => (false, false, false)
      | Some original =>
        (if computable_eq_dec original.π1 candidate then false else true,
         if computable_eq_dec (trans original.π1) (trans candidate) then true else false,
         accepted (certify_rebuilt_type (Σ := Σ) w inj norm comparison normalize guards
           1000 [] (sq localenv_nil) raw candidate original))
      end
    end
  end.

Example convertible_rebuilt_annotations_are_accepted :
  rebuilt_type_test rebuilt_type_with_alias = (true, true, true).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** The constructor-field path uses the looked-up arity and the certified
    empty contexts. A wrong conclusion sort must still be rejected. *)
Definition constructor_fields_test : bool * bool :=
  match checked_nat, quoted_nat.2 with
  | Some environment, Ast.tInd ind u =>
    let Σ : global_env_ext := (environment.π1, Monomorphic_ctx) in
    let w := environment.π2.1.1.1 in
    let inj := assumed_injectivity Σ w in
    let norm := assumed_normalization Σ w in
    let comparison := assumed_comparison_injectivity Σ w in
    let guards := res_guard quoted_resources Σ in
    let normalize := principal_head_exposure (Σ := Σ) w inj norm comparison in
    match infer_template (Σ := Σ) w inj norm comparison normalize guards
      1000 [] (sq localenv_nil) (Ast.tInd ind u) with
    | None => (false, false)
    | Some inferred =>
      match expose_sort (Σ := Σ) w normalize inferred with
      | None => (false, false)
      | Some original =>
        (accepted (certify_constructor_from_fields (Σ := Σ) w
           ind.(inductive_mind) ind.(inductive_ind) u [] [] [] [] Sort.type0
           (sq localenv_nil) (sq (ctx_inst_nil (typing Σ) [])) (Ast.tInd ind u) original),
         accepted (certify_constructor_from_fields (Σ := Σ) w
           ind.(inductive_mind) ind.(inductive_ind) u [] [] [] [] Sort.sSProp
           (sq localenv_nil) (sq (ctx_inst_nil (typing Σ) [])) (Ast.tInd ind u) original))
      end
    end
  | _, _ => (false, false)
  end.

Example constructor_fields_certify_the_declared_sort :
  constructor_fields_test = (true, false).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

(** Certification from fields runs without invoking term inference. *)
Definition constructor_shape_test : bool * bool * bool :=
  match checked_nat, quoted_nat.2 with
  | Some environment, Ast.tInd ind u =>
    let Σ : global_env_ext := (environment.π1, Monomorphic_ctx) in
    let w := environment.π2.1.1.1 in
    let certify := certify_constructor_shape (Σ := Σ) w
      ind.(inductive_mind) ind.(inductive_ind) u [] [] [] [] Sort.type0
      (sq localenv_nil) (sq (ctx_inst_nil (typing Σ) [])) [] [] []
      (sq All2_nil) (sq All2_nil) (sq All2_nil) in
    (accepted (certify (Ast.tInd ind u)),
     accepted (certify (Ast.tSort Sort.type0)),
     accepted (certify (Ast.tCast (Ast.tInd ind u) Cast (Ast.tSort Sort.type0))))
  | _, _ => (false, false, false)
  end.

Example constructor_shape_is_checked_without_inference :
  constructor_shape_test = (true, false, false).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Example invalid_rebuilt_annotations_are_rejected :
  rebuilt_type_test rebuilt_type_with_invalid_cache = (true, true, false).
Proof. Timeout 60 vm_compute. reflexivity. Qed.

End GuardParameters.
