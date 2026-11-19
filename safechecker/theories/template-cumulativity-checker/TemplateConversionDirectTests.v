(* Distributed under the terms of the MIT license. *)
(** Fixtures for the direct Template checkers: declarations, contexts and
    typings that the split tests reuse. *)

(** * [TemplateConversionParityTests] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UnivConstraintType uGraph.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests TemplateConversion PCUICSafeConversionAttemptTests.
From MetaRocq.SafeChecker.GuardChecker Require PCUICUncheckedGuard.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Module TemplateConversionParityTests.

End TemplateConversionParityTests.

(** * [TemplateConversionCoherenceTests] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness TemplateConversionSimulations.
From Stdlib Require ssreflect ssrbool.
Module TemplateConversionCoherenceTests.
End TemplateConversionCoherenceTests.

(** * [TemplateConversionTests] *)
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Module TemplateConversionTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Computation tests of the Template-only prototype. These definitions use
    raw Template syntax and require no PCUIC sources or typing witnesses. *)
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversion.
Import ssreflect ssrbool.
Local Open Scope string_scope.
Module R := Ast.
Module RE := Ast.Env.
Module RB := TemplateBasicAst.
Definition direct_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition direct_bool := mkInd (MPfile [],"DirectBool") 0.
Definition direct_wrapper := mkInd (MPfile [],"DirectWrapper") 0.
Definition direct_record := mkInd (MPfile [],"DirectRecord") 0.
Definition direct_coind := mkInd (MPfile [],"DirectCoind") 0.
Definition direct_stream := mkInd (MPfile [],"DirectStream") 0.
Definition direct_proof := mkInd (MPfile [],"DirectProof") 0.
Definition direct_B := R.tInd direct_bool [].
Definition direct_C := R.tInd direct_coind [].
Definition direct_S := R.tInd direct_stream [].
Definition direct_false := R.tConstruct direct_bool 0 [].
Definition direct_true := R.tConstruct direct_bool 1 [].
Definition direct_arrow A B := R.tProd direct_name A B.
Definition direct_id := R.tLambda direct_name direct_B (R.tRel 0).
Fixpoint direct_constructor_arguments arity ty : RE.context :=
 match arity,ty with
 | S n,R.tProd na A B => direct_constructor_arguments n B ++ [RE.vass na A]
 | _,_ => [] end.
Definition direct_ctor name ty arity : RE.constructor_body :=
 {| RE.cstr_name := name; RE.cstr_args := direct_constructor_arguments arity ty; RE.cstr_indices := [];
    RE.cstr_type := ty; RE.cstr_arity := arity |}.
Definition direct_projection_body name ty : RE.projection_body :=
 {| RE.proj_name := name; RE.proj_relevance := Relevant; RE.proj_type := ty |}.
Definition direct_ind_body name s relevance ctors projs : RE.one_inductive_body :=
 {| RE.ind_name := name; RE.ind_indices := []; RE.ind_sort := s;
    RE.ind_type := R.tSort s; RE.ind_kelim := IntoAny;
    RE.ind_ctors := ctors; RE.ind_projs := projs; RE.ind_relevance := relevance |}.
Definition direct_block finite body : RE.mutual_inductive_body :=
 {| RE.ind_finite := finite; RE.ind_npars := 0; RE.ind_npars_rec := 0; RE.ind_params := [];
    RE.ind_bodies := [body]; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
Definition direct_axiom_kn := (MPfile [],"DirectAxiom").
Definition direct_alias_kn := (MPfile [],"DirectAlias").
Definition direct_global_constant body : RE.constant_body :=
 {| RE.cst_type := direct_B; RE.cst_body := body;
    RE.cst_universes := Monomorphic_ctx; RE.cst_relevance := Relevant;
    RE.cst_quot := None ; RE.cst_height := 0; RE.cst_abbrev := false  |}.
Definition direct_env : RE.global_declarations :=
 [(direct_bool.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Bool" Sort.type0 Relevant
      [direct_ctor "false" (R.tRel 0) 0; direct_ctor "true" (R.tRel 0) 0] [])));
  (direct_record.(inductive_mind), RE.InductiveDecl (direct_block BiFinite
    (direct_ind_body "Box" Sort.type0 Relevant
      [direct_ctor "box" (direct_arrow direct_B (R.tRel 1)) 1]
      [direct_projection_body "field" direct_B])));
  (direct_wrapper.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Wrapper" Sort.type0 Relevant
      [direct_ctor "wrap" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_coind.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Coind" Sort.type0 Relevant
      [direct_ctor "next" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_stream.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Stream" Sort.type0 Relevant
      [direct_ctor "cons" (direct_arrow direct_B (direct_arrow (R.tRel 1) (R.tRel 2))) 2]
      [direct_projection_body "head" direct_B; direct_projection_body "tail" direct_S])));
  (direct_proof.(inductive_mind), RE.InductiveDecl (direct_block Finite
    {| RE.ind_name := "Proof"; RE.ind_indices := [RE.vass direct_name direct_B];
       RE.ind_sort := Sort.sSProp; RE.ind_type := direct_arrow direct_B (R.tSort Sort.sSProp);
       RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
       RE.ind_ctors := [{| RE.cstr_name := "proof"; RE.cstr_args := []; RE.cstr_indices := [direct_true];
         RE.cstr_type := R.mkApps (R.tRel 0) [direct_true]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |}));
  (direct_axiom_kn,RE.ConstantDecl (direct_global_constant None));
  (direct_alias_kn,RE.ConstantDecl (direct_global_constant (Some direct_true)))].
Definition direct_value_context := [RE.vass direct_name direct_B].
Definition direct_parameterized_record := mkInd (MPfile [],"DirectParameterizedRecord") 0.
Definition direct_parameterized_type A := R.mkApps (R.tInd direct_parameterized_record []) [A].
Definition direct_parameterized_body : RE.one_inductive_body :=
 {| RE.ind_name := "ParameterizedRecord"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
    RE.ind_type := direct_arrow (R.tSort Sort.type0) (R.tSort Sort.type0);
    RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
    RE.ind_ctors :=
     [{| RE.cstr_name := "parameterized_box";
         RE.cstr_args := [RE.vass direct_name (R.tRel 0)]; RE.cstr_indices := [];
         RE.cstr_type := direct_arrow (R.tSort Sort.type0)
           (direct_arrow (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1])); RE.cstr_arity := 1 |}];
    RE.ind_projs := [direct_projection_body "parameterized_field" (R.tRel 1)] |}.
Definition direct_parameterized_env : RE.global_declarations :=
 (direct_parameterized_record.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := BiFinite; RE.ind_npars := 1; RE.ind_npars_rec := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies := [direct_parameterized_body]; RE.ind_universes := Monomorphic_ctx;
      RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_projection := mkProjection direct_parameterized_record 1 0.
Definition direct_parameterized_box A x := R.mkApps (R.tConstruct direct_parameterized_record 0 []) [A;x].
Definition direct_field_branch body : R.branch R.term := {| R.bcontext := [direct_name]; R.bbody := body |}.
Definition direct_parameterized_variant := mkInd (MPfile [],"DirectParameterizedVariant") 0.
Definition direct_parameterized_variant_type A := R.mkApps (R.tInd direct_parameterized_variant []) [A].
Definition direct_parameterized_case_env : RE.global_declarations :=
 (direct_parameterized_variant.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_npars_rec := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies :=
       [{| RE.ind_name := "Variant"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
           RE.ind_type := direct_parameterized_body.(RE.ind_type); RE.ind_kelim := IntoAny;
           RE.ind_relevance := Relevant; RE.ind_ctors := direct_parameterized_body.(RE.ind_ctors);
           RE.ind_projs := [] |}];
      RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_case_info : case_info :=
 {| ci_ind := direct_parameterized_variant; ci_npar := 1; ci_relevance := Relevant |}.
End TemplateConversionTests.

(** * [TemplateConversionTypedTests] *)
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateCheckCompleteness TemplateBidirectional.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From Stdlib Require Lia.
Module TemplateConversionTypedTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparisons with constructed source typing derivations. Unlike the
    synthetic family fixtures, these tests assume no typing of the inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalComparison.
Import PCUICToTemplate.
Import PCUICSafeConversionComplete TemplateConversion TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionReduction TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionComparison TemplateConversionSimulations.TemplateConversionSyntactic TemplateCheckCompleteness TemplateBidirectional TemplateSyntaxEquality.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition typed_test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition typed_test_decl := vass typed_test_name (Sort.super Sort.type0) (tSort Sort.type0).
Definition typed_test_context := [typed_test_decl;typed_test_decl].

Section Typings.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Lemma typed_test_domain Γ (wfΓ : wf_local Σ Γ) :
  lift_typing typing Σ Γ (j_vass_s typed_test_name (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
  - now split.
Qed.

Lemma typed_test_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_decl :: Γ).
Proof. intro wfΓ. exact (localenv_cons_abs wfΓ (typed_test_domain Γ wfΓ)). Qed.

Lemma typed_test_context_wf : wf_local Σ typed_test_context.
Proof. apply typed_test_extend. apply typed_test_extend. constructor. Qed.

Definition typed_test_left : typing Σ typed_test_context (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 0 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_right : typing Σ typed_test_context (tRel 1) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 1 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_sorted : typing Σ typed_test_context (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ typed_test_context Sort.type0 typed_test_context_wf (wf_sort_type0 Σ).

Definition typed_test_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0) (tRel 0))
    (tRel 0).

Definition typed_test_beta_codomain :
  typing Σ (typed_test_decl :: typed_test_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_context_wf) (wf_sort_type0 Σ).
Definition typed_test_beta_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ _ 0 typed_test_decl (typed_test_extend _ typed_test_context_wf) eq_refl.

Definition typed_test_beta_conversion :
  convSpec0 typing Σ typed_test_context  typed_test_beta (tRel 0) (tSort Sort.type0) :=
  conv_beta typing Σ typed_test_context  typed_test_name (tSort Sort.type0) (tRel 0) (tRel 0)
    (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
    typed_test_name (tSort Sort.type0) (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain typed_test_beta_body typed_test_left
    (type_Lambda Σ typed_test_context typed_test_name (tSort Sort.type0) (tRel 0) (tSort Sort.type0)
      (Sort.super Sort.type0) (Sort.super Sort.type0)
      (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain typed_test_beta_body).

Context (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Definition typed_test_beta_typed : typing Σ typed_test_context typed_test_beta (tSort Sort.type0) :=
  (conv_typing wfΣ _  _ _ _ typed_test_beta_conversion).1.

(** Two successive head contractions exercise the general surface trace
    theorem on a source whose typing is constructed from the kernel rules. *)
Definition typed_test_two_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) typed_test_beta.

Definition typed_test_two_beta_typed :
  typing Σ typed_test_context typed_test_two_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context _ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) typed_test_beta
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    (annotated_app_head typed_test_beta_typed) typed_test_beta_typed.

Definition typed_test_arrow :=
  tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0).
Definition typed_test_arrow_sort := Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0).
Definition typed_test_function_decl := vass typed_test_name typed_test_arrow_sort typed_test_arrow.
Definition typed_test_function_context := [typed_test_function_decl; typed_test_function_decl].

Lemma typed_test_arrow_sorted Γ (wfΓ : wf_local Σ Γ) :
  typing Σ Γ typed_test_arrow (tSort typed_test_arrow_sort).
Proof.
  exact (type_Prod Σ Γ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) (typed_test_domain Γ wfΓ)
    (type_Sort Σ _ Sort.type0 (typed_test_extend Γ wfΓ) (wf_sort_type0 Σ))).
Qed.

Lemma typed_test_function_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_function_decl :: Γ).
Proof.
  intro wfΓ. constructor; [exact wfΓ|].
  split; [exact tt|]. exists typed_test_arrow_sort.
  split; [exact (typed_test_arrow_sorted Γ wfΓ)|]. now split.
Qed.

Lemma typed_test_function_context_wf : wf_local Σ typed_test_function_context.
Proof. apply typed_test_function_extend. apply typed_test_function_extend. constructor. Qed.

Definition typed_test_function_left : typing Σ typed_test_function_context (tRel 0) typed_test_arrow :=
  type_Rel Σ _ 0 typed_test_function_decl typed_test_function_context_wf eq_refl.
Definition typed_test_function_sorted := typed_test_arrow_sorted _ typed_test_function_context_wf.
Definition typed_test_eta_body index :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) (tRel (S index)) (tRel 0).

Definition typed_test_eta_body_left :
  typing Σ (typed_test_decl :: typed_test_function_context) (typed_test_eta_body 0) (tSort Sort.type0) :=
  ComputationalComparison.comp_eta_expansion_typing wfΣ typed_test_function_sorted typed_test_function_left.
Definition typed_test_eta_codomain :
  typing Σ (typed_test_decl :: typed_test_function_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_function_context_wf) (wf_sort_type0 Σ).

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

End Typings.
End TemplateConversionTypedTests.

(** * [TemplateConversionIndexedProofTests] *)
From MetaRocq.Template Require Loader.
From MetaRocq.SafeChecker Require TemplateIndCheck TemplateAnnotationSearch.
From MetaRocq.TemplatePCUIC Require TemplateEnvWalk.
Module TemplateConversionIndexedProofTests.

End TemplateConversionIndexedProofTests.

(** * [TemplateConversionSoundnessTests] *)
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
Module TemplateConversionSoundnessTests.
End TemplateConversionSoundnessTests.

Export TemplateConversionParityTests TemplateConversionCoherenceTests TemplateConversionTests TemplateConversionTypedTests TemplateConversionIndexedProofTests TemplateConversionSoundnessTests.
