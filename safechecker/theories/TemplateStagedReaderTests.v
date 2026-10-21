(* Distributed under the terms of the MIT license. *)
(** Exercise the generic reader proofs in the staged model. These tests
    include let-bindings between arguments and at the end of a telescope. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionPartialTestSuite TemplateConversionVerdicts
  TemplateConversionPartialProofs TemplateConversionSimulations
  TemplateDirectCheckHeadTests TemplateStagedEnvironment TemplateStagedEnvironmentTests
  TemplateStagedConversion TemplateStagedConversionTests TemplateStagedReaders.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionLocalModel TemplateConversionPartialGraph
  TemplateConversionPartialInference TemplateConversionPartialReduction TemplateConversionTelescope.
Local Open Scope type_scope.
Local Open Scope string_scope.

Definition staged_reader_test_tel : context :=
  [vass heads_name (Sort.super Sort.type0) (tSort Sort.type0);
   vdef heads_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0);
   vass heads_name Sort.type0 (tRel 0)].
Definition staged_reader_test_signature := staged_test_block []
  [{| signature_name := "WithLet";
      signature_indices := trans_local (List.rev staged_reader_test_tel);
      signature_sort := Sort.type0;
      signature_type := trans (it_mkProd_or_LetIn (List.rev staged_reader_test_tel)
        (Sort.super Sort.type0) (tSort Sort.type0));
      signature_relevance := Relevant |}] Monomorphic_ctx.
Definition staged_reader_test_declarations :=
  stage_arities [] heads_box.(inductive_mind) staged_reader_test_signature.
Definition staged_reader_test_universes := template_constraint_universes UnivConstraintSet.empty.
Definition staged_reader_test_run := staged_split_run staged_reader_test_declarations staged_reader_test_universes.
Definition staged_reader_source_context : context :=
  [vass heads_name Sort.type0 (tSort Sort.sProp)].
Definition staged_reader_test_context := trans_local staged_reader_source_context.

Example staged_generic_application :
  staged_conversion_test_run (split_local (request_infer []
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp]))) ↦ Some (Ast.tSort Sort.type0).
Proof.
  apply staged_split_graph_value.
  eapply (template_generic_infer_mkApp _ _
    (model := staged_split_local_model staged_test_declarations staged_reader_test_universes))
    with (cod := Ast.tSort Sort.type0).
  - apply staged_split_value_graph. exact staged_reader_pending_head.
  - apply template_generic_whnf_leaf. exact I.
Qed.

Example staged_generic_telescope_skips_definition :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp; Ast.tRel 0]))) ↦ Some (Ast.tSort Sort.type0).
Proof.
  apply staged_split_graph_value.
  eapply (template_generic_infer_mkApps _ _
    (model := staged_split_local_model staged_reader_test_declarations staged_reader_test_universes)).
  - unfold graph. constructor.
  - pose proof (read := template_generic_apply_telescope _ _
      (model := staged_split_local_model staged_reader_test_declarations staged_reader_test_universes)
      staged_reader_test_tel (Sort.super Sort.type0) (tSort Sort.type0) []
      [tSort Sort.sProp; tRel 0] (tSort Sort.type0) staged_reader_source_context eq_refl).
    rewrite subst_empty in read.
    cbn [signature_type snd].
    assert (instantiated : subst_instance []
      (trans (it_mkProd_or_LetIn (List.rev staged_reader_test_tel)
        (Sort.super Sort.type0) (tSort Sort.type0))) =
      trans (it_mkProd_or_LetIn (List.rev staged_reader_test_tel)
        (Sort.super Sort.type0) (tSort Sort.type0))).
    { apply eqb_eq. vm_compute. reflexivity. }
    rewrite instantiated. exact read.
Qed.

Example staged_reader_partial_telescope_keeps_trailing_definition :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp]))) ↦
    Some (Ast.tLetIn heads_name (Ast.tSort Sort.sProp) (Ast.tSort Sort.type0)
      (Ast.tProd heads_name (Ast.tRel 0) (Ast.tSort Sort.type0))).
Proof. staged_conversion_exec. Qed.

Example staged_reader_telescope_rejects_extra_argument :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp; Ast.tRel 0; Ast.tRel 0]))) ↦ None.
Proof. staged_conversion_exec. Qed.

Example staged_reader_telescope_keeps_pending_constructor_unavailable :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context (Ast.tConstruct heads_box 0 []))) ↦ None.
Proof. staged_conversion_exec. Qed.
