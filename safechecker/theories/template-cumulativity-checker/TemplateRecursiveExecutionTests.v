(** Completed Template inference uses recursive comparison below binders. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectConversionModel.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedLazyDeltaTests UntypedRecursiveTests UntypedOpaqueTests.
From Partial Require Import Util Partial PFix.
Import ListNotations.

Example completed_template_arguments_under_lambda :
 infer_template_backend_conversion recursive_declarations template_exact_universes []
   (recursive_lambda (Ast.tApp ld_f [Ast.tSort Sort.type0]))
   (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver template_completed_backend template_reference_backend].
 test_production_conversion.
Qed.

Example completed_template_beta_under_lambda :
 infer_template_backend_conversion recursive_declarations template_exact_universes []
   (recursive_lambda (recursive_beta (Ast.tApp ld_f [Ast.tSort Sort.type0])))
   (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver template_completed_backend template_reference_backend].
 test_production_conversion.
Qed.

Example completed_template_zeta_under_lambda :
 infer_template_backend_conversion recursive_declarations template_exact_universes []
   (recursive_lambda (recursive_zeta (Ast.tApp ld_f [Ast.tSort Sort.type0])))
   (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver template_completed_backend template_reference_backend].
 test_production_conversion.
Qed.

From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionRun.
Open Scope bs_scope.

(** An unrelated, still-pending signature must not disable recursive comparison
    of already completed definitions. *)
Definition recursive_pending_signature : template_mutual_signature :=
 {| signature_finite := Finite; signature_npars := 0; signature_npars_rec := 0;
    signature_params := [];
    signature_bodies :=
      [{| signature_name := "pending_comparison"; signature_indices := [];
          signature_sort := Sort.type0; signature_type := Ast.tSort Sort.type0;
          signature_relevance := Relevant |}];
    signature_universes := Monomorphic_ctx; signature_variance := None |}.
Definition recursive_pending_declarations :=
 staged_push (fst ld_kn, "pending_comparison") (template_pending recursive_pending_signature)
   (stage_completed recursive_declarations).
Definition recursive_pending_environment := staged_completed_view recursive_pending_declarations.

Section Pending.
Local Instance recursive_pending_backend :
 template_split_backend recursive_pending_environment template_exact_universes :=
 staged_split_backend recursive_pending_declarations template_exact_universes.

Example staged_template_arguments_under_lambda :
 infer_template_backend_conversion recursive_pending_environment template_exact_universes []
   (recursive_lambda (Ast.tApp ld_f [Ast.tSort Sort.type0]))
   (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver recursive_pending_backend staged_split_backend template_reference_backend].
 cbv [recursive_pending_environment recursive_pending_declarations recursive_pending_signature
      staged_completed_view stage_completed recursive_declarations recursive_alias
      recursive_lambda recursive_domain].
 test_production_conversion.
Qed.

Example staged_template_beta_under_lambda :
 infer_template_backend_conversion recursive_pending_environment template_exact_universes []
   (recursive_lambda (recursive_beta (Ast.tApp ld_f [Ast.tSort Sort.type0])))
   (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver recursive_pending_backend staged_split_backend template_reference_backend].
 cbv [recursive_pending_environment recursive_pending_declarations recursive_pending_signature
      staged_completed_view stage_completed recursive_declarations recursive_alias
      recursive_lambda recursive_domain recursive_beta].
 test_production_conversion.
Qed.
End Pending.

Example split_public_arguments_under_lambda :
 TemplateConversionRun.isconv_template_split recursive_declarations template_exact_universes []
   (Ast.tSort Sort.type1) (Sort.super Sort.type1)
   (recursive_lambda (Ast.tApp ld_f [Ast.tSort Sort.type0]))
   (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof. exact arguments_under_lambda. Qed.
