(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICNestedPositivityTests.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedGenericPositivity TemplateNestedGenericPositivitySoundness
 TemplateNestedPositivityTests TemplateNestedNonuniformCounterexample TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.

Definition ng_run declarations depth t :=
 template_nested_generic_argument declarations (nested_test_kn "rose") [] [0] depth t.
Ltac generic_exec := unfold ng_run, template_nested_generic_argument;
 apply template_nested_generic_graph_value; solve_partial_graph.

Example generic_rejects_unsafe_nonuniform_specialization :
 ng_run nnc_quoted.1.(Ast.Env.declarations) 0
   (Ast.mkApps (Ast.tInd nnc_ind []) [nt_self;nnc_identity]) ↦ false.
Proof. generic_exec. Qed.
Example generic_accepts_list : ng_run nt_declarations 0 (nt_list nt_self) ↦ true.
Proof. generic_exec. Qed.
Example generic_accepts_double_list : ng_run nt_declarations 0 (nt_list (nt_list nt_self)) ↦ true.
Proof. generic_exec. Qed.
Example generic_rejects_contravariance :
 ng_run [nt_declaration "contra" nt_contravariant] 0
  (Ast.mkApps (Ast.tInd (nested_test_ind "contra") []) [nt_self]) ↦ false.
Proof. generic_exec. Qed.
Example generic_accepts_phantom : ng_run nt_declarations 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "phantom") [])
   [Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)]) ↦ true.
Proof. generic_exec. Qed.

(** Nonuniformity itself is allowed: the changing parameter below is data,
    and generic inspection succeeds without making it uniform. *)
From MetaRocq.Template Require Import Loader TemplateMonad.Common TemplateMonad.Core.
Import MRMonadNotation.
Module GenericPositiveContainer.
Inductive changing (A B : Type) : Type :=
 | stop : changing A B
 | step : A -> changing A unit -> changing A B.
Inductive good : Type := wrap : changing good unit -> good.
End GenericPositiveContainer.
MetaRocq Run (p <- tmQuoteRecTransp GenericPositiveContainer.changing false ;;
 tmDefinition "ng_positive_quoted" p).
MetaRocq Run (p <- tmQuote unit ;; tmDefinition "ng_unit" p).
Definition ng_positive_ind := match ng_positive_quoted.2 with
 | Ast.tInd ind _ => ind | _ => nested_test_ind "invalid" end.
Example generic_accepts_safe_nonuniform_parameter :
 ng_run ng_positive_quoted.1.(Ast.Env.declarations) 0
   (Ast.mkApps (Ast.tInd ng_positive_ind []) [nt_self;ng_unit]) ↦ true.
Proof. generic_exec. Qed.

Example generic_safe_nonuniform_certificate :
 squash (nested_generic_argument ng_positive_quoted.1.(Ast.Env.declarations)
   (nested_test_kn "rose") [] [0] [] 0
   (Ast.mkApps (Ast.tInd ng_positive_ind []) [nt_self;ng_unit])).
Proof.
 apply template_nested_generic_argument_certified.
 exact generic_accepts_safe_nonuniform_parameter.
Qed.
