(* Distributed under the terms of the MIT license. *)
(** These examples certify finite executions of the unbounded worker.
    The observation depth is used only to prove their call graphs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateDirectPositivityTotal
  PCUICPositivityCheckTests TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition direct_positive_test_decls :=
  [(test_id_kn, Ast.Env.ConstantDecl (trans_constant_body (test_type_function (tRel 0))));
   (test_discard_kn, Ast.Env.ConstantDecl (trans_constant_body (test_type_function (tSort Sort.type0))))].
Definition direct_positive_test := direct_positivity direct_positive_test_decls test_kn [] [0].
Definition direct_positive_cstr t := direct_positive_test (positive_constructor_request 0 t).
Definition direct_positive_arg t := direct_positive_test (positive_argument_request t).
Definition direct_positive_field t := Ast.tProd test_anon t (trans test_self).
Ltac positive_exec := apply direct_positivity_graph_value;
  eapply (@observe_graph direct_positivity_request direct_positivity_response _ 32);
  vm_compute; reflexivity.

Example direct_positive_conclusion : direct_positive_cstr (trans test_self) ↦ true.
Proof. positive_exec. Qed.
Example direct_positive_recursive_field : direct_positive_cstr (direct_positive_field (trans test_self)) ↦ true.
Proof. positive_exec. Qed.
Example direct_positive_negative_field :
  direct_positive_cstr (direct_positive_field (Ast.tProd test_anon (trans test_self) (Ast.tSort Sort.type0))) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_identity :
  direct_positive_cstr (direct_positive_field (trans (test_apply test_id_kn test_self))) ↦ true.
Proof. positive_exec. Qed.
Example direct_positive_discard_negative :
  direct_positive_arg (trans (test_apply test_discard_kn
    (tProd test_anon Sort.type0 Sort.type0 test_self (tSort Sort.type0)))) ↦ true.
Proof. positive_exec. Qed.
Example direct_positive_expose_negative :
  direct_positive_arg (trans (test_apply test_id_kn
    (tProd test_anon Sort.type0 Sort.type0 test_self (tSort Sort.type0)))) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_relevant_fix : direct_positive_arg (trans (test_fix_on_constructor Relevant)) ↦ true.
Proof. positive_exec. Qed.
Example direct_positive_irrelevant_fix : direct_positive_arg (trans (test_fix_on_constructor Irrelevant)) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_manifest_constructor :
  direct_positive_cstr (trans (test_apply test_id_kn test_self)) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_wrong_conclusion :
  direct_positive_cstr (Ast.tInd (mkInd test_kn 1) []) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_bad_arity :
  direct_positive_arg (Ast.mkApps (trans test_self) [Ast.tSort Sort.type0]) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_unknown_mutual_body : direct_positive_arg (Ast.tInd (mkInd test_kn 1) []) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_local_alias :
  direct_positive_arg (Ast.tLetIn test_anon (trans test_self) (Ast.tSort Sort.type0) (Ast.tRel 0)) ↦ true.
Proof. positive_exec. Qed.
Example direct_positive_negative_alias :
  direct_positive_arg (Ast.tLetIn test_anon (trans test_self) (Ast.tSort Sort.type0)
    (Ast.tProd test_anon (Ast.tRel 0) (Ast.tSort Sort.type0))) ↦ false.
Proof. positive_exec. Qed.
Example direct_positive_unused_alias :
  direct_positive_arg (Ast.tLetIn test_anon (trans test_self) (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)) ↦ true.
Proof. positive_exec. Qed.
Example direct_positive_no_local_delta :
  direct_positivity_reduct direct_positive_test_decls (Ast.tRel 0) = None.
Proof. reflexivity. Qed.

Section GuardParameters.
Context {gc : PCUICCumulativitySpec.GuardChecker}.

(** The public entry point has no observation/fuel argument. These equalities
    hold for every proof that the input was checked before positivity runs. *)
Definition direct_positive_total kind raw (certificate : direct_positivity_certificate direct_positive_test_decls raw) :=
  check_template_direct_positivity direct_positive_test_decls test_kn [] [0] kind raw certificate.

Lemma direct_positive_total_from_execution kind raw answer certificate
  (execution : direct_positive_test (direct_positive_request kind raw) ↦ answer) :
  direct_positive_total kind raw certificate = answer.
Proof.
  unfold direct_positive_total, check_template_direct_positivity.
  exact (proj1 (hasdef_equiv _ answer
    (direct_positivity_domain direct_positive_test_decls test_kn [] [0] kind raw certificate)) execution).
Qed.

Example direct_positive_total_recursive certificate :
  direct_positive_total (Some 0) (direct_positive_field (trans test_self)) certificate = true.
Proof. apply direct_positive_total_from_execution. exact direct_positive_recursive_field. Qed.
Example direct_positive_total_negative certificate :
  direct_positive_total (Some 0)
    (direct_positive_field (Ast.tProd test_anon (trans test_self) (Ast.tSort Sort.type0))) certificate = false.
Proof. apply direct_positive_total_from_execution. exact direct_positive_negative_field. Qed.
Example direct_positive_total_alias certificate :
  direct_positive_total None
    (Ast.tLetIn test_anon (trans test_self) (Ast.tSort Sort.type0) (Ast.tRel 0)) certificate = true.
Proof. apply direct_positive_total_from_execution. exact direct_positive_local_alias. Qed.
End GuardParameters.
