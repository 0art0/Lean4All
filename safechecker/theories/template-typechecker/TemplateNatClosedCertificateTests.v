From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNatClosedCertificate TemplateConversionPartial TemplateConversionTwoContexts.
Import ListNotations.
Local Open Scope bs_scope.

(* Scope/selection observations only; the synthetic declarations are not kernel
   typing fixtures.  Genuine typing and forged-proof controls live in the importer. *)
Definition cc_value := Ast.tSort Sort.sProp.
Definition cc_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition cc_definition body : TemplateBasicAst.context_decl Ast.term :=
 {| decl_name := cc_name;decl_body := Some body;decl_type := cc_value |}.
Definition cc_proof : TemplateBasicAst.context_decl Ast.term :=
 {| decl_name := {| binder_name := nAnon;binder_relevance := Irrelevant |};
    decl_body := Some cc_value;decl_type := cc_value |}.

Example closed_data_is_resolved_tail_first :
 arithmetic_closed_definitions [cc_definition (Ast.tRel 0);cc_definition cc_value] =
 [Some cc_value;Some cc_value].
Proof. reflexivity. Qed.

Example irrelevant_data_is_never_observed :
 arithmetic_closed_definitions [cc_proof;cc_definition cc_value] = [None;Some cc_value].
Proof. reflexivity. Qed.

Example unresolved_definitions_stay_open :
 arithmetic_closed_definitions [cc_definition (Ast.tRel 0)] = [None].
Proof. reflexivity. Qed.

Example local_candidate_preserves_binder_depth :
 arithmetic_closed_candidate [cc_definition cc_value]
  (Ast.tLambda cc_name cc_value (Ast.tRel 1)) = Ast.tLambda cc_name cc_value cc_value.
Proof. reflexivity. Qed.

Example closed_requests_keep_the_existing_dispatch :
 arithmetic_certificate_request [] (split_local (request_whnf [] cc_value)) = false.
Proof. reflexivity. Qed.

Example non_whnf_requests_keep_the_existing_dispatch :
 arithmetic_certificate_request [] (split_local (request_infer [] cc_value)) = false.
Proof. reflexivity. Qed.
