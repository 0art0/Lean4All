(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICTyping.
From MetaRocq.Template Require Import Loader Ast TemplateMonad.Core.
Set Default Goal Selector "!".

(** Inspect the actual native inductives, rather than reconstructed metadata.
    This is an index-policy compatibility test, not a quotation/annotation
    correctness theorem or a complete PCUIC typing certificate. *)
MetaRocq Quote Definition nested_native_all := @All.
MetaRocq Quote Definition nested_native_all2 := @All2.
MetaRocq Quote Definition nested_native_alli := @Alli.
MetaRocq Quote Definition nested_native_all2i := @All2i.
MetaRocq Quote Definition nested_native_case_side := @case_side_conditions.
MetaRocq Quote Definition nested_native_case_branch := @case_branch_typing.
MetaRocq Quote Definition nested_native_local := @All_local_env.
MetaRocq Quote Definition nested_native_ctx := @ctx_inst.
MetaRocq Quote Definition nested_native_cumul := @cumulSpec0.
MetaRocq Quote Definition nested_native_eq := @eq.

Definition nested_quote_family (t : Ast.term) (name : ident) :
    TemplateMonad Ast.Env.mutual_inductive_body :=
  match t with
  | Ast.tInd ind _ => tmBind (tmQuoteInductive ind.(inductive_mind)) (tmDefinition name)
  | _ => tmFail "Expected an inductive head"
  end.
MetaRocq Run (nested_quote_family nested_native_all "nested_all_metadata").
MetaRocq Run (nested_quote_family nested_native_all2 "nested_all2_metadata").
MetaRocq Run (nested_quote_family nested_native_alli "nested_alli_metadata").
MetaRocq Run (nested_quote_family nested_native_all2i "nested_all2i_metadata").
MetaRocq Run (nested_quote_family nested_native_case_side "nested_case_side_metadata").
MetaRocq Run (nested_quote_family nested_native_case_branch "nested_case_branch_metadata").
MetaRocq Run (nested_quote_family nested_native_local "nested_local_metadata").
MetaRocq Run (nested_quote_family nested_native_ctx "nested_ctx_metadata").
MetaRocq Run (nested_quote_family nested_native_cumul "nested_cumul_metadata").
MetaRocq Run (nested_quote_family nested_native_eq "nested_eq_metadata").

(** If an index telescope does not mention a parameter, substituting a
    recursive predicate for that parameter cannot introduce recursion into
    its index types. Each declaration lives over the tail of the telescope. *)
Fixpoint nested_index_parameter_absent (parameter : nat) (Γ : Ast.Env.context) : bool :=
  match Γ with
  | [] => true
  | d :: tail =>
    let absent := Ast.noccur_between (#|tail| + parameter) 1 in
    nested_index_parameter_absent parameter tail &&
      option_default absent d.(TemplateBasicAst.decl_body) true &&
      absent d.(TemplateBasicAst.decl_type)
  end.

Definition nested_family_index_policy (md : Ast.Env.mutual_inductive_body)
    (recursive_parameter : nat) : bool :=
  match md.(Ast.Env.ind_bodies) with
  | [body] =>
    (recursive_parameter <? md.(Ast.Env.ind_npars)) &&
    (#|md.(Ast.Env.ind_params)| =? md.(Ast.Env.ind_npars)) &&
    forallb (fun d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end) md.(Ast.Env.ind_params) &&
    nested_index_parameter_absent (md.(Ast.Env.ind_npars) - S recursive_parameter)
      body.(Ast.Env.ind_indices)
  | _ => false
  end.

(** Parameter positions are in application order: [All A P], [All2 A B P],
    [Alli A P n], [All2i A B P n], [All_local_env P], [ctx_inst P Γ],
    and [cumulSpec0 cf gc typing Σ Γ pb]. The case records have both a
    local-context predicate and a typing predicate, and no indices.
    Their other parameters are data, with no occurrence of native [typing]. *)
Example typing_indexed_helpers_admit_recursive_predicates :
  nested_family_index_policy nested_all_metadata 1 &&
  nested_family_index_policy nested_all2_metadata 2 &&
  nested_family_index_policy nested_alli_metadata 1 &&
  nested_family_index_policy nested_all2i_metadata 2 &&
  nested_family_index_policy nested_case_side_metadata 1 &&
  nested_family_index_policy nested_case_side_metadata 2 &&
  nested_family_index_policy nested_case_branch_metadata 1 &&
  nested_family_index_policy nested_case_branch_metadata 2 &&
  nested_family_index_policy nested_local_metadata 0 &&
  nested_family_index_policy nested_ctx_metadata 0 &&
  nested_family_index_policy nested_cumul_metadata 2 = true.
Proof. vm_compute; reflexivity. Qed.

(** [eq A x] has index type [A], so replacing [A] by the recursive block
    fails this condition. Equality at data types remains ordinary positivity. *)
Example equality_indices_depend_on_carrier :
  nested_family_index_policy nested_eq_metadata 0 = false.
Proof. vm_compute; reflexivity. Qed.
