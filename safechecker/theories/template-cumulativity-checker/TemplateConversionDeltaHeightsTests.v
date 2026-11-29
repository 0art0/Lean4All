(* Distributed under the terms of the MIT license. *)
(** Routing certificates distinguish one-sided unfolding from eager unfolding
    of both heads. Bad hints are supported and never justify a verdict. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes Reflect.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionDeltaHeights
  TemplateConversionLazyDelta TemplateConversionTestFixtures.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph.
From Partial Require Import Util Partial.
Import ListNotations TemplateDeltaHeights.
Local Open Scope string_scope.
Module T := Ast.
Module E := Ast.Env.
Definition dh_name s : kername := (MPfile [],s).
Definition dh_const s := T.tConst (dh_name s) [].
Definition dh_binder := mkBindAnn nAnon Relevant.
Definition dh_value := T.tSort Sort.type0.
Definition dh_decl body height : E.global_decl := E.ConstantDecl
  {| E.cst_type := T.tSort Sort.type1; E.cst_body := body; E.cst_universes := Monomorphic_ctx;
     E.cst_relevance := Relevant; E.cst_quot := None; E.cst_height := height; E.cst_abbrev := false  |}.
Definition dh_env := [(dh_name "high", dh_decl (Some (dh_const "middle")) 3);
  (dh_name "middle", dh_decl (Some (dh_const "base")) 2);
  (dh_name "alias", dh_decl (Some (dh_const "base")) 2);
  (dh_name "base", dh_decl (Some dh_value) 1)].
Example larger_left_only : next dh_env (dh_const "high",dh_const "middle") =
  Some (dh_const "middle",dh_const "middle"). Proof. vm_compute. reflexivity. Qed.
Example larger_right_only : next dh_env (dh_const "middle",dh_const "high") =
  Some (dh_const "middle",dh_const "middle"). Proof. vm_compute. reflexivity. Qed.
Example equal_heights_both : next dh_env (dh_const "middle",dh_const "alias") =
  Some (dh_const "base",dh_const "base"). Proof. vm_compute. reflexivity. Qed.
Example stops_at_shared_head : schedule dh_env (dh_const "high",dh_const "base") =
  Some (dh_const "base",dh_const "base"). Proof. vm_compute. reflexivity. Qed.
Definition dh_opaque := [(dh_name "opaque",dh_decl None 9);
  (dh_name "transparent",dh_decl (Some (dh_const "opaque")) 1)].
Example opaque_head_not_unfolded : next dh_opaque (dh_const "opaque",dh_const "transparent") =
  Some (dh_const "opaque",dh_const "opaque"). Proof. vm_compute. reflexivity. Qed.
Definition dh_bad := [(dh_name "high",dh_decl (Some (dh_const "base")) 0);
  (dh_name "base",dh_decl (Some dh_value) 0)].
Example bad_hints_stop : schedule dh_bad (dh_const "high",dh_const "base") =
  Some (dh_const "base",subst_instance [] dh_value). Proof. vm_compute. reflexivity. Qed.
Definition dh_beta := [(dh_name "higher",dh_decl (Some (T.tLambda dh_binder (T.tSort Sort.type1)
  (T.tApp (dh_const "base") [T.tRel 0]))) 2);
  (dh_name "base",dh_decl (Some (T.tLambda dh_binder (T.tSort Sort.type1) dh_value)) 1)].
Example beta_exposes_shared_head : schedule dh_beta
  (T.tApp (dh_const "higher") [dh_value],T.tApp (dh_const "base") [dh_value]) =
  Some (T.tApp (dh_const "base") [dh_value],T.tApp (dh_const "base") [dh_value]).
Proof. vm_compute. reflexivity. Qed.
(** This oracle accepts only the pair reached without unfolding [middle]. *)
Definition dh_only_middle (_ : E.context) (t u : T.term) : partial (option bool) :=
  p_ret (if eqb_template_term t (dh_const "middle") && eqb_template_term u (dh_const "middle")
    then Some true else None).
Example selected_side_is_sufficient : compare dh_only_middle dh_env []
  (dh_const "high") (dh_const "middle") ↦ Some true.
Proof.
  change (TemplateLazyDelta.positive_or_else (p_ret (Some true))
    (fun _ => dh_only_middle [] (dh_const "high") (dh_const "middle")) ↦ Some true).
  apply TemplateLazyDelta.positive_or_else_accept. apply hasdef_ret.
Qed.
Definition dh_fallback (_ : E.context) (t u : T.term) : partial (option bool) :=
  p_ret (if eqb_template_term t (dh_const "high") && eqb_template_term u (dh_const "middle")
    then Some true else Some false).
Example failed_probe_uses_original_pair : compare dh_fallback dh_env []
  (dh_const "high") (dh_const "middle") ↦ Some true.
Proof.
  change (TemplateLazyDelta.positive_or_else (p_ret (Some false)) (fun _ => p_ret (Some true)) ↦ Some true).
  eapply TemplateLazyDelta.positive_or_else_reject with (answer := Some false);
    [discriminate|apply hasdef_ret|apply hasdef_ret].
Qed.

Ltac dh_exec :=
  first [test_lazy_delta_step dh_exec
  | progress unfold untyped_height_conversion; dh_exec
  | progress unfold untyped_argument_conversion; dh_exec
  | apply hasdef_ret
  | apply untyped_graph_value; solve_partial_graph
  | progress cbn [dh_env dh_bad dh_decl dh_const dh_name dh_value]; dh_exec
  | eapply hasdef_bind; [dh_exec|cbn; dh_exec]].
Example public_larger_head_first : untyped_frontend_conversion dh_env template_exact_universes []
  (dh_const "high") (dh_const "middle") ↦ Some true.
Proof. unfold untyped_frontend_conversion. dh_exec. Qed.
Example public_zero_hints_still_work : untyped_frontend_conversion dh_bad template_exact_universes []
  (dh_const "high") (dh_const "base") ↦ Some true.
Proof. unfold untyped_frontend_conversion. dh_exec. Qed.
