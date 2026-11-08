(* Distributed under the terms of the MIT license. *)
(** Executable regressions for declaration checks and Template prefixes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  PartialFixpointGraph TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateConversionOrigins
  TemplateDirectCheck TemplateDirectCheckCasts
  TemplateDirectDeclarationCheck TemplateDirectEnvCheck.
From MetaRocq.SafeChecker Require Import TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.

Definition declaration_test_levels := LevelSet.singleton Level.lzero.
Definition declaration_test_sort := direct_sortb false declaration_test_levels.
Definition declaration_test_instance := direct_instanceb declaration_test_levels UnivConstraintSet.empty.
Definition declaration_test_guard : direct_environment_guard := fun _ _ _ _ => false.
Definition declaration_test_univs : ContextSet.t := (LevelSet.empty, UnivConstraintSet.empty).
Definition declaration_test_name := mkBindAnn nAnon Relevant.
Definition declaration_test_type := Ast.tSort Sort.type0.
Definition declaration_test_kn name : kername := (MPfile [], name).
Definition declaration_test_constant ty body : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := ty; Ast.Env.cst_body := body;
     Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant;
     Ast.Env.cst_quot := None |}.
Definition declaration_test_context : Ast.Env.context :=
  [Ast.Env.vass declaration_test_name (Ast.tRel 0);
   Ast.Env.vass declaration_test_name declaration_test_type].

Definition declaration_test_check :=
  direct_declaration [] (template_constraint_universes UnivConstraintSet.empty)
    declaration_test_sort declaration_test_instance (fun _ _ _ => false).
Definition declaration_test_check_context :=
  direct_context [] (template_constraint_universes UnivConstraintSet.empty)
    declaration_test_sort declaration_test_instance (fun _ _ _ => false) [].

Ltac declaration_graph :=
  cbv beta iota zeta delta [Ast.isApp map eqb relevance_of_sort declaration_test_name binder_relevance
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_constant direct_lambda direct_let direct_apply direct_application direct_cast direct_sort direct_check direct_head];
  lazymatch goal with
  | |- p_ret _ ↦ _ => apply hasdef_ret
  | |- template_backend_run _ _ _ ↦ _ =>
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ =>
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ =>
      first [eapply direct_bind_some; [declaration_graph|declaration_graph]
            |apply direct_bind_none; declaration_graph]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [declaration_graph|declaration_graph]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion, infer_template_conversion_with; declaration_graph
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; declaration_graph
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); declaration_graph|]; cbv beta iota);
      cbn; constructor
  | |- (if ?b then _ else _) ↦ _ =>
      let reduced := eval compute in b in change b with reduced; declaration_graph
  | |- _ => fail 1 "Unsupported declaration execution goal"
  end.

Ltac declaration_test_exec :=
  cbv beta iota zeta delta [declaration_test_check declaration_test_check_context direct_context direct_context_view
    direct_declaration direct_constant_declaration declaration_test_context
    TemplateBasicAst.map_decl Ast.Env.vass Ast.Env.vdef
    TemplateBasicAst.decl_type TemplateBasicAst.decl_body TemplateBasicAst.decl_name
    declaration_test_name declaration_test_type List.rev List.app List.rev_append];
  declaration_graph.

Example declaration_checks_type_before_body :
  declaration_test_check [] Relevant (Ast.tRel 0) (Some declaration_test_type) ↦ None.
Proof. declaration_test_exec. Qed.

Example declaration_rejects_irrelevant_type :
  declaration_test_check [] Irrelevant declaration_test_type None ↦ None.
Proof. declaration_test_exec. Qed.

Example declaration_rejects_unbound_body :
  declaration_test_check [] Relevant declaration_test_type (Some (Ast.tRel 0)) ↦ None.
Proof. declaration_test_exec. Qed.

Example declaration_accepts_sorted_assumption :
  declaration_test_check [] Relevant declaration_test_type None ↦ Some (Sort.super Sort.type0).
Proof. declaration_test_exec. Qed.

Example declaration_accepts_checked_definition :
  declaration_test_check [] Relevant (Ast.tSort (Sort.super Sort.type0)) (Some declaration_test_type) ↦
    Some (Sort.super (Sort.super Sort.type0)).
Proof. declaration_test_exec. Qed.

Example declaration_rejects_mistyped_definition :
  declaration_test_check [] Relevant (Ast.tSort Sort.sProp) (Some declaration_test_type) ↦ None.
Proof. declaration_test_exec. Qed.

Example declaration_checks_dependent_context_tail_first :
  declaration_test_check_context declaration_test_context ↦ Some [Sort.type0; Sort.super Sort.type0].
Proof. declaration_test_exec. Qed.

Example declaration_rejects_forward_context_reference :
  declaration_test_check_context (List.rev declaration_test_context) ↦ None.
Proof. cbn [List.rev rev_append declaration_test_context]. declaration_test_exec. Qed.

Example declaration_checks_local_definition :
  declaration_test_check_context
    (Ast.Env.vdef declaration_test_name (Ast.tRel 0) (Ast.tRel 1) :: declaration_test_context) ↦
    Some [Sort.type0; Sort.type0; Sort.super Sort.type0].
Proof. declaration_test_exec. Qed.

Example declaration_rejects_undeclared_universe :
  declaration_test_check [] Relevant (Ast.tSort (Sort.sType (Universe.make (Level.level "missing", 0)))) None ↦ None.
Proof. declaration_test_exec. Qed.

Example environment_rejects_duplicate_before_checking_declaration retro guard worker bad :
  direct_global_declaration false guard worker declaration_test_univs retro
    [(declaration_test_kn "A", Ast.Env.ConstantDecl (declaration_test_constant declaration_test_type None))]
    (declaration_test_kn "A") bad ↦ None.
Proof. unfold direct_global_declaration. try rw direct_declaration_universes_prepare. cbn [direct_freshb forallb].
  replace (eqb (declaration_test_kn "A") (declaration_test_kn "A")) with true by reflexivity.
  apply hasdef_ret.
Qed.

Example environment_rejects_inductive_without_worker Σ kn raw :
  direct_reject_inductive Σ kn raw ↦ None.
Proof. apply hasdef_ret. Qed.

Definition declaration_test_prefix : Ast.Env.global_declarations :=
  [(declaration_test_kn "x", Ast.Env.ConstantDecl
      (declaration_test_constant (Ast.tConst (declaration_test_kn "A") []) None));
   (declaration_test_kn "A", Ast.Env.ConstantDecl
      (declaration_test_constant declaration_test_type None))].

Ltac environment_test_exec :=
  cbv beta iota zeta delta [direct_global_declarations direct_global_declaration
    direct_constant_declaration direct_constant_view direct_declaration
    direct_freshb direct_registered_tags direct_registered direct_primitive_constant List.filter
    MetaRocq.Common.Environment.Retroknowledge.empty MetaRocq.Common.Environment.Retroknowledge.retro_int63
    MetaRocq.Common.Environment.Retroknowledge.retro_float64 MetaRocq.Common.Environment.Retroknowledge.retro_string
    MetaRocq.Common.Environment.Retroknowledge.retro_array
    declaration_test_prefix declaration_test_constant
    declaration_test_type Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_relevance Ast.Env.cst_quot fst snd]; declaration_graph.

Example environment_checks_prefix_before_reference :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty declaration_test_prefix ↦ Some declaration_test_prefix.
Proof. environment_test_exec. Qed.

Example environment_rejects_forward_global_reference :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty (List.rev declaration_test_prefix) ↦ None.
Proof. cbv beta iota zeta delta [List.rev List.app declaration_test_prefix]. environment_test_exec. Qed.

Example environment_rejects_duplicate_in_prefix :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    [(declaration_test_kn "A", Ast.Env.ConstantDecl (declaration_test_constant declaration_test_type None));
     (declaration_test_kn "A", Ast.Env.ConstantDecl (declaration_test_constant declaration_test_type None))] ↦ None.
Proof. environment_test_exec. Qed.

Definition declaration_test_inconsistent : ContextSet.t :=
  (LevelSet.empty, UnivConstraintSet.singleton
    (Universe.succ (Universe.make LevelExpr.set), ConstraintType.Le, Universe.make LevelExpr.set)).

Example environment_rejects_inconsistent_universes retro guard worker :
  direct_global_environment false guard worker
    (direct_prefix declaration_test_inconsistent retro []) ↦ None.
Proof.
  unfold direct_global_environment, direct_prefix.
  cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge]. declaration_graph.
Qed.

Example environment_accepts_empty retro guard worker :
  direct_global_environment false guard worker
    (direct_prefix declaration_test_univs retro []) ↦ Some (direct_prefix declaration_test_univs retro []).
Proof.
  unfold direct_global_environment, direct_prefix.
  cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge].
  cbv beta iota zeta delta [direct_global_declarations]. declaration_graph.
Qed.

Example environment_checks_cast_before_adapting_constant :
  direct_global_declaration false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty [] (declaration_test_kn "cast")
    (Ast.Env.ConstantDecl (declaration_test_constant
      (Ast.tCast declaration_test_type Cast (Ast.tSort (Sort.super Sort.type0))) None)) ↦
  Some (Ast.Env.ConstantDecl (declaration_test_constant declaration_test_type None)).
Proof. environment_test_exec. Qed.

Example environment_rejects_invalid_cast_in_constant :
  direct_global_declaration false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty [] (declaration_test_kn "bad_cast")
    (Ast.Env.ConstantDecl (declaration_test_constant
      (Ast.tCast declaration_test_type Cast (Ast.tSort Sort.sProp)) None)) ↦ None.
Proof. environment_test_exec. Qed.
