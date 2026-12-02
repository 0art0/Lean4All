From MetaRocq.SafeChecker Require Import TemplateNatStagedContext.
From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueTests.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRecursiveTests.
(* Distributed under the terms of the MIT license. *)
(** Executable regressions for declaration checks and Template prefixes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDelta TemplateConversionLazyDeltaBackend.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateConversionOrigins TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck TemplateDirectEnvCheck TemplateConversionCumul.
From MetaRocq.SafeChecker Require Import TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.Utils Require PartialFixpoint.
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
     Ast.Env.cst_quot := None ; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |}.
Definition declaration_test_context : Ast.Env.context :=
  [Ast.Env.vass declaration_test_name (Ast.tRel 0);
   Ast.Env.vass declaration_test_name declaration_test_type].

Definition declaration_test_check :=
  direct_declaration [] (template_constraint_universes UnivConstraintSet.empty)
    declaration_test_sort declaration_test_instance (fun _ _ _ => false).
Definition declaration_test_check_context :=
  direct_context [] (template_constraint_universes UnivConstraintSet.empty)
    declaration_test_sort declaration_test_instance (fun _ _ _ => false) [].

Ltac declaration_reduce_step :=
  first
    [ progress cbn [template_cumul_policy_step template_cumul_step template_cumul_heads cumul_accept cumul_prod_plan]
    | match goal with
      | |- context [if ?b then _ else _] =>
          let reduced := eval compute in b in change b with reduced; cbv beta iota
      | |- context [match template_sort_compare ?u ?x ?y with _ => _ end] =>
          let reduced := eval compute in (template_sort_compare u x y) in
          change (template_sort_compare u x y) with reduced; cbv beta iota
      | |- context [match template_sort_leq ?u ?x ?y with _ => _ end] =>
          let reduced := eval compute in (template_sort_leq u x y) in
          change (template_sort_leq u x y) with reduced; cbv beta iota
      end ].

(** Computes the closed conditions left in a goal by an earlier step. *)
Ltac declaration_reduce_ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] =>
      let reduced := eval compute in b in progress change b with reduced; cbv beta iota
  end.

From MetaRocq.Utils Require Import CertifiedShortcut.
From MetaRocq.SafeChecker Require Import TemplateNatStagedContext
 TemplateSyntaxSharingScope TemplateNatArithmeticBackend TemplateNatBooleanBackend TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateCertifiedStrategy.

Ltac declaration_graph :=
  cbv beta iota zeta delta [TemplateNatStagedContext.direct_arithmetic_constant_check
    TemplateNatContextStage.direct_arithmetic_constant_check Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_quot
    Ast.Env.cst_relevance Ast.Env.cst_universes Ast.isApp map eqb relevance_of_sort declaration_test_name binder_relevance
    template_syntax_scope template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_constant direct_lambda direct_let direct_apply direct_application direct_cast direct_sort direct_check direct_head
    direct_check_with direct_redex_head direct_product_view template_cumul_conv];
  first [test_opaque_delta_step | test_recursive_delta_step declaration_graph | test_lazy_delta_step declaration_graph |
  lazymatch goal with
  | |- p_ret ?v ↦ ?w =>
      let v' := eval compute in v in
      let w' := eval compute in w in
      change (p_ret v' ↦ w'); apply hasdef_ret
  | |- direct_arithmetic_constant_check _ _ _ _ _ _ _ _ ↦ _ =>
      unfold direct_arithmetic_constant_check; declaration_graph
  | |- direct_constant_declaration _ _ _ _ _ _ _ _ ↦ _ =>
      unfold direct_constant_declaration; declaration_graph
  | |- direct_declaration _ _ _ _ _ _ _ _ _ ↦ _ =>
      unfold direct_declaration; declaration_graph
  | |- @template_backend_run ?ds ?universes (arithmetic_worker_driver _ _ _ _) ?request ↦ _ =>
      unfold template_backend_run;
      cbn [TemplateNatContextStage.arithmetic_worker_driver
        TemplateNatContextStage.arithmetic_worker_frozen_driver arithmetic_worker_driver template_shortcut_driver template_split_execute template_backend_driver
        template_completed_backend template_reference_backend];
      unfold shortcut_run;
      refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      solve_partial_graph
  | |- @template_backend_run ?ds ?universes (TemplateNatContextStage.arithmetic_worker_driver _ _ _ _ _) ?request ↦ _ =>
      unfold template_backend_run;
      cbn [TemplateNatContextStage.arithmetic_worker_driver
        TemplateNatContextStage.arithmetic_worker_frozen_driver arithmetic_worker_driver template_shortcut_driver template_split_execute template_backend_driver
        template_completed_backend template_reference_backend];
      unfold shortcut_run;
      refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      solve_partial_graph
  | |- template_backend_run _ _ _ ↦ _ =>
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ =>
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ =>
      unfold direct_bind; eapply hasdef_bind; [declaration_graph|cbv beta iota; declaration_reduce_ifs; declaration_graph]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [declaration_graph|cbv beta iota; declaration_reduce_ifs; declaration_graph]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion;
      cbn [template_backend_prefer_split template_backend_completed template_backend_driver
        TemplateNatContextStage.arithmetic_worker_driver
        TemplateNatContextStage.arithmetic_worker_frozen_driver arithmetic_worker_driver arithmetic_worker_certified_backend
        TemplateNatContextStage.ProofStage6.arithmetic_worker_certified_backend
        TemplateNatContextStage.ProofStage6.arithmetic_worker_frozen_backend
        template_shortcut_driver template_shortcut_backend
        template_completed_backend template_reference_backend TemplateStaged.staged_split_backend];
      declaration_graph
  | |- infer_template_backend_argument_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_argument_conversion; declaration_graph
  | |- infer_template_backend_conversion_frontend _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_frontend; declaration_graph
  | |- infer_template_backend_conversion_reference _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_reference, infer_template_conversion_with; declaration_graph
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; declaration_graph
  | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold direct_backend_cumul, template_cumul_policy_with;
      first [apply hasdef_ret
      | refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
        unfold graph; apply orec_returns_graph; declaration_graph]
  | |- direct_cumul_run _ _ (split_local _) ↦ _ => cbn [direct_cumul_run]; declaration_graph
  | |- direct_cumul_run _ _ (split_compare _ _ _ _ _ _ _ _) ↦ _ => cbn [direct_cumul_run]; declaration_graph
  | |- template_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold template_backend_cumul, template_cumul_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; declaration_graph
  | |- orec_returns _ (o_ret _) _ => apply returns_ret
  | |- orec_returns _ (orec_bind (o_lift _) _) _ =>
      eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); declaration_graph|cbv beta iota; declaration_graph]
  | |- orec_returns _ (o_rec _ _) _ =>
      eapply returns_call; [unfold graph; apply orec_returns_graph; declaration_graph|cbv beta iota; declaration_graph]
  | |- orec_returns _ _ _ => declaration_reduce_step; declaration_graph
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); declaration_graph|]; cbv beta iota);
      cbn; apply returns_ret
  | |- context [template_lookup ?Σ ?kn] =>
      let reduced := eval compute in (template_lookup Σ kn) in
      change (template_lookup Σ kn) with reduced; declaration_graph
  | |- context [subst_instance ?u ?t] =>
      let reduced := eval compute in (subst_instance u t) in
      change (subst_instance u t) with reduced; declaration_graph
  | |- (if ?b then _ else _) ↦ _ =>
      let reduced := eval compute in b in change b with reduced; declaration_graph
  | |- context [template_sort_compare ?u ?x ?y] =>
      let reduced := eval compute in (template_sort_compare u x y) in
      change (template_sort_compare u x y) with reduced; cbv beta iota; declaration_graph
  | |- context [template_sort_leq ?u ?x ?y] =>
      let reduced := eval compute in (template_sort_leq u x y) in
      change (template_sort_leq u x y) with reduced; cbv beta iota; declaration_graph
  | |- context [direct_prepared_instanceb ?l ?p ?d ?u] =>
      let reduced := eval compute in (direct_prepared_instanceb l p d u) in
      change (direct_prepared_instanceb l p d u) with reduced; cbv beta iota; declaration_graph
  | |- match ?x with Some _ => _ | None => _ end ↦ _ =>
      let reduced := eval compute in x in change x with reduced; cbv beta iota; declaration_graph
  | |- ?g => fail 1 "Unsupported declaration execution goal" g
  end].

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

(** The tests of note 26: a sort raise and a top level raise of an arity. *)
Definition eta_test_nat := Ast.tConst (declaration_test_kn "nat") [].
Definition eta_test_zero := Ast.tConst (declaration_test_kn "zero") [].
Definition eta_test_h := Ast.tConst (declaration_test_kn "h") [].
Definition eta_test_d_type := Ast.tProd declaration_test_name eta_test_nat (Ast.tSort Sort.type1).
Definition eta_test_prefix : Ast.Env.global_declarations :=
  [(declaration_test_kn "h", Ast.Env.ConstantDecl (declaration_test_constant
      (Ast.tProd declaration_test_name eta_test_nat
        (Ast.tProd declaration_test_name eta_test_nat declaration_test_type)) None));
   (declaration_test_kn "zero", Ast.Env.ConstantDecl (declaration_test_constant eta_test_nat None));
   (declaration_test_kn "nat", Ast.Env.ConstantDecl (declaration_test_constant declaration_test_type None))].

Ltac environment_test_exec :=
  cbv beta iota zeta delta [direct_global_declarations direct_global_declaration
    eta_test_prefix eta_test_nat eta_test_h eta_test_zero eta_test_d_type
    direct_constant_declaration direct_constant_view direct_constant_view_shared direct_cast_view_shared
    direct_cast_view_delta view_pick view_list_delta view_branches_delta view_defs_delta direct_declaration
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

(** [d_simple : Type := nat] is a sort raise: accepted unchanged. *)
Example environment_accepts_sort_raise :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    ((declaration_test_kn "d_simple", Ast.Env.ConstantDecl
       (declaration_test_constant (Ast.tSort Sort.type1) (Some eta_test_nat))) :: eta_test_prefix) ↦
  Some ((declaration_test_kn "d_simple", Ast.Env.ConstantDecl
       (declaration_test_constant (Ast.tSort Sort.type1) (Some eta_test_nat))) :: eta_test_prefix).
Proof. environment_test_exec. Qed.

(** [d : nat -> Type := h 0], with [h 0 : nat -> Type@{0}] and
    [d : nat -> Type@{1}], is a raise of the codomain of an arity. The check
    is inference followed by the Cumul comparison (TO_REVIEW.md 105), which
    accepts it by one arity lift on the body; the lift is erased, so the
    declaration is accepted unchanged, with no eta expansion. *)
Example environment_accepts_top_level_arity_lift :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    ((declaration_test_kn "d", Ast.Env.ConstantDecl
       (declaration_test_constant eta_test_d_type (Some (Ast.tApp eta_test_h [eta_test_zero])))) :: eta_test_prefix) ↦
  Some ((declaration_test_kn "d", Ast.Env.ConstantDecl
       (declaration_test_constant eta_test_d_type (Some (Ast.tApp eta_test_h [eta_test_zero])))) :: eta_test_prefix).
Proof. environment_test_exec. Qed.

(** Inner cumulativity (TO_REVIEW.md 105): with [f : (nat -> Type@{1}) -> nat],
    the argument of [f (h 0)] has the type [nat -> Type@{0}]. It is accepted
    by an arity lift on the argument, erased from the result: no eta
    expansion appears anywhere in the accepted declaration. *)
Definition lift_test_f : Ast.term := Ast.tConst (declaration_test_kn "f") [].
Definition lift_test_prefix : Ast.Env.global_declarations :=
  (declaration_test_kn "f", Ast.Env.ConstantDecl (declaration_test_constant
     (Ast.tProd declaration_test_name eta_test_d_type eta_test_nat) None)) :: eta_test_prefix.

Ltac lift_test_exec :=
  cbv beta iota zeta delta [lift_test_prefix lift_test_f]; environment_test_exec.

Example environment_accepts_inner_arity_lift :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    ((declaration_test_kn "e", Ast.Env.ConstantDecl
       (declaration_test_constant eta_test_nat
         (Some (Ast.tApp lift_test_f [Ast.tApp eta_test_h [eta_test_zero]])))) :: lift_test_prefix) ↦
  Some ((declaration_test_kn "e", Ast.Env.ConstantDecl
       (declaration_test_constant eta_test_nat
         (Some (Ast.tApp lift_test_f [Ast.tApp eta_test_h [eta_test_zero]])))) :: lift_test_prefix).
Proof. lift_test_exec. Qed.

(** Dependent use of an inner lift (TO_REVIEW.md 46): with
    [P : (nat -> Type@{1}) -> Type@{1}],
    [Q : forall F : nat -> Type@{1}, P F -> Type@{1}] and [p : P (h 0)], the
    term [Q (h 0) p] is accepted unchanged. The expected type of [p] is
    computed from the lifted argument, and its erasure is [P (h 0)]; the
    declared type of [p] already needs the lift. *)
Definition lift_test_P : Ast.term := Ast.tConst (declaration_test_kn "P") [].
Definition lift_test_Q : Ast.term := Ast.tConst (declaration_test_kn "Q") [].
Definition lift_test_p : Ast.term := Ast.tConst (declaration_test_kn "p") [].
Definition lift_test_h0 : Ast.term := Ast.tApp eta_test_h [eta_test_zero].
Definition lift_test_dependent_prefix : Ast.Env.global_declarations :=
  (declaration_test_kn "p", Ast.Env.ConstantDecl (declaration_test_constant
     (Ast.tApp lift_test_P [lift_test_h0]) None)) ::
  (declaration_test_kn "Q", Ast.Env.ConstantDecl (declaration_test_constant
     (Ast.tProd declaration_test_name eta_test_d_type
       (Ast.tProd declaration_test_name (Ast.tApp lift_test_P [Ast.tRel 0]) (Ast.tSort Sort.type1))) None)) ::
  (declaration_test_kn "P", Ast.Env.ConstantDecl (declaration_test_constant
     (Ast.tProd declaration_test_name eta_test_d_type (Ast.tSort Sort.type1)) None)) :: eta_test_prefix.

Ltac lift_dependent_test_exec :=
  cbv beta iota zeta delta [lift_test_dependent_prefix lift_test_P lift_test_Q lift_test_p lift_test_h0];
  environment_test_exec.

Example environment_accepts_dependent_arity_lift :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    ((declaration_test_kn "e", Ast.Env.ConstantDecl
       (declaration_test_constant (Ast.tSort Sort.type1)
         (Some (Ast.tApp lift_test_Q [lift_test_h0; lift_test_p])))) :: lift_test_dependent_prefix) ↦
  Some ((declaration_test_kn "e", Ast.Env.ConstantDecl
       (declaration_test_constant (Ast.tSort Sort.type1)
         (Some (Ast.tApp lift_test_Q [lift_test_h0; lift_test_p])))) :: lift_test_dependent_prefix).
Proof. lift_dependent_test_exec. Qed.

(** Codomain subtyping under two binders: [h : nat -> nat -> Type@{0}] is
    accepted at [nat -> nat -> Type@{1}], at top level and as an argument of
    [f2 : (nat -> nat -> Type@{1}) -> nat], unchanged in both cases. *)
Definition lift_test_binary_type : Ast.term :=
  Ast.tProd declaration_test_name eta_test_nat eta_test_d_type.

Example environment_accepts_binary_arity_lift :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    ((declaration_test_kn "d2", Ast.Env.ConstantDecl
       (declaration_test_constant lift_test_binary_type (Some eta_test_h))) :: eta_test_prefix) ↦
  Some ((declaration_test_kn "d2", Ast.Env.ConstantDecl
       (declaration_test_constant lift_test_binary_type (Some eta_test_h))) :: eta_test_prefix).
Proof. cbv beta iota zeta delta [lift_test_binary_type]; environment_test_exec. Qed.

Example environment_accepts_inner_binary_arity_lift :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    ((declaration_test_kn "e2", Ast.Env.ConstantDecl
       (declaration_test_constant eta_test_nat
         (Some (Ast.tApp (Ast.tConst (declaration_test_kn "f2") []) [eta_test_h])))) ::
     (declaration_test_kn "f2", Ast.Env.ConstantDecl (declaration_test_constant
       (Ast.tProd declaration_test_name lift_test_binary_type eta_test_nat) None)) :: eta_test_prefix) ↦
  Some ((declaration_test_kn "e2", Ast.Env.ConstantDecl
       (declaration_test_constant eta_test_nat
         (Some (Ast.tApp (Ast.tConst (declaration_test_kn "f2") []) [eta_test_h])))) ::
     (declaration_test_kn "f2", Ast.Env.ConstantDecl (declaration_test_constant
       (Ast.tProd declaration_test_name lift_test_binary_type eta_test_nat) None)) :: eta_test_prefix).
Proof. cbv beta iota zeta delta [lift_test_binary_type]; environment_test_exec. Qed.

(** The lift only goes up: [g : (nat -> Type@{0}) -> nat] rejects an argument
    of type [nat -> Type@{1}]. *)
Example environment_rejects_inner_arity_lowering :
  direct_global_declarations false declaration_test_guard direct_reject_inductive
    declaration_test_univs MetaRocq.Common.Environment.Retroknowledge.empty
    [(declaration_test_kn "e", Ast.Env.ConstantDecl
       (declaration_test_constant eta_test_nat
         (Some (Ast.tApp (Ast.tConst (declaration_test_kn "g") [])
           [Ast.tApp (Ast.tConst (declaration_test_kn "k") []) [eta_test_zero]]))));
     (declaration_test_kn "g", Ast.Env.ConstantDecl (declaration_test_constant
       (Ast.tProd declaration_test_name
         (Ast.tProd declaration_test_name eta_test_nat declaration_test_type) eta_test_nat) None));
     (declaration_test_kn "k", Ast.Env.ConstantDecl (declaration_test_constant
       (Ast.tProd declaration_test_name eta_test_nat eta_test_d_type) None));
     (declaration_test_kn "zero", Ast.Env.ConstantDecl (declaration_test_constant eta_test_nat None));
     (declaration_test_kn "nat", Ast.Env.ConstantDecl (declaration_test_constant declaration_test_type None))] ↦ None.
Proof. lift_test_exec. Qed.
