(* Distributed under the terms of the MIT license. *)
(** Executable regressions for positive congruence and delta fallback. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionLazyDelta TemplateConversionLazyDeltaBackend TemplateConversionTestFixtures.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph.
From Partial Require Import Util Partial PFix.
Local Open Scope string_scope.
Local Open Scope type_scope.
Module T := Ast.
Module E := Ast.Env.

Definition ld_name := mkBindAnn nAnon Relevant.
Definition ld_type := T.tSort Sort.type0.
Definition ld_kn : kername := (MPfile [], "lazy_delta_f").
Definition ld_f := T.tConst ld_kn [].
Definition ld_alias t := T.tLetIn ld_name t (T.tSort (Sort.type1)) (T.tRel 0).
Definition ld_body := T.tLambda ld_name (T.tSort Sort.type1) ld_type.
Definition ld_declaration : E.constant_body :=
  {| E.cst_type := T.tProd ld_name (T.tSort Sort.type1) (T.tSort Sort.type1);
     E.cst_body := Some ld_body; E.cst_universes := Monomorphic_ctx;
     E.cst_relevance := Relevant; E.cst_quot := None ; E.cst_height := 0; E.cst_abbrev := false; E.cst_opaque := false  |}.
Definition ld_declarations := [(ld_kn, E.ConstantDecl ld_declaration)].

(** A reference oracle that deliberately refuses the outer application.
    Success through this oracle proves that the probe did not request fallback
    on [f x] or unfold [f]; argument comparison still uses the real checker. *)
Definition ld_block_outer_with declarations (Γ : E.context) (t u : T.term) : partial (option bool) :=
  match t with
  | T.tApp (T.tConst _ _) _ => p_ret None
  | _ => untyped_reference_conversion declarations template_exact_universes Γ t u
  end.

Definition ld_block_outer := ld_block_outer_with ld_declarations.

Definition ld_probe t u :=
  TemplateLazyDelta.compare ld_block_outer
    (TemplateLazyDeltaBackend.same_constant template_exact_universes)
    (TemplateLazyDeltaBackend.head_state ld_declarations) TemplateLazyDeltaBackend.argument_state t [] u.

Ltac ld_exec :=
  first [progress unfold untyped_frontend_conversion; ld_exec
  | test_lazy_delta_step ld_exec
  | progress unfold untyped_height_conversion; ld_exec
  | progress unfold untyped_argument_conversion; ld_exec
  | apply hasdef_ret
  | apply untyped_graph_value; solve_partial_graph
  | progress cbn [ld_probe TemplateLazyDelta.compare TemplateLazyDelta.arguments
      TemplateLazyDelta.positive_or_else TemplateLazyDeltaBackend.head_relevance TemplateLazyDeltaBackend.head_state
      TemplateLazyDeltaBackend.argument_state ld_block_outer ld_block_outer_with
      TemplateLazyDeltaBackend.same_constant ld_f ld_kn ld_declarations ld_declaration]; ld_exec
  | eapply hasdef_bind; [ld_exec|cbn; ld_exec]].

Example arguments_before_delta :
  ld_probe (T.tApp ld_f [ld_type]) (T.tApp ld_f [ld_alias ld_type]) ↦ Some true.
Proof. ld_exec. Qed.

Example nested_arguments_before_delta :
  ld_probe (T.tApp ld_f [T.tApp ld_f [ld_type]])
    (T.tApp ld_f [T.tApp ld_f [ld_alias ld_type]]) ↦ Some true.
Proof. ld_exec. Qed.

(** The first argument comparison fails; a constant function still makes the
    original applications convertible after delta/beta reduction. *)
Example failed_arguments_fall_back :
  untyped_frontend_conversion ld_declarations template_exact_universes []
    (T.tApp ld_f [ld_type])
    (T.tApp ld_f [T.tProd ld_name ld_type ld_type]) ↦ Some true.
Proof.
  unfold untyped_frontend_conversion, TemplateLazyDeltaBackend.compare.
  cbn [template_partial_shortcut]. ld_exec.
Qed.

(** The successful prefix supplies the dependent second argument's type. *)
Definition ld_dep_kn : kername := (MPfile [], "lazy_delta_dependent").
Definition ld_alias_kn : kername := (MPfile [], "lazy_delta_type_alias").
Definition ld_dep := T.tConst ld_dep_kn [].
Definition ld_dep_declaration : E.constant_body :=
  {| E.cst_type := T.tProd ld_name (T.tSort Sort.type1)
       (T.tProd ld_name (T.tRel 0) (T.tSort Sort.type1));
     E.cst_body := Some (T.tLambda ld_name (T.tSort Sort.type1)
       (T.tLambda ld_name (T.tRel 0) ld_type));
     E.cst_universes := Monomorphic_ctx; E.cst_relevance := Relevant; E.cst_quot := None ; E.cst_height := 0; E.cst_abbrev := false; E.cst_opaque := false  |}.
Definition ld_type_alias_declaration : E.constant_body :=
  {| E.cst_type := T.tSort Sort.type1; E.cst_body := Some ld_type;
     E.cst_universes := Monomorphic_ctx; E.cst_relevance := Relevant; E.cst_quot := None ; E.cst_height := 0; E.cst_abbrev := false; E.cst_opaque := false  |}.
Definition ld_dependent_declarations :=
  [(ld_dep_kn, E.ConstantDecl ld_dep_declaration);
   (ld_alias_kn, E.ConstantDecl ld_type_alias_declaration)].
Definition ld_dependent_probe t u :=
  TemplateLazyDelta.compare (ld_block_outer_with ld_dependent_declarations)
    (TemplateLazyDeltaBackend.same_constant template_exact_universes)
    (TemplateLazyDeltaBackend.head_state ld_dependent_declarations)
    TemplateLazyDeltaBackend.argument_state t [] u.

Example dependent_arguments_before_delta :
  ld_dependent_probe (T.tApp ld_dep [ld_type; T.tSort Sort.sProp])
    (T.tApp ld_dep [T.tConst ld_alias_kn []; T.tSort Sort.sProp]) ↦ Some true.
Proof.
  unfold ld_dependent_probe, ld_dependent_declarations, ld_dep_declaration,
    ld_type_alias_declaration, ld_dep, ld_dep_kn, ld_alias_kn. ld_exec.
Qed.

Definition ld_opaque_declaration : E.constant_body :=
  {| E.cst_type := ld_declaration.(E.cst_type); E.cst_body := None;
     E.cst_universes := Monomorphic_ctx; E.cst_relevance := Relevant; E.cst_quot := None ; E.cst_height := 0; E.cst_abbrev := false; E.cst_opaque := false  |}.
Definition ld_opaque_declarations := [(ld_kn, E.ConstantDecl ld_opaque_declaration)].

Example opaque_arguments_reject :
  untyped_frontend_conversion ld_opaque_declarations template_exact_universes []
    (T.tApp ld_f [ld_type]) (T.tApp ld_f [T.tProd ld_name ld_type ld_type]) ↦ Some false.
Proof.
  unfold untyped_frontend_conversion, TemplateLazyDeltaBackend.compare, ld_opaque_declarations,
    ld_opaque_declaration. cbn [template_partial_shortcut]. ld_exec.
Qed.

(** Unknown speculative answers also invoke the original application fallback. *)
Definition ld_unknown_reference (Γ : E.context) (t u : T.term) : partial (option bool) :=
  match t with T.tApp _ _ => p_ret (Some true) | _ => p_ret None end.
Example unknown_arguments_fall_back :
  TemplateLazyDelta.compare ld_unknown_reference
    (TemplateLazyDeltaBackend.same_constant template_exact_universes)
    (TemplateLazyDeltaBackend.head_state ld_declarations) TemplateLazyDeltaBackend.argument_state
    (T.tApp ld_f [ld_type]) [] (T.tApp ld_f [T.tProd ld_name ld_type ld_type]) ↦ Some true.
Proof. unfold ld_unknown_reference. ld_exec. Qed.

(** The same probe with the two-context Template comparator as its oracle.
    Both arguments are codes at Type1; the oracle refuses outer applications,
    so this execution cannot be explained by delta-reducing the function. *)
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts TemplateConversionOrigins.
Import TemplateConversionTwoContextsGraph.
Definition ld_template_declarations :=
  [(ld_kn, E.ConstantDecl ld_declaration);
   (ld_alias_kn, E.ConstantDecl ld_type_alias_declaration)].
Definition ld_template_reference (Γ : E.context) (t u : T.term) : partial (option bool) :=
  match t with
  | T.tApp (T.tConst _ _) _ => p_ret None
  | _ => template_split_run ld_template_declarations template_exact_universes
      (split_compare Γ (T.tSort Sort.type1) (Sort.super Sort.type1)
        Γ (T.tSort Sort.type1) (Sort.super Sort.type1) t u)
  end.
Ltac ld_template_exec :=
  first [apply hasdef_ret
  | apply template_split_graph_value; solve_partial_graph
  | progress cbn [TemplateLazyDeltaBackend.compare template_partial_shortcut
      TemplateLazyDelta.compare TemplateLazyDelta.arguments TemplateLazyDelta.positive_or_else
      TemplateLazyDeltaBackend.head_relevance TemplateLazyDeltaBackend.head_state TemplateLazyDeltaBackend.argument_state
      TemplateLazyDeltaBackend.same_constant ld_template_reference ld_template_declarations
      ld_f ld_kn ld_alias_kn ld_declaration ld_type_alias_declaration ld_type]; ld_template_exec
  | eapply hasdef_bind; [ld_template_exec|cbn; ld_template_exec]].
Example typed_arguments_before_delta :
  TemplateLazyDeltaBackend.compare ld_template_reference ld_template_declarations template_exact_universes []
    (T.tApp ld_f [ld_type]) (T.tApp ld_f [T.tConst ld_alias_kn []]) ↦ Some true.
Proof. ld_template_exec. Qed.

(** Universe-instance agreement is part of head recognition. Unknown universe
    equality must invoke the reference, even if a mock oracle accepts arguments. *)
Example same_constant_instance_recognized :
  TemplateLazyDeltaBackend.same_constant template_exact_universes
    (T.tConst ld_kn [Universe.make LevelExpr.set])
    (T.tConst ld_kn [Universe.make LevelExpr.set]) = true.
Proof. vm_compute; reflexivity. Qed.
Definition ld_arguments_only_reference (Γ : E.context) (t u : T.term) : partial (option bool) :=
  match t with T.tApp _ _ => p_ret (Some false) | _ => p_ret (Some true) end.
Example unknown_constant_instances_fall_back :
  TemplateLazyDelta.compare ld_arguments_only_reference
    (TemplateLazyDeltaBackend.same_constant template_exact_universes)
    (TemplateLazyDeltaBackend.head_state ld_declarations) TemplateLazyDeltaBackend.argument_state
    (T.tApp (T.tConst ld_kn [Universe.make LevelExpr.set]) [ld_type]) []
    (T.tApp (T.tConst ld_kn [Universe.make LevelExpr.type1]) [ld_type]) ↦ Some false.
Proof. change (p_ret (Some false) ↦ Some false). apply hasdef_ret. Qed.
