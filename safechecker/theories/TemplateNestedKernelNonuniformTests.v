(* Distributed under the terms of the MIT license. *)
(** Typed generic policy over the nonuniform-opening regression fixtures of
    [TemplateNestedKernelTests]; the native regression requires rejection of
    the unsafe extension and acceptance of a safe container whose nonuniform
    data parameter changes recursively.
    The associated constructor/case diagonal contradiction is proved in
    [TemplateNestedNonuniformCounterexample]. No recursive term blocks or
    proof-body computations occur in this fixture. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectInductiveTests TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivityTypedGeneric.
(** The fixtures [nested_nonuniform_good], [nested_nonuniform_bad],
    [nested_nonuniform_safe_environment] and their blocks are upstream's
    (in [TemplateNestedKernelTests]); this file only adds the typed generic
    policy requests over them. *)
(** The (typed) generic policy checks F before substituting its chosen actual value. *)
Definition nested_nonuniform_generic := template_nested_typed_generic
 nested_nonuniform_prefix
 {| nested_global_constraints := UnivConstraintSet.empty;
    nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |}
 nested_nonuniform_bad_kn [] [0]
 (nt_argument [] None [] 0
   (nested_nonuniform_shift (Ast.tInd (mkInd nested_nonuniform_bad_kn 0) []) nested_nonuniform_id)).

(** Since upstream 679ddfc41 the public kernel keeps nonuniform container
    parameters abstract and rejects [nested_nonuniform_bad] itself; the
    generic environment policy below must agree. *)
Definition nested_nonuniform_bad_generic_environment := nested_typed_generic_environment nested_nonuniform_bad.
Definition nested_nonuniform_good_generic_environment := nested_typed_generic_environment nested_nonuniform_good.
Definition nested_nonuniform_safe_generic_environment := nested_typed_generic_environment nested_nonuniform_safe_environment.
