(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICWfUniverses.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification
  PCUICNativeTypingAnnotationOracle PCUICNativeTypingAnnotation
  PCUICNativeTypingRecoveredTypes.

(** Contexts are stored newest first. Query each declaration in its original
    source tail, so dependent types and local definitions keep their scope. *)
Ltac native_annotation_constructor_metadata kn md cached cd finish :=
 let parameters := eval vm_compute in md.(NT.Env.ind_params) in
 let named := eval vm_compute in (native_name_constructor kn #|md.(NT.Env.ind_bodies)|
   md.(NT.Env.ind_npars)
   (Instance.of_level_instance (abstract_instance md.(NT.Env.ind_universes))) cd) in
 let args := eval vm_compute in named.(NT.Env.cstr_args) in
 let indices := eval vm_compute in named.(NT.Env.cstr_indices) in
 let Γ := eval vm_compute in (args ++ parameters) in
 native_annotation_context parameters args ltac:(fun fields =>
 native_annotation_map native_annotation_synthesize Γ indices ltac:(fun values =>
   let name := eval vm_compute in named.(NT.Env.cstr_name) in
   let arity := eval vm_compute in named.(NT.Env.cstr_arity) in
   finish {| NEP.cstr_name := name; NEP.cstr_args := fields;
     NEP.cstr_indices := values; NEP.cstr_type := cached; NEP.cstr_arity := arity |})).
Ltac native_annotation_constructor_metadata_list kn md types constructors finish :=
 lazymatch types with
 | [] => lazymatch constructors with [] => finish (@nil NEP.constructor_body) end
 | ?cached :: ?types =>
   lazymatch constructors with ?cd :: ?constructors =>
   native_annotation_constructor_metadata kn md cached cd ltac:(fun field =>
   native_annotation_constructor_metadata_list kn md types constructors ltac:(fun rest =>
     finish (field :: rest))) end
 end.

Definition recovered_typing_block : NEP.mutual_inductive_body :=
 ltac:(let declaration := eval vm_compute in native_block in
   lazymatch declaration with Some ?md =>
   let parameters := eval vm_compute in md.(NT.Env.ind_params) in
   let bodies := eval vm_compute in md.(NT.Env.ind_bodies) in
   lazymatch bodies with [?body] =>
   let indices := eval vm_compute in body.(NT.Env.ind_indices) in
   let arity := eval vm_compute in body.(NT.Env.ind_type) in
   let constructors := eval vm_compute in body.(NT.Env.ind_ctors) in
   let cached := eval cbv delta [recovered_typing_constructor_types] in
      recovered_typing_constructor_types in
   native_annotation_context (@nil NT.Env.context_decl) parameters ltac:(fun params =>
   native_annotation_context parameters indices ltac:(fun realargs =>
   native_annotation_sort (@nil NT.Env.context_decl) arity ltac:(fun arity_sort =>
   native_annotation_synthesize (@nil NT.Env.context_decl) arity ltac:(fun type =>
   native_annotation_constructor_metadata_list native_owner.(inductive_mind) md cached constructors
     ltac:(fun fields =>
       let named := constr:({| NEP.ind_name := body.(NT.Env.ind_name);
         NEP.ind_indices := realargs; NEP.ind_sort := body.(NT.Env.ind_sort);
         NEP.ind_type := type; NEP.ind_type_sort := arity_sort;
         NEP.ind_kelim := Some body.(NT.Env.ind_kelim);
         NEP.ind_ctors := fields; NEP.ind_projs := [];
         NEP.ind_relevance := body.(NT.Env.ind_relevance) |}) in
       exact {| NEP.ind_finite := md.(NT.Env.ind_finite);
         NEP.ind_npars := md.(NT.Env.ind_npars); NEP.ind_npars_rec := md.(NT.Env.ind_npars_rec); NEP.ind_params := params;
         NEP.ind_bodies := [named]; NEP.ind_universes := md.(NT.Env.ind_universes);
         NEP.ind_variance := md.(NT.Env.ind_variance) |}))))) end end).

Definition recovered_constructor_universes (cd : NEP.constructor_body) :=
  @wf_ctx_universes prop_checker_flags native_annotation_universe_sigma cd.(NEP.cstr_args) &&
  forallb (@wf_universes prop_checker_flags native_annotation_universe_sigma)
    cd.(NEP.cstr_indices) &&
  @wf_universes prop_checker_flags native_annotation_universe_sigma cd.(NEP.cstr_type).
Definition recovered_body_universes (b : NEP.one_inductive_body) :=
  @wf_ctx_universes prop_checker_flags native_annotation_universe_sigma b.(NEP.ind_indices) &&
  @on_sortb prop_checker_flags (wf_universeb native_annotation_universe_sigma) b.(NEP.ind_sort) &&
  @on_sortb prop_checker_flags (wf_universeb native_annotation_universe_sigma) b.(NEP.ind_type_sort) &&
  @wf_universes prop_checker_flags native_annotation_universe_sigma b.(NEP.ind_type) &&
  forallb recovered_constructor_universes b.(NEP.ind_ctors).
Example recovered_typing_metadata_universes :
 @wf_ctx_universes prop_checker_flags native_annotation_universe_sigma recovered_typing_block.(NEP.ind_params) &&
 forallb recovered_body_universes recovered_typing_block.(NEP.ind_bodies) = true.
Proof. vm_compute. reflexivity. Qed.

(** Recovering annotations cannot silently drop or reorder constructors. *)
Example recovered_typing_metadata_constructor_types :
 match recovered_typing_block.(NEP.ind_bodies) with
 | [body] => map NEP.cstr_type body.(NEP.ind_ctors)
 | _ => [] end = recovered_typing_constructor_types.
Proof. reflexivity. Qed.
