(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Loader Ast AstUtils.

(** Untrusted annotation queries. The native kernel infers a type after closing
    the supplied local context. Local definitions disappear from that inferred
    type, so reopen it along the assumption positions of the original context.
    These queries produce data; PCUIC typing must independently check it. *)
Module AnnotationNative := Ast.

Fixpoint annotation_close_context (Γ : AnnotationNative.Env.context)
    (t : AnnotationNative.term) : AnnotationNative.term :=
  match Γ with
  | [] => t
  | d :: Γ => annotation_close_context Γ
      (match d.(TemplateBasicAst.decl_body) with
       | None => AnnotationNative.tLambda d.(TemplateBasicAst.decl_name)
           d.(TemplateBasicAst.decl_type) t
       | Some b => AnnotationNative.tLetIn d.(TemplateBasicAst.decl_name) b
           d.(TemplateBasicAst.decl_type) t
       end)
  end.
Fixpoint annotation_assumption_positions (Γ : AnnotationNative.Env.context) k :=
  match Γ with
  | [] => []
  | d :: Γ =>
      match d.(TemplateBasicAst.decl_body) with
      | None => AnnotationNative.tRel k :: annotation_assumption_positions Γ (S k)
      | Some _ => annotation_assumption_positions Γ (S k)
      end
  end.
Fixpoint annotation_strip_products n (t : AnnotationNative.term) :=
  match n with
  | 0 => Some t
  | S n => match t with
      | AnnotationNative.tProd _ _ b => annotation_strip_products n b
      | _ => None
      end
  end.
Definition annotation_reopen_type Γ t :=
  option_map (AnnotationNative.subst (annotation_assumption_positions Γ 0) 0)
    (annotation_strip_products
      (List.length (annotation_assumption_positions Γ 0)) t).

Ltac native_annotation_infer_type Γ t finish :=
  let closed := eval vm_compute in (annotation_close_context Γ t) in
  denote_term closed ltac:(fun value =>
    quote_type_of_term value ltac:(fun quoted =>
      let result := eval vm_compute in (annotation_reopen_type Γ quoted) in
      lazymatch result with
      | Some ?ty => finish ty
      | None => fail 1 "native annotation query: unexpected inferred telescope"
      end)).

Ltac native_annotation_type Γ t finish :=
  native_annotation_infer_type Γ t finish.

(** Include a local definition before a dependent assumption. Omitting the
    reopening step would incorrectly return Rel 1 instead of Rel 2. *)
Definition annotation_query_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition annotation_query_context : AnnotationNative.Env.context :=
  [TemplateBasicAst.mkdecl annotation_query_name None (AnnotationNative.tRel 0);
   TemplateBasicAst.mkdecl annotation_query_name (Some (AnnotationNative.tRel 0))
      (AnnotationNative.tSort Sort.type0);
   TemplateBasicAst.mkdecl annotation_query_name None (AnnotationNative.tSort Sort.type0)].
Definition annotation_query_local_type : AnnotationNative.term :=
  ltac:(native_annotation_type annotation_query_context (AnnotationNative.tRel 0)
    ltac:(fun ty => exact ty)).
Example annotation_query_preserves_local_definitions :
  annotation_query_local_type = AnnotationNative.tRel 2 := eq_refl.

(** Recheck the returned type in the original context, including the let. *)
Definition annotation_query_local_cast : forall A : Set, A -> A :=
  ltac:(let closed := eval vm_compute in
    (annotation_close_context annotation_query_context
      (AnnotationNative.tCast (AnnotationNative.tRel 0) Cast
        annotation_query_local_type)) in
    denote_term closed ltac:(fun value => exact value)).

Fixpoint annotation_close_type_context (Γ : AnnotationNative.Env.context)
    (t : AnnotationNative.term) : AnnotationNative.term :=
  match Γ with
  | [] => t
  | d :: Γ => annotation_close_type_context Γ
      (match d.(TemplateBasicAst.decl_body) with
       | None => AnnotationNative.tProd d.(TemplateBasicAst.decl_name)
           d.(TemplateBasicAst.decl_type) t
       | Some b => AnnotationNative.tLetIn d.(TemplateBasicAst.decl_name) b
           d.(TemplateBasicAst.decl_type) t
       end)
  end.

(** Products, rather than lambdas, keep the telescope visible to reopening
    even if a native evaluator contracts function eta redexes. *)
Ltac native_annotation_normal_type Γ t finish :=
  let closed := eval vm_compute in (annotation_close_type_context Γ t) in
  denote_term closed ltac:(fun value =>
    let depth := eval vm_compute in (List.length (annotation_assumption_positions Γ 0)) in
    quote_head_under_products depth value ltac:(fun quoted =>
      let result := eval vm_compute in (annotation_reopen_type Γ quoted) in
      lazymatch result with
      | Some ?ty => finish ty
      | None => fail 1 "native annotation normalization: unexpected telescope"
      end)).
Ltac native_annotation_sort Γ t finish :=
  native_annotation_type Γ t ltac:(fun inferred =>
    lazymatch inferred with
    | AnnotationNative.tSort ?s => finish s
    | _ => native_annotation_normal_type Γ inferred ltac:(fun normal =>
        lazymatch normal with
        | AnnotationNative.tSort ?s => finish s
        | _ => fail 1 "native annotation query expected a type"
        end)
    end).
(** Use the exact sort rules at universe constructors. Native inference may
    otherwise introduce a fresh upper universe, which is unsuitable as a cache
    without also recording and checking its new universe constraints. *)
Ltac native_annotation_type Γ t finish ::=
  let raw := eval vm_compute in t in
  lazymatch raw with
  | AnnotationNative.tSort ?s =>
      let ty := eval vm_compute in (AnnotationNative.tSort (Sort.super s)) in finish ty
  | AnnotationNative.tProd ?na ?a ?b =>
      native_annotation_sort Γ a ltac:(fun sa =>
        let extended := constr:(TemplateBasicAst.mkdecl na None a :: Γ) in
        native_annotation_sort extended b ltac:(fun sb =>
          let ty := eval vm_compute in
            (AnnotationNative.tSort (Sort.sort_of_product sa sb)) in finish ty))
  | _ => native_annotation_infer_type Γ raw finish
  end.
Definition annotation_query_sort_of_type0 : Sort.t :=
  ltac:(native_annotation_sort (@nil AnnotationNative.Env.context_decl)
    (AnnotationNative.tSort Sort.type0) ltac:(fun s => exact s)).
Example annotation_query_raises_type0 :
  annotation_query_sort_of_type0 = Sort.super Sort.type0 := eq_refl.
