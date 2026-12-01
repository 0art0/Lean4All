(* Distributed under the terms of the MIT license. *)
(** Pure annotation views shared by the guard specification and recovery.
    This module depends only on syntax, keeping the guard specification
    independent of the safe checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.
Local Open Scope type_scope.

Definition erased_context (Γ : context) : context :=
  map (fun d => vass d.(decl_name) Sort.type0 (tSort Sort.type0)) Γ.

(** Keep computational nodes and their binding structure, replacing caches
    with closed placeholders. Inductive applications retain their saturation,
    and matches retain their inversion indices. *)
Fixpoint annotation_skeleton (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map annotation_skeleton args)
  | tNat ind value => tNat ind value
  | tStr n p e => tStr n p (annotation_skeleton e)
  | tSort s => tSort s
  (* [trans] erases a lift, so the skeleton does too. *)
  | tUp _ _ A => annotation_skeleton A
  (* [trans] erases an arity lift too; the guard strips it where it
     compares with variables (TO_REVIEW note 92). *)
  | tUpA _ _ f => annotation_skeleton f
  | tProd na _ _ A B => tProd na Sort.type0 Sort.type0 (annotation_skeleton A) (annotation_skeleton B)
  | tLambda na _ _ A _ b => tLambda na Sort.type0 Sort.type0 (annotation_skeleton A) (tSort Sort.type0) (annotation_skeleton b)
  | tLetIn na _ b A t _ => tLetIn na Sort.type0 (annotation_skeleton b) (annotation_skeleton A) (annotation_skeleton t) (tSort Sort.type0)
  | tApp _ _ _ _ _ f a => tApp {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (annotation_skeleton f) (annotation_skeleton a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map annotation_skeleton args)
  | tConstruct ind k u args => tConstruct ind k u (map annotation_skeleton args)
  | tCase ci p c brs => tCase ci
      {| puinst := p.(puinst); psort := Sort.type0;
         pparams := map annotation_skeleton p.(pparams);
         pindices := map annotation_skeleton p.(pindices);
         pcontext := erased_context p.(pcontext); preturn := annotation_skeleton p.(preturn) |}
      (annotation_skeleton c)
      (map (fun b => {| bcontext := erased_context b.(bcontext); bbody := annotation_skeleton b.(bbody) |}) brs)
  | tProj p _ _ _ c => tProj p Instance.empty [] Sort.type0 (annotation_skeleton c)
  | tFix ds i => tFix (map (map_def_su (fun _ => Sort.type0) annotation_skeleton annotation_skeleton) ds) i
  | tCoFix ds i => tCoFix (map (map_def_su (fun _ => Sort.type0) annotation_skeleton annotation_skeleton) ds) i
  | tPrim p => tPrim (map_prim annotation_skeleton p)
  end.

(** Erasing annotations twice preserves the first computational view. *)
Lemma annotation_skeleton_idempotent t :
  annotation_skeleton (annotation_skeleton t) = annotation_skeleton t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def_su in *; cbn in *;
    autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Definition skeleton_def : def sort term -> def sort term :=
  map_def_su (fun _ : sort => Sort.type0) annotation_skeleton annotation_skeleton.

Definition recursive_skeleton_context : context -> context :=
  map_context_su (fun _ => Sort.type0) annotation_skeleton.

Definition guard_constructor_skeleton (cd : constructor_body) : constructor_body :=
  {| cstr_name := cd.(cstr_name);
     cstr_args := recursive_skeleton_context cd.(cstr_args);
     cstr_indices := map annotation_skeleton cd.(cstr_indices);
     cstr_type := annotation_skeleton cd.(cstr_type);
     cstr_arity := cd.(cstr_arity) |}.

Definition guard_projection_skeleton (pd : projection_body) : projection_body :=
  {| proj_name := pd.(proj_name); proj_relevance := pd.(proj_relevance);
     proj_type := annotation_skeleton pd.(proj_type); proj_sort := Sort.type0 |}.

Definition guard_inductive_skeleton (body : one_inductive_body) : one_inductive_body :=
  {| ind_name := body.(ind_name);
     ind_indices := recursive_skeleton_context body.(ind_indices);
     ind_sort := body.(ind_sort); ind_type := annotation_skeleton body.(ind_type);
     ind_type_sort := Sort.type0; ind_kelim := body.(ind_kelim);
     ind_ctors := map guard_constructor_skeleton body.(ind_ctors);
     ind_projs := map guard_projection_skeleton body.(ind_projs);
     ind_relevance := body.(ind_relevance) |}.

Definition guard_block_skeleton (block : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := block.(ind_finite); ind_npars := block.(ind_npars); ind_npars_rec := block.(ind_npars_rec);
     ind_params := recursive_skeleton_context block.(ind_params);
     ind_bodies := map guard_inductive_skeleton block.(ind_bodies);
     ind_universes := block.(ind_universes); ind_variance := block.(ind_variance) |}.

Definition guard_declaration_skeleton (decl : global_decl) : global_decl :=
  match decl with
  | ConstantDecl cb => ConstantDecl (map_constant_body annotation_skeleton cb)
  | InductiveDecl block => InductiveDecl (guard_block_skeleton block)
  end.

(** Every successful source lookup has a target answer with the same
    computational data. Target declarations may contain additional names. *)
Definition guard_annotation_lookup_agreement (Σ Σ' : global_env) : Prop :=
  forall kn decl, lookup_env Σ kn = Some decl ->
    exists decl', lookup_env Σ' kn = Some decl' /\
      guard_declaration_skeleton decl = guard_declaration_skeleton decl'.
