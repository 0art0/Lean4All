(** * Run 132 (D131-1 b): the extended re-check of the regrouped block (A3)

    Twin of [mvp_np_recheckb] / [mvp_np_checkb] (NestedMvpNonUniformCheck.v,
    not edited).  Three changes:
    - the inference is [mvp_infer_cvap] (NestedMvpInferAP.v): the
      name-tolerant inference with the projection case of run 119;
    - each declaration also checks the relevance of its sort (needed by
      [lift_typing]);
    - the conversion oracle is [mvp_cv_d11] (NestedMvpConvRup3.v, sound by
      [mvp_cv_d11_sound]), which extends [mvp_cv_d5] = [mvp_copy_dv5],
      or the template comparison under a product [mvp_cv_ptmpl]
      (NestedMvpConvPTmpl.v, the let field 16 of [conv_iota_irrel]).
    The check reads [md' := mvp_np_md md] only and builds no derivation of
    its own.  Nothing here is wired into the gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpConv NestedMvpInferA NestedMvpInferAP NestedMvpConvTmpl NestedMvpConvPTmpl
  NestedMvpConvRup3 NestedMvpArgSOpen NestedMvpNonUniform.

Section NpCheck2.
Context {orc : mvp_orc}.

(** The lookup and the conversion oracle of the arities environment of [m]. *)
Definition mvp_np_lk2 (D : global_declarations) (kn : kername) (m : mutual_inductive_body) :=
  lookup_global (mvp_src_decls D kn m).
Definition mvp_np_cv2 (D : global_declarations) (kn : kername) (m : mutual_inductive_body) :=
  fun Γ s T B => mvp_cv_d11 (lookup_global (mvp_src_decls D kn m)) mvp_poly_inst (mvp_src_decls D kn m) Γ s T B
    || mvp_cv_ptmpl (lookup_global (mvp_src_decls D kn m)) mvp_poly_inst Γ s T B.

Section Ctx.
Context (lk : kername -> option global_decl) (cv : context -> Sort.t -> term -> term -> bool).

Definition mvp_np_declb2 (Γ : context) (d : context_decl) : bool :=
  (relevance_of_sort d.(decl_sort) == binder_relevance d.(decl_name)) &&
  mvp_check_cviap lk mvp_poly_inst cv Γ (Sort.super d.(decl_sort)) d.(decl_type) (tSort d.(decl_sort)) &&
  match d.(decl_body) with
  | None => true
  | Some b => mvp_check_cviap lk mvp_poly_inst cv Γ d.(decl_sort) b d.(decl_type)
  end.

Fixpoint mvp_np_telb2 (Γ : context) (l : list context_decl) {struct l} : bool :=
  match l with
  | [] => true
  | d :: l' => mvp_np_declb2 Γ d && mvp_np_telb2 (Γ ,, d) l'
  end.

Definition mvp_np_ctorb2 (pars : context) (b : one_inductive_body) (c : constructor_body) : bool :=
  let Γ := pars ,,, c.(cstr_args) in
  let Δ := lift_context #|c.(cstr_args)| 0 b.(ind_indices) in
  mvp_np_telb2 pars (List.rev c.(cstr_args)) &&
  mvp_np_telb2 Γ (List.rev Δ) &&
  mvp_inst_loop (mvp_infer_cvap lk mvp_poly_inst cv Γ) (mvp_cmp_cv cv Γ) c.(cstr_indices) (List.rev Δ).
End Ctx.

Definition mvp_np_recheckb2 (D : global_declarations) (kn : kername) (m : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (mvp_np_ctorb2 (mvp_np_lk2 D kn m) (mvp_np_cv2 D kn m) m.(ind_params) b) b.(ind_ctors))
    m.(ind_bodies).

Definition mvp_np_checkb2 (D : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_np_recheckb2 D kn (mvp_np_md md).

End NpCheck2.
