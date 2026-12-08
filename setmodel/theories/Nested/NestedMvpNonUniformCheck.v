(** * Run 131: the decidable re-check of the regrouped block (A3)

    The regrouped block [md' := mvp_np_md md] ([NestedMvpNonUniform]) has
    the same constructor types as [md], but its arities environment is a
    different declaration (fewer parameters, more indices).  A typing
    derivation in [arities_env Σ kn md] cannot be transported to
    [arities_env Σ kn md'] under the abstract guard interface: a derivation
    of a fix-free type may still contain [tFix]/[tCoFix] nodes (in the
    intermediate terms of [conv_Trans], or under [conv_Refl]), and no law of
    [GuardCheckerCorrect] relates the guard of two environments whose
    declarations of [kn] differ in [ind_npars]/[ind_params]/[ind_indices]
    ([guard_environment_reannotation] and [guard_rename_inductives] both ask
    the parameters and indices to agree).

    So the constructor fields and indices of [md'] are RE-CHECKED by the
    sound inference of [NestedMvpInferA] in the environment
    [mvp_src_decls D kn md'], with the conversion oracle [mvp_copy_dv5].
    The check reads [md'] only; it builds no derivation of its own, so no
    guard law is involved.  Its soundness would yield
    [on_cargs]/[on_cindices] for [md'].  Nothing here is wired into the gate.

    MEASURED (run 131, recorder only): [mvp_np_checkb] is FALSE on
    [convSpec0], with both the cert oracle and the permissive one.  6 of 46
    constructors fail: conv_fix, conv_quot_lift, conv_quot_ind (a [tProj] of
    the record [app_annot_]: [mvp_infer_cva] has no projection case),
    conv_Fix, conv_CoFix (an application whose argument comparison fails)
    and conv_iota_irrel (the let field fails its top-level comparison).  So
    this soundness proof was not written; see NESTED_MODEL_HANDOFF run 131. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpConv NestedMvpInferA NestedMvpConvTmpl
  NestedMvpArgSOpen NestedMvpArgSOpenZ10 NestedMvpNonUniform.

Section NpCheck.
Context {orc : mvp_orc}.

(** The lookup and the conversion oracle of the arities environment of [m]. *)
Definition mvp_np_lk (D : global_declarations) (kn : kername) (m : mutual_inductive_body) :=
  lookup_global (mvp_src_decls D kn m).
Definition mvp_np_cv (D : global_declarations) (kn : kername) (m : mutual_inductive_body) :=
  mvp_copy_dv5 (mvp_src_decls D kn m).

Section Ctx.
Context (lk : kername -> option global_decl) (cv : context -> Sort.t -> term -> term -> bool).

(** One declaration over [Γ]: its type is a type of its sort, its body (if
    any) has its type. *)
Definition mvp_np_declb (Γ : context) (d : context_decl) : bool :=
  mvp_check_cvia lk mvp_poly_inst cv Γ (Sort.super d.(decl_sort)) d.(decl_type) (tSort d.(decl_sort)) &&
  match d.(decl_body) with
  | None => true
  | Some b => mvp_check_cvia lk mvp_poly_inst cv Γ d.(decl_sort) b d.(decl_type)
  end.

(** A context given OUTERMOST FIRST, extending [Γ]. *)
Fixpoint mvp_np_telb (Γ : context) (l : list context_decl) {struct l} : bool :=
  match l with
  | [] => true
  | d :: l' => mvp_np_declb Γ d && mvp_np_telb (Γ ,, d) l'
  end.

(** A constructor of a body: its fields over the parameters, the lifted
    indices of the body over the fields, its indices against them. *)
Definition mvp_np_ctorb (pars : context) (b : one_inductive_body) (c : constructor_body) : bool :=
  let Γ := pars ,,, c.(cstr_args) in
  let Δ := lift_context #|c.(cstr_args)| 0 b.(ind_indices) in
  mvp_np_telb pars (List.rev c.(cstr_args)) &&
  mvp_np_telb Γ (List.rev Δ) &&
  mvp_inst_loop (mvp_infer_cva lk mvp_poly_inst cv Γ) (mvp_cmp_cv cv Γ) c.(cstr_indices) (List.rev Δ).
End Ctx.

(** The re-check of a block [m] (meant for [m := mvp_np_md md]). *)
Definition mvp_np_recheckb (D : global_declarations) (kn : kername) (m : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (mvp_np_ctorb (mvp_np_lk D kn m) (mvp_np_cv D kn m) m.(ind_params) b) b.(ind_ctors))
    m.(ind_bodies).

(** The side check of option (A'): the re-check of the regrouped block. *)
Definition mvp_np_checkb (D : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_np_recheckb D kn (mvp_np_md md).

End NpCheck.
