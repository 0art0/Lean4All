(* Distributed under the terms of the MIT license. *)
(** Run 78 (R1′, OBL-B): the decidable re-check [mvp_k_keptb_std] of a kept
    block, renamed by ρ, over Σ′ (the K-mutualized prefix).

    - Rose over Box, Tree over Rose: Tree is kept and renamed onto the
      compiled Rose block; Box is kept verbatim.
    - The same over list (RoseL).
    - ListTree over list: nothing replaced, ListTree re-checked as is.
    - Refused neighbour: a Tree whose constructor argument mentions a
      variable that is out of scope. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer SupportedNestedSpec NestedRepeatedSpecializationTests NestedMvpCompileTests ModelNestedGenv
  NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeTests NestedMvpMutualizeKKept.

Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[local] Instance r78_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The check of the head block of [decls] (kept), renamed, over Σ′ of the tail. *)
Definition r78_kept (all decls : global_declarations) : bool :=
  let cs := mvp_k_conts all in
  match decls with
  | (kn, InductiveDecl md) :: rest =>
    let d' := (mvp_mutualize_k cs rest).1 in
    let md' := mvp_rename_mib (mvp_rho (mvp_mutualize_k cs rest).2) md in
    negb (mvp_k_replb cs kn md) &&
    mvp_k_keptb_std (mk_global_env ContextSet.empty d' Retroknowledge.empty) kn md'
  | _ => false
  end.

(** ** Rose over Box, Tree over Rose *)
Example r78_rb_tree : r78_kept r74_rb_env r74_rb_env = true.
Proof. vm_compute. reflexivity. Qed.
Example r78_rb_box : r78_kept r74_rb_env [(nm_target, InductiveDecl nmd_parameter_block)] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Rose over list, Tree over Rose *)
Example r78_rl_tree : r78_kept r74_rl_env r74_rl_env = true.
Proof. vm_compute. reflexivity. Qed.

(** ** ListTree over list: nothing replaced *)
Example r78_lt : r78_kept r74_lt_env r74_lt_env = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Refused neighbours *)
(** Tree over Σ′ without the renaming ρ: it still mentions Rose, which Σ′ no
    longer declares (Rose was replaced by its compiled block), so the
    re-check fails. *)
Definition r78_kept_unrenamed (all decls : global_declarations) : bool :=
  let cs := mvp_k_conts all in
  match decls with
  | (kn, InductiveDecl md) :: rest =>
    mvp_k_keptb_std (mk_global_env ContextSet.empty (mvp_mutualize_k cs rest).1 Retroknowledge.empty) kn md
  | _ => false
  end.
Example r78_rb_tree_unrenamed : r78_kept_unrenamed r74_rb_env r74_rb_env = false.
Proof. vm_compute. reflexivity. Qed.
Example r78_rl_tree_unrenamed : r78_kept_unrenamed r74_rl_env r74_rl_env = false.
Proof. vm_compute. reflexivity. Qed.

(** A Tree whose second constructor has an out-of-scope argument type. *)
Definition r78_bad_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf",ncv_result []);("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tRel 7)) (ncv_result []))] |}.
Definition r78_bad_env :=
  (nm_source, InductiveDecl (nested_declaration_block nm_source Monomorphic_ctx [] [r78_bad_view] [])) :: r74_rl_E1.
Example r78_bad : r78_kept r78_bad_env r78_bad_env = false.
Proof. vm_compute. reflexivity. Qed.
