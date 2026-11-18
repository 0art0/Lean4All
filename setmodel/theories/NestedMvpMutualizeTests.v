(* Distributed under the terms of the MIT license. *)
(** Run 74 (V2, stage 1): the translated environment Σ′ on toy environments.

    - ListTree over list: list stays (plain), ListTree becomes a fresh
      two-family mutual block (ListTree, list copy).
    - Rose over Box, Tree over Rose ([nmc_rose_copy_rejected] of
      [NestedMvpCompileTests.v]: refused by the plain compiler over Σ, it
      needed the born keys of runs 56-72): Box stays, Rose becomes a block
      (Rose, Box copy), and Tree, renamed onto the Rose block, is compiled by
      the plain [mvp_compile] over Σ′ into (Tree, Rose copy, Box copy); the
      cap checks of the nested step pass over Σ′.
    - Rose over list, Tree over Rose: the same shape over list.
    For each nested step: the alias, the number of families, and the
    hypotheses of [mvp_mutualize_wf_nested] that are boolean checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer SupportedNestedSpec NestedRepeatedSpecializationTests NestedMvpCompileTests ModelNestedGenv NestedMvpMutualize.

Local Open Scope bs_scope.
#[local] Instance r74_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The boolean premises of [mvp_mutualize_wf_nested] for the last block of
    [decls], and its alias / family count. *)
Definition r74_line (decls : global_declarations) : (bool × nat) × list bool :=
  match decls with
  | (kn, InductiveDecl md) :: rest =>
    let d' := mvp_env' rest in
    let md' := mvp_rename_mib (mvp_rho_of rest) md in
    let tg := mvp_target_name d' kn in
    (mvp_rho_of decls kn == tg, #|(mvp_mu_block rest kn md).(ind_bodies)|,
     [negb (mvp_mu_plainb kn md'); mvp_source_okb md'; mvp_block_okb md'; forallb is_assumption md'.(ind_params);
      mvp_indexed_capb d' kn tg md'; mvp_fields_okb d' kn tg md'; mvp_copies_validb d' kn tg md';
      mvp_order_capb d' kn tg md'; mvp_copy_sorts_okb d' kn tg md'; mvp_copy_capb d' kn tg md';
      mvp_deps_capb d' kn tg md'; mvp_s2_keys_okb d' kn tg md'])
  | _ => (false, 0, [])
  end.

Definition r74_ok := (true, 2, repeat true 12).

(** Names declared in Σ′, in order. *)
Definition r74_names (decls : global_declarations) := map fst (mvp_env' decls).

(** ** ListTree over list *)
Definition r74_lt_env := (nm_source, InductiveDecl nmc_listtree_block) :: nmc_list_env.
Example r74_lt_names : r74_names r74_lt_env = [mvp_target_name nmc_list_env nm_source; nmc_list_name].
Proof. reflexivity. Qed.
Example r74_lt_line : r74_line r74_lt_env = r74_ok.
Proof. vm_compute. reflexivity. Qed.

(** ** Rose over Box, Tree over Rose *)
Definition r74_rb_E1 := nrs_env.1.(declarations).
Definition r74_rb_env := (nm_source, InductiveDecl nrs_tree_block) :: r74_rb_E1.
Example r74_rb_rose_line : r74_line r74_rb_E1 = r74_ok.
Proof. vm_compute. reflexivity. Qed.
Example r74_rb_tree_line : r74_line r74_rb_env = (true, 3, repeat true 12).
Proof. vm_compute. reflexivity. Qed.
Example r74_rb_names : r74_names r74_rb_env =
  [mvp_target_name (mvp_env' r74_rb_E1) nm_source; mvp_target_name [(nm_target, InductiveDecl nmd_parameter_block)] nrs_rose_name; nm_target].
Proof. reflexivity. Qed.
(** Tree is renamed onto the Rose block before compilation. *)
Example r74_rb_alias : mvp_rho_of r74_rb_E1 nrs_rose_name <> nrs_rose_name.
Proof. vm_compute. discriminate. Qed.

(** ** Rose over list, Tree over Rose *)
Definition r74_rl_name : kername := (MPfile [], "RoseL").
Definition r74_rl := mkInd r74_rl_name 0.
Definition r74_rl_view :=
 {| nbv_name := "RoseL"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tRel 0)) (ncv_result [tRel 1]));
      ("node", ncv_argument nm_name Sort.type0 Sort.type0
       (nfv_constant (tInd (mkInd nmc_list_name 0) [] [tInd r74_rl [] [tRel 0]])) (ncv_result [tRel 1]))] |}.
Definition r74_rl_block := nested_declaration_block r74_rl_name Monomorphic_ctx [nmd_parameter] [r74_rl_view] [].
Definition r74_rlt_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf",ncv_result []);("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd r74_rl [] [nrs_tree])) (ncv_result []))] |}.
Definition r74_rlt_block := nested_declaration_block nm_source Monomorphic_ctx [] [r74_rlt_view] [].
Definition r74_rl_E1 := (r74_rl_name, InductiveDecl r74_rl_block) :: nmc_list_env.
Definition r74_rl_env := (nm_source, InductiveDecl r74_rlt_block) :: r74_rl_E1.
Example r74_rl_rose_line : r74_line r74_rl_E1 = r74_ok.
Proof. vm_compute. reflexivity. Qed.
Example r74_rl_tree_line : r74_line r74_rl_env = (true, 3, repeat true 12).
Proof. vm_compute. reflexivity. Qed.

(** Constants are dropped. *)
Example r74_const_dropped cb : r74_names ((nmc_nat_name, ConstantDecl cb) :: r74_lt_env) = r74_names r74_lt_env.
Proof. reflexivity. Qed.
