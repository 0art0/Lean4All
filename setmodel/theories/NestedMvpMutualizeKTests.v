(* Distributed under the terms of the MIT license. *)
(** Run 76 (V2, design K): Σ′ = [mvp_env_k] on toy environments.

    - ListTree over list: no nested block uses ListTree as a container, so
      nothing is replaced and Σ′ = Σ (ListTree stays a source block).
    - Rose over Box, Tree over Rose: Rose is a container of Tree and not
      plain, so Rose is replaced (by the same block as in run 74); Box (plain)
      and Tree (used by nobody) are kept, Tree renamed onto the Rose block.
    - The same over list (RoseL).
    - Constants are kept verbatim; R_K holds for a constant using the source
      nested block ListTree, and for one not mentioning Rose, and fails for
      one mentioning the replaced Rose. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer SupportedNestedSpec NestedRepeatedSpecializationTests NestedMvpCompileTests ModelNestedGenv
  NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeTests.

Local Open Scope bs_scope.
#[local] Instance r76_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The boolean premises of [mvp_k_wf_repl] for the last block of [decls]
    inside the whole environment [all] (whose containers decide). *)
Definition r76_line (all decls : global_declarations) : (bool × nat) × list bool :=
  let cs := mvp_k_conts all in
  match decls with
  | (kn, InductiveDecl md) :: rest =>
    let d' := (mvp_mutualize_k cs rest).1 in
    let md' := mvp_rename_mib (mvp_rho (mvp_mutualize_k cs rest).2) md in
    let tg := mvp_target_name d' kn in
    (mvp_rho (mvp_mutualize_k cs decls).2 kn == tg, #|(mvp_k_block cs rest kn md).(ind_bodies)|,
     [mvp_k_replb cs kn md; mvp_source_okb md'; mvp_block_okb md'; forallb is_assumption md'.(ind_params);
      mvp_indexed_capb d' kn tg md'; mvp_fields_okb d' kn tg md'; mvp_copies_validb d' kn tg md';
      mvp_order_capb d' kn tg md'; mvp_copy_sorts_okb d' kn tg md'; mvp_copy_capb d' kn tg md';
      mvp_deps_capb d' kn tg md'; mvp_s2_keys_okb d' kn tg md'])
  | _ => (false, 0, [])
  end.

Definition r76_repl (decls : global_declarations) := mvp_k_repl (mvp_k_conts decls) decls.
Definition r76_cond (decls : global_declarations) := mvp_k_condb (mvp_k_conts decls) decls.
Definition r76_names (decls : global_declarations) := map fst (mvp_env_k decls).

Definition r76_axiom (T : term) : constant_body :=
  {| cst_type := T; cst_body := None; cst_universes := Monomorphic_ctx; cst_relevance := Relevant;
     cst_quot := None; cst_height := 0; cst_abbrev := false; cst_opaque := false |}.
Definition r76_c : kername := (MPfile [], "c").

(** ** ListTree over list: nothing replaced, Σ′ = Σ *)
Example r76_lt_repl : r76_repl r74_lt_env = [].
Proof. vm_compute. reflexivity. Qed.
Example r76_lt_same : mvp_env_k r74_lt_env = r74_lt_env.
Proof. vm_compute. reflexivity. Qed.
Example r76_lt_cond : r76_cond r74_lt_env = true.
Proof. vm_compute. reflexivity. Qed.

(** A constant using the source nested block ListTree: kept verbatim, R_K holds. *)
Definition r76_ltc_env :=
  (r76_c, ConstantDecl (r76_axiom (tInd (mkInd nm_source 0) [] [tInd (mkInd nmc_nat_name 0) [] []]))) :: r74_lt_env.
Example r76_ltc_repl : r76_repl r76_ltc_env = [].
Proof. vm_compute. reflexivity. Qed.
Example r76_ltc_same : mvp_env_k r76_ltc_env = r76_ltc_env.
Proof. vm_compute. reflexivity. Qed.
Example r76_ltc_cond : r76_cond r76_ltc_env = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Rose over Box, Tree over Rose: exactly Rose is replaced *)
Example r76_rb_conts : mvp_k_conts r74_rb_env = [nrs_rose_name; nm_target].
Proof. vm_compute. reflexivity. Qed.
Example r76_rb_repl : r76_repl r74_rb_env = [nrs_rose_name].
Proof. vm_compute. reflexivity. Qed.
Example r76_rb_names : r76_names r74_rb_env =
  [nm_source; mvp_target_name [(nm_target, InductiveDecl nmd_parameter_block)] nrs_rose_name; nm_target].
Proof. vm_compute. reflexivity. Qed.
(** The replaced Rose step: same checks (and same block) as run 74. *)
Example r76_rb_rose_line : r76_line r74_rb_env r74_rb_E1 = r74_ok.
Proof. vm_compute. reflexivity. Qed.
Example r76_rb_rose_block :
  mvp_k_block (mvp_k_conts r74_rb_env) (tl r74_rb_E1) nrs_rose_name nrs_rose_block = mvp_mu_block (tl r74_rb_E1) nrs_rose_name nrs_rose_block.
Proof. vm_compute. reflexivity. Qed.
(** Tree is kept, renamed onto the Rose block. *)
Example r76_rb_tree_kept : mvp_k_replb (mvp_k_conts r74_rb_env) nm_source nrs_tree_block = false.
Proof. vm_compute. reflexivity. Qed.
Example r76_rb_tree_renamed : hd_error (mvp_env_k r74_rb_env) =
  Some (nm_source, InductiveDecl (mvp_rename_mib (mvp_rho [(nrs_rose_name,
    mvp_target_name [(nm_target, InductiveDecl nmd_parameter_block)] nrs_rose_name)]) nrs_tree_block)).
Proof. vm_compute. reflexivity. Qed.
Example r76_rb_cond : r76_cond r74_rb_env = true.
Proof. vm_compute. reflexivity. Qed.

(** A constant between Rose and Tree that does not mention Rose: kept
    verbatim, R_K holds; one mentioning Rose violates R_K. *)
Definition r76_rbc_env (T : term) :=
  (nm_source, InductiveDecl nrs_tree_block) :: (r76_c, ConstantDecl (r76_axiom T)) :: r74_rb_E1.
Definition r76_box_nat := tInd (mkInd nm_target 0) [] [tInd (mkInd nmc_nat_name 0) [] []].
Definition r76_rose_nat := tInd (mkInd nrs_rose_name 0) [] [tInd (mkInd nmc_nat_name 0) [] []].
Example r76_rbc_repl : r76_repl (r76_rbc_env r76_box_nat) = [nrs_rose_name].
Proof. vm_compute. reflexivity. Qed.
Example r76_rbc_cond : r76_cond (r76_rbc_env r76_box_nat) = true.
Proof. vm_compute. reflexivity. Qed.
Example r76_rbc_kept : In (r76_c, ConstantDecl (r76_axiom r76_box_nat)) (mvp_env_k (r76_rbc_env r76_box_nat)).
Proof. vm_compute. right. left. reflexivity. Qed.
Example r76_rbc_bad : r76_cond (r76_rbc_env r76_rose_nat) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Rose over list, Tree over Rose *)
Example r76_rl_repl : r76_repl r74_rl_env = [r74_rl_name].
Proof. vm_compute. reflexivity. Qed.
Example r76_rl_rose_line : r76_line r74_rl_env r74_rl_E1 = r74_ok.
Proof. vm_compute. reflexivity. Qed.
Example r76_rl_cond : r76_cond r74_rl_env = true.
Proof. vm_compute. reflexivity. Qed.
(** Without Tree, RoseL is used as a container by no block: kept. *)
Example r76_rl_alone : r76_repl r74_rl_E1 = [] /\ mvp_env_k r74_rl_E1 = r74_rl_E1.
Proof. vm_compute. split; reflexivity. Qed.
