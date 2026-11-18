(* Distributed under the terms of the MIT license. *)
(** Run 77 (V2, design K): the O-POS restriction (i) on toys and on the real
    environment.

    - Rose over Box, Tree over Rose: Tree (kept, nesting through the replaced
      Rose) is the newest declaration, so [mvp_k_lastb] holds.
    - The same with a constant declared after Tree: R_K still holds, but Tree
      is no longer the newest declaration, so [mvp_k_lastb] fails (and with it
      the full condition [mvp_k_okb]).
    - Rose over list (RoseL): holds.  ListTree over list: nothing replaced,
      holds.
    - The real environment: [typing] (kept, nesting through the replaced
      [convSpec0]) is the newest declaration, so [mvp_k_okb] holds. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer SupportedNestedSpec NestedRepeatedSpecializationTests NestedMvpCompileTests ModelNestedGenv
  NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeTests NestedMvpMutualizeKTests
  NestedMvpMutualizeKScan NestedMvpMutualizeKLast.

Local Open Scope bs_scope.

Definition r77_ok (decls : global_declarations) := mvp_k_okb (mvp_k_conts decls) decls.
Definition r77_last (decls : global_declarations) := mvp_k_lastb (mvp_k_conts decls) decls.

(** ** Rose over Box, Tree over Rose: Tree is the newest declaration *)
Example r77_rb_ok : r77_ok r74_rb_env = true.
Proof. vm_compute. reflexivity. Qed.
(** Tree is the only kept block nesting through a replaced container. *)
Example r77_rb_tree_nests :
  mvp_k_nestsb (mvp_k_repl (mvp_k_conts r74_rb_env) r74_rb_env) nm_source nrs_tree_block = true.
Proof. vm_compute. reflexivity. Qed.

(** ** A declaration after Tree: R_K holds, O-POS fails *)
Definition r77_rbc_env := (r76_c, ConstantDecl (r76_axiom r76_box_nat)) :: r74_rb_env.
Example r77_rbc_cond : r76_cond r77_rbc_env = true.
Proof. vm_compute. reflexivity. Qed.
Example r77_rbc_last : r77_last r77_rbc_env = false.
Proof. vm_compute. reflexivity. Qed.
Example r77_rbc_ok : r77_ok r77_rbc_env = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Rose over list, ListTree over list *)
Example r77_rl_ok : r77_ok r74_rl_env = true.
Proof. vm_compute. reflexivity. Qed.
Example r77_lt_ok : r77_ok r74_lt_env = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The real environment *)
Example r77_real_ok : r77_ok r76_real_decls = true.
Proof. vm_compute. reflexivity. Qed.
