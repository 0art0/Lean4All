(* Distributed under the terms of the MIT license. *)
(** Run 76 (V2, design K): syntactic measurement on the real environment.

    The environment checked by the native gate is the unelaborated
    [typing_environment] (959 declarations) with the [typing] block on top.
    Under design K exactly [convSpec0] is replaced (it is the only non-plain
    block used as a container, by [typing]), and the condition R_K holds.
    Only names and booleans are computed; nothing is compiled or elaborated. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMvpMutualize NestedMvpMutualizeK.

Local Open Scope bs_scope.

Definition r76_real_decls : global_declarations :=
  (native_owner.(inductive_mind), InductiveDecl typing_block) :: typing_environment.(declarations).
Definition r76_conv : kername := (MPfile ["PCUICCumulativitySpec"; "PCUIC"; "MetaRocq"], "convSpec0").

Example r76_real_repl : mvp_k_repl (mvp_k_conts r76_real_decls) r76_real_decls = [r76_conv].
Proof. vm_compute. reflexivity. Qed.

Example r76_real_cond : mvp_k_condb (mvp_k_conts r76_real_decls) r76_real_decls = true.
Proof. vm_compute. reflexivity. Qed.
