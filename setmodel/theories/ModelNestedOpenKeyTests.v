(* Distributed under the terms of the MIT license. *)
(** Run 21 (ruling 3): tests of the open key argument without block
    occurrence ([mvp_kx], [mvp_key_args_ok], [mvp_open_arg_mb]).  The block
    [T (X : Type) := leaf | node (l : list (list X)) (z : zall (list X)
    (fun _ => T X) l)] has the key argument [list X], open in the block
    parameter and without block occurrence. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpNorm NestedMvpNormPass NestedMvpStripPass ModelNestedGenv ModelNestedEnv
  ModelNestedEnvTests NestedMvpZeta SupportedNestedSpec ModelNestedNewInd.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

Module ModelNestedOpenKeyTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import T := ModelNestedEnvTests.ModelNestedEnvTests Z C.
  Local Open Scope bs_scope.

  (** The block [T (X : Type0) := leaf | node (p : pair A (T X))], with
      the first key argument [A] (stated under [X]). *)
  Definition ok_blk (A : term) := nested_declaration_block nm_source Monomorphic_ctx [nmd_parameter]
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("leaf", ncv_result [tRel 0]);
        ("node", ncv_argument nm_name Sort.type0 Sort.type0
           (nfv_constant (tInd (mkInd pair_name 0) [] [A; tInd (mkInd nm_source 0) [] [tRel 0]]))
           (ncv_result [tRel 1]))] |}] [].
  Definition ok_open := ok_blk (tInd (mkInd nmc_list_name 0) [] [tRel 0]).
  Definition ok_closed := ok_blk nmc_nat.
  Definition ok_E md := (nm_source, InductiveDecl md) :: pair_env.
  Definition ok_tg := mvp_target_name pair_env nm_source.

  (** The open key argument [list X] gives a key only at [mvp_hkx_on]; the
      capture gate at the run 19 record [mvp_hx_on] refuses the open block,
      the one at [mvp_hkx_on] accepts it.  The closed control [nat] is
      unchanged. *)
  Example ok_keys_gate :
    map (fun md => (#|mvp_keys (hxf := mvp_hx_off) pair_env nm_source ok_tg md|,
                    #|mvp_keys (hxf := mvp_hkx_on) pair_env nm_source ok_tg md|,
                    E.mvp_nested_cap_okb (orc := mvp_orc_none) (hxf := mvp_hx_on) pair_env nm_source md,
                    E.mvp_nested_cap_okb (orc := mvp_orc_none) (hxf := mvp_hkx_on) pair_env nm_source md)) [ok_closed; ok_open]
    = [(1, 1, true, true); (0, 1, false, true)].
  Proof. vm_compute. reflexivity. Qed.

  (** The run 21 gate [mvp_env_okb_n] accepts both blocks; the frozen run 20
      gate and the plain gate refuse the open one (acceptance unchanged). *)
  Example ok_env_gates :
    map (fun md => (E.mvp_env_okb_n [] (ok_E md), E.mvp_env_okb_n_r20 [] (ok_E md), E.mvp_env_okb (ok_E md),
                    E.mvp_nested_k_okb [] pair_env nm_source md)) [ok_closed; ok_open]
    = [(true, true, true, true); (true, false, false, true)].
  Proof. vm_compute. reflexivity. Qed.
End ModelNestedOpenKeyTests.
