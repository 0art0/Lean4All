(* Distributed under the terms of the MIT license. *)
(** Run 47: tests of the seventeenth switch [mvp_rx] of
    [mvp_hkcusxwnoplcitbder_on]: the instance check of the result indices
    of a constructor ([mvp_res_inst_cvib], under [mvp_indexed_capb]) reads
    the late oracle [mvp_late_cve mvp_ex] instead of the gate oracle
    ([mvp_indexed_dvb] of [NestedMvpTarget.v]).

    The block [r47_blk e] is the indexed tree of [ModelNestedCvTests.v]
    with the closed result index [e]:
    [node : forall (n : nat) (l : list (T (S n))), T (S n) -> T e];
    typing [e] against the index type [nat] compares the type of an axiom
    with [nat].  The environment is the one of [ModelNestedExTests.v]:
    [xi : idc nat], [xu : Up 0 1 (idc nat)], [xup : Up 0 1 nat],
    [xil : idc (list nat)], [xia : idax nat], [xul : Up 0 1 (idc (list nat))].

    - Accepted by the live gate, refused by the frozen run 46 gate
      [mvp_env_okb_n_r47a]: R1 ([S xi], delta and beta: the entry
      [mvp_cv_d2] of the late oracle) and R2 ([S xu], the lowering entry
      [mvp_cv_d2u] of run 46);
    - accepted by both: R0 ([S xup], the entry [mvp_cv_lift] of the gate
      oracle);
    - refused: [S xil], [S xul] (not convertible to [nat]) and [S xia] (no
      body to unfold).

    One statement, checked once by a VM cast. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests ModelNestedCvTests NestedMvpZeta SupportedNestedSpec.

Module ModelNestedRxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import V := ModelNestedCvTests.ModelNestedCvTests Z C.
  Import V.U V.U.T.
  Local Open Scope bs_scope.

  Definition r47_up01 (a : term) := tUp Sort.type0 Sort.type1 a.
  Definition r47_env :=
    r45_ax_ "xup" (r47_up01 nmc_nat) ::
    r45_ax_ "xua" (r47_up01 (r45_idc_app (r45_cst_ "idax") nmc_nat)) ::
    r45_ax_ "xul" (r47_up01 (r45_idc_app (r45_cst_ "idc") r45_lnat)) ::
    r45_ax_ "xu" (r47_up01 (r45_idc_app (r45_cst_ "idc") nmc_nat)) :: r45_env3.
  Definition r47_E md := (nm_source, InductiveDecl md) :: r47_env.
  Definition r47_blk (e : term) := idx_node_block
    (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat) (idx_arg idx_list_u
      (idx_arg (nfv_recursive 0 [idx_succ (tRel 1)]) (ncv_result [e])))).
  (** live gate, frozen run 46 gate *)
  Definition r47_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r47_E md), E.mvp_env_okb_n_r47a (orc := up_orc) [] (r47_E md)).
  Example r47_res_late :
    (map r47_V [r47_blk (idx_succ (r45_cst_ "xi")); r47_blk (idx_succ (r45_cst_ "xu")); r47_blk (idx_succ (r45_cst_ "xup"))],
     map (fun md => E.mvp_env_okb_n (orc := up_orc) [] (r47_E md))
       [r47_blk (idx_succ (r45_cst_ "xil")); r47_blk (idx_succ (r45_cst_ "xul")); r47_blk (idx_succ (r45_cst_ "xia"))]) =
    ([(true, false); (true, false); (true, true)], [false; false; false]).
  Proof. vm_cast_no_check (@eq_refl _ ([(true, false); (true, false); (true, true)], [false; false; false])). Qed.
End ModelNestedRxTests.
