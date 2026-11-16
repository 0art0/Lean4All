(* Distributed under the terms of the MIT license. *)
(** Run 46: tests of the lowering entry of the late oracle, the sixteenth
    switch [mvp_ex] of [mvp_hkcusxwnoplcitbde_on].

    The oracle of the late check and of the lead check is
    [mvp_late_cve mvp_ex]: when [mvp_cv_d2] refuses an inferred type
    that is a lift [Up s1 s2 T0], the lift is removed ([type_Lower]) and
    [mvp_cv_d2] is asked again on [T0] ([mvp_cv_d2u] of
    [NestedMvpConvD.v]).  The blocks are those of
    [ModelNestedCvTests.v]; on top of its environment [r45_env3]:
    [xu : Up 0 1 (idc nat)], [xul : Up 0 1 (idc (list nat))],
    [xua : Up 0 1 (idax nat)] and [xup : Up 0 1 nat].

    - Accepted by the live gate, refused by the frozen run 45 gate
      [mvp_env_okb_n_r46a]: E1 (late field [t : T (S xu)]) and E2 (lead
      check, [node (v : vec Tree xu)]);
    - accepted by both: E0 ([S xup], the entry [mvp_cv_lift] of run 30);
    - refused: [S xul] (what is under the lift is not convertible to
      [nat]) and [S xua] (no body to unfold).

    One statement, checked once by a VM cast (about 3 s). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests ModelNestedCvTests NestedMvpZeta SupportedNestedSpec.

Module ModelNestedExTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import V := ModelNestedCvTests.ModelNestedCvTests Z C.
  Import V.U V.U.T.
  Local Open Scope bs_scope.

  Definition r46_up01 (a : term) := tUp Sort.type0 Sort.type1 a.
  Definition r46_env :=
    r45_ax_ "xup" (r46_up01 nmc_nat) ::
    r45_ax_ "xua" (r46_up01 (r45_idc_app (r45_cst_ "idax") nmc_nat)) ::
    r45_ax_ "xul" (r46_up01 (r45_idc_app (r45_cst_ "idc") r45_lnat)) ::
    r45_ax_ "xu" (r46_up01 (r45_idc_app (r45_cst_ "idc") nmc_nat)) :: r45_env3.
  Definition r46_E md := (nm_source, InductiveDecl md) :: r46_env.
  (** live gate, frozen run 45 gate *)
  Definition r46_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r46_E md), E.mvp_env_okb_n_r46a (orc := up_orc) [] (r46_E md)).
  Example r46_lower_d2 :
    (map r46_V [r45_blk2 (idx_succ (r45_cst_ "xu")); r45_lead (r45_cst_ "xu"); r45_blk2 (idx_succ (r45_cst_ "xup"))],
     map (fun md => E.mvp_env_okb_n (orc := up_orc) [] (r46_E md))
       [r45_blk2 (idx_succ (r45_cst_ "xul")); r45_blk2 (idx_succ (r45_cst_ "xua"))]) =
    ([(true, false); (true, false); (true, true)], [false; false]).
  Proof. vm_cast_no_check (@eq_refl _ ([(true, false); (true, false); (true, true)], [false; false])). Qed.
End ModelNestedExTests.
