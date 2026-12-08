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

(* ---- run 211: merged from ModelNestedRxTests.v ---- *)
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

(* ---- run 211: merged from ModelNestedGx2Tests.v ---- *)
(** Run 50: tests of the lambda-over-lift arm pair after run 50.

    1. Regression test of the lift-source scan [mvp_lsrc_in_l] (run 49):
       a container [sg4] whose family argument is a lambda over a lifted
       copy reference, [fun _ : nat => Up (xbox n U)], where the copy of
       [xbox] captures the field [n : Type1] (so the copy lives in [Type2]
       while its source lives in [Type1]), and [sg4 ..] is itself a lifted
       argument of the outer container [up_pair4]: block [r50_T1].  The
       scan must go through the lift around [sg4 ..] to re-source the lift
       under the lambda at the copy sort.  Accepted by the live gate and by
       the frozen run 49 gate [mvp_env_okb_n_r50a], refused by the frozen
       run 47 gate [mvp_env_okb_n_r49a].  Checked by running in run 50:
       with the arm [tUp _ _ b => mvp_lsrc_in_l t b] removed, [r50_T1] is
       refused while its two neighbours stay accepted: [r50_T1b] (no outer
       container) and [r50_T1c] (no capture: [ubox U], copy sort = source
       sort).

    2. The pretest [mvp_gx_preb] of the pair (run 50: the guard of the
       run 47 pair) against the run 49 one [mvp_gx_preb_r50a]: they differ
       on [r50_T7] (a plain block without any lambda over a lift), and the
       live and frozen gates agree on every block here (no block that
       separates them is known).  [r50_T2] (the lambda over a lift is
       inside a container of the environment) and [r50_T3] (it is made by
       substituting a lifted argument in a container body) are refused by
       all three gates.

    One statement, checked once by a VM cast. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests ModelNestedGxTests SupportedNestedSpec.

Module ModelNestedGx2Tests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import G := ModelNestedGxTests.ModelNestedGxTests Z C.
  Import G.U. Import G.U.T.
  Local Open Scope bs_scope.

  Definition r50_t4 := Sort.super e4_type3.
  (** [sg4 (A : Set) (P : A -> Type3) : Type3 := ex4 (a : A) (p : P a)]; [up_pair4 (A : Type4) : Type4 := mk4 (a : A)] *)
  Definition r50_sg4_name : kername := (MPfile [], "sg4").
  Definition r50_sg4_block := nested_declaration_block r50_sg4_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |};
     {| nb_name := nm_name; nb_sort := r50_t4; nb_type := tProd nm_name Sort.type0 (Sort.super e4_type3) (tRel 0) (tSort e4_type3) |}]
    [{| nbv_name := "sg4"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type3;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("ex4", ncv_argument nm_name Sort.type0 e4_type3 (nfv_constant (tRel 1))
          (ncv_argument nm_name e4_type3 e4_type3
            (nfv_constant (tApp nm_name Sort.type0 (Sort.super e4_type3) (tRel 2) (tSort e4_type3) (tRel 1) (tRel 0)))
            (ncv_result [tRel 3; tRel 2])))] |}] [].
  Definition r50_p4_name : kername := (MPfile [], "up_pair4").
  Definition r50_p4_block := nested_declaration_block r50_p4_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.super r50_t4; nb_type := tSort r50_t4 |}]
    [{| nbv_name := "up_pair4"; nbv_captures := []; nbv_indices := []; nbv_sort := r50_t4;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mk4", ncv_argument nm_name r50_t4 r50_t4 (nfv_constant (tRel 0)) (ncv_result [tRel 1]))] |}] [].
  (** [wb (A : Set) : Type2 := mkw (c : sg2 nat (fun _ => Up (ubox A)))] *)
  Definition r50_wb_name : kername := (MPfile [], "wb").
  Definition r50_wb_block := nested_declaration_block r50_wb_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}]
    [{| nbv_name := "wb"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkw", ncv_argument nm_name e4_type2 e4_type2
           (nfv_constant (r49_sg2 (r49_lam e4_type2 (r49_up (r37_ubox (tRel 1)))))) (ncv_result [tRel 1]))] |}] [].
  (** [fam (X : Type2) : Type2 := mkf (c : sg2 nat (fun _ => X))] *)
  Definition r50_fam_name : kername := (MPfile [], "fam").
  Definition r50_fam_block := nested_declaration_block r50_fam_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := e4_type3; nb_type := tSort e4_type2 |}]
    [{| nbv_name := "fam"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkf", ncv_argument nm_name e4_type2 e4_type2
           (nfv_constant (r49_sg2 (r49_lam e4_type2 (tRel 1)))) (ncv_result [tRel 1]))] |}] [].
  Definition r50_env0 := (r41_xbox_name, InductiveDecl r41_xbox_block) :: (r41_pair3_name, InductiveDecl r41_pair3_block) :: r49_env.
  Definition r50_env := (r50_sg4_name, InductiveDecl r50_sg4_block) :: (r50_p4_name, InductiveDecl r50_p4_block) ::
    (r50_wb_name, InductiveDecl r50_wb_block) :: (r50_fam_name, InductiveDecl r50_fam_block) :: r50_env0.
  Definition r50_EE md := (nm_source, InductiveDecl md) :: r50_env.
  Definition r50_sg4 (P : term) := tInd (mkInd r50_sg4_name 0) [] [nmc_nat; P].
  Definition r50_p4 a := tInd (mkInd r50_p4_name 0) [] [a].
  Definition r50_wb a := tInd (mkInd r50_wb_name 0) [] [a].
  Definition r50_fam a := tInd (mkInd r50_fam_name 0) [] [a].
  Definition r50_lam3 (body : term) := tLambda nm_name Sort.type0 (Sort.super e4_type3) nmc_nat (tSort e4_type3) body.
  (** Item 3, the block of the scan fix:
      [T : Type4 := leaf | node (n : Type1) (c : up_pair4 (Up (sg4 nat (fun _ => Up (xbox n U))))) with U : Set].
      The copy of [xbox] captures [n : Type1] and lives in [Type2]. *)
  Definition r50_T1 := r41_blk r50_t4 [r41_ctor "node" r50_t4 e4_type2 r41_ty1
    (fun _ => r50_p4 (tUp e4_type3 r50_t4 (r50_sg4 (r50_lam3 (tUp Sort.type1 e4_type3 (r41_xbox (tRel 1) k1_u))))))].
  (** the same without the outer container *)
  Definition r50_T1b := r41_blk e4_type3 [r41_ctor "node" e4_type3 e4_type2 r41_ty1
    (fun _ => r50_sg4 (r50_lam3 (tUp Sort.type1 e4_type3 (r41_xbox (tRel 1) k1_u))))].
  (** the same without the capture ([ubox U]) *)
  Definition r50_T1c := r41_blk r50_t4 [r41_ctor "node" r50_t4 e4_type2 r41_ty1
    (fun _ => r50_p4 (tUp e4_type3 r50_t4 (r50_sg4 (r50_lam3 (tUp Sort.type1 e4_type3 (r37_ubox k1_u))))))].
  (** a lambda over a lift only inside a container of the environment; one made by substitution *)
  Definition r50_T2 := r49_blk (r50_wb k1_u).
  Definition r50_T3 := r49_blk (r50_fam (r49_up (r37_ubox k1_u))).
  Definition r50_T7 := r30_blk_s Sort.type1 (r37_ubox k1_u).
  (** live gate, frozen run 49 gate, frozen run 47 gate *)
  Definition r50_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r50_EE md), E.mvp_env_okb_n_r50a (orc := up_orc) [] (r50_EE md),
    E.mvp_env_okb_n_r49a (orc := up_orc) [] (r50_EE md)).
  Definition r50_P md := (E.mvp_gx_preb [] r50_env md, E.mvp_gx_preb_r50a [] r50_env md).
  Definition r50_expected :=
    ([(true, true, false); (true, true, false); (true, true, false); (false, false, false); (false, false, false);
      (true, true, false); (true, true, true)],
     [(true, true); (true, false)]).
  Example r50_scan_and_pretest :
    (map r50_V [r50_T1; r50_T1b; r50_T1c; r50_T2; r50_T3; r49_A; r50_T7], map r50_P [r50_T1; r50_T7]) = r50_expected.
  Proof. vm_cast_no_check (@eq_refl _ r50_expected). Qed.
End ModelNestedGx2Tests.

(* ---- run 211: merged from ModelNestedYxTests.v ---- *)
(** Run 53: tests of the nineteenth switch [mvp_yx] of the flag record
    (live record [mvp_hkcusxwnoplcitbdergy_on]): the constructor-index
    instance check of the copies ([mvp_lead_yb], conjunct of the capture
    gate) and the β index side ([mvp_beta_idx_okb_y]) may convert with the
    run 45 δβ oracle [mvp_cv_d2] ([mvp_copy_cvy]) when the plain
    container oracle [mvp_copy_cv] refuses.

    The environment has a container [c1 (A : Type0) : nat -> Type0 :=
    mk1 (n : F) (a : A) : c1 A n] whose result index is the field [n : F],
    compared with the index binder [nat]; a constant [k2 : Type0 -> Type0
    -> Type0 := fun X Y => X]; the abbreviations of run 44 ([cva_env]);
    and a lifted type ([ubox] of run 30, which the pretest of the arm pair
    asks for).  The block is [Tree : Type0 := leaf | node (c : c1 Tree 0)].

    - A0 [F := nat], A1 [F := cva_natalias] (a 0-ary constant with body
      [nat]): accepted by the live gate and by the frozen run 52 gate
      [mvp_env_okb_n_r53a];
    - A2 [F := k2 nat nat] (δβ of a constant applied to two arguments):
      accepted by the live gate, refused by the frozen run 52 gate;
    - refused neighbours: N1 [F := cva_listalias] (body [list nat]), N2
      [F := k2ax nat nat] (the same constant without body), N3 [F := k2
      (list nat) nat] (wrong first argument).

    One statement, checked once by a VM cast. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests ModelNestedGxTests SupportedNestedSpec.

Module ModelNestedYxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import G := ModelNestedGxTests.ModelNestedGxTests Z C.
  Import G.U. Import G.U.T.
  Local Open Scope bs_scope.

  Definition r53_ty0 := tSort Sort.type0.
  Definition r53_k2_ty := tProd nm_name Sort.type1 Sort.type1 r53_ty0 (tProd nm_name Sort.type1 Sort.type1 r53_ty0 r53_ty0).
  Definition r53_k2_body := tLambda nm_name Sort.type1 Sort.type1 r53_ty0 (tProd nm_name Sort.type1 Sort.type1 r53_ty0 r53_ty0)
    (tLambda nm_name Sort.type1 Sort.type1 r53_ty0 r53_ty0 (tRel 1)).
  Definition r53_k2_name : kername := (MPfile [], "k2").
  Definition r53_k2ax_name : kername := (MPfile [], "k2ax").
  Definition r53_app (c : kername) x y := tApp nm_name Sort.type1 Sort.type1 r53_ty0 r53_ty0
    (tApp nm_name Sort.type1 Sort.type1 r53_ty0 (tProd nm_name Sort.type1 Sort.type1 r53_ty0 r53_ty0) (tConst c []) x) y.
  Definition r53_c1_name : kername := (MPfile [], "c1").
  Definition r53_c1_block (F : term) := nested_declaration_block r53_c1_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := r53_ty0 |}]
    [{| nbv_name := "c1"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mk1", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant F)
            (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1)) (ncv_result [tRel 2; tRel 1])))] |}] [].
  Definition r53_env (F : term) := (r53_c1_name, InductiveDecl (r53_c1_block F)) ::
    (r53_k2_name, ConstantDecl (cva_const r53_k2_ty (Some r53_k2_body))) ::
    (r53_k2ax_name, ConstantDecl (cva_const r53_k2_ty None)) ::
    (r30_ubox_name, InductiveDecl r30_ubox_block) :: (up_pair_name, InductiveDecl up_pair_block) :: cva_env.
  Definition r53_blk := nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", ncv_argument nm_name Sort.type0 Sort.type0
            (nfv_constant (tInd (mkInd r53_c1_name 0) [] [tInd (mkInd nm_source 0) [] []; idx_zero])) (ncv_result []))] |};
    k1_u_view] [].
  (** (environment accepted by the live gate, live gate, frozen run 52 gate) *)
  Definition r53_V (F : term) :=
    (E.mvp_env_okb_n (orc := up_orc) [] (r53_env F),
     E.mvp_env_okb_n (orc := up_orc) [] ((nm_source, InductiveDecl r53_blk) :: r53_env F),
     E.mvp_env_okb_n_r53a (orc := up_orc) [] ((nm_source, InductiveDecl r53_blk) :: r53_env F)).
  Definition r53_expected :=
    [(true, true, true); (true, true, true); (true, true, false);
     (true, false, false); (true, false, false); (true, false, false)].
  Example r53_yx_lead :
    map r53_V [nmc_nat; cva_natalias; r53_app r53_k2_name nmc_nat nmc_nat;
               tConst cva_listalias_name []; r53_app r53_k2ax_name nmc_nat nmc_nat;
               r53_app r53_k2_name (k1_list nmc_nat) nmc_nat] = r53_expected.
  Proof. vm_cast_no_check (@eq_refl _ r53_expected). Qed.
End ModelNestedYxTests.

(* ---- run 211: merged from ModelNestedFxTests.v ---- *)
(** Run 58: tests of the twenty-first switch [mvp_fx] of the flag record
    (live record [mvp_hkcusxwnoplcitbdergyaf_on]): a fixed field of a
    container constructor that comes after a β-field and mentions an
    earlier field ("late field") is checked, when its run 18 test in the
    container parameters fails, in the parameters extended by the leading
    fixed fields of the constructor ([mvp_copy_late_field1b], read only by
    the late-field test [mvp_copy_late_lt] of the third β arm
    [mvp_beta_key_okb_wyl], open keys only).  This is the shape of key 14
    ([All] after the β-fields of [prim_array_hyps]) of the real block
    [PCUICTyping.typing].

    The containers are [sgw (A : Type1) (P : A -> Type2) : Type2 :=
    exw (X : Type1) (a : A) (p : P a) (x : X)] (the late field [x] mentions
    the leading field [X]) and its neighbour [sgv] with the same fields in
    the order [a p X x] ([X] is not leading).  The block is the one of
    [ModelNestedAxTests.v], [Tree : Type2 := leaf | node (c : K) with U : Set]
    with [K] the container at [tUp nat] and [fun _ => tUp (ubox U)].

    - Accepted by the live gate, refused by the frozen run 55 gate
      [mvp_env_okb_n_r58a]: [K = sgw ..];
    - refused by both: N1 [K = sgv ..] ([x] mentions a field that is not
      leading); N2 the accepted block at an oracle that refuses every sort
      relation.
    - Regression: the run 55 accepted block stays accepted by the live gate.

    One statement, checked once by a VM cast. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests ModelNestedGxTests ModelNestedAxTests SupportedNestedSpec.

Module ModelNestedFxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import A := ModelNestedAxTests.ModelNestedAxTests Z C.
  Import A.G. Import A.G.U. Import A.G.U.T.
  Local Open Scope bs_scope.

  (** [P a] in the context [.., A, P, ..] with [A = #nA], [P = #nP], [a = #na] *)
  Definition r58_Pa (nA nP na : nat) :=
    tApp nm_name Sort.type1 (Sort.super e4_type2) (tRel nA) (tSort e4_type2) (tRel nP) (tRel na).
  Definition r58_params :=
    [{| nb_name := nm_name; nb_sort := Sort.super Sort.type1; nb_type := tSort Sort.type1 |};
     {| nb_name := nm_name; nb_sort := e4_type3; nb_type := tProd nm_name Sort.type1 (Sort.super e4_type2) (tRel 0) (tSort e4_type2) |}].
  Definition r58_sgw_name : kername := (MPfile [], "sgw").
  Definition r58_sgw_block := nested_declaration_block r58_sgw_name Monomorphic_ctx r58_params
    [{| nbv_name := "sgw"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("exw",
          ncv_argument nm_name (Sort.super Sort.type1) e4_type2 (nfv_constant (tSort Sort.type1))
          (ncv_argument nm_name Sort.type1 e4_type2 (nfv_constant (tRel 2))
          (ncv_argument nm_name e4_type2 e4_type2 (nfv_constant (r58_Pa 3 2 0))
          (ncv_argument nm_name Sort.type1 e4_type2 (nfv_constant (tRel 2))
            (ncv_result [tRel 5; tRel 4])))))] |}] [].
  Definition r58_sgv_name : kername := (MPfile [], "sgv").
  Definition r58_sgv_block := nested_declaration_block r58_sgv_name Monomorphic_ctx r58_params
    [{| nbv_name := "sgv"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("exv",
          ncv_argument nm_name Sort.type1 e4_type2 (nfv_constant (tRel 1))
          (ncv_argument nm_name e4_type2 e4_type2 (nfv_constant (r58_Pa 2 1 0))
          (ncv_argument nm_name (Sort.super Sort.type1) e4_type2 (nfv_constant (tSort Sort.type1))
          (ncv_argument nm_name Sort.type1 e4_type2 (nfv_constant (tRel 0))
            (ncv_result [tRel 5; tRel 4])))))] |}] [].
  Definition r58_env := (r58_sgv_name, InductiveDecl r58_sgv_block) :: (r58_sgw_name, InductiveDecl r58_sgw_block) :: r55_env.
  Definition r58_E md := (nm_source, InductiveDecl md) :: r58_env.
  Definition r58_K (n : kername) := tInd (mkInd n 0) [] [r55_dom; r55_lam r55_dom (r49_up (r37_ubox k1_u))].
  Definition r58_A := r49_blk (r58_K r58_sgw_name).
  Definition r58_N1 := r49_blk (r58_K r58_sgv_name).
  (** live gate, frozen run 55 gate *)
  Definition r58_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r58_E md), E.mvp_env_okb_n_r58a (orc := up_orc) [] (r58_E md)).
  Definition r58_expected :=
    ([(true, false); (false, false)], false, true).
  Example r58_late_field :
    (map r58_V [r58_A; r58_N1],
     E.mvp_env_okb_n (orc := NestedMvpInfer.mvp_orc_none) [] (r58_E r58_A),
     E.mvp_env_okb_n (orc := up_orc) [] (r55_E r55_A)) = r58_expected.
  Proof. vm_cast_no_check (@eq_refl _ r58_expected). Qed.
End ModelNestedFxTests.
