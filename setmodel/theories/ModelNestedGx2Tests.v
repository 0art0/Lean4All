(* Distributed under the terms of the MIT license. *)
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
