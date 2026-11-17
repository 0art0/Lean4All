(* Distributed under the terms of the MIT license. *)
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
