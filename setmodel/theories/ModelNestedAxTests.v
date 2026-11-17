(* Distributed under the terms of the MIT license. *)
(** Run 55: tests of the twentieth switch [mvp_ax] of the flag record (live
    record [mvp_hkcusxwnoplcitbdergya_on]): a key argument that is a
    one-binder lambda over a lifted inner occurrence whose DOMAIN is closed
    but itself a lift, [fun x : tUp .. A => tUp .. (C .. T ..)], is read by
    the run 51 reader [mvp_lamupx_arg_mb] (eighth arm of the argument
    check), and the β-field [P a] of the copy, whose redex domain is the
    lift [tUp .. A], passes the domain test [mvp_wfu 0] (after
    [mvp_wfc 0], which has no lift case, failed; this domain test is a
    flag-free proved widening of [mvp_beta_aok], so the frozen gate has it
    too and refuses the block only through the argument check).  This is the shape of key
    13 ([All] over the guard obligations, [fun _ : tUp fix_obligation =>
    tUp (typing ..)]) of the real block [PCUICTyping.typing].

    The container is [sgu (A : Type1) (P : A -> Type2) : Type2 := exu (a :
    A) (p : P a)], the block is the one of [ModelNestedGxTests.v],
    [Tree : Type2 := leaf | node (c : sgu (tUp nat) F) with U : Set], over
    [r30_env] extended by [sgu] and the run 49 containers.

    - Accepted by the live gate, refused by the frozen run 53 gate
      [mvp_env_okb_n_r55a]: [F = fun _ : tUp Set Type1 nat => tUp Type1
      Type2 (ubox U)];
    - refused by both: N1 the lifted body is not an inner occurrence
      ([ubox (U -> U)]); N2 the domain of the lambda is not the first
      argument ([tUp Set Type1 U], it mentions the block); N3 the
      accepted block at an oracle that refuses every sort relation.
    - Regression: the run 49 accepted block stays accepted by the live gate.

    One statement, checked once by a VM cast. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests ModelNestedGxTests SupportedNestedSpec.

Module ModelNestedAxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import G := ModelNestedGxTests.ModelNestedGxTests Z C.
  Import G.U. Import G.U.T.
  Local Open Scope bs_scope.

  Definition r55_sgu_name : kername := (MPfile [], "sgu").
  Definition r55_sgu_block := nested_declaration_block r55_sgu_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.super Sort.type1; nb_type := tSort Sort.type1 |};
     {| nb_name := nm_name; nb_sort := e4_type3; nb_type := tProd nm_name Sort.type1 (Sort.super e4_type2) (tRel 0) (tSort e4_type2) |}]
    [{| nbv_name := "sgu"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("exu", ncv_argument nm_name Sort.type1 e4_type2 (nfv_constant (tRel 1))
          (ncv_argument nm_name e4_type2 e4_type2
            (nfv_constant (tApp nm_name Sort.type1 (Sort.super e4_type2) (tRel 2) (tSort e4_type2) (tRel 1) (tRel 0)))
            (ncv_result [tRel 3; tRel 2])))] |}] [].
  Definition r55_env := (r55_sgu_name, InductiveDecl r55_sgu_block) :: r49_env.
  Definition r55_E md := (nm_source, InductiveDecl md) :: r55_env.
  Definition r55_dom := tUp Sort.type0 Sort.type1 nmc_nat.
  Definition r55_sgu (P : term) := tInd (mkInd r55_sgu_name 0) [] [r55_dom; P].
  (** [fun _ : dom => body], with the codomain annotation at [Type2] *)
  Definition r55_lam (dom : term) (body : term) := tLambda nm_name Sort.type1 (Sort.super e4_type2) dom (tSort e4_type2) body.
  Definition r55_A := r49_blk (r55_sgu (r55_lam r55_dom (r49_up (r37_ubox k1_u)))).
  Definition r55_N1 := r49_blk (r55_sgu (r55_lam r55_dom (r49_up (r37_ubox r37_bad)))).
  Definition r55_N2 := r49_blk (r55_sgu (r55_lam (tUp Sort.type0 Sort.type1 k1_u) (r49_up (r37_ubox k1_u)))).
  (** live gate, frozen run 53 gate *)
  Definition r55_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r55_E md), E.mvp_env_okb_n_r55a (orc := up_orc) [] (r55_E md)).
  Definition r55_expected :=
    ([(true, false); (false, false); (false, false)], false, true).
  Example r55_lam_upx_copy :
    (map r55_V [r55_A; r55_N1; r55_N2],
     E.mvp_env_okb_n (orc := NestedMvpInfer.mvp_orc_none) [] (r55_E r55_A),
     E.mvp_env_okb_n (orc := up_orc) [] (r49_E r49_A)) = r55_expected.
  Proof. vm_cast_no_check (@eq_refl _ r55_expected). Qed.
End ModelNestedAxTests.
