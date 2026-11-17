(* Distributed under the terms of the MIT license. *)
(** Run 49: tests of the eighteenth switch [mvp_gx] of
    [mvp_hkcusxwnoplcitbderg_on] (route G): a key argument that is a lambda
    over a lifted inner occurrence, [fun x : A => tUp .. (C .. T ..)], is
    compiled to a lambda over a lifted reference to a copy and read by
    [mvp_lamupc_arg_mb]; the field [P a] of the container's copy is read
    by [mvp_beta_lcupb].

    The container is the [sigT]-like
    [sg2 (A : Set) (P : A -> Type2) : Type2 := ex2 (a : A) (p : P a)]
    (monomorphic: the family argument is written directly in its
    normal form, so no certificate is needed and the gate is evaluated
    with the empty certificate table).  The block is the one of
    [ModelNestedUxTests.v],
    [Tree : Type2 := leaf | node (c : sg2 nat F) with U : Set],
    over the environment [r30_env] ([ubox (A : Set) : Type1]).

    - Accepted by the live gate, refused by the frozen run 47 gate
      [mvp_env_okb_n_r49a]: [F = fun _ : nat => tUp Type1 Type2 (ubox U)];
    - refused by both: N1 the lifted body is not an inner occurrence
      ([ubox (U -> U)]); N2 two binders (the container [sg3] with the
      family [P : nat -> nat -> Type2]); N3 the lift is not directly
      under the lambda (the arity lift [tUpA] of [fun _ => ubox U], the
      form before the certified eta step); N4 the innermost lift source is
      not the sort of the copy ([tUp Set Type2 (ubox U)]); N5 the accepted
      block at an oracle that refuses every sort relation
      ([mvp_orc_none]).

    One statement, checked once by a VM cast. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests SupportedNestedSpec.

Module ModelNestedGxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import U := ModelNestedUxTests.ModelNestedUxTests Z C.
  Import U.T.
  Local Open Scope bs_scope.

  Definition r49_sg2_name : kername := (MPfile [], "sg2").
  Definition r49_sg2_block := nested_declaration_block r49_sg2_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |};
     {| nb_name := nm_name; nb_sort := e4_type3; nb_type := tProd nm_name Sort.type0 (Sort.super e4_type2) (tRel 0) (tSort e4_type2) |}]
    [{| nbv_name := "sg2"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("ex2", ncv_argument nm_name Sort.type0 e4_type2 (nfv_constant (tRel 1))
          (ncv_argument nm_name e4_type2 e4_type2
            (nfv_constant (tApp nm_name Sort.type0 (Sort.super e4_type2) (tRel 2) (tSort e4_type2) (tRel 1) (tRel 0)))
            (ncv_result [tRel 3; tRel 2])))] |}] [].
  (** [sg3 (P : nat -> nat -> Type2) : Type2 := ex3 (a b : nat) (p : P a b)] *)
  Definition r49_sg3_name : kername := (MPfile [], "sg3").
  Definition r49_sg3_block := nested_declaration_block r49_sg3_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := e4_type3;
        nb_type := tProd nm_name Sort.type0 (Sort.super e4_type2) nmc_nat
          (tProd nm_name Sort.type0 (Sort.super e4_type2) nmc_nat (tSort e4_type2)) |}]
    [{| nbv_name := "sg3"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("ex3", ncv_argument nm_name Sort.type0 e4_type2 (nfv_constant nmc_nat)
          (ncv_argument nm_name Sort.type0 e4_type2 (nfv_constant nmc_nat)
            (ncv_argument nm_name e4_type2 e4_type2
              (nfv_constant
                (tApp nm_name Sort.type0 (Sort.super e4_type2) nmc_nat (tSort e4_type2)
                  (tApp nm_name Sort.type0 (Sort.super e4_type2) nmc_nat
                     (tProd nm_name Sort.type0 (Sort.super e4_type2) nmc_nat (tSort e4_type2)) (tRel 2) (tRel 1))
                  (tRel 0)))
              (ncv_result [tRel 3]))))] |}] [].
  Definition r49_env := (r49_sg3_name, InductiveDecl r49_sg3_block) :: (r49_sg2_name, InductiveDecl r49_sg2_block) :: r30_env.
  Definition r49_E md := (nm_source, InductiveDecl md) :: r49_env.
  Definition r49_sg2 (P : term) := tInd (mkInd r49_sg2_name 0) [] [nmc_nat; P].
  Definition r49_sg3 (P : term) := tInd (mkInd r49_sg3_name 0) [] [P].
  (** [fun _ : nat => body], with the codomain annotation at [b] *)
  Definition r49_lam (b : Sort.t) (body : term) := tLambda nm_name Sort.type0 (Sort.super b) nmc_nat (tSort b) body.
  Definition r49_up := tUp Sort.type1 e4_type2.
  Definition r49_blk (F : term) := r30_blk_s e4_type2 F.
  Definition r49_A := r49_blk (r49_sg2 (r49_lam e4_type2 (r49_up (r37_ubox k1_u)))).
  Definition r49_N1 := r49_blk (r49_sg2 (r49_lam e4_type2 (r49_up (r37_ubox r37_bad)))).
  Definition r49_N2 := r49_blk (r49_sg3 (r49_lam (Sort.super e4_type2)
    (tLambda nm_name Sort.type0 (Sort.super e4_type2) nmc_nat (tSort e4_type2) (r49_up (r37_ubox k1_u))))).
  Definition r49_N3 := r49_blk (r49_sg2
    (tUpA (tProd nm_name Sort.type0 (Sort.super Sort.type1) nmc_nat (tSort Sort.type1)) e4_type2 (r49_lam Sort.type1 (r37_ubox k1_u)))).
  Definition r49_N4 := r49_blk (r49_sg2 (r49_lam e4_type2 (tUp Sort.type0 e4_type2 (r37_ubox k1_u)))).
  (** live gate, frozen run 47 gate *)
  Definition r49_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r49_E md), E.mvp_env_okb_n_r49a (orc := up_orc) [] (r49_E md)).
  Example r49_lam_up_copy :
    (map r49_V [r49_A; r49_N1; r49_N2; r49_N3; r49_N4],
     E.mvp_env_okb_n (orc := NestedMvpInfer.mvp_orc_none) [] (r49_E r49_A)) =
    ([(true, false); (false, false); (false, false); (false, false); (false, false)], false).
  Proof. vm_cast_no_check (@eq_refl _ ([(true, false); (false, false); (false, false); (false, false); (false, false)], false)). Qed.
End ModelNestedGxTests.
