(* Distributed under the terms of the MIT license. *)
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
