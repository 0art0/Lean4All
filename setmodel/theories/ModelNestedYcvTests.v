(* Distributed under the terms of the MIT license. *)
(** Run 54: tests of the widened stacked-lift case of the run 45 δβ
    oracle ([mvp_ycv] of NestedMvpConvD.v, read by [mvp_cv_d2] and so by
    [mvp_copy_cvy] behind the switch [mvp_yx]).  A stacked lift
    [tUp s' s'' (tUp s s' c)] is related to [tUp s s'' b] when one
    [mvp_dbn] unfolding of the inside [c] gives exactly [b] at the sort
    [s] ([conv_Up] twice, [conv_up_up], [conv_Trans]); the stacked lift
    may be on either side ([mvp_ycv_upd], [mvp_ycv_updr]).  This is the
    shape of the real block's [All_def_type_c] constructor index, where
    the kernel term carries [Sort.t] unfolded in an argument type and
    folded in the index type [mfixpoint Sort.t term].

    - accepted: both sides, at the top and under an inductive argument
      ([list]), through [mvp_cv_d2];
    - refused: a constant without body ([cva_natax]), a body that is not
      the other side ([cva_listalias]), the constant at another sort
      ([cva_natalias1 : Type1]), a wrong comparison sort.

    Checked by VM casts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarationsTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpConvD ModelNestedEnvTests.

Local Open Scope bs_scope.

Definition r54_t0 := Sort.type0.
Definition r54_t1 := Sort.type1.
Definition r54_t2 : Sort.t := sType (Universe.make (Level.lzero, 2)).
Definition r54_lk := lookup_global cva_env.
(** [tUp s1 s2 (tUp s0 s1 c)] against [tUp s0 s2 b] *)
Definition r54_stk (s0 s1 s2 : Sort.t) (c : term) := tUp s1 s2 (tUp s0 s1 c).
Definition r54_ycv (T Ty B : term) := mvp_ycv r54_lk mvp_poly_inst (orc := up_orc) T [] Ty B.
Definition r54_lst (A : term) := tInd (mkInd nmc_list_name 0) [] [A].
Definition r54_d2 (T B : term) := mvp_cv_d2 r54_lk mvp_poly_inst (orc := up_orc) cva_env [] r54_t0 T B.
Definition r54_c (k : kername) := tConst k [].
Definition r54_tests :=
  [ (* accepted *)
    r54_ycv (tUp r54_t0 r54_t2 nmc_nat) (tSort r54_t2) (r54_stk r54_t0 r54_t1 r54_t2 cva_natalias);
    r54_ycv (r54_stk r54_t0 r54_t1 r54_t2 cva_natalias) (tSort r54_t2) (tUp r54_t0 r54_t2 nmc_nat);
    r54_d2 (r54_lst (tUp r54_t0 r54_t0 nmc_nat)) (r54_lst (r54_stk r54_t0 r54_t0 r54_t0 cva_natalias));
    r54_d2 (r54_lst (r54_stk r54_t0 r54_t0 r54_t0 cva_natalias)) (r54_lst (tUp r54_t0 r54_t0 nmc_nat));
    (* refused *)
    r54_ycv (tUp r54_t0 r54_t2 nmc_nat) (tSort r54_t2) (r54_stk r54_t0 r54_t1 r54_t2 (r54_c cva_natax_name));
    r54_ycv (tUp r54_t0 r54_t2 nmc_nat) (tSort r54_t2) (r54_stk r54_t0 r54_t1 r54_t2 (r54_c cva_listalias_name));
    r54_ycv (tUp r54_t0 r54_t2 nmc_nat) (tSort r54_t2) (r54_stk r54_t0 r54_t1 r54_t2 (r54_c cva_natalias1_name));
    r54_ycv (tUp r54_t0 r54_t2 nmc_nat) (tSort r54_t1) (r54_stk r54_t0 r54_t1 r54_t2 cva_natalias)].
Definition r54_expected := [true; true; true; true; false; false; false; false].
(** The run 44 extension oracle [mvp_xcv], all the run 53 stacked-lift case
    asked for, refuses the two accepted top-level pairs (it needs the same
    inside on both sides). *)
Definition r54_xcv (T Ty B : term) := mvp_xcv r54_lk mvp_poly_inst (orc := up_orc) T [] Ty B.
Example r54_xcv_refuses :
  [r54_xcv (tUp r54_t0 r54_t2 nmc_nat) (tSort r54_t2) (r54_stk r54_t0 r54_t1 r54_t2 cva_natalias);
   r54_xcv (r54_stk r54_t0 r54_t1 r54_t2 cva_natalias) (tSort r54_t2) (tUp r54_t0 r54_t2 nmc_nat)] = [false; false].
Proof. vm_cast_no_check (@eq_refl _ [false; false]). Qed.
Example r54_ycv_upd : r54_tests = r54_expected.
Proof. vm_cast_no_check (@eq_refl _ r54_expected). Qed.
