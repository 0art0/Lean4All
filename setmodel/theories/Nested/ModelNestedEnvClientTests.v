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

(* ---- run 211: merged from ModelNestedZetaTests.v ---- *)
(** Run 20: tests of the zeta arm [mvp_nested_zeta_okb] of the normalizing
    gate [mvp_env_okb_n]: the run 17 block M3a (accepted with its
    certificate) with one closed let-in field [x := 0 : nat] inserted at
    each position of its constructor [node] is accepted by [mvp_env_okb_n]
    and refused by the run 19 gate, the plain gate and [mvp_env_okb_x];
    neighbours (no certificate, a let-in parameter, a let-in body with a
    [tCase] on the block) are refused. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpNorm NestedMvpNormPass NestedMvpStripPass ModelNestedGenv ModelNestedEnv
  ModelNestedEnvTests NestedMvpZeta.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

Module ModelNestedZetaTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import T := ModelNestedEnvTests.ModelNestedEnvTests Z C.
  Local Open Scope bs_scope.

  (** Insert the let-in [d] (stated in the context of the outer [#|args| -
      pos] fields) before the [pos] innermost fields of [node]. *)
  Definition z_addlet (d : context_decl) (pos : nat) (md : mutual_inductive_body) : mutual_inductive_body :=
    let fixc i b c := if c.(cstr_name) == "node" then
       let args := c.(cstr_args) in
       let args' := List.app (mapi (fun j d => lift_decl 1 (pos - 1 - j) d) (firstn pos args)) (d :: skipn pos args) in
       {| cstr_name := c.(cstr_name); cstr_args := args'; cstr_indices := map (lift 1 pos) c.(cstr_indices);
          cstr_type := mvp_ctor_type nm_source md i b args' (map (lift 1 pos) c.(cstr_indices)); cstr_arity := c.(cstr_arity) |}
      else c in
    {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
       ind_params := md.(ind_params);
       ind_bodies := mapi (fun i b => {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
              ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
              ind_ctors := map (fixc i b) b.(ind_ctors); ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}) md.(ind_bodies);
       ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

  Definition z_let := vdef nm_name r17_t0 r17_zero nmc_nat.
  Definition z_L0 := z_addlet z_let 0 r17_M3a.
  Definition z_L1 := z_addlet z_let 1 r17_M3a.
  Definition z_L2 := z_addlet z_let 2 r17_M3a.

  (** Neighbour: the let-in body is a [tCase] on the block (restriction z6). *)
  Definition z_case : term :=
    tCase {| ci_ind := mkInd nm_source 0; ci_npar := 0; ci_relevance := Relevant |}
      {| pparams := []; pindices := []; psort := r17_t0; puinst := []; pcontext := []; preturn := nmc_nat |}
      (tRel 0) [].
  Definition z_Lcase := z_addlet (vdef nm_name r17_t0 z_case nmc_nat) 1 r17_M3a.

  (** Neighbour: a let-in parameter (restriction z2). *)
  Definition z_Lpar : mutual_inductive_body :=
    {| ind_finite := z_L1.(ind_finite); ind_npars := z_L1.(ind_npars); ind_npars_rec := z_L1.(ind_npars_rec);
       ind_params := z_let :: z_L1.(ind_params); ind_bodies := z_L1.(ind_bodies);
       ind_universes := z_L1.(ind_universes); ind_variance := z_L1.(ind_variance) |}.

  Definition z_E md := (nm_source, InductiveDecl md) :: r17_env.

  (** The milestone: accepted by the zeta arm and the normalizing gate,
      refused by the run 19 gate (and the plain and extended gates). *)
  Example z_milestone :
    map (fun md => (E.mvp_nested_zeta_okb r17_ncs r17_env nm_source md,
                    E.mvp_env_okb_n r17_ncs (z_E md), E.mvp_env_okb_n_r19 r17_ncs (z_E md),
                    E.mvp_env_okb (z_E md), E.mvp_env_okb_x (z_E md))) [z_L0; z_L1; z_L2]
    = [(true, true, false, false, false); (true, true, false, false, false); (true, true, false, false, false)].
  Proof. vm_compute; reflexivity. Qed.

  (** Refused neighbours: without the certificate, with a [tCase] on the
      block in a let-in body, with a let-in parameter. *)
  Example z_neighbours :
    (E.mvp_env_okb_n [] (z_E z_L1),
     mvp_nocase_block nm_source z_Lcase, E.mvp_env_okb_n r17_ncs (z_E z_Lcase),
     option_map (fun _ => tt) (mvp_zeta_block nm_source z_Lpar), E.mvp_env_okb_n r17_ncs (z_E z_Lpar))
    = (false, false, false, None, false).
  Proof. vm_compute; reflexivity. Qed.

  (** Previous target unchanged: M3a (no let-in) is not seen by the zeta arm
      and stays accepted. *)
  Example z_previous :
    (E.mvp_nested_zeta_okb r17_ncs r17_env nm_source r17_M3a, E.mvp_env_okb_n r17_ncs (z_E r17_M3a),
     E.mvp_env_okb_n_r19 r17_ncs (z_E r17_M3a)) = (false, true, true).
  Proof. vm_compute; reflexivity. Qed.

End ModelNestedZetaTests.

(* ---- run 211: merged from ModelNestedYcvTests.v ---- *)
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
