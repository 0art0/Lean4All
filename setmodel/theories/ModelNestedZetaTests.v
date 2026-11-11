(* Distributed under the terms of the MIT license. *)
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
