(* Distributed under the terms of the MIT license. *)
(** Run 34 (decision E): tests of the last alternative
    [mvp_nested_fe_okb] of the normalizing gate [mvp_env_okb_n]: the gate
    itself runs the block normalisation pass at [mvp_nfl_on]
    ([mvp_norm_block_g], certificates from the table), after the zeta pass
    when the block has a let-in field, and checks the block it computed
    with the run 33 capture alternatives at [mvp_hkcusxwn_on].

    The block [r34_A] is [node (n : UpA (fun _ => nat) 0) (c : dbox (Up
    nat) n T)]: the original field [n] needs [nc_upab] (a lift applied to
    its argument, only at [mvp_nfl_on]) and a β step under the lift to
    become [Up nat], and the normalised block is the run 33 block
    [r33_N4_a], which needs the flagged capture argument.  It is accepted
    by the live gate with its certificate and refused by the frozen run 33
    gate [mvp_env_okb_n_r33]; so are its variants with a block-free let-in
    field.  The certificate table is keyed by the field type AFTER zeta. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests NestedMvpZeta SupportedNestedSpec.

Module ModelNestedPassTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import U := ModelNestedUxTests.ModelNestedUxTests Z C.
  Import U.T.
  Local Open Scope bs_scope.

  Definition r34_an : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
  Definition r34_arS := tProd r34_an Sort.type0 (Sort.super Sort.type0) nmc_nat (tSort Sort.type0).
  Definition r34_uapp (P : term) (f a : term) :=
    match P with tProd na sA sB A B => tApp na sA sB A B f a | _ => f end.
  Definition r34_fn := tLambda r34_an Sort.type0 (Sort.super Sort.type0) nmc_nat (tSort Sort.type0) nmc_nat.
  (** [(UpA (fun _ : nat => nat)) 0], convertible to [Up nat] by [nc_upab] then β under the lift. *)
  Definition r34_X := r34_uapp (arity_up r34_arS Sort.type1) (tUpA r34_arS Sort.type1 r34_fn) idx_zero.
  Definition r34_cert := nc_seq nc_upab (nc_up nc_beta).
  Definition r34_ncs : list (term × mvp_nc) := [(r34_X, r34_cert)].
  Definition r34_A := r32_N4_blk r34_X (fun n => r33_dbox up_nat n r32_tree).
  Definition r34_lk md := mvp_norm_lk r33_env nm_source md.


  (** Insert the let-in [d] before the [pos] innermost fields of [node];
      with [cap] the inner fields keep their indices, so that a reference
      to the field just before the let-in becomes a reference to the let-in. *)
  Definition r34_addlet (cap : bool) (d : context_decl) (pos : nat) (md : mutual_inductive_body) : mutual_inductive_body :=
    let fixc i b c := if c.(cstr_name) == "node" then
       let args := c.(cstr_args) in
       let args' := List.app (mapi (fun j d => lift_decl 1 (if cap then pos - j else pos - 1 - j) d) (firstn pos args)) (d :: skipn pos args) in
       {| cstr_name := c.(cstr_name); cstr_args := args'; cstr_indices := map (lift 1 pos) c.(cstr_indices);
          cstr_type := mvp_ctor_type nm_source md i b args' (map (lift 1 pos) c.(cstr_indices)); cstr_arity := c.(cstr_arity) |}
      else c in
    {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
       ind_params := md.(ind_params);
       ind_bodies := mapi (fun i b => {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
              ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
              ind_ctors := map (fixc i b) b.(ind_ctors); ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}) md.(ind_bodies);
       ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.
  Definition r34_let := vdef nm_name r17_t0 r17_zero nmc_nat.
  Definition r34_L k := r34_addlet false r34_let k r34_A.
  Definition r34_Lc := r34_addlet true (vdef nm_name Sort.type1 (tRel 0) up_nat) 1 r34_A.
  Definition r34_case : term :=
    tCase {| ci_ind := mkInd nm_source 0; ci_npar := 0; ci_relevance := Relevant |}
      {| pparams := []; pindices := []; psort := r17_t0; puinst := []; pcontext := []; preturn := nmc_nat |}
      (tRel 0) [].
  (** neighbours *)
  Definition r34_Lcase := r34_addlet false (vdef nm_name r17_t0 r34_case nmc_nat) 0 r34_A.
  Definition r34_N2 := r32_N4_blk r34_X (fun n => r33_dbox r32_tree n r32_tree).
  Definition r34_X1 := tApp r34_an Sort.type0 (Sort.super Sort.type0) nmc_nat (tSort Sort.type0) r34_fn idx_zero.
  Definition r34_N1 := r32_N4_blk r34_X1 (fun n => r33_dbox up_nat n r32_tree).
  Definition r34_ncs1 : list (term × mvp_nc) := [(r34_X1, nc_beta)].
  Definition r34_Lold := r34_addlet false r34_let 1 r33_N4_a.

  Definition r34_V ncs md :=
    (E.mvp_env_okb_n (orc := up_orc) ncs (r33_E md), E.mvp_env_okb_n_r33 (orc := up_orc) ncs (r33_E md)).

  (** The pass: the certificate is replayed only at [mvp_nfl_on]; the
      generic pass returns the run 33 block, the old pass (its
      [mvp_nfl_off] instance) refuses. *)
  Example r34_pass :
    (mvp_nred (nfl := mvp_nfl_on) (r34_lk r34_A) r34_cert r34_X == Some up_nat,
     mvp_nred (nfl := mvp_nfl_off) (r34_lk r34_A) r34_cert r34_X,
     match mvp_norm_block_g mvp_nfl_on (r34_lk r34_A) r34_ncs nm_source r34_A with Some m => Some (m == r33_N4_a) | None => None end,
     option_map (fun _ => tt) (mvp_norm_block (r34_lk r34_A) r34_ncs nm_source r34_A))
    = (true, None, Some true, None).
  Proof. vm_cast_no_check (@eq_refl _ (true, @None term, Some true, @None unit)). Qed.

  (** The milestone: accepted live, refused by the run 33 gate; the
      controls (the already normal run 33 block, with or without table)
      are accepted by both. *)
  Example r34_accepted :
    (E.mvp_env_okb_n_r33 (orc := up_orc) r34_ncs r33_env,
     [r34_V r34_ncs r34_A; r34_V r34_ncs r33_N4_a; r34_V [] r33_N4_a])
    = (true, [(true, false); (true, true); (true, true)]).
  Proof. vm_cast_no_check (@eq_refl _ (true, [(true, false); (true, true); (true, true)])). Qed.

  (** With a block-free let-in field: a closed [x := 0 : nat] at each
      position of [node], and [x := n : Up nat] used as the capture of the
      container field.  The zeta pass gives back [r34_A]; the
      normalisation pass alone refuses a field with a body. *)
  Example r34_letin_pass :
    (map (fun md => match mvp_zeta_block nm_source md with Some m => Some (m == r34_A) | None => None end)
       [r34_L 0; r34_L 1; r34_L 2; r34_Lc],
     map (fun md => option_map (fun _ => tt) (mvp_norm_block_g mvp_nfl_on (r34_lk md) r34_ncs nm_source md))
       [r34_L 0; r34_L 1; r34_L 2; r34_Lc])
    = ([Some true; Some true; Some true; Some true], [None; None; None; None]).
  Proof. vm_cast_no_check (@eq_refl _ ([Some true; Some true; Some true; Some true], [@None unit; None; None; None])). Qed.

  Example r34_letin_accepted :
    map (r34_V r34_ncs) [r34_L 0; r34_L 1; r34_L 2; r34_Lc]
    = [(true, false); (true, false); (true, false); (true, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, false); (true, false); (true, false)]). Qed.

  (** Refused neighbours.  Without the certificate table. *)
  Example r34_no_table :
    map (r34_V []) [r34_A; r34_L 0; r34_L 1; r34_L 2; r34_Lc]
    = [(false, false); (false, false); (false, false); (false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(false, false); (false, false); (false, false); (false, false); (false, false)]). Qed.

  (** A certificate that does not replay ([nc_beta] at the head); a
      certificate that replays but stops before the normal form ([nc_upab]
      alone: the field is [Up ((fun _ => nat) 0)], not the parameter type
      of the container); normalised blocks refused by the capture gate
      ([r34_N2], [r34_N1], normalising to the refused run 33 neighbours);
      a refused block that the pass leaves unchanged; a let-in body with a
      [tCase] on the block. *)
  Example r34_neighbour_blocks :
    (match mvp_norm_block_g mvp_nfl_on (r34_lk r34_N1) r34_ncs1 nm_source r34_N1 with Some m => Some (m == r33_N4_N1) | None => None end,
     match mvp_norm_block_g mvp_nfl_on (r34_lk r34_N2) r34_ncs nm_source r34_N2 with Some m => Some (m == r33_N4_N2) | None => None end,
     option_map (fun _ => tt) (mvp_norm_block_g mvp_nfl_on (r34_lk r34_A) [(r34_X, nc_beta)] nm_source r34_A),
     match mvp_norm_block_g mvp_nfl_on (r34_lk r34_A) [(r34_X, nc_upab)] nm_source r34_A with Some m => Some (m == r33_N4_a) | None => None end,
     mvp_nocase_block nm_source r34_Lcase)
    = (Some true, Some true, None, Some false, false).
  Proof. vm_cast_no_check (@eq_refl _ (Some true, Some true, @None unit, Some false, false)). Qed.

  Example r34_neighbours :
    [r34_V [(r34_X, nc_beta)] r34_A; r34_V [(r34_X, nc_upab)] r34_A; r34_V r34_ncs r34_N2; r34_V r34_ncs1 r34_N1;
     r34_V r34_ncs r33_N4_N2; r34_V r34_ncs r34_Lcase]
    = [(false, false); (false, false); (false, false); (false, false); (false, false); (false, false)].
  Proof.
    vm_cast_no_check (@eq_refl _ [(false, false); (false, false); (false, false); (false, false); (false, false); (false, false)]).
  Qed.

  (** Control: a let-in field on the already normal block is the business
      of the run 33 alternative (zeta then capture gate), with or without
      table. *)
  Example r34_letin_old :
    [r34_V r34_ncs r34_Lold; r34_V [] r34_Lold] = [(true, true); (true, true)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, true); (true, true)]). Qed.

  (** Run 35 (item 2): the pass followed by the capture gate at
      [mvp_hkcusxwno_on] (alternative [mvp_nested_fq_okb]).  The block is
      [T := leaf | node (n : X) (c : dbox (Up nat) n (Up (W (idx_fn 0))))
      with W : nat -> Set := mkw : W 0] with [X] the run 34 redex
      (convertible to [Up nat] by the supplied certificate): the pass
      normalises the type of the capture [n], and the lifted occurrence has
      an index argument that is an application.  The frozen run 34 gate
      refuses (run 30 leaf); the live gate accepts with the table and
      refuses without it; with a let-in field the block goes through zeta
      first.  [r35_Pn] is the block the pass returns (no table needed).
      Neighbours: an ill-typed index, and the wrong certificate. *)
  Definition r35_envx := (idx_fn_name, ConstantDecl idx_fn_decl) :: r33_env.
  Definition r35_Ex md := (nm_source, InductiveDecl md) :: r35_envx.
  Definition r35_blk_x (X : term) (F : term -> term) := nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result []);
          ("node", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant X)
             (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (F (tRel 0))) (ncv_result [])))] |};
     r35_w_view] [].
  Definition r35_F (i : term) (n : term) := r33_dbox up_nat n (k1_up (r35_w i)).
  Definition r35_P := r35_blk_x r34_X (r35_F (idx_fn_app idx_zero)).
  Definition r35_Pn := r35_blk_x up_nat (r35_F (idx_fn_app idx_zero)).
  Definition r35_PL := r34_addlet false r34_let 1 r35_P.
  Definition r35_PN := r35_blk_x r34_X (r35_F (idx_fn_app nmc_nat)).
  (** (live gate, frozen run 34 gate) at a certificate table *)
  Definition r35_PV ncs md :=
    (E.mvp_env_okb_n (orc := up_orc) ncs (r35_Ex md), E.mvp_env_okb_n_r34 (orc := up_orc) ncs (r35_Ex md)).

  Example r35_pass_index_accepted :
    (E.mvp_env_okb_n_r34 (orc := up_orc) r34_ncs r35_envx,
     [r35_PV r34_ncs r35_P; r35_PV r34_ncs r35_PL; r35_PV [] r35_Pn]) =
    (true, [(true, false); (true, false); (true, false)]).
  Proof. vm_cast_no_check (@eq_refl _ (true, [(true, false); (true, false); (true, false)])). Qed.

  Example r35_pass_index_refused :
    [r35_PV [] r35_P; r35_PV [] r35_PL; r35_PV r34_ncs r35_PN; r35_PV [(r34_X, nc_beta)] r35_P] =
    [(false, false); (false, false); (false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(false, false); (false, false); (false, false); (false, false)]). Qed.

  (** Run 44 (item 3): the η step [nc_eta] of the certified pass
      ([NestedMvpNorm.mvp_neta], FAS [conv_η_fun]), read under the same
      switch [mvp_nirr] as the other run 23+ steps, so behind the existing
      pass alternatives of the gate.  The container is [ebox (P : nat ->
      Type1) (B : Type1) := eb (n : nat) (p : P n) (b : B)] and the block
      [T := leaf | node (c : ebox (UpA (fun _ : nat => nat)) T)]: the
      parameter is instantiated by an arity lift of a function, which is
      stuck (the only computation rule of [tUpA] is at an applied lift) and
      which no capture alternative reads.  The certificate η-expands it at
      its own type, then reduces under the new binder ([nc_upab], β under
      the lift): [fun _ : nat => Up nat], annotated at the parameter type.
      The live gate accepts with the table and refuses without it, or with
      a certificate that stops after the expansion; the old pass
      ([mvp_nfl_off]) does not read the step.  (Every gate whose pass
      alternative runs at [mvp_nfl_on] reads the step: what changed is the
      certificate language, as in run 24; [mvp_nc_r23 nc_eta = false].) *)
  Definition r44_ebox_name : kername := (MPfile [], "ebox").
  Definition r44_arU := arity_up r34_arS Sort.type1.
  Definition r44_ebox_block := nested_declaration_block r44_ebox_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := e4_type2; nb_type := r44_arU |}; up_param]
    [{| nbv_name := "ebox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("eb", ncv_argument nm_name Sort.type0 Sort.type1 (nfv_constant nmc_nat)
          (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (r34_uapp r44_arU (tRel 2) (tRel 0)))
          (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 2)) (ncv_result [tRel 4; tRel 3]))))] |}] [].
  Definition r44_ebox a b := tInd (mkInd r44_ebox_name 0) [] [a; b].
  Definition r44_eenv := (r44_ebox_name, InductiveDecl r44_ebox_block) :: r33_env.
  Definition r44_blk (X : term) := nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result []);
          ("node", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (r44_ebox X r32_tree)) (ncv_result []))] |}] [].
  (** [UpA (fun _ : nat => nat) : nat -> Type1] and its η-normal form. *)
  Definition r44_XU := tUpA r34_arS Sort.type1 r34_fn.
  Definition r44_XN := tLambda r34_an Sort.type0 (Sort.super Sort.type1) nmc_nat (tSort Sort.type1) up_nat.
  Definition r44_F := r44_ebox r44_XU r32_tree.
  Definition r44_ecert := nc_ind 0 (nc_seq nc_eta (nc_lam (nc_seq nc_upab (nc_up nc_beta)))).
  Definition r44_encs : list (term × mvp_nc) := [(r44_F, r44_ecert)].
  Definition r44_elk := mvp_norm_lk r44_eenv nm_source (r44_blk r44_XU).
  Definition r44_EV ncs md := E.mvp_env_okb_n (orc := up_orc) ncs ((nm_source, InductiveDecl md) :: r44_eenv).

  Example r44_eta_pass :
    (mvp_nred (nfl := mvp_nfl_on) r44_elk r44_ecert r44_F == Some (r44_ebox r44_XN r32_tree),
     mvp_nred (nfl := mvp_nfl_off) r44_elk r44_ecert r44_F,
     mvp_nred (nfl := mvp_nfl_on) r44_elk (nc_ind 0 (nc_seq nc_upab (nc_up nc_beta))) r44_F,
     mvp_nred (nfl := mvp_nfl_on) r44_elk nc_eta r44_F,
     match mvp_norm_block_g mvp_nfl_on r44_elk r44_encs nm_source (r44_blk r44_XU) with
     | Some m => Some (m == r44_blk r44_XN) | None => None end,
     mvp_nc_r23 r44_ecert)
    = (true, None, None, None, Some true, false).
  Proof. vm_cast_no_check (@eq_refl _ (true, @None term, @None term, @None term, Some true, false)). Qed.

  Example r44_eta_accepted :
    [r44_EV r44_encs (r44_blk r44_XU); r44_EV [] (r44_blk r44_XU); r44_EV [(r44_F, nc_ind 0 nc_eta)] (r44_blk r44_XU)]
    = [true; false; false].
  Proof. vm_cast_no_check (@eq_refl _ [true; false; false]). Qed.
End ModelNestedPassTests.
