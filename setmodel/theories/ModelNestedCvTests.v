(* Distributed under the terms of the MIT license. *)
(** Run 45 (topic D2): tests of the conversion-aware late check, the
    fifteenth switch [mvp_dx] of [mvp_hkcusxwnoplcitbd_on].

    A late field (a field after the first container occurrence that has
    no occurrence itself) is typed in the source environment.  Up to run
    44 this was done by [mvp_check_app], which compares types literally;
    behind [mvp_dx] a field refused that way is typed by [mvp_infer_cv]
    at the oracle [mvp_late_cv] ([mvp_late_fieldb_d]), the inferred type
    being literally the sort of the field.

    The block [r45_blk s A] is
    [node (n : A) (u : list U) (t : T (S n)) : T (S n)]: the late field
    [t] applies the constructor [S] to [n : A] where [nat] is expected.

    - A1 [A := cva_natalias], a constant with body [nat]: accepted by the
      live gate, refused by the frozen run 44 gate [mvp_env_okb_n_r45a];
    - A0 [A := nat]: accepted by both (the old comparison succeeds);
    - refused neighbours: N1 [A := cva_listalias] (a constant with body
      [list nat]), N2 [A := cva_natax] (a constant without body);
    - N3 [A := cva_natalias1 : Type1]: refused by the frozen gate.  Up to
      run 46 the live gate refused it too, and only because of the result
      index [S n], whose instance check ran at the gate oracle (which
      does not unfold [cva_natalias1], declared at another sort); since
      run 47 that check reads the late oracle (seventeenth switch
      [mvp_rx], see [ModelNestedRxTests.v]) and the live gate accepts N3.
      The expected value of N3 changed from [(false, false)] to
      [(true, false)] in run 47 for that reason.

    The environment has a lifted type ([ubox] of run 30), which the late
    alternatives of the gate ask for ([mvp_s2_preb]).  One statement,
    checked once by a VM cast (about 3 s).  The second half of the file
    tests the entries that steps (c) and (b) add to the late oracle. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests NestedMvpZeta SupportedNestedSpec.

Module ModelNestedCvTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import U := ModelNestedUxTests.ModelNestedUxTests Z C.
  Import U.T.
  Local Open Scope bs_scope.

  (** the nine constants of [cvi_env] on top of the run 30 environment *)
  Definition r45_env := List.app (firstn 9 cvi_env) r30_env.
  Definition r45_E md := (nm_source, InductiveDecl md) :: r45_env.
  Definition r45_blk (s : Sort.t) (A : term) := idx_node_block
    (ncv_argument nm_name s Sort.type0 (nfv_constant A) (idx_arg idx_list_u
      (idx_arg (nfv_recursive 0 [idx_succ (tRel 1)]) (ncv_result [idx_succ (tRel 2)])))).
  Definition r45_A1 := r45_blk Sort.type0 cva_natalias.
  Definition r45_A0 := r45_blk Sort.type0 nmc_nat.
  Definition r45_N1 := r45_blk Sort.type0 (tConst cva_listalias_name []).
  Definition r45_N2 := r45_blk Sort.type0 (tConst cva_natax_name []).
  Definition r45_N3 := r45_blk Sort.type1 (tConst cva_natalias1_name []).
  (** live gate, frozen run 44 gate *)
  Definition r45_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r45_E md), E.mvp_env_okb_n_r45a (orc := up_orc) [] (r45_E md)).
  Example r45_late_cv :
    map r45_V [r45_A1; r45_A0; r45_N1; r45_N2; r45_N3] =
    [(true, false); (true, true); (false, false); (false, false); (true, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, true); (false, false); (false, false); (true, false)]). Qed.

  (** ** Steps (c) and (b): the late oracle [mvp_cv_d2] of [NestedMvpConvD.v]

      The late field of [r45_blk2 e] is [t : T e] for a closed index [e];
      typing [e] compares the type of an axiom with the domain of another.
      Declarations on top of [r45_env]: [idc := fun X : Type0 => X],
      [idax] (an axiom of the same type), [polybox] with an irrelevant
      universe, [pbal := polybox@{Set} nat], [kc : Type2 -> Type0], and
      axioms whose types are given below.

      Accepted by the live gate, refused by the frozen run 44 gate:
      - D1 [S xi], [xi : idc nat]: delta and one beta on the inferred type
        ([mvp_dbn], step (b));
      - D2 [fp x1], [x1 : polybox@{1} (Up nat)], [fp : pbal -> nat]: the
        expected type is unfolded, then [conv_up_Ind] is read from right
        to left ([mvp_cv_upind_r]);
      - D3 [fq x1], [fq : polybox@{Set} nat -> nat]: the same without the
        unfolding;
      - D4 [gk xk], [xk : kc (Up 0 2 nat)],
        [gk : kc (Up 1 2 (Up 0 1 nat)) -> nat]: application congruence;
      - D5 [gk2 xk2]: the same with the stacked lift on the inferred side;
      - D6 [gv xv], [xv : polybox@{Set} (kc (Up 1 2 (Up 0 1 nat)))],
        [gv : polybox@{1} (Up 0 1 (kc (Up 0 2 nat))) -> nat]: the argument
        is converted first, then lifted through the inductive
        ([mvp_cv_upv]).
      Accepted by both: D0 [gk xk2] (the literal comparison succeeds).
      Refused: N4 [S xil], [xil : idc (list nat)]; N5 [S xia],
      [xia : idax nat] (no body); N6 [fq xv]; N7 [gk x1].
      One statement, checked once by a VM cast (about 8 s). *)
  Definition r45_kn_ (s : string) : kername := (MPfile [], s).
  Definition r45_cst_ (s : string) := tConst (r45_kn_ s) [].
  Definition r45_ax_ (s : string) (ty : term) := (r45_kn_ s, ConstantDecl (cva_const ty None)).
  Definition r45_df_ (s : string) (ty b : term) := (r45_kn_ s, ConstantDecl (cva_const ty (Some b))).
  Definition r45_with_var (v : option (list Variance.t)) (m : mutual_inductive_body) : mutual_inductive_body :=
    Build_mutual_inductive_body m.(ind_finite) m.(ind_npars) m.(ind_npars_rec) m.(ind_params) m.(ind_bodies)
      m.(ind_universes) v.
  Definition r45_ut1 : Universe.t := Universe.make LevelExpr.type1.
  Definition r45_pb (u : Universe.t) (a : term) := tInd (mkInd polybox_name 0) [u] [a].
  Definition r45_s0p : sort := subst_instance_sort [nmc_uset] nmc_us.
  Definition r45_s1p : sort := subst_instance_sort [r45_ut1] nmc_us.
  Definition r45_upnat := tUp Sort.type0 Sort.type1 nmc_nat.
  Definition r45_arr (sA : sort) (A : term) := tProd nm_name sA Sort.type0 A nmc_nat.
  Definition r45_app_ (sA : sort) (A : term) (f a : term) := tApp nm_name sA Sort.type0 A nmc_nat f a.
  (* idc := fun X : Type0 => X *)
  Definition r45_idc_ty := tProd nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0).
  Definition r45_idc_app (c a : term) := tApp nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0) c a.
  (* kc : Type2 -> Type0 *)
  Definition r45_kc_ty := tProd nm_name e4_type3 Sort.type1 (tSort e4_type2) (tSort Sort.type0).
  Definition r45_kc_app (a : term) := tApp nm_name e4_type3 Sort.type1 (tSort e4_type2) (tSort Sort.type0) (r45_cst_ "kc") a.
  Definition r45_up02 := tUp Sort.type0 e4_type2 nmc_nat.
  Definition r45_up012 := tUp Sort.type1 e4_type2 (tUp Sort.type0 Sort.type1 nmc_nat).
  Definition r45_lnat := tInd (mkInd nmc_list_name 0) [] [nmc_nat].
  Definition r45_env2 :=
    r45_ax_ "xia" (r45_idc_app (r45_cst_ "idax") nmc_nat) ::
    r45_ax_ "xil" (r45_idc_app (r45_cst_ "idc") r45_lnat) ::
    r45_ax_ "xi" (r45_idc_app (r45_cst_ "idc") nmc_nat) ::
    r45_ax_ "gv" (r45_arr r45_s1p (r45_pb r45_ut1 (tUp Sort.type0 Sort.type1 (r45_kc_app r45_up02)))) ::
    r45_ax_ "xv" (r45_pb nmc_uset (r45_kc_app r45_up012)) ::
    r45_ax_ "gk2" (r45_arr Sort.type0 (r45_kc_app r45_up02)) ::
    r45_ax_ "xk2" (r45_kc_app r45_up012) ::
    r45_ax_ "gk" (r45_arr Sort.type0 (r45_kc_app r45_up012)) ::
    r45_ax_ "xk" (r45_kc_app r45_up02) ::
    r45_ax_ "kc" r45_kc_ty ::
    r45_ax_ "fq" (r45_arr r45_s0p (r45_pb nmc_uset nmc_nat)) ::
    r45_ax_ "fp" (r45_arr r45_s0p (r45_cst_ "pbal")) ::
    r45_ax_ "x1" (r45_pb r45_ut1 r45_upnat) ::
    r45_df_ "pbal" (tSort r45_s0p) (r45_pb nmc_uset nmc_nat) ::
    (polybox_name, InductiveDecl (r45_with_var (Some [Variance.Irrelevant]) (polybox_block UnivConstraintSet.empty))) ::
    r45_ax_ "idax" r45_idc_ty ::
    r45_df_ "idc" r45_idc_ty (tLambda nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) :: r45_env.
  Definition r45_E2 md := (nm_source, InductiveDecl md) :: r45_env2.
  Definition r45_blk2 (e : term) := idx_node_block
    (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat) (idx_arg idx_list_u
      (idx_arg (nfv_recursive 0 [e]) (ncv_result [idx_succ (tRel 2)])))).
  Definition r45_D1 := r45_blk2 (idx_succ (r45_cst_ "xi")).
  Definition r45_N4 := r45_blk2 (idx_succ (r45_cst_ "xil")).
  Definition r45_N5 := r45_blk2 (idx_succ (r45_cst_ "xia")).
  Definition r45_D2 := r45_blk2 (r45_app_ r45_s0p (r45_cst_ "pbal") (r45_cst_ "fp") (r45_cst_ "x1")).
  Definition r45_D3 := r45_blk2 (r45_app_ r45_s0p (r45_pb nmc_uset nmc_nat) (r45_cst_ "fq") (r45_cst_ "x1")).
  Definition r45_D4 := r45_blk2 (r45_app_ Sort.type0 (r45_kc_app r45_up012) (r45_cst_ "gk") (r45_cst_ "xk")).
  Definition r45_D5 := r45_blk2 (r45_app_ Sort.type0 (r45_kc_app r45_up02) (r45_cst_ "gk2") (r45_cst_ "xk2")).
  Definition r45_D6 := r45_blk2 (r45_app_ r45_s1p (r45_pb r45_ut1 (tUp Sort.type0 Sort.type1 (r45_kc_app r45_up02))) (r45_cst_ "gv") (r45_cst_ "xv")).
  Definition r45_D0 := r45_blk2 (r45_app_ Sort.type0 (r45_kc_app r45_up012) (r45_cst_ "gk") (r45_cst_ "xk2")).
  Definition r45_N6 := r45_blk2 (r45_app_ r45_s0p (r45_pb nmc_uset nmc_nat) (r45_cst_ "fq") (r45_cst_ "xv")).
  Definition r45_N7 := r45_blk2 (r45_app_ Sort.type0 (r45_kc_app r45_up012) (r45_cst_ "gk") (r45_cst_ "x1")).
  Definition r45_V2 md := (E.mvp_env_okb_n (orc := up_orc) [] (r45_E2 md), E.mvp_env_okb_n_r45a (orc := up_orc) [] (r45_E2 md)).
  Example r45_late_d2 :
    (map r45_V2 [r45_D1; r45_D2; r45_D3; r45_D4; r45_D5; r45_D6; r45_D0],
     map (fun md => E.mvp_env_okb_n (orc := up_orc) [] (r45_E2 md)) [r45_N4; r45_N5; r45_N6; r45_N7]) =
    ([(true, false); (true, false); (true, false); (true, false); (true, false); (true, false); (true, true)],
     [false; false; false; false]).
  Proof. vm_cast_no_check (@eq_refl _ ([(true, false); (true, false); (true, false); (true, false); (true, false); (true, false); (true, true)],
     [false; false; false; false])). Qed.
  (** The lead check at the late oracle (run 45, same switch [mvp_dx]):
      the index instance of a container occurrence is checked against the
      index telescope of the container up to [mvp_cv_d2] when the former
      oracle refuses.  [r45_lead e] is
      [Tree := leaf | node (v : vec Tree e)] with [vec (A) : nat -> Type0].
      Accepted now, refused by the frozen gate: L1 [e := xi],
      [xi : idc nat].  Accepted by both: L0 [e := 0].  Refused: [xil]
      ([idc (list nat)]) and [xia] ([idax nat], no body). *)
  Definition r45_env3 := List.app (firstn 1 cvl_env) r45_env2.
  Definition r45_E3 md := (nm_source, InductiveDecl md) :: r45_env3.
  Definition r45_lead (e : term) := allv_tree
    (idx_arg (nfv_constant (tInd (mkInd cvl_vec 0) [] [nrs_tree; e])) (ncv_result [])).
  Definition r45_V3 md := (E.mvp_env_okb_n (orc := up_orc) [] (r45_E3 md), E.mvp_env_okb_n_r45a (orc := up_orc) [] (r45_E3 md)).
  Example r45_lead_d2 :
    map r45_V3 [r45_lead (r45_cst_ "xi"); r45_lead idx_zero; r45_lead (r45_cst_ "xil"); r45_lead (r45_cst_ "xia")] =
    [(true, false); (true, true); (false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, true); (false, false); (false, false)]). Qed.
  (** Open key arguments at the late oracle (run 45, step (d), same
      switch [mvp_dx]): a key argument that mentions a captured variable
      and is refused by [mvp_clamn_arg_ib] is checked by
      [mvp_open_arg_db], the run 35 check [mvp_open_arg_ib] at the oracle
      [mvp_copy_dv] ([mvp_cv_d2], which now ends with the entry
      [mvp_cv_upw]: an instance lift whose arguments are lifted
      accordingly, [I@{u} (Up s s' a)] against [I@{u'} (Up s s3 a)]).
      [r45_oblk sX X F] is [T := leaf | node (n : X) (c : F n)] and the
      containers are [cbA (x : polybox@{Set} nat) (B : Type1)] and
      [cbW (x : polybox@{2} (Up 0 2 nat)) (B : Type1)]; the key is
      [up_pair (cb n (Up nat)) T], so [n] is checked against the type of
      [x].  Accepted now, refused by the frozen gate: O1
      ([n : polybox@{1} (Up 0 1 nat)] in [cbA], the reversed lift of step
      (c)) and O2 (the same [n] in [cbW], the new entry).  Accepted by
      both: O0 ([n : polybox@{Set} nat] in [cbA]).  Refused: M1 and M2
      ([n : polybox@{1} (Up 0 1 (list nat))] in [cbW], [cbA]) and M3
      ([n : Up nat] in [cbW]). *)
  Definition r45_ut2 : Universe.t := match e4_type2 with sType u => u | _ => r45_ut1 end.
  Definition r45_s2p : sort := subst_instance_sort [r45_ut2] nmc_us.
  Definition r45_cb_block (nm : kername) (s : sort) (ty : term) := nested_declaration_block nm Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := s; nb_type := ty |}; up_param]
    [{| nbv_name := "cb"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkc", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 0))
          (ncv_result [tRel 2; tRel 1]))] |}] [].
  Definition r45_cbA_name := r45_kn_ "cbA".
  Definition r45_cbW_name := r45_kn_ "cbW".
  Definition r45_env4 :=
    (r45_cbW_name, InductiveDecl (r45_cb_block r45_cbW_name r45_s2p (r45_pb r45_ut2 (tUp Sort.type0 r45_s2p nmc_nat)))) ::
    (r45_cbA_name, InductiveDecl (r45_cb_block r45_cbA_name r45_s0p (r45_pb nmc_uset nmc_nat))) :: r45_env2.
  Definition r45_E4 md := (nm_source, InductiveDecl md) :: r45_env4.
  Definition r45_cb (nm : kername) x a := tInd (mkInd nm 0) [] [x; a].
  Definition r45_oblk (sX : sort) (X : term) (F : term -> term) := nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result []);
          ("node", ncv_argument nm_name sX Sort.type1 (nfv_constant X)
             (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (F (tRel 0))) (ncv_result [])))] |}] [].
  Definition r45_okey (nm : kername) := fun n => up_pair (r45_cb nm n up_nat) r32_tree.
  Definition r45_X1 := r45_pb r45_ut1 r45_upnat.
  Definition r45_XL := r45_pb r45_ut1 (tUp Sort.type0 Sort.type1 r45_lnat).
  Definition r45_O1 := r45_oblk r45_s1p r45_X1 (r45_okey r45_cbA_name).
  Definition r45_O2 := r45_oblk r45_s1p r45_X1 (r45_okey r45_cbW_name).
  Definition r45_O0 := r45_oblk r45_s0p (r45_pb nmc_uset nmc_nat) (r45_okey r45_cbA_name).
  Definition r45_M1 := r45_oblk r45_s1p r45_XL (r45_okey r45_cbW_name).
  Definition r45_M2 := r45_oblk r45_s1p r45_XL (r45_okey r45_cbA_name).
  Definition r45_M3 := r45_oblk Sort.type1 up_nat (r45_okey r45_cbW_name).
  Definition r45_V4 md := (E.mvp_env_okb_n (orc := up_orc) [] (r45_E4 md), E.mvp_env_okb_n_r45a (orc := up_orc) [] (r45_E4 md)).
  Example r45_open_d2 :
    (map r45_V4 [r45_O1; r45_O2; r45_O0],
     map (fun md => E.mvp_env_okb_n (orc := up_orc) [] (r45_E4 md)) [r45_M1; r45_M2; r45_M3]) =
    ([(true, false); (true, false); (true, true)], [false; false; false]).
  Proof. vm_cast_no_check (@eq_refl _ ([(true, false); (true, false); (true, true)], [false; false; false])). Qed.
End ModelNestedCvTests.
