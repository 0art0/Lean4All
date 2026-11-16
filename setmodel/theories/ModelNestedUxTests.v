(* Distributed under the terms of the MIT license. *)
(** Run 29 (coordinator ruling 1, S3): tests of the fourth alternative
    [mvp_nested_fu_okb] of [mvp_env_okb_n] (switch [mvp_ux] of
    [mvp_hkcux_on]): an inner occurrence whose container arguments are
    block-free, possibly open in the enclosing λ.  The blocks are the run
    27 one-family blocks [r27_C3_blk F] with node field [F]:

    - B1 [sigT nat (λk. prod (T k) (ctxbox (λ_. nat) k))];
    - B2 the swapped product [prod (ctxbox (λ_. nat) k) (T k)];
    - B4 the closed index [prod (T 0) (ctxbox (λ_. nat) k)].

    The live gate accepts them; the frozen run 27 gate
    [mvp_env_okb_n_r27] and the run 27 arm [mvp_nested_fc_okb] (switch
    off) refuse them.  Refused neighbours: N3 a function type sibling
    (not a container argument), N5 the sibling under a second binder
    through [pbox] with a captured variable, N6 a block occurrence
    inside the block-free position.  For N6 only the new arm is
    evaluated: the earlier gate already takes about 20 s to refuse this
    block (measured, run 29), and the live gate is the earlier
    alternatives followed by the new arm.

    The tests live in their own file so that the compile time of
    [ModelNestedEnvTests] stays comparable with its baseline; each
    statement is checked once, by a VM cast. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpNorm NestedMvpNormPass NestedMvpStripPass ModelNestedGenv ModelNestedEnv
  ModelNestedEnvTests SupportedNestedSpec.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The old recogniser only narrows the widened one (not used by the
    proofs; kept here so that [NestedMvpIContainer] compiles as fast as
    before). *)
Lemma mvp_inner_occ_u_of Σ kn a : mvp_inner_occ Σ kn a = true -> mvp_inner_occ_u Σ kn a = true.
Proof.
  enough (H : forall a, (mvp_inner_occ Σ kn a = true -> mvp_inner_occ_u Σ kn a = true) /\
    forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_inner_occ Σ kn b = true -> mvp_inner_occ_u Σ kn b = true)
    by exact (proj1 (H a)).
  clear a. induction a using term_forall_list_ind.
  all: split; [|intros na0 sA0 sS0 A0 B0 b0 e; try discriminate].
  all: try (injection e; intros; subst; tauto).
  all: try discriminate.
  cbn [mvp_inner_occ mvp_inner_occ_u].
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h1 h2] h3]. rewrite h1 h3 andb_true_r /=.
  apply forallb_forall => x hx. move: (proj1 (forallb_forall _ _) h2 x hx).
  have [IH1 IH2] : (mvp_inner_occ Σ kn x = true -> mvp_inner_occ_u Σ kn x = true) /\
    forall na sA sS A B b, x = tLambda na sA sS A B b -> mvp_inner_occ Σ kn b = true -> mvp_inner_occ_u Σ kn b = true.
  { clear -X hx. induction X; [destruct hx|destruct hx; [subst; assumption|auto]]. }
  move=> /orP [h|/orP [h|h]].
  - by rewrite h !orb_true_r.
  - by rewrite (IH1 h) !orb_true_r.
  - destruct x; try discriminate. move: h => /andP [/andP [ha hc] ht].
    by rewrite ha hc (IH2 _ _ _ _ _ _ eq_refl ht) /= !orb_true_r.
Qed.

Lemma mvp_lam_inner_occ_u_of Σ kn a : mvp_lam_inner_occ Σ kn a = true -> mvp_lam_inner_occ_u Σ kn a = true.
Proof. destruct a; try discriminate. cbn. move=> /andP [h1 h2]. by rewrite h1 (mvp_inner_occ_u_of _ _ _ h2). Qed.

Lemma mvp_inner_x_u_of Σ kn a : mvp_inner_x Σ kn a = true -> mvp_inner_x_u Σ kn a = true.
Proof.
  rewrite /mvp_inner_x /mvp_inner_x_u. move=> /orP [h|h].
  - by rewrite (mvp_inner_occ_u_of _ _ _ h).
  - by rewrite (mvp_lam_inner_occ_u_of _ _ _ h) orb_true_r.
Qed.

Module ModelNestedUxTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import T := ModelNestedEnvTests.ModelNestedEnvTests Z C.
  Local Open Scope bs_scope.

  Definition r29_env := (r12_sig_name, InductiveDecl r12_sig_block) :: (r12_prod_name, InductiveDecl r12_prod_block) ::
    (ctxbox_name, InductiveDecl ctxbox_block) :: pbox_env.
  Definition r29_cb n := tInd (mkInd ctxbox_name 0) [] [r9_lam nmc_nat; n].
  Definition r29_E md := (nm_source, InductiveDecl md) :: r29_env.
  (** live gate, frozen run 27 gate *)
  Definition r29_V md := (E.mvp_env_okb_n [] (r29_E md), E.mvp_env_okb_n_r27 [] (r29_E md)).
  Definition r29_B1 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at (tRel 0)) (r29_cb (tRel 0))))).
  Definition r29_B2 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (r29_cb (tRel 0)) (kidx_at (tRel 0))))).
  Definition r29_B4 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at idx_zero) (r29_cb (tRel 0))))).
  Definition r29_N3 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at (tRel 0))
    (tProd nm_name r12_t0 r12_t0 (kidx_at (tRel 0)) nmc_nat)))).
  Definition r29_N5 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (kidx_pbox (r9_lam (r12_prodt (kidx_at (tRel 0)) (r29_cb (tRel 1))))))).
  Definition r29_N6 := r27_C3_blk (r12_sigt nmc_nat (r12_lam (r12_prodt (kidx_at (tRel 0)) (r29_cb (kidx_at (tRel 0)))))).

  Example r29_S3_accepted : map r29_V [r29_B1; r29_B2; r29_B4] = [(true, false); (true, false); (true, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, false); (true, false)]). Qed.

  (** Switch off: the run 27 arm (the same arm at [mvp_hkcx_on]) refuses. *)
  Example r29_S3_switch_off : map (E.mvp_nested_fc_okb [] r29_env nm_source) [r29_B1; r29_B2; r29_B4] = [false; false; false].
  Proof. vm_cast_no_check (@eq_refl _ [false; false; false]). Qed.

  Example r29_S3_neighbours_refused :
    map r29_V [r29_N3; r29_N5] = [(false, false); (false, false)]
    /\ E.mvp_nested_fu_okb [] r29_env nm_source r29_N6 = false.
  Proof.
    split.
    - vm_cast_no_check (@eq_refl _ [(false, false); (false, false)]).
    - vm_cast_no_check (@eq_refl _ false).
  Qed.
  (** Run 30 (S2): a container argument that is a lifted direct occurrence
      of the block, [up_pair (tUp Set Type1 nat) (tUp Set Type1 U)] with
      [U : Set] a body of the block.  The copy of the container has the field
      [U] itself (the body of the lift) at the sort [Set].
      [r30_blk_s s F] is
      [Tree : s := leaf | node (c : F) with U : Set := mku | su (u : U)]. *)
  Definition r30_blk_s (s : Sort.t) (F : term) := nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", ncv_argument nm_name s s (nfv_constant F) (ncv_result []))] |}; k1_u_view] [].
  Definition r30_blk := r30_blk_s Sort.type1.
  (** [ubox (A : Set) : Type1 := mkub (a : tUp Set Type1 A)]: the lift is in
      the container; [up_pair2 (A : Type2) : Type2 := mkp2 (a : A)]. *)
  Definition r30_ubox_name : kername := (MPfile [], "ubox").
  Definition r30_ubox_block := nested_declaration_block r30_ubox_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}]
    [{| nbv_name := "ubox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkub", ncv_argument nm_name Sort.type1 Sort.type1
          (nfv_constant (tUp Sort.type0 Sort.type1 (tRel 0))) (ncv_result [tRel 1]))] |}] [].
  Definition r30_pair2_name : kername := (MPfile [], "up_pair2").
  Definition r30_pair2_block := nested_declaration_block r30_pair2_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.super e4_type2; nb_type := tSort e4_type2 |}]
    [{| nbv_name := "up_pair2"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type2;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkp2", ncv_argument nm_name e4_type2 e4_type2 (nfv_constant (tRel 0)) (ncv_result [tRel 1]))] |}] [].
  Definition r30_env := (r30_pair2_name, InductiveDecl r30_pair2_block) :: (r30_ubox_name, InductiveDecl r30_ubox_block) :: up_env.
  Definition r30_E md := (nm_source, InductiveDecl md) :: r30_env.
  (** live gate, frozen run 29 gate, frozen run 27 gate *)
  Definition r30_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r30_E md), E.mvp_env_okb_n_r29 (orc := up_orc) [] (r30_E md),
    E.mvp_env_okb_n_r27 (orc := up_orc) [] (r30_E md)).
  Definition r30_tree := tInd (mkInd nm_source 0) [] [].
  (** the lifted occurrence alone, under a second container, twice, and
      next to a plain direct occurrence *)
  Definition r30_A0 := r30_blk (up_pair up_nat (k1_up k1_u)).
  Definition r30_A1 := r30_blk (up_pair up_nat (up_pair up_nat (k1_up k1_u))).
  Definition r30_A4 := r30_blk (up_pair (k1_up k1_u) (k1_up k1_u)).
  Definition r30_A5 := r30_blk (up_pair (k1_up k1_u) r30_tree).
  (** the lift in the container only; stacked lifts; one lift over two levels *)
  Definition r30_B0 := r30_blk (tInd (mkInd r30_ubox_name 0) [] [k1_u]).
  Definition r30_B1 := r30_blk_s e4_type2 (tInd (mkInd r30_pair2_name 0) [] [tUp Sort.type1 e4_type2 (k1_up k1_u)]).
  Definition r30_B2 := r30_blk_s e4_type2 (tInd (mkInd r30_pair2_name 0) [] [tUp Sort.type0 e4_type2 k1_u]).

  Example r30_S2_accepted : map r30_V [r30_A0; r30_A1; r30_A4; r30_A5; r30_B0; r30_B1; r30_B2] =
    [(true, false, false); (true, false, false); (true, false, false); (true, false, false);
     (true, false, false); (true, false, false); (true, false, false)].
  Proof.
    vm_cast_no_check (@eq_refl _ [(true, false, false); (true, false, false); (true, false, false); (true, false, false);
      (true, false, false); (true, false, false); (true, false, false)]).
  Qed.

  (** Switch off: the run 29 arm (the same arm at [mvp_hkcux_on]) refuses. *)
  Example r30_S2_switch_off : map (E.mvp_nested_fu_okb (orc := up_orc) [] r30_env nm_source)
    [r30_A0; r30_A1; r30_A4; r30_A5; r30_B0; r30_B1; r30_B2] = [false; false; false; false; false; false; false].
  Proof. vm_cast_no_check (@eq_refl _ [false; false; false; false; false; false; false]). Qed.

  (** Refused neighbours: the body of the lift is not a direct occurrence
      ([list U]); the target sort of the lift is not the sort of the container
      field ([Set], and [Type2] for a parameter at [Type1]); the source sort
      of the lift is not the sort of [U] ([Prop], [Type1]); a lift refused by
      the oracle inside a stack. *)
  Definition r30_N1 := r30_blk (up_pair up_nat (k1_up (k1_list k1_u))).
  Definition r30_N2 := r30_blk (up_pair up_nat (tUp Sort.type0 Sort.type0 k1_u)).
  Definition r30_N3 := r30_blk (up_pair up_nat (tUp Sort.type1 e4_type2 (k1_up k1_u))).
  Definition r30_N4 := r30_blk (up_pair up_nat (tUp Sort.sProp Sort.type1 k1_u)).
  Definition r30_N5 := r30_blk (up_pair up_nat (tUp Sort.type1 Sort.type1 k1_u)).
  Definition r30_N6 := r30_blk (up_pair up_nat (tUp Sort.type0 Sort.type1 (tUp Sort.type1 Sort.type0 k1_u))).

  (** Run 39: [r30_N1] (a lift of the nested occurrence [list U]) is
      accepted by the live gate since D1 and refused by the frozen run 36
      gate, see [r39_up_copy_accepted] and [r39_up_copy_frozen]. *)
  Example r30_S2_neighbours_refused :
    map (fun md => E.mvp_env_okb_n (orc := up_orc) [] (r30_E md)) [r30_N2; r30_N3; r30_N4; r30_N5; r30_N6] =
    [false; false; false; false; false].
  Proof. vm_cast_no_check (@eq_refl _ [false; false; false; false; false]). Qed.

  (** The syntactic pretest of the arm ([mvp_s2_preb]): it holds as soon as
      a lift occurs in the block or in the environment, and fails on the
      run 29 neighbours, whose refusal does not pay for the run 30 arm. *)
  Example r30_S2_pretest :
    (mvp_s2_preb r30_env r30_A0, mvp_s2_preb r30_env r30_B0, mvp_s2_preb up_env r30_A0,
     mvp_s2_preb r29_env r29_N3, mvp_s2_preb r29_env r29_N5) = (true, true, true, false, false).
  Proof. vm_cast_no_check (@eq_refl _ (true, true, true, false, false)). Qed.

  (** Run 32 (D4): capture binders compared up to the binder name.  The
      block is [kidx_cap_two_block] with its two captured arguments named
      differently: [node (n m : nat) (l : list (T n)) (l' : list (T m)) :
      T (S m)].  The two occurrences of the key [list (T _)] capture [n] and
      [m]; the run 31 comparison [mvp_binder_eqb] also compares the binder
      names and refuses, the run 32 one ([mvp_binder_eqwb], behind the
      switch [mvp_wx], sixth alternative of the gate) compares the
      relevance, the sort and the type only. *)
  Definition r32_nm s := {| binder_name := nNamed s; binder_relevance := Relevant |}.
  Definition r32_nmi s := {| binder_name := nNamed s; binder_relevance := Irrelevant |}.
  Definition r32_arg na := ncv_argument na Sort.type0 Sort.type0.
  Definition r32_D4_blk na1 na2 T2 :=
    kidx_block (r32_arg na1 (nfv_constant nmc_nat) (r32_arg na2 (nfv_constant T2)
      (idx_arg (kidx_list (kidx_at (tRel 1))) (idx_arg (kidx_list (kidx_at (tRel 1)))
        (ncv_result [idx_succ (tRel 2)]))))).
  Definition r32_E md := (nm_source, InductiveDecl md) :: r30_env.
  (** (live gate, run 31 gate). *)
  Definition r32_V md :=
    (E.mvp_env_okb_n (orc := up_orc) [] (r32_E md), E.mvp_env_okb_n_r31 (orc := up_orc) [] (r32_E md)).
  Definition r32_D4_A := r32_D4_blk (r32_nm "n") (r32_nm "m") nmc_nat.
  (** Same names: already accepted by the run 31 gate. *)
  Definition r32_D4_same := r32_D4_blk (r32_nm "n") (r32_nm "n") nmc_nat.
  (** Neighbours: the second binder differs by its relevance, or by its type. *)
  Definition r32_D4_N1 := r32_D4_blk (r32_nm "n") (r32_nmi "m") nmc_nat.
  Definition r32_D4_N2 :=
    r32_D4_blk (r32_nm "n") (r32_nm "m") (tInd (mkInd nmc_list_name 0) [] [nmc_nat]).

  Example r32_D4_accepted :
    map r32_V [r32_D4_A; r32_D4_same] = [(true, false); (true, true)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, true)]). Qed.

  Example r32_D4_neighbours_refused :
    map r32_V [r32_D4_N1; r32_D4_N2] = [(false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(false, false); (false, false)]). Qed.

  (** The check itself, at the run 32 and at the run 30 flag instances. *)
  Example r32_D4_caps :
    map (fun md =>
      (mvp_caps_okb (hxf := mvp_hkcusxw_on) r30_env nm_source (mvp_target_name r30_env nm_source) md,
       mvp_caps_okb (hxf := mvp_hkcusx_on) r30_env nm_source (mvp_target_name r30_env nm_source) md))
      [r32_D4_A; r32_D4_same; r32_D4_N1; r32_D4_N2] =
    [(true, false); (true, true); (false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, true); (false, false); (false, false)]). Qed.

  (** The run 32 alternative sits behind the same syntactic pretest as the
      run 30 one: without a lift in the block or in the environment (and
      with an empty table) it is not tried. *)
  Example r32_D4_pretest :
    (mvp_s2_preb r30_env r32_D4_A, mvp_s2_preb up_env r32_D4_A,
     E.mvp_env_okb_n (orc := up_orc) [] ((nm_source, InductiveDecl r32_D4_A) :: up_env)) =
    (true, false, false).
  Proof. vm_cast_no_check (@eq_refl _ (true, false, false)). Qed.
  (** Run 32, item 2 (N4): the capture telescope and the key-index clause
      checked with the lift-aware level test [mvp_levels_wb] and the
      application-aware inference at the polymorphic instance oracle.
      [ibox (A B : Type1) : A -> Type1 := mkib (a : A) (b : B) : ibox A B a]
      is an indexed container, [cbox (x : Up nat) (A : Type1) : Type1 :=
      mkc (a : A)] a container with a parameter of a lifted type; the block
      is [T : Type1 := leaf | node (n : X) (c : F n)]. *)
  Definition r32_ibox_name : kername := (MPfile [], "ibox").
  Definition r32_ibox_block := nested_declaration_block r32_ibox_name Monomorphic_ctx [up_param; up_param]
    [{| nbv_name := "ibox"; nbv_captures := [];
        nbv_indices := [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tRel 1 |}]; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkib", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 1))
          (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 1)) (ncv_result [tRel 3; tRel 2; tRel 1])))] |}] [].
  Definition r32_ibox a b i := tInd (mkInd r32_ibox_name 0) [] [a; b; i].
  Definition r32_cbox_name : kername := (MPfile [], "cbox").
  Definition r32_cbox_block := nested_declaration_block r32_cbox_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := up_nat |}; up_param]
    [{| nbv_name := "cbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkc", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 0))
          (ncv_result [tRel 2; tRel 1]))] |}] [].
  Definition r32_cbox x a := tInd (mkInd r32_cbox_name 0) [] [x; a].
  Definition r32_env :=
    (r32_cbox_name, InductiveDecl r32_cbox_block) :: (r32_ibox_name, InductiveDecl r32_ibox_block) :: r30_env.
  Definition r32_tree := tInd (mkInd nm_source 0) [] [].
  Definition r32_N4_blk (X : term) (F : term -> term) := nested_declaration_block nm_source Monomorphic_ctx []
    [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("leaf", ncv_result []);
          ("node", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant X)
             (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (F (tRel 0))) (ncv_result [])))] |}] [].
  Definition r32_E4 md := (nm_source, InductiveDecl md) :: r32_env.
  Definition r32_V4 md :=
    (E.mvp_env_okb_n (orc := up_orc) [] (r32_E4 md), E.mvp_env_okb_n_r31 (orc := up_orc) [] (r32_E4 md)).
  (** [node (n : Up nat) (c : cbox n T)]: the capture [n : Up nat] (N4,
      telescope); [node (n : Up nat) (c : ibox (Up nat) T n)]: the key index
      of type [Up nat] (N4, key-index clause); a control without either. *)
  Definition r32_N4_a := r32_N4_blk up_nat (fun n => r32_cbox n r32_tree).
  Definition r32_N4_b := r32_N4_blk up_nat (fun n => r32_ibox up_nat r32_tree n).
  Definition r32_N4_c := r32_N4_blk up_nat (fun n => up_pair r32_tree up_nat).
  (** neighbours: a capture of the wrong type ([nat] where [Up nat] is
      expected), and the block at the index type of the container *)
  Definition r32_N4_N1 := r32_N4_blk nmc_nat (fun n => r32_cbox n r32_tree).
  Definition r32_N4_N2 := r32_N4_blk up_nat (fun n => r32_ibox r32_tree up_nat n).

  Example r32_N4_accepted :
    map r32_V4 [r32_N4_a; r32_N4_b; r32_N4_c] = [(true, false); (true, false); (true, true)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, false); (true, true)]). Qed.

  Example r32_N4_neighbours_refused :
    map r32_V4 [r32_N4_N1; r32_N4_N2] = [(false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(false, false); (false, false)]). Qed.

  (** Per key: the capture telescope (run 32, old) and the key-index clause
      (run 32, old). *)
  Definition r32_N4_parts (o : NestedMvpInfer.mvp_orc) (hx : mvp_hxf) (md : mutual_inductive_body) :=
    let tg := mvp_target_name r32_env nm_source in
    map (fun k : mvp_key =>
      match mvp_container r32_env k with
      | None => []
      | Some cmd =>
        let caps := mvp_key_caps r32_env nm_source tg md k in
        let ue := Some (NestedMvpInfer.mvp_levels md cmd) in
        [mvp_cap_tel_wb ue r32_env true caps; mvp_cap_telescope_okb ue r32_env caps;
         NestedMvpCvLead.mvp_copy_indices_wb true (NestedMvpCvLead.mvp_copy_cv r32_env) ue r32_env k cmd;
         NestedMvpCvLead.mvp_copy_indices_cvb (NestedMvpCvLead.mvp_copy_cv r32_env) ue r32_env k cmd]
      end) (mvp_keys r32_env nm_source tg md).
  Example r32_N4_parts_ok :
    map (r32_N4_parts (NestedMvpInfer.mvp_orc_fas up_orc) mvp_hkcusxw_on) [r32_N4_a; r32_N4_b] = [[[true; false; true; true]]; [[true; true; true; false]]].
  Proof. vm_cast_no_check (@eq_refl _ [[[true; false; true; true]]; [[true; true; true; false]]]). Qed.

  (** Run 32, item 3 (N1).  No check changed: the level set [mvp_levels]
      reads [ind_type] and [cstr_type], and the certified pass
      [mvp_norm_block] rebuilds every [cstr_type] from the normalized
      arguments ([mvp_ctor_type]), so the levels brought in by a
      delta-unfolding are in the level set of its output.  The run 31 "54
      against 48 levels" was measured on a block whose arguments were
      normalized by hand and whose [cstr_type]s were left stale; such a block
      is not [on_inductive].  [r32_N1_step md0 md]: the constructor types of
      [md0] are the ones rebuilt from the arguments of [md].  True for a
      declared block and for the output of the pass; false (the refused
      neighbour) for the stale combination. *)
  Definition r32_N1_step (md0 md : mutual_inductive_body) : bool :=
    forallb (fun x => x) (mapi (fun i bb => forallb2 (fun c0 c =>
      c0.(cstr_type) == NestedMvpNormPass.mvp_ctor_type nm_source md i bb.2 c.(cstr_args) c.(cstr_indices))
      bb.1.(ind_ctors) bb.2.(ind_ctors)) (combine md0.(ind_bodies) md.(ind_bodies))).
  Example r32_N1_in_step :
    match mvp_norm_block (mvp_norm_lk nn_env nm_source (nn_block nn_field)) nn_ncs nm_source (nn_block nn_field) with
    | Some md' => (r32_N1_step (nn_block nn_field) (nn_block nn_field), r32_N1_step md' md',
                   r32_N1_step (nn_block nn_field) md')
    | None => (false, false, true) end = (true, true, false).
  Proof. vm_cast_no_check (@eq_refl _ (true, true, false)). Qed.

  (** Run 33, item 2 (N4 at the argument side): the type of a dependent
      container parameter, instantiated at the earlier key arguments, checked
      with the lift-aware level test and the application-aware inference
      ([mvp_dtype_wb], behind [mvp_nx]).  [dbox (A : Type1) (x : A) (B :
      Type1) : Type1 := mkd (b : B)] has the dependent parameter [x : A]; the
      block is [T : Type1 := leaf | node (n : X) (c : F n)]. *)
  Definition r33_dbox_name : kername := (MPfile [], "dbox").
  Definition r33_dbox_block := nested_declaration_block r33_dbox_name Monomorphic_ctx
    [up_param; {| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tRel 0 |}; up_param]
    [{| nbv_name := "dbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkd", ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant (tRel 0))
          (ncv_result [tRel 3; tRel 2; tRel 1]))] |}] [].
  Definition r33_dbox a x b := tInd (mkInd r33_dbox_name 0) [] [a; x; b].
  Definition r33_env := (r33_dbox_name, InductiveDecl r33_dbox_block) :: r32_env.
  Definition r33_E md := (nm_source, InductiveDecl md) :: r33_env.
  (** (live gate, run 32 gate). *)
  Definition r33_V md :=
    (E.mvp_env_okb_n (orc := up_orc) [] (r33_E md), E.mvp_env_okb_n_r32 (orc := up_orc) [] (r33_E md)).
  (** [node (n : Up nat) (c : dbox (Up nat) n T)]: the second parameter has
      the instantiated type [Up nat]; a control accepted by the run 32 gate. *)
  Definition r33_N4_a := r32_N4_blk up_nat (fun n => r33_dbox up_nat n r32_tree).
  Definition r33_N4_c := r32_N4_blk up_nat (fun n => r32_cbox n r32_tree).
  (** neighbours: a capture of the wrong type ([n : nat] where [Up nat] is
      expected); the first argument mentions the block and occurs in the
      type of the second parameter (with [n : Up nat], and with [n : T]). *)
  Definition r33_N4_N1 := r32_N4_blk nmc_nat (fun n => r33_dbox up_nat n r32_tree).
  Definition r33_N4_N2 := r32_N4_blk up_nat (fun n => r33_dbox r32_tree n r32_tree).
  Definition r33_N4_N3 := r32_N4_blk r32_tree (fun n => r33_dbox r32_tree n r32_tree).

  Example r33_N4_accepted :
    (E.mvp_env_okb_n_r32 (orc := up_orc) [] r33_env, map r33_V [r33_N4_a; r33_N4_c]) =
    (true, [(true, false); (true, true)]).
  Proof. vm_cast_no_check (@eq_refl _ (true, [(true, false); (true, true)])). Qed.

  Example r33_N4_neighbours_refused :
    map r33_V [r33_N4_N1; r33_N4_N2; r33_N4_N3] = [(false, false); (false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(false, false); (false, false); (false, false)]). Qed.

  (** Per key: the non-dependent and the dependent argument check, at the
      run 33 and at the run 32 flag instances. *)
  Definition r33_N4_parts (hx : mvp_hxf) (md : mutual_inductive_body) :=
    let tg := mvp_target_name r33_env nm_source in
    map (fun k : mvp_key =>
      match mvp_container r33_env k with
      | None => []
      | Some cmd =>
        let caps := mvp_key_caps r33_env nm_source tg md k in
        let ue := Some (NestedMvpInfer.mvp_levels md cmd) in
        [mvp_args_r11_capb (orc := NestedMvpInfer.mvp_orc_fas up_orc) (hxf := hx) ue r33_env tg md nm_source caps k cmd;
         mvp_dargs_capb (orc := NestedMvpInfer.mvp_orc_fas up_orc) (hxf := hx) ue r33_env tg md nm_source caps k cmd]
      end) (mvp_keys (hxf := hx) r33_env nm_source tg md).
  Example r33_N4_parts_ok :
    map (fun md => (r33_N4_parts mvp_hkcusxwn_on md, r33_N4_parts mvp_hkcusxw_on md)) [r33_N4_a; r33_N4_N1] =
    [([[false; true]], [[false; false]]); ([[false; false]], [[false; false]])].
  Proof.
    vm_cast_no_check (@eq_refl _ [([[false; true]], [[false; false]]); ([[false; false]], [[false; false]])]).
  Qed.
  (** Run 35 (item 2): the lifted direct occurrence with index arguments
      (switch [mvp_ox] of [mvp_hkcusxwno_on], leaf [mvp_clam0_ib]).  The
      block is [Tree : s := leaf | node (c : F) with W : nat -> Set := mkw :
      W 0] ([r35_blk_c]: [node (n : nat) (c : F)]), in the run 30
      environment with the constant [idx_fn : nat -> nat].

      - controls, accepted by the frozen run 34 gate (index arguments in
        the fragment of the run 30 leaf): B0 [up_pair (Up nat) (Up (W 0))],
        B1 [up_pair (Up nat) (Up (W n))];
      - accepted by the live gate, refused by the run 34 gate: A0
        [Up (W (idx_fn 0))] (the index is an application), A1
        [Up (W (idx_fn n))] (over a capture), A2 stacked lifts in
        [up_pair2] at [Type2], A3 two lifted occurrences in one key;
      - refused neighbours: N1 an ill-typed index ([idx_fn nat]), N2 a
        wrong annotation on the application, N3 an index mentioning the
        block, N4 a missing index, N5 one index too many, N6 a lift from
        the wrong sort. *)
  Definition r35_env := (idx_fn_name, ConstantDecl idx_fn_decl) :: r30_env.
  Definition r35_E md := (nm_source, InductiveDecl md) :: r35_env.
  Definition r35_w_view :=
   {| nbv_name := "W"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
      nbv_elimination := IntoAny; nbv_relevance := Relevant;
      nbv_constructors := [("mkw", ncv_result [idx_zero])] |}.
  Definition r35_blk_s (s : Sort.t) (F : term) := nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", ncv_argument nm_name s s (nfv_constant F) (ncv_result []))] |}; r35_w_view] [].
  Definition r35_blk := r35_blk_s Sort.type1.
  (** [node (n : nat) (c : F n)] *)
  Definition r35_blk_c (F : term) := nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []);
         ("node", ncv_argument nm_name Sort.type0 Sort.type1 (nfv_constant nmc_nat)
            (ncv_argument nm_name Sort.type1 Sort.type1 (nfv_constant F) (ncv_result [])))] |}; r35_w_view] [].
  Definition r35_w i := tInd (mkInd nm_source 1) [] [i].
  (** (live gate, frozen run 34 gate) *)
  Definition r35_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r35_E md), E.mvp_env_okb_n_r34 (orc := up_orc) [] (r35_E md)).
  Definition r35_B0 := r35_blk (up_pair up_nat (k1_up (r35_w idx_zero))).
  Definition r35_B1 := r35_blk_c (up_pair up_nat (k1_up (r35_w (tRel 0)))).
  Definition r35_A0 := r35_blk (up_pair up_nat (k1_up (r35_w (idx_fn_app idx_zero)))).
  Definition r35_A1 := r35_blk_c (up_pair up_nat (k1_up (r35_w (idx_fn_app (tRel 0))))).
  Definition r35_A2 := r35_blk_s e4_type2 (tInd (mkInd r30_pair2_name 0) [] [tUp Sort.type1 e4_type2 (k1_up (r35_w (idx_fn_app (idx_succ idx_zero))))]).
  Definition r35_A3 := r35_blk (up_pair (k1_up (r35_w (idx_fn_app idx_zero))) (k1_up (r35_w idx_zero))).
  Definition r35_N1 := r35_blk (up_pair up_nat (k1_up (r35_w (idx_fn_app nmc_nat)))).
  Definition r35_N2 := r35_blk (up_pair up_nat (k1_up (r35_w (tApp nm_name Sort.type1 Sort.type0 nmc_nat nmc_nat (tConst idx_fn_name []) idx_zero)))).
  Definition r35_N3 := r35_blk (up_pair up_nat (k1_up (r35_w (idx_fn_app (tInd (mkInd nm_source 0) [] []))))).
  Definition r35_N4 := r35_blk (up_pair up_nat (k1_up (tInd (mkInd nm_source 1) [] []))).
  Definition r35_N5 := r35_blk (up_pair up_nat (k1_up (tInd (mkInd nm_source 1) [] [idx_fn_app idx_zero; idx_zero]))).
  Definition r35_N6 := r35_blk (up_pair up_nat (tUp Sort.type1 Sort.type1 (r35_w (idx_fn_app idx_zero)))).

  Example r35_S2_index_accepted :
    (E.mvp_env_okb_n_r34 (orc := up_orc) [] r35_env, map r35_V [r35_B0; r35_B1],
     map r35_V [r35_A0; r35_A1; r35_A2; r35_A3]) =
    (true, [(true, true); (true, true)], [(true, false); (true, false); (true, false); (true, false)]).
  Proof.
    vm_cast_no_check (@eq_refl _ (true, [(true, true); (true, true)],
      [(true, false); (true, false); (true, false); (true, false)])).
  Qed.

  Example r35_S2_index_neighbours_refused :
    map r35_V [r35_N1; r35_N2; r35_N3; r35_N4; r35_N5; r35_N6] =
    [(false, false); (false, false); (false, false); (false, false); (false, false); (false, false)].
  Proof.
    vm_cast_no_check (@eq_refl _ [(false, false); (false, false); (false, false); (false, false); (false, false); (false, false)]).
  Qed.
  (** Run 35, item 3 (N3, G'(i)): a block-free open term over the captures
      as a container argument, checked by the lift-aware inference
      ([mvp_open_arg_ib], behind [mvp_ox]).  Block [T : Type1 := leaf |
      node (n : X) (c : F n)] in [r33_env] (which has [dbox (A : Type1) (x :
      A) (B : Type1)] and [up_pair]).  Accepted by the live gate, refused by
      the frozen run 34 gate: [up_pair (dbox (Up nat) n (Up nat)) T] (A1),
      the open argument in second position (A2), under another container
      ([cbox], A3), nested in an inner [up_pair] (A4); [C] is a closed
      control accepted by both. *)
  Definition r35o_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r33_E md), E.mvp_env_okb_n_r34 (orc := up_orc) [] (r33_E md)).
  Definition r35o_open n := r33_dbox up_nat n up_nat.
  Definition r35o_C := r32_N4_blk up_nat (fun _ => up_pair up_nat r32_tree).
  Definition r35o_A1 := r32_N4_blk up_nat (fun n => up_pair (r35o_open n) r32_tree).
  Definition r35o_A2 := r32_N4_blk up_nat (fun n => up_pair r32_tree (r35o_open n)).
  Definition r35o_A3 := r32_N4_blk up_nat (fun n => up_pair (r32_cbox n up_nat) r32_tree).
  Definition r35o_A4 := r32_N4_blk up_nat (fun n => up_pair (up_pair (r35o_open n) up_nat) r32_tree).
  (** Refused neighbours: N1 the capture has the wrong type ([n : nat]); N2
      an unlifted [nat] at a [Type1] parameter; N3 the bare capture (of type
      [Up nat], not a type) as the argument; N4 a lift from the wrong sort;
      N5 a [Prop] leaf (the level test refuses [sProp], whose
      well-formedness depends on the checker flags). *)
  Definition r35o_N1 := r32_N4_blk nmc_nat (fun n => up_pair (r35o_open n) r32_tree).
  Definition r35o_N2 := r32_N4_blk up_nat (fun n => up_pair (r33_dbox up_nat n nmc_nat) r32_tree).
  Definition r35o_N3 := r32_N4_blk up_nat (fun n => up_pair n r32_tree).
  Definition r35o_N4 := r32_N4_blk up_nat (fun n => up_pair (r33_dbox up_nat n (tUp Sort.type1 e4_type2 up_nat)) r32_tree).
  Definition r35o_N5 := r32_N4_blk up_nat (fun n => up_pair (r33_dbox up_nat n (tSort sProp)) r32_tree).

  Example r35_open_arg_accepted :
    (E.mvp_env_okb_n_r34 (orc := up_orc) [] r33_env, map r35o_V [r35o_C; r35o_A1; r35o_A2; r35o_A3; r35o_A4]) =
      (true, [(true, true); (true, false); (true, false); (true, false); (true, false)]).
  Proof.
    vm_cast_no_check (@eq_refl _ (true, [(true, true); (true, false); (true, false); (true, false); (true, false)])).
  Qed.

  Example r35_open_arg_neighbours_refused :
    map r35o_V [r35o_N1; r35o_N2; r35o_N3; r35o_N4; r35o_N5] =
      [(false, false); (false, false); (false, false); (false, false); (false, false)].
  Proof.
    vm_cast_no_check (@eq_refl _ [(false, false); (false, false); (false, false); (false, false); (false, false)]).
  Qed.

  (** Run 36, decision P: a [Prop] leaf in an open container argument.  The
      open class accepts the sort [Prop] behind the ninth switch [mvp_px],
      which the live gate sets to [negb use_sprop]: [Prop] is accepted
      exactly at checker flags where it is well formed.  P1 is [r35o_N5]
      ([up_pair (dbox (Up nat) n Prop) T], [Prop : Type1]); P2 has [Prop]
      as the domain of a product ([dbox (Up nat) n (Prop -> Up nat)]).
      (live gate at [prop_checker_flags], live gate at
      [sprop_checker_flags], frozen run 35 gate). *)
  Definition r36p_V md :=
    (E.mvp_env_okb_n (cf := config.prop_checker_flags) (orc := up_orc) [] (r33_E md),
     E.mvp_env_okb_n (cf := config.sprop_checker_flags) (orc := up_orc) [] (r33_E md),
     E.mvp_env_okb_n_r35 (orc := up_orc) [] (r33_E md)).
  Definition r36p_P2 := r32_N4_blk up_nat (fun n =>
    up_pair (r33_dbox up_nat n (tProd nm_name Sort.type1 Sort.type1 (tSort sProp) up_nat)) r32_tree).
  (** Refused neighbours at both flags: N1 an [SProp] leaf; N2 [Prop] where
      the capture's type is expected ([dbox Prop n Prop], [n : Up nat]);
      N3 a [Prop] leaf with a wrong product annotation (domain sort
      [Type0] for [Prop : Type1]). *)
  Definition r36p_N1 := r32_N4_blk up_nat (fun n => up_pair (r33_dbox up_nat n (tSort sSProp)) r32_tree).
  Definition r36p_N2 := r32_N4_blk up_nat (fun n => up_pair (r33_dbox (tSort sProp) n (tSort sProp)) r32_tree).
  Definition r36p_N3 := r32_N4_blk up_nat (fun n =>
    up_pair (r33_dbox up_nat n (tProd nm_name Sort.type0 Sort.type1 (tSort sProp) up_nat)) r32_tree).

  Example r36_prop_leaf_accepted :
    (E.mvp_env_okb_n (cf := config.prop_checker_flags) (orc := up_orc) [] r33_env, map r36p_V [r35o_C; r35o_N5; r36p_P2]) =
      (true, [(true, true, true); (true, false, false); (true, false, false)]).
  Proof.
    vm_cast_no_check (@eq_refl _ (true, [(true, true, true); (true, false, false); (true, false, false)])).
  Qed.

  Example r36_prop_leaf_neighbours_refused :
    map r36p_V [r36p_N1; r36p_N2; r36p_N3] =
      [(false, false, false); (false, false, false); (false, false, false)].
  Proof.
    vm_cast_no_check (@eq_refl _ [(false, false, false); (false, false, false); (false, false, false)]).
  Qed.
  (** Run 37 (D1, recogniser only): the lifted inner occurrence
      [up_pair2 (Up (ubox k1_u))] (a lift over an inner occurrence, the
      shape of the [prod]/[sigT] field of the real block under the mask
      [[true;true]]) is an occurrence ([mvp_iocc]) behind the tenth switch
      [mvp_lx] only.  Pairs: (run 36 live instance, the instance with
      [mvp_lx] on).  (Run 39: the live gate now has alternatives at
      [mvp_hkcusxwnopl_on]; see [r39_up_copy_accepted].) *)
  Definition r37_occ (X : term) := tInd (mkInd r30_pair2_name 0) [] [X].
  Definition r37_R (X : term) :=
    (NestedMvpIContainer.mvp_iocc (hxf := NestedMvpIContainer.mvp_hkcusxwnop_on (cf := config.prop_checker_flags)) r30_env nm_source (r37_occ X),
     NestedMvpIContainer.mvp_iocc (hxf := NestedMvpIContainer.mvp_hkcusxwnopl_on (cf := config.prop_checker_flags)) r30_env nm_source (r37_occ X)).
  Definition r37_ubox X := tInd (mkInd r30_ubox_name 0) [] [X].
  Definition r37_bad := tProd nm_name Sort.type1 Sort.type1 k1_u k1_u.

  Example r37_up_inner_recognised :
    map r37_R [tUp Sort.type1 e4_type2 (r37_ubox k1_u); tUp Sort.type1 e4_type2 (k1_up k1_u)] = [(false, true); (true, true)].
  Proof. vm_compute. reflexivity. Qed.

  (** Neighbours refused at both: a lift over a product mentioning the
      block, and a lift over a container whose argument is not a key. *)
  Example r37_up_inner_neighbours_refused :
    map r37_R [tUp Sort.type1 e4_type2 r37_bad; tUp Sort.type1 e4_type2 (r37_ubox r37_bad)] = [(false, false); (false, false)].
  Proof. vm_compute. reflexivity. Qed.
  (** Run 39 (D1): the live gate reads [mvp_lx] (alternatives at
      [mvp_hkcusxwnopl_on]): a lifted inner occurrence is compiled to a
      lifted copy reference [tUp^m (I_c ..)], checked by the class
      [mvp_upcopy_arg_mb].  Accepted by the live gate: a lift of [ubox U]
      and of [list U] in [up_pair2]; the lift of [list U] in [up_pair]
      ([r30_N1]).  The frozen run 36 gate refuses the first and the third. *)
  Definition r39_L md := E.mvp_env_okb_n (orc := up_orc) [] (r30_E md).
  Definition r39_F md := E.mvp_env_okb_n_r36 (orc := up_orc) [] (r30_E md).
  Example r39_up_copy_accepted :
    map r39_L [r30_blk_s e4_type2 (r37_occ (tUp Sort.type1 e4_type2 (r37_ubox k1_u)));
      r30_blk_s e4_type2 (r37_occ (tUp Sort.type1 e4_type2 (k1_up (k1_list k1_u))));
      r30_blk (up_pair up_nat (k1_up (k1_list k1_u)))] = [true; true; true].
  Proof. vm_cast_no_check (@eq_refl _ [true; true; true]). Qed.
  Example r39_up_copy_frozen :
    map r39_F [r30_blk_s e4_type2 (r37_occ (tUp Sort.type1 e4_type2 (r37_ubox k1_u)));
      r30_blk (up_pair up_nat (k1_up (k1_list k1_u)))] = [false; false].
  Proof. vm_cast_no_check (@eq_refl _ [false; false]). Qed.

  (** Neighbours refused by the live gate (hence by the frozen one,
      [E.mvp_env_okb_n_of_r36]): the lift does not reach the container
      parameter sort ([Type1 -> Type1] at [Type2]); the source sort is not
      the sort of the copy ([Type0] for [ubox U : Type1]); the lifted
      container argument is not a key ([ubox (U -> U)]); a lift
      [Type1 -> Type1] of [list U] at [Type1]; a stacked lift whose inner
      source sort is wrong. *)
  Example r39_up_copy_neighbours_refused :
    map r39_L [r30_blk_s e4_type2 (r37_occ (tUp Sort.type1 Sort.type1 (r37_ubox k1_u)));
      r30_blk_s e4_type2 (r37_occ (tUp Sort.type0 e4_type2 (r37_ubox k1_u)));
      r30_blk_s e4_type2 (r37_occ (tUp Sort.type1 e4_type2 (r37_ubox r37_bad)));
      r30_blk (up_pair (tUp Sort.type1 Sort.type1 (k1_list k1_u)) up_nat);
      r30_blk_s e4_type2 (r37_occ (tUp Sort.type1 e4_type2 (tUp Sort.type0 Sort.type1 (r37_ubox k1_u))))] =
    [false; false; false; false; false].
  Proof. vm_cast_no_check (@eq_refl _ [false; false; false; false; false]). Qed.
  (** Run 41 (D1, route (a2)): the lifted copy reference at the
      capture-lifted sort.  [xbox (x : Type1) (A : Set) : Type1 := mkx (a :
      Up A)] has a parameter of sort [Type2]; a capture [n : Type1] passed
      for [x] lifts the copy of [xbox] to [Type2] ([mvp_cap_sort]).
      [up_pair3 (A : Type3) : Type3 := mk3 (a : A)].  The block is
      [T : Type3 := leaf | node (n : Type1) (c : up_pair3 (Up_{Type1,Type3}
      (xbox n U))) with U : Set].  Behind the eleventh switch [mvp_lc]
      (live alternatives at [mvp_hkcusxwnoplc_on]) the compiled reference
      is [tUp Type2 Type3 (xbox_c n U)], the innermost lift source being
      the sort of the copy computed from the occurrence's own captures
      ([mvp_lc_sort]); the frozen run 39 gate emits [tUp Type1 Type3 ..]
      and refuses. *)
  Definition r41_xbox_name : kername := (MPfile [], "xbox").
  Definition r41_xbox_block := nested_declaration_block r41_xbox_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := e4_type2; nb_type := tSort Sort.type1 |};
     {| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}]
    [{| nbv_name := "xbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type1;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mkx", ncv_argument nm_name Sort.type1 Sort.type1
          (nfv_constant (tUp Sort.type0 Sort.type1 (tRel 0))) (ncv_result [tRel 2; tRel 1]))] |}] [].
  Definition r41_pair3_name : kername := (MPfile [], "up_pair3").
  Definition r41_pair3_block := nested_declaration_block r41_pair3_name Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := Sort.super e4_type3; nb_type := tSort e4_type3 |}]
    [{| nbv_name := "up_pair3"; nbv_captures := []; nbv_indices := []; nbv_sort := e4_type3;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("mk3", ncv_argument nm_name e4_type3 e4_type3 (nfv_constant (tRel 0)) (ncv_result [tRel 1]))] |}] [].
  Definition r41_env := (r41_xbox_name, InductiveDecl r41_xbox_block) :: (r41_pair3_name, InductiveDecl r41_pair3_block) :: r30_env.
  Definition r41_E md := (nm_source, InductiveDecl md) :: r41_env.
  Definition r41_xbox x a := tInd (mkInd r41_xbox_name 0) [] [x; a].
  Definition r41_p3 a := tInd (mkInd r41_pair3_name 0) [] [a].
  (** a constructor [name (n : N) (c : F n)] of a block of sort [s];
      [sN] is the sort of [N] *)
  Definition r41_ctor (cn : string) (s sN : Sort.t) (N : term) (F : term -> term) :=
    (cn, ncv_argument nm_name sN s (nfv_constant N) (ncv_argument nm_name s s (nfv_constant (F (tRel 0))) (ncv_result []))).
  Definition r41_blk (s : Sort.t) cs := nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "T"; nbv_captures := []; nbv_indices := []; nbv_sort := s;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := ("leaf", ncv_result []) :: cs |}; k1_u_view] [].
  Definition r41_ty1 := tSort Sort.type1.
  Definition r41_ty0 := tSort Sort.type0.
  Definition r41_c3 (s1 : Sort.t) n := r41_p3 (tUp s1 e4_type3 (r41_xbox n k1_u)).
  Definition r41_A1 := r41_blk e4_type3 [r41_ctor "node" e4_type3 e4_type2 r41_ty1 (r41_c3 Sort.type1)].
  (** live gate, frozen run 39 gate *)
  Definition r41_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r41_E md), E.mvp_env_okb_n_r39 (orc := up_orc) [] (r41_E md)).
  Example r41_lc_copy_accepted : map r41_V [r41_A1] = [(true, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false)]). Qed.

  (** Neighbours refused by the live gate (hence by the frozen one,
      [E.mvp_env_okb_n_of_r39]): N1 the lift does not reach above the
      capture-lifted copy sort ([Type1 -> Type2] in [up_pair2]); N2 the
      captures of two occurrences of the same key differ ([n : Set] first,
      then [n : Type1]: the copy and its sort follow the first occurrence);
      N3 the lifted container argument is not a key ([xbox n (U -> U)]). *)
  Definition r41_N1 := r41_blk e4_type3 [r41_ctor "node" e4_type3 e4_type2 r41_ty1
    (fun n => r37_occ (tUp Sort.type1 e4_type2 (r41_xbox n k1_u)))].
  Definition r41_N2 := r41_blk e4_type3 [r41_ctor "node0" e4_type3 Sort.type1 r41_ty0 (r41_c3 Sort.type1);
    r41_ctor "node" e4_type3 e4_type2 r41_ty1 (r41_c3 Sort.type1)].
  Definition r41_N3 := r41_blk e4_type3 [r41_ctor "node" e4_type3 e4_type2 r41_ty1
    (fun n => r41_p3 (tUp Sort.type1 e4_type3 (r41_xbox n r37_bad)))].
  Example r41_lc_copy_neighbours_refused :
    map r41_V [r41_N1; r41_N2; r41_N3] = [(false, false); (false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(false, false); (false, false); (false, false)]). Qed.

  (** Run 42: captures of a key nested below a lifted inner occurrence of
      another key.  [cbox (x : Up nat) (A : Type1) : Type1] (run 32) takes
      a capture [n : Up nat] whose sort is the sort of the container, so
      its copy keeps the sort [Type1].  The block is
      [T : Type2 := leaf | node (n : Up nat) (c : up_pair2 (Up_{Type1,Type2}
      (M n))) with U : Set], where [M n] is a container occurrence that has
      the key [cbox n (Up U)] among its arguments: A1
      [up_pair (Up nat) (cbox n (Up U))].  The only occurrence of the inner key
      [cbox _ (Up U)] is below the lifted occurrence of the key of [M].
      Behind the twelfth switch [mvp_li] (live alternatives at
      [mvp_hkcusxwnoplci_on]) [mvp_inner_caps] goes on below the lifted
      occurrence and finds the capture [n] of the inner key; the frozen
      run 41 gate gives the inner key no capture, compiles its copy
      without the index [n] and refuses the reference [cbox_c n].  C1 is a
      control accepted by both gates: the key directly below the lift.
      (Few blocks on purpose: each gate evaluation costs about 0.4 s.) *)
  Definition r42_env := (r32_cbox_name, InductiveDecl r32_cbox_block) :: r41_env.
  Definition r42_E md := (nm_source, InductiveDecl md) :: r42_env.
  Definition r42_K n := r32_cbox n (k1_up k1_u).
  Definition r42_up := tUp Sort.type1 e4_type2.
  Definition r42_blk (N : term) (sN : Sort.t) (F : term -> term) :=
    r41_blk e4_type2 [r41_ctor "node" e4_type2 sN N (fun n => r37_occ (F n))].
  Definition r42_A1 := r42_blk up_nat Sort.type1 (fun n => r42_up (up_pair up_nat (r42_K n))).
  Definition r42_C1 := r42_blk up_nat Sort.type1 (fun n => r42_up (r42_K n)).
  (** live gate, frozen run 41 gate *)
  Definition r42_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r42_E md), E.mvp_env_okb_n_r41 (orc := up_orc) [] (r42_E md)).
  Example r42_li_caps_accepted :
    map r42_V [r42_A1; r42_C1] = [(true, false); (true, true)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, true)]). Qed.

  (** Neighbours refused by the live gate (hence by the frozen one,
      [E.mvp_env_okb_n_of_r41]): N1 the argument of the inner
      container is not a key ([cbox n (U -> U)]); N2 the inner copy has a
      capture-lifted sort ([xbox n U] of run 41, [n : Type1]: a direct reference to a
      copy whose sort is lifted by its captures is not accepted, the
      "D1" limit that also blocks the [sigT] keys of the real block). *)
  Definition r42_N1 := r42_blk up_nat Sort.type1 (fun n => r42_up (up_pair up_nat (r32_cbox n r37_bad))).
  Definition r42_N2 := r41_blk e4_type3 [r41_ctor "node" e4_type3 e4_type2 r41_ty1
    (fun n => r41_p3 (tUp e4_type2 e4_type3 (r37_occ (r41_xbox n k1_u))))].
  Example r42_li_caps_neighbours_refused :
    map r42_V [r42_N1; r42_N2] = [(false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(false, false); (false, false)]). Qed.

  (** Run 43: lambda keys whose domains and remaining telescopes are
      typed by the conversion-aware polymorphic inference.  The
      containers [qbox1 (P : polybox@{Set} nat -> Type0) : Type0 := qb] and
      [qbox2 (P : Up nat -> polybox@{Set} nat -> Type0) : Type0 := qb] take a
      family over the universe-polymorphic [polybox] (and over a lifted
      type); the keys are A1 [qbox1 (fun _ : polybox nat => Tree)] and A2
      [qbox2 (fun (_ : Up nat) (_ : polybox nat) => Tree)].  Up to run 42 the
      lambda domain and the remaining telescope [polybox nat -> Type0] of a
      lambda key are read by the monomorphic check only ([mvp_tele_okb],
      [mvp_check .. mvp_mono_inst]), which refuses the polymorphic
      instance.  Behind the thirteenth switch [mvp_tx] (live alternatives
      at [mvp_hkcusxwnoplcit_on]) the last arm [mvp_clamn_arg_ib] of the
      capture check reads them with [mvp_dom_wb] and [mvp_tele_wb]
      ([mvp_infer_cv .. mvp_poly_inst] at the levels of the block and the
      container); the frozen run 42 gate refuses.  (Few blocks on purpose:
      each gate evaluation costs about 0.2 s.) *)
  Definition r43_pb := polybox_nat.
  Definition r43_fam1 (D : term) := tProd nm_name Sort.type0 Sort.type1 D (tSort Sort.type0).
  Definition r43_fam2 (D : term) := tProd nm_name Sort.type1 s01 up_nat (r43_fam1 D).
  Definition r43_lam1 (D body : term) := tLambda nm_name Sort.type0 Sort.type1 D (tSort Sort.type0) body.
  Definition r43_lam2 (D body : term) := tLambda nm_name Sort.type1 s01 up_nat (r43_fam1 D) (r43_lam1 D body).
  Definition r43_q1_name : kername := (MPfile [], "qbox1").
  Definition r43_q2_name : kername := (MPfile [], "qbox2").
  Definition r43_qblock (kn : kername) (sP : Sort.t) (P : term) := nested_declaration_block kn Monomorphic_ctx
    [{| nb_name := nm_name; nb_sort := sP; nb_type := P |}]
    [{| nbv_name := "qbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("qb", ncv_result [tRel 0])] |}] [].
  (** [cs]: the constraints of the declaration of [polybox] *)
  Definition r43_env (cs : UnivConstraintSet.t) :=
    (r43_q2_name, InductiveDecl (r43_qblock r43_q2_name (Sort.sort_of_product Sort.type1 s01) (r43_fam2 r43_pb))) ::
    (r43_q1_name, InductiveDecl (r43_qblock r43_q1_name Sort.type1 (r43_fam1 r43_pb))) ::
    (polybox_name, InductiveDecl (polybox_block cs)) :: up_env.
  Definition r43_tree (F : term) := nested_declaration_block nm_source Monomorphic_ctx []
   [{| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant;
       nbv_constructors := [("leaf", ncv_result []); ("node", idx_arg (nfv_constant F) (ncv_result []))] |}] [].
  Definition r43_k1 a := tInd (mkInd r43_q1_name 0) [] [a].
  Definition r43_k2 a := tInd (mkInd r43_q2_name 0) [] [a].
  Definition r43_E cs F := (nm_source, InductiveDecl (r43_tree F)) :: r43_env cs.
  Definition r43_cs0 := UnivConstraintSet.empty.
  Definition r43_cs1 := UnivConstraintSet.singleton (nmc_ul, UnivConstraintType.ConstraintType.Le, nmc_ul).
  Definition r43_A1 := r43_E r43_cs0 (r43_k1 (r43_lam1 r43_pb nrs_tree)).
  Definition r43_A2 := r43_E r43_cs0 (r43_k2 (r43_lam2 r43_pb nrs_tree)).
  (** live gate, frozen run 42 gate *)
  Definition r43_V e := (E.mvp_env_okb_n (orc := up_orc) [] e, E.mvp_env_okb_n_r42 (orc := up_orc) [] e).
  Example r43_tele_poly_accepted : map r43_V [r43_A1; r43_A2] = [(true, false); (true, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, false)]). Qed.

  (** Neighbours refused by the live gate (hence by the frozen one,
      [E.mvp_env_okb_n_of_r42]): N1 the domain of the lambda is not the
      domain of the parameter ([fun _ : nat => Tree] for [P : polybox nat ->
      Type0]); N2 the key A1 when [polybox] is declared with a universe
      constraint (a constrained polymorphic declaration is not read by
      [mvp_poly_inst]; the environment without the block is accepted). *)
  Definition r43_N1 := r43_E r43_cs0 (r43_k1 (r43_lam1 nmc_nat nrs_tree)).
  Definition r43_N2 := r43_E r43_cs1 (r43_k1 (r43_lam1 r43_pb nrs_tree)).
  Example r43_tele_poly_neighbours_refused :
    map (E.mvp_env_okb_n (orc := up_orc) []) [r43_N1; r43_N2; r43_env r43_cs1] = [false; false; true].
  Proof. vm_cast_no_check (@eq_refl _ [false; false; true]). Qed.

  (** Run 44 (item 2, B'): open redex arguments of a β-field.  The
      container is [pboxs (P : nat -> Type0) : Type0 := pbs ..] and the
      block [Tree := leaf | node (b : pboxs (fun _ : nat => Tree))].  Up to
      run 43 the argument of a β-field [P x] is an earlier fixed field
      (a variable) or a closed term typed at the empty context
      ([mvp_xokb]).  Behind the fourteenth switch [mvp_bx] (live
      alternatives at [mvp_hkcusxwnoplcitb_on]) an argument that is not
      closed is typed by the open-argument oracle [mvp_xoko] at the
      earliest fields of the constructor, as long as their types are
      closed ([mvp_beta_key_okb_w]):
      - A1 [pbs (n : nat) (p : P (S n))];
      - A2 [pbs (n : nat) (c : ctxbox (fun _ => nat) n) (m : nat) (p : P (S n))]:
        the fields from [c] on are dropped (the type of [c] is not
        closed) and [S n] is typed at [n : nat] alone, the shape of the
        fields 2 and 3 of [prim_array_hyps] in the real block.
      The frozen run 43 gate ([mvp_env_okb_n_r44a], the live gate before
      this switch) refuses A1.  Refused neighbour N1
      [pbs (n : nat) (c : ctxbox (fun _ => nat) n) (m : nat) (p : P (S m))]:
      the argument mentions a field that comes after a field whose type
      is not closed.  The environment has a lifted type ([qbox2] of run
      43), which the late alternatives ask for ([mvp_s2_preb]).  (Few
      evaluations on purpose: each costs 0.2 to 0.5 s.) *)
  Definition r44_papp (i : nat) (x : term) := tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel i) x.
  Definition r44_name : kername := (MPfile [], "pboxs").
  Definition r44_box (fs : nested_constructor_view) := nested_declaration_block r44_name Monomorphic_ctx [pbox_param]
   [{| nbv_name := "pboxs"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
       nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := [("pbs", fs)] |}] [].
  Definition r44_E fs := (nm_source, InductiveDecl (ptree_lam_in r44_name)) :: (r44_name, InductiveDecl (r44_box fs)) ::
    (ctxbox_name, InductiveDecl ctxbox_block) :: r43_env r43_cs0.
  Definition r44_fs3 (x : term) := idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (r29_cb (tRel 0)))
    (idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (r44_papp 3 x)) (ncv_result [tRel 4])))).
  Definition r44_A1 := idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant (r44_papp 1 (idx_succ (tRel 0)))) (ncv_result [tRel 2])).
  Definition r44_A2 := r44_fs3 (idx_succ (tRel 2)).
  Definition r44_N1 := r44_fs3 (idx_succ (tRel 0)).
  (** live gate, frozen run 43 gate (A1); live gate (A2, N1) *)
  Example r44_open_arg :
    (E.mvp_env_okb_n (orc := up_orc) [] (r44_E r44_A1), E.mvp_env_okb_n_r44a (orc := up_orc) [] (r44_E r44_A1),
     map (fun fs => E.mvp_env_okb_n (orc := up_orc) [] (r44_E fs)) [r44_A2; r44_N1]) = (true, false, [true; false]).
  Proof. vm_cast_no_check (@eq_refl _ (true, false, [true; false])). Qed.
End ModelNestedUxTests.
