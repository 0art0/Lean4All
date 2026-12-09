(* Distributed under the terms of the MIT license. *)
(** Run 84: tests of the born keys up to moved (index) arguments
    ([NestedMvpBornIx.v]; not read by any gate).

    - Nonuniform container [N (A : Type0) (n : nat) := c : A -> N A (S n) -> N A n]
      under [Tree := node (n : nat) (N Tree n)]: the copy of [N Tree n]
      (capture [n]) has the field [N Tree (S n)].  Run 57: [S n] is a key
      argument, a new key per round, the closure check fails (2 entries,
      not closed).  Run 84: [S n] is target-free and mentions the copy-local
      [n], it MOVES: the born key is [N Tree #0] over the moved binder
      [nat], which is the existing key; one entry, closed.
    - Refused neighbour [N2 (A B : Type0) := c : B -> N2 A (B -> A) -> N2 A B]
      under [Tree := node (N2 Tree nat)]: the varying argument [nat -> Tree]
      mentions the target (it is recursive), it is NOT moved (no
      induction-induction): the keys still grow, not closed, as in run 57.
    - Regression: on the run 56/57 environments (Rose over Box, Rose2,
      ill-ordered, ListTree, W2, W4, W3) the run 84 table is literally the
      run 57 table. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn ModelNestedBornTests NestedMvpBornIx.
Local Open Scope bs_scope.
#[local] Instance r84_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
Definition r84_S x := tConstruct (mkInd nmc_nat_name 0) 1 [] [x].
Definition r84_n_name : kername := (MPfile [], "N").
(* N (A : Type0) (n : nat) := c : A -> N A (S n) -> N A n *)
Definition r84_n_block := nested_declaration_block r84_n_name Monomorphic_ctx [nmd_parameter; r57_nat_param]
  [r57_view "N" [("c", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1))
     (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd r84_n_name 0) [] [tRel 2; r84_S (tRel 1)]))
       (ncv_result [tRel 4; tRel 3])))]] [].
Definition r84_E := (r84_n_name, InductiveDecl r84_n_block) :: r57_E.
(* Tree := node (n : nat) (N Tree n) *)
Definition r84_tree := nested_declaration_block nm_source Monomorphic_ctx []
  [r57_view "Tree" [("node", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
     (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tInd (mkInd r84_n_name 0) [] [nrs_tree; tRel 0])) (ncv_result [])))]] [].
Definition r84_n2_name : kername := (MPfile [], "N2").
(* N2 (A B : Type0) := c : B -> N2 A (B -> A) -> N2 A B : the moved candidate (B -> A) mentions the target once A := Tree *)
Definition r84_n2_block := nested_declaration_block r84_n2_name Monomorphic_ctx [nmd_parameter; nmd_parameter]
  [r57_view "N2" [("c", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 0))
     (ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (tInd (mkInd r84_n2_name 0) [] [tRel 2; tProd nm_name Sort.type0 Sort.type0 (tRel 1) (tRel 3)]))
       (ncv_result [tRel 4; tRel 3])))]] [].
Definition r84_E2 := (r84_n2_name, InductiveDecl r84_n2_block) :: r57_E.
(* Tree := node (N2 Tree nat) *)
Definition r84_tree2 := nested_declaration_block nm_source Monomorphic_ctx []
  [r57_view "Tree" [("node", ncv_argument nm_name Sort.type0 Sort.type0
     (nfv_constant (tInd (mkInd r84_n2_name 0) [] [nrs_tree; nmc_nat])) (ncv_result []))]] [].
Definition r84_line (E : global_declarations) (md : mutual_inductive_body) :=
  let To := mvp_btab_born E nm_source nmb_target md in
  let Tn := mvp_btab_bix E nm_source nmb_target md in
  (#|To|, mvp_born_closedb E nmb_target md To, #|Tn|, mvp_bix_closedb E nmb_target md Tn,
   map (fun e : mvp_key * list nested_binder => (e.1.1.1.2, #|e.2|)) Tn).

Definition r84_expected :=
  [(2, false, 1, true, [("N", 1)]); (2, false, 2, false, [("N2", 0); ("N2", 0)])].

Example r84_bix_nonuniform : map (fun x => r84_line x.1 x.2) [(r84_E, r84_tree); (r84_E2, r84_tree2)] = r84_expected.
Proof. vm_cast_no_check (@eq_refl _ r84_expected). Qed.

(** The run 84 table is the run 57 table on every earlier test (keys and
    capture telescopes; binders compared by name-free type and sort). *)
Definition r84_tab_view (T : mvp_btab) :=
  map (fun e : mvp_key * list nested_binder => (e.1, map (fun nb => (nb.(nb_type), nb.(nb_sort))) e.2)) T.
Example r84_bix_regression :
  forallb (fun x => r84_tab_view (mvp_btab_bix x.1 nm_source nmb_target x.2) ==
                    r84_tab_view (mvp_btab_born x.1 nm_source nmb_target x.2))
    ([(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block);
      (nmc_list_env, nmc_listtree_block)] ++ map (fun W => (r57_E, r57_tree W)) [r57_w2_name; r57_w4_name; r57_w3_name])
  = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(* ---- run 211: merged from ModelNestedKKBornFoldTests.v ---- *)
(** * Run 85 tests: key-only born table (D84-1).

    [mvp_btab_bixk] keeps the first telescope of each born key.  On the
    run 84 non-uniform tests it agrees with the pair table (N: one key,
    closed; N2: two distinct keys and a non-stable step, still refused)
    and the capture-conversion check holds.  On every earlier test the
    key-only table equals the run 84 pair table. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn ModelNestedBornTests NestedMvpBornIx NestedMvpBornIxK.
Local Open Scope bs_scope.
#[local] Instance r85_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Instance r85_ft : mvp_ftab := mvp_ft_nil.

Definition r85_line (E : global_declarations) (md : mutual_inductive_body) :=
  let T := mvp_btab_bixk E nm_source nmb_target md in
  (#|T|, mvp_bixk_closedb E nmb_target md T,
   mvp_bixk_capsb (lookup_global E) (fun _ => true) E nm_source nmb_target md T,
   map (fun e : mvp_key * list nested_binder => (e.1.1.1.2, #|e.2|)) T).

Definition r85_expected :=
  [(1, true, true, [("N", 1)]); (2, false, true, [("N2", 0); ("N2", 0)])].

Example r85_bixk_dedup : map (fun x => r85_line x.1 x.2) [(r84_E, r84_tree); (r84_E2, r84_tree2)] = r85_expected.
Proof. vm_cast_no_check (@eq_refl _ r85_expected). Qed.

Example r85_bixk_regression :
  forallb (fun x => r84_tab_view (mvp_btab_bixk x.1 nm_source nmb_target x.2) ==
                    r84_tab_view (mvp_btab_bix x.1 nm_source nmb_target x.2))
    ([(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block);
      (nmc_list_env, nmc_listtree_block)] ++ map (fun W => (r57_E, r57_tree W)) [r57_w2_name; r57_w4_name; r57_w3_name])
  = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(* ---- run 211: merged from ModelNestedKKBornFoldTests.v ---- *)
(** * Run 123 tests: the born fold and the check of its replaced steps on
    the toy environments.

    [mvp_kkb_born_okb] (ModelNestedKKBornFold.v) is the decidable part of a
    replaced step of the born fold: the pre-environment pass succeeds, the
    parameters are assumptions, the originals pass the recursive-argument
    test and the final born acceptance [mvp_born_okb_final] holds on the
    emitted block.  Here it is evaluated with ONE oracle (the block is built
    and checked under [mvp_orc_none]) and with the per-step table functions
    of the acceptance test of [typing] (tests-long/TypingAcceptance.v):

    - on the top block of the nine born test environments of runs 56 .. 85
      it holds on seven; it refuses the non-uniform test with two distinct
      keys ([r84_E2]) and [r57_w3_name], as the earlier acceptances do;
    - on the toys with a replaced container (Rose over Box under Tree, Rose
      over list under a tree) the fold [mvp_mutualize_kkb] has the names and
      the renaming of the plain fold [mvp_mutualize_kk], the replaced step
      is accepted, the emitted block is the old compile there, and the top
      block is accepted over the folded environment.

    These are evaluations of the decidable checks only: the two certificate
    fields of [mvp_kkb_cert] (the body check and the model of the replaced
    block) are not tested here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn ModelNestedBornTests NestedMvpBornIx NestedMvpBornIxK NestedMvpMutualizeTests NestedMvpMutualizeKTests.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeKK
  NestedMvpNormGen NestedMvpNormGen4 NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornChecks NestedMvpBornBodiesFinal
  SupportedNestedSpec ModelNestedGenv NestedMvpBornFix NestedMvpBornStrip NestedMvpBornLp NestedMvpBornFinal NestedMvpBornFinalStep ModelNestedKKBornFold.
Import MetaRocq.SetModel.Nested.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.NestedMvpNormGen4.NestedMvpBornKb MetaRocq.SetModel.Nested.NestedMvpBornFix.NestedMvpNormGenWl MetaRocq.SetModel.Nested.NestedMvpBornStrip.NestedMvpNormGenCopy.
Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[local] Instance t123_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergyaf_on config.prop_checker_flags.
#[local] Instance t123_ft : mvp_ftab := mvp_ft_nil.
Definition t123_ftf (d' : global_declarations) (kn0 tg : kername) (md2 : mutual_inductive_body) : mvp_ftab :=
  mvp_ngen_copy_ft_wln_ks_k true true mvp_wl_default (mvp_env_consts d') d' kn0 tg md2.
Definition t123_ft2f (o0 : mvp_orc) (d' : global_declarations) (kn0 tg : kername) (md2 : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ngen_copy_ft2nfr4_ks_k (orc := o0) (ft := t123_ftf d' kn0 tg md2) true 8 true mvp_wl_default (mvp_env_consts d') d' kn0 tg md2.
Definition t123_Lff (d' : global_declarations) (kn0 : kername) (md' md2 : mutual_inductive_body) (T : mvp_btab) : LevelSet.t :=
  mvp_tab_levels_e d' md' md2 T.
Definition t123_envs : list (global_declarations * mutual_inductive_body) :=
  [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block);
   (nmc_list_env, nmc_listtree_block); (r84_E, r84_tree); (r84_E2, r84_tree2)]
  ++ map (fun W => (r57_E, r57_tree W)) [r57_w2_name; r57_w4_name; r57_w3_name].

Definition t123_top (o : mvp_orc) (x : global_declarations * mutual_inductive_body) : bool :=
  mvp_kkb_born_okb o (orc := o) true t123_ftf (t123_ft2f o) t123_Lff x.1 nm_source x.2.

Example t123_born_okb_small :
  map (t123_top NestedMvpInfer.mvp_orc_none) t123_envs = [true; true; true; true; true; false; true; true; false].
Proof. vm_compute. reflexivity. Qed.

Section Fold.
Context (o : mvp_orc).
Definition t123_mkb cs decls := mvp_mutualize_kkb (orc := o) true t123_ftf (t123_ft2f o) cs decls.
Definition t123_sz (d : kername * global_decl) := match d.2 with InductiveDecl m => #|m.(ind_bodies)| | _ => 0 end.
Fixpoint t123_steps (cs : list kername) (decls : global_declarations) : list (ident * bool * bool) :=
  match decls with
  | [] => []
  | (kn, InductiveDecl md) :: rest =>
    let r := t123_mkb cs rest in
    let md' := mvp_kk_ren r.2 kn md in
    (if mvp_k_replb cs kn md then
       [(kn.2, mvp_kkb_born_okb o (orc := o) true t123_ftf (t123_ft2f o) t123_Lff r.1 kn md',
         mvp_kkb_block (orc := o) true t123_ftf (t123_ft2f o) r.1 kn md' == mvp_compile r.1 kn (mvp_target_name r.1 kn) md')]
     else []) ++ t123_steps cs rest
  | _ :: rest => t123_steps cs rest
  end.
Definition t123_fold (decls : global_declarations) :=
  let cs := mvp_k_conts decls in
  let rest := tl decls in
  let r := t123_mkb cs rest in
  let r0 := mvp_mutualize_kk cs rest in
  (#|rest|, map t123_sz r.1, map fst r.1 == map fst r0.1, r.2 == r0.2,
   t123_steps cs rest,
   match decls with
   | (kn, InductiveDecl md) :: _ =>
     let md' := mvp_kk_ren r.2 kn md in
     (mvp_k_replb cs kn md, mvp_kkb_born_okb o (orc := o) true t123_ftf (t123_ft2f o) t123_Lff r.1 kn md')
   | _ => (false, false) end).
End Fold.

(** [(declarations below the top, sizes of the folded blocks, same names as
    the plain fold, same renaming, replaced steps (name, accepted, block =
    old compile), (top replaced, top accepted))]. *)
Example t123_fold_rb :
  t123_fold NestedMvpInfer.mvp_orc_none r74_rb_env = (2, [1; 2; 1], true, true, [("SourceRose", true, true)], (false, true)).
Proof. vm_compute. reflexivity. Qed.
Example t123_fold_rl :
  t123_fold NestedMvpInfer.mvp_orc_none r74_rl_env = (2, [1; 2; 1], true, true, [("RoseL", true, true)], (false, true)).
Proof. vm_compute. reflexivity. Qed.
Example t123_fold_lt :
  t123_fold NestedMvpInfer.mvp_orc_none r74_lt_env = (1, [1], true, true, [], (false, true)).
Proof. vm_compute. reflexivity. Qed.
