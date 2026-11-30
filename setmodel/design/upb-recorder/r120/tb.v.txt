(* r120: the n3 born table in the two modes on the born test environments (run 56/57/84) and on
   two new ones (TA: capturable type argument; TB: type argument over a dependent local). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn ModelNestedBornTests NestedMvpBornIx
  ModelNestedBornIxTests NestedMvpInfer NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpBornKb.
Local Open Scope bs_scope.
#[local] Existing Instance r84_hxf.
Definition p2_name : kername := (MPfile [], "P2").
Definition dq_name : kername := (MPfile [], "Dq").
(* P2 (A B : Type0) := c : A -> B -> P2 A B *)
Definition p2_block := nested_declaration_block p2_name Monomorphic_ctx [nmd_parameter; nmd_parameter]
  [r57_view "P2" [("c", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1))
     (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1)) (ncv_result [tRel 4; tRel 3])))]] [].
Definition pair2 n := tInd (mkInd r57_pair2_name 0) [] [nmc_nat; n].
(* Dq (n : nat) (m : Pair2 nat n) := d : Dq n m *)
Definition dq_block := nested_declaration_block dq_name Monomorphic_ctx
  [r57_nat_param; {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := pair2 (tRel 0) |}]
  [r57_view "Dq" [("d", ncv_result [tRel 1; tRel 0])]] [].
Definition p2 a b := tInd (mkInd p2_name 0) [] [a; b].
Definition wa_name : kername := (MPfile [], "WA").
Definition wb_name : kername := (MPfile [], "WB").
Definition wc_name : kername := (MPfile [], "WC").
Definition wd_name : kername := (MPfile [], "WD").
(* WA A := w (n : nat) (P2 (Pair2 nat n) A) : capturable type argument *)
Definition wa_block := r57_wrap wa_name nmc_nat (p2 (pair2 (tRel 0)) (tRel 1)).
(* WB A := w (n : nat) (m : Pair2 nat n) (P2 (Dq n m) A) : type argument over a dependent local *)
Definition wb_block := nested_declaration_block wb_name Monomorphic_ctx [nmd_parameter]
  [r57_view "W" [("w", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant nmc_nat)
     (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (pair2 (tRel 0)))
     (ncv_argument nm_name Sort.type0 Sort.type0
        (nfv_constant (p2 (tInd (mkInd dq_name 0) [] [tRel 1; tRel 0]) (tRel 2))) (ncv_result [tRel 3]))))]] [].
(* WC A := w (n : nat) (P2 (Pair2 nat n) (P2 (Pair2 nat (S n)) A)) : two shapes of the kept argument *)
Definition wc_block := r57_wrap wc_name nmc_nat (p2 (pair2 (tRel 0)) (p2 (pair2 (r84_S (tRel 0))) (tRel 1))).
(* WD A := w (n : nat) (P2 (Pair2 nat n) (WA A)) : the kept argument re-read inside another copy *)
Definition wd_block := r57_wrap wd_name nmc_nat (p2 (pair2 (tRel 0)) (tInd (mkInd wa_name 0) [] [tRel 1])).
Definition EB := (wd_name, InductiveDecl wd_block) :: (wc_name, InductiveDecl wc_block) :: (wb_name, InductiveDecl wb_block)
  :: (wa_name, InductiveDecl wa_block) :: (dq_name, InductiveDecl dq_block) :: (p2_name, InductiveDecl p2_block) :: r84_E.
Definition tab (kb : bool) (E : global_declarations) (md : mutual_inductive_body) :=
  mvp_btab_bixk_n3 (ft := mvp_ft_nil) (ft2 := mvp_ft2_of_list_k kb []) (orc := mvp_orc_none) true E nm_source nmb_target md.
Definition line (kb : bool) (E : global_declarations) (md : mutual_inductive_body) :=
  let T := tab kb E md in
  (#|T|, mvp_bixk_closedb_n2 (ft := mvp_ft_nil) (ft2 := mvp_ft2_of_list_k kb []) (orc := mvp_orc_none) true E nmb_target md T,
   map (fun e : mvp_key * list nested_binder => (e.1.1.1.2, map (fun nb => nb.(nb_sort) == Sort.type1) e.2)) T).
Definition envs : list (global_declarations * mutual_inductive_body) :=
  ([(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block);
   (nmc_list_env, nmc_listtree_block)] ++ map (fun W => (r57_E, r57_tree W)) [r57_w2_name; r57_w4_name; r57_w3_name]
   ++ [(r84_E, r84_tree); (r84_E2, r84_tree2); (EB, r57_tree wa_name); (EB, r57_tree wb_name); (EB, r57_tree wc_name); (EB, r57_tree wd_name)])%list.
Definition same := map (fun x : global_declarations * mutual_inductive_body => r84_tab_view (tab true x.1 x.2) == r84_tab_view (tab false x.1 x.2)) envs.
Definition oldsame := map (fun x : global_declarations * mutual_inductive_body => r84_tab_view (tab false x.1 x.2) == r84_tab_view (mvp_btab_bix x.1 nm_source nmb_target x.2)) envs.
Eval vm_compute in ("SAME_B_vs_moving", same).
Eval vm_compute in ("n3_moving_vs_run84", oldsame).
Eval vm_compute in ("MOVING", map (fun x : global_declarations * mutual_inductive_body => line false x.1 x.2) envs).
Eval vm_compute in ("B", map (fun x : global_declarations * mutual_inductive_body => line true x.1 x.2) envs).
