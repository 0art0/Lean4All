(* Distributed under the terms of the MIT license. *)
(** Run 77 (V2, design K), route R1: the isomorphism terms on a toy, and the
    structural guard on them.

    RoseL over list, Tree over RoseL ([r74_rl_env]): design K replaces RoseL
    by the block [tg] with bodies [RoseL'] (0) and [listC] (1), [listC] the
    copy of [list] at [RoseL' A]; [list] itself stays in Σ′.  The
    isomorphism between the copy and the container at the completed type is

      from : forall A, listC A -> list (RoseL' A)
        := fix from A l := match l with nilC => nil | consC r l' => cons r (from A l') end
      to   : forall A, list (RoseL' A) -> listC A
        := fix to A l := match l with nil => nilC | cons r l' => consC r (to A l') end

    [from] recurses on the copy (block [tg]), [to] on the kept container
    ([list]); both are recursor-shaped, and the structural guard
    ([FixShape.skeleton_accepted], what [GuardDef.structural_guard Fix]
    computes) accepts both over Σ′.  Over the arities environment of Σ′ (the
    block [tg] without constructors, [ind_kelim = None]) the guard rejects
    [from] and every fixpoint on [tg] (STR-K (c), guard part), and still
    accepts [to] (it never looks [tg] up as the recursive inductive).

    Typing of the terms is not checked here (see the handoff, run 77). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer NestedMvpCompileTests ModelNestedGenv NestedMvpMutualize NestedMvpMutualizeK
  NestedMvpMutualizeTests.

Local Open Scope bs_scope.
#[local] Instance r77_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

Definition r77_E := mvp_env_k r74_rl_env.
Definition r77_tg := mvp_rho_k r74_rl_env r74_rl_name.
Definition r77_Σ := mk_global_env ContextSet.empty r77_E Retroknowledge.empty.

(** Σ′ = [Tree; tg; list], and [tg] is the RoseL target. *)
Example r77_E_names : map fst r77_E = [nm_source; r77_tg; nmc_list_name].
Proof. vm_compute. reflexivity. Qed.

Definition i_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition i_s0 := Sort.type0.
Definition i_s1 := Sort.type1.
Definition i_ty := tSort Sort.type0.
Definition i_lam A t := tLambda i_name i_s1 i_s0 A i_ty t.
Definition i_lam0 A t := tLambda i_name i_s0 i_s0 A i_ty t.
Definition i_app u v := tApp i_name i_s0 i_s0 i_ty i_ty u v.
Definition i_rose (A : term) := tInd (mkInd r77_tg 0) [] [A].
Definition i_listC (A : term) := tInd (mkInd r77_tg 1) [] [A].
Definition i_list (A : term) := tInd (mkInd nmc_list_name 0) [] [A].
Definition i_pred (A : term) :=
  {| pparams := [A]; pindices := []; psort := i_s0; puinst := [];
     pcontext := [vass i_name i_s0 i_ty]; preturn := i_ty |}.
Definition i_two := [vass i_name i_s0 i_ty; vass i_name i_s0 i_ty].

(** [from A l]: fixpoint variable 0, under [A] (1) and [l] (0); in the
    [consC] branch [r] is 1 and [l'] is 0. *)
Definition r77_from : mfixpoint :=
  [{| dname := i_name; dsort := i_s0; rarg := 1;
      dtype := tProd i_name i_s1 i_s0 i_ty (tProd i_name i_s0 i_s0 (i_listC (tRel 0)) (i_list (i_rose (tRel 1))));
      dbody := i_lam i_ty (i_lam0 (i_listC (tRel 0))
        (tCase (mk_case_info (mkInd r77_tg 1) 1 Relevant) (i_pred (tRel 1)) (tRel 0)
           [mk_branch [] (tConstruct (mkInd nmc_list_name 0) 0 [] [i_rose (tRel 1)]);
            mk_branch i_two (tConstruct (mkInd nmc_list_name 0) 1 []
              [i_rose (tRel 3); tRel 1; i_app (i_app (tRel 4) (tRel 3)) (tRel 0)])])) |}].

Definition r77_to : mfixpoint :=
  [{| dname := i_name; dsort := i_s0; rarg := 1;
      dtype := tProd i_name i_s1 i_s0 i_ty (tProd i_name i_s0 i_s0 (i_list (i_rose (tRel 0))) (i_listC (tRel 1)));
      dbody := i_lam i_ty (i_lam0 (i_list (i_rose (tRel 0)))
        (tCase (mk_case_info (mkInd nmc_list_name 0) 1 Relevant) (i_pred (i_rose (tRel 1))) (tRel 0)
           [mk_branch [] (tConstruct (mkInd r77_tg 1) 0 [] [tRel 1]);
            mk_branch i_two (tConstruct (mkInd r77_tg 1) 1 []
              [tRel 3; tRel 1; i_app (i_app (tRel 4) (tRel 3)) (tRel 0)])])) |}].

Example r77_from_accepted : FixShape.skeleton_accepted r77_Σ r77_from = true.
Proof. vm_compute. reflexivity. Qed.
Example r77_to_accepted : FixShape.skeleton_accepted r77_Σ r77_to = true.
Proof. vm_compute. reflexivity. Qed.

(** A call on the argument itself is rejected (sanity check of the test). *)
Definition r77_from_bad : mfixpoint :=
  [{| dname := i_name; dsort := i_s0; rarg := 1;
      dtype := tProd i_name i_s1 i_s0 i_ty (tProd i_name i_s0 i_s0 (i_listC (tRel 0)) (i_list (i_rose (tRel 1))));
      dbody := i_lam i_ty (i_lam0 (i_listC (tRel 0))
        (tCase (mk_case_info (mkInd r77_tg 1) 1 Relevant) (i_pred (tRel 1)) (tRel 0)
           [mk_branch [] (tConstruct (mkInd nmc_list_name 0) 0 [] [i_rose (tRel 1)]);
            mk_branch i_two (i_app (i_app (tRel 4) (tRel 3)) (tRel 2))])) |}].
Example r77_from_bad_rejected : FixShape.skeleton_accepted r77_Σ r77_from_bad = false.
Proof. vm_compute. reflexivity. Qed.

(** ** The arities environment of Σ′ at [tg] (STR-K (c), guard part) *)
Definition r77_tg_block : mutual_inductive_body :=
  match lookup_env r77_Σ r77_tg with Some (InductiveDecl m) => m | _ => r74_rl_block end.
Definition r77_Σar := mk_global_env ContextSet.empty
  ((r77_tg, InductiveDecl (arities_decl r77_tg_block)) :: tl (tl r77_E)) Retroknowledge.empty.

Example r77_from_rejected_ar : FixShape.skeleton_accepted r77_Σar r77_from = false.
Proof. vm_compute. reflexivity. Qed.
Example r77_to_accepted_ar : FixShape.skeleton_accepted r77_Σar r77_to = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- run 211: merged from NestedMvpMutualizeKKeptTests.v ---- *)
(** Run 78 (R1′, OBL-B): the decidable re-check [mvp_k_keptb_std] of a kept
    block, renamed by ρ, over Σ′ (the K-mutualized prefix).

    - Rose over Box, Tree over Rose: Tree is kept and renamed onto the
      compiled Rose block; Box is kept verbatim.
    - The same over list (RoseL).
    - ListTree over list: nothing replaced, ListTree re-checked as is.
    - Refused neighbour: a Tree whose constructor argument mentions a
      variable that is out of scope. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer SupportedNestedSpec NestedRepeatedSpecializationTests NestedMvpCompileTests ModelNestedGenv
  NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeTests NestedMvpMutualizeKKept.

Local Open Scope bs_scope.
#[local] Existing Instance config.prop_checker_flags.
#[local] Instance r78_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

(** The check of the head block of [decls] (kept), renamed, over Σ′ of the tail. *)
Definition r78_kept (all decls : global_declarations) : bool :=
  let cs := mvp_k_conts all in
  match decls with
  | (kn, InductiveDecl md) :: rest =>
    let d' := (mvp_mutualize_k cs rest).1 in
    let md' := mvp_rename_mib (mvp_rho (mvp_mutualize_k cs rest).2) md in
    negb (mvp_k_replb cs kn md) &&
    mvp_k_keptb_std (mk_global_env ContextSet.empty d' Retroknowledge.empty) kn md'
  | _ => false
  end.

(** ** Rose over Box, Tree over Rose *)
Example r78_rb_tree : r78_kept r74_rb_env r74_rb_env = true.
Proof. vm_compute. reflexivity. Qed.
Example r78_rb_box : r78_kept r74_rb_env [(nm_target, InductiveDecl nmd_parameter_block)] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Rose over list, Tree over Rose *)
Example r78_rl_tree : r78_kept r74_rl_env r74_rl_env = true.
Proof. vm_compute. reflexivity. Qed.

(** ** ListTree over list: nothing replaced *)
Example r78_lt : r78_kept r74_lt_env r74_lt_env = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Refused neighbours *)
(** Tree over Σ′ without the renaming ρ: it still mentions Rose, which Σ′ no
    longer declares (Rose was replaced by its compiled block), so the
    re-check fails. *)
Definition r78_kept_unrenamed (all decls : global_declarations) : bool :=
  let cs := mvp_k_conts all in
  match decls with
  | (kn, InductiveDecl md) :: rest =>
    mvp_k_keptb_std (mk_global_env ContextSet.empty (mvp_mutualize_k cs rest).1 Retroknowledge.empty) kn md
  | _ => false
  end.
Example r78_rb_tree_unrenamed : r78_kept_unrenamed r74_rb_env r74_rb_env = false.
Proof. vm_compute. reflexivity. Qed.
Example r78_rl_tree_unrenamed : r78_kept_unrenamed r74_rl_env r74_rl_env = false.
Proof. vm_compute. reflexivity. Qed.

(** A Tree whose second constructor has an out-of-scope argument type. *)
Definition r78_bad_view :=
 {| nbv_name := "Tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("leaf",ncv_result []);("node", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tRel 7)) (ncv_result []))] |}.
Definition r78_bad_env :=
  (nm_source, InductiveDecl (nested_declaration_block nm_source Monomorphic_ctx [] [r78_bad_view] [])) :: r74_rl_E1.
Example r78_bad : r78_kept r78_bad_env r78_bad_env = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- run 211: merged from NestedMvpMutualizeKLastTests.v ---- *)
(** Run 77 (V2, design K): the O-POS restriction (i) on toys and on the real
    environment.

    - Rose over Box, Tree over Rose: Tree (kept, nesting through the replaced
      Rose) is the newest declaration, so [mvp_k_lastb] holds.
    - The same with a constant declared after Tree: R_K still holds, but Tree
      is no longer the newest declaration, so [mvp_k_lastb] fails (and with it
      the full condition [mvp_k_okb]).
    - Rose over list (RoseL): holds.  ListTree over list: nothing replaced,
      holds.
    - The real environment: [typing] (kept, nesting through the replaced
      [convSpec0]) is the newest declaration, so [mvp_k_okb] holds. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer SupportedNestedSpec NestedRepeatedSpecializationTests NestedMvpCompileTests ModelNestedGenv
  NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeTests NestedMvpMutualizeKTests NestedMvpMutualizeKLast.
Import MetaRocq.SetModel.Nested.NestedMvpMutualizeK.NestedMvpMutualizeKScan.

Local Open Scope bs_scope.

Definition r77_ok (decls : global_declarations) := mvp_k_okb (mvp_k_conts decls) decls.
Definition r77_last (decls : global_declarations) := mvp_k_lastb (mvp_k_conts decls) decls.

(** ** Rose over Box, Tree over Rose: Tree is the newest declaration *)
Example r77_rb_ok : r77_ok r74_rb_env = true.
Proof. vm_compute. reflexivity. Qed.
(** Tree is the only kept block nesting through a replaced container. *)
Example r77_rb_tree_nests :
  mvp_k_nestsb (mvp_k_repl (mvp_k_conts r74_rb_env) r74_rb_env) nm_source nrs_tree_block = true.
Proof. vm_compute. reflexivity. Qed.

(** ** A declaration after Tree: R_K holds, O-POS fails *)
Definition r77_rbc_env := (r76_c, ConstantDecl (r76_axiom r76_box_nat)) :: r74_rb_env.
Example r77_rbc_cond : r76_cond r77_rbc_env = true.
Proof. vm_compute. reflexivity. Qed.
Example r77_rbc_last : r77_last r77_rbc_env = false.
Proof. vm_compute. reflexivity. Qed.
Example r77_rbc_ok : r77_ok r77_rbc_env = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Rose over list, ListTree over list *)
Example r77_rl_ok : r77_ok r74_rl_env = true.
Proof. vm_compute. reflexivity. Qed.
Example r77_lt_ok : r77_ok r74_lt_env = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The real environment *)
Example r77_real_ok : r77_ok r76_real_decls = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- run 211: merged from NestedMvpElabDTests.v ---- *)
(** * Tests of the run 79 elaborator variant [NestedMvpElabD]

    - On the toy blocks of [NestedMvpElabTests] the variant is the original
      elaborator (no binder domain unfolds).
    - On the real block [typing] over [el_rest_b], with the permissive lift
      oracle of the run 78 probes ([mvp_upb := true]; not a sound oracle, see
      the handoff, run 79), the 19 constructors pass the check
      [mvp_k_ctorb] of [NestedMvpMutualizeKCheck] (18 with the original
      elaborator: [type_Case] fails), and the variant differs from the
      original by the pin (a binder domain changes). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMutualSyntaxTests NestedMvpReannot NestedMvpElab NestedMvpElabD NestedMvpElabTests
  NestedMvpInfer NestedMvpConv NestedMvpConvD NestedMvpTarget NestedMvpMutualizeKCheck NestedMvpMutualizeKKept.
Import PCUICAst PCUICEnvironment.

Module NestedMvpElabDTests.
#[local] Existing Instance config.default_checker_flags.

Example eld_toys :
  (mvp_elabd_block (lookup_global el_k1e) nm_source el_k1_single0 == el_block el_k1e el_k1_single0,
   mvp_elabd_block (lookup_global el_k1e) nm_source el_k1_multi0 == el_block el_k1e el_k1_multi0,
   mvp_elabd_block (lookup_global el_k1e) nm_source el_k1_single == el_block el_k1e el_k1_single) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

Definition eld_orc_all : mvp_orc :=
  {| mvp_upb := fun _ _ => true; mvp_tbl := []; mvp_extb := true; mvp_fasb := false |}.

Section Real.
#[local] Instance eld_orc : mvp_orc := mvp_orc_fas eld_orc_all.

Definition eld_ctors (md : mutual_inductive_body) : list bool :=
  let lka := mvp_ext_lookup el_rest_b el_kn md in
  let cva := mvp_k_cv lka el_rest_b in
  match md.(ind_bodies) with
  | b0 :: _ => map (mvp_k_ctorb lka cva (fun _ => true) el_kn md 0 b0) b0.(ind_ctors)
  | [] => []
  end.

Definition eld_md := mvp_elabd_block (lookup_global el_rest_b) el_kn typing_block.
Definition eld_md0 := mvp_elab_block (lookup_global el_rest_b) el_kn typing_block.

Example eld_typing_ctors :
  (#|filter id (eld_ctors eld_md)|, #|eld_ctors eld_md|, mvp_pin_blockb eld_md eld_md0) = (21, 21, false).
(* (20, 20, false) before the string literal node, which adds the 21st constructor [type_Str]; it is accepted. *)
(* (19, 20, false) before run 157: [type_Nat] was refused at its argument [lookup_env Σ.1 key = ...], where [Σ.1 : global_env_ext] must convert to the domain of [fst] at its template instance; run 157 adds the entry [mvp_cv_d2ul] (unfolding, then [mvp_cv_d2u]) to [mvp_k_cv] (design/R157-typeNat.md). The third component compares with the original elaborator and stays [false]. *)
(* (19, 19, false) before the merge of fully-annotated-syntax in run 152, which adds the 20th constructor [type_Nat]; it is the one refused here (probe r153/ProbeD.v). *)
(* (17, 19, false) with template [BasicAst.def] before the nested lifted-argument step [mvp_cv_upnd] of [mvp_k_cv]. *)
Proof. vm_compute. reflexivity. Qed.
End Real.
End NestedMvpElabDTests.
