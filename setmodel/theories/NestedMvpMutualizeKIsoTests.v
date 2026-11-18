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
