(* Distributed under the terms of the MIT license. *)
(** Run 23, steps (1a) and (1b, below): tests of the type-level [conv_up_Ind] conversion
    case [NestedMvpConv.mvp_cv_upind], read only at an oracle with the mode
    flag [mvp_fasb] on ([mvp_orc_fas]).  The container is the constraint-free
    polymorphic [polybox@{u} (A : Type@{u}) : Type@{u} := pbx : A -> polybox A]
    of [ModelNestedEnvTests], declared with the variance [Irrelevant]
    ([vpb_env]); the comparison is [polybox@{Set} nat] against
    [polybox@{Type1} (tUp Set Type1 nat)] at [Type@{Type1}]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpStripPass ModelNestedGenv
  ModelNestedEnv ModelNestedEnvTests NestedMvpZeta SupportedNestedSpec ModelNestedNewInd NestedMvpElab.

Module ModelNestedUpIndTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import T := ModelNestedEnvTests.ModelNestedEnvTests Z C.
  Local Open Scope bs_scope.

  Definition with_var (v : option (list Variance.t)) (m : mutual_inductive_body) : mutual_inductive_body :=
    Build_mutual_inductive_body m.(ind_finite) m.(ind_npars) m.(ind_npars_rec) m.(ind_params) m.(ind_bodies)
      m.(ind_universes) v.
  Definition vpb_env v := (polybox_name, InductiveDecl (with_var v (polybox_block UnivConstraintSet.empty))) :: idx_fn_env.
  Definition ut1 : Universe.t := Universe.make LevelExpr.type1.
  Definition pb (u : Universe.t) (a : term) := tInd (mkInd polybox_name 0) [u] [a].
  Definition s1 : sort := subst_instance_sort [ut1] nmc_us.
  Definition orc_ok : mvp_orc := mvp_orc_check UnivConstraintSet.empty [].
  Definition cv (o : mvp_orc) env (s : sort) (A B : term) : bool :=
    mvp_cv_ext (lookup_global env) mvp_poly_inst (orc := o) [] [] s A B.
  Definition irr := Some [Variance.Irrelevant].
  Definition upnat := tUp Sort.type0 Sort.type1 nmc_nat.

  (** Accepted at [mvp_orc_fas orc_ok] only; the same inputs with the flag
      off (every oracle before run 23) refuse. *)
  Example upind_accept :
    (cv (mvp_orc_fas orc_ok) (vpb_env irr) s1 (pb nmc_uset nmc_nat) (pb ut1 upnat),
     cv orc_ok (vpb_env irr) s1 (pb nmc_uset nmc_nat) (pb ut1 upnat),
     cv (mvp_orc_base orc_ok) (vpb_env irr) s1 (pb nmc_uset nmc_nat) (pb ut1 upnat),
     cv mvp_orc_none (vpb_env irr) s1 (pb nmc_uset nmc_nat) (pb ut1 upnat))
    = (true, false, false, false).
  Proof. vm_compute. reflexivity. Qed.

  (** Refused neighbours, all at the flag on: no variance (the shipped
      [polybox], and FAS's rule needs one); an [Invariant] variance with a
      moved instance; an argument that is not the left one under one lift;
      the comparison at another sort than the right node's; an oracle that
      grants no lift; the lift in the wrong direction. *)
  Example upind_refuse :
    (cv (mvp_orc_fas orc_ok) (vpb_env None) s1 (pb nmc_uset nmc_nat) (pb ut1 upnat),
     cv (mvp_orc_fas orc_ok) (vpb_env (Some [Variance.Invariant])) s1 (pb nmc_uset nmc_nat) (pb ut1 upnat),
     cv (mvp_orc_fas orc_ok) (vpb_env irr) s1 (pb nmc_uset nmc_nat) (pb ut1 (tUp Sort.type0 Sort.type1 polybox_nat)),
     cv (mvp_orc_fas orc_ok) (vpb_env irr) Sort.type0 (pb nmc_uset nmc_nat) (pb ut1 upnat),
     cv (mvp_orc_fas mvp_orc_none) (vpb_env irr) s1 (pb nmc_uset nmc_nat) (pb ut1 upnat),
     cv (mvp_orc_fas orc_ok) (vpb_env irr) (subst_instance_sort [nmc_uset] nmc_us) (pb ut1 upnat) (pb nmc_uset nmc_nat))
    = (false, false, false, false, false, false).
  Proof. vm_compute. reflexivity. Qed.

  (** The pinned identical argument ([up_shape_id]) is accepted as well. *)
  Example upind_same_arg :
    cv (mvp_orc_fas orc_ok) (vpb_env irr) s1 (pb nmc_uset nmc_nat) (pb ut1 nmc_nat) = true.
  Proof. vm_compute. reflexivity. Qed.
  (** ** Step (1b): [conv_Construct_irr] then ι ([NestedMvpNorm.nc_iirr]),
      read only at the flag [mvp_nirr] on.  The redex is a match at the
      predicate instance [Type1] and parameter [tUp Set Type1 nat] on the
      node [pbx@{Set} nat t]. *)
  Definition an : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
  Definition pbx (u : Universe.t) (a t : term) := tConstruct (mkInd polybox_name 0) 0 [u] [a; t].
  Definition iredex (pu : Universe.t) (pp : term) (c : term) :=
    tCase (mk_case_info (mkInd polybox_name 0) 1 Relevant)
      {| pparams := [pp]; pindices := []; psort := Sort.type0; puinst := [pu];
         pcontext := [vass an Sort.type0 (pb pu pp)]; preturn := nmc_nat |}
      c [mk_branch [vass an Sort.type0 (tRel 0)] (tRel 0)].
  Definition nr (fl : mvp_nfl) v c t := mvp_nred (nfl := fl) (lookup_global (vpb_env v)) c t.

  Example iirr_accept :
    (nr mvp_nfl_on irr nc_iirr (iredex ut1 upnat (pbx nmc_uset nmc_nat (tRel 7))),
     nr mvp_nfl_off irr nc_iirr (iredex ut1 upnat (pbx nmc_uset nmc_nat (tRel 7))),
     nr mvp_nfl_on irr nc_iota (iredex ut1 upnat (pbx nmc_uset nmc_nat (tRel 7))))
    = (Some (tRel 7), None, None).
  Proof. vm_compute. reflexivity. Qed.

  (** Refused neighbours at the flag on: no variance; [Invariant]; a
      predicate parameter that is not the node's under one lift; a moved
      field type that is not a lift of the old one. *)
  Example iirr_refuse :
    (nr mvp_nfl_on None nc_iirr (iredex ut1 upnat (pbx nmc_uset nmc_nat (tRel 7))),
     nr mvp_nfl_on (Some [Variance.Invariant]) nc_iirr (iredex ut1 upnat (pbx nmc_uset nmc_nat (tRel 7))),
     nr mvp_nfl_on irr nc_iirr (iredex ut1 polybox_nat (pbx nmc_uset nmc_nat (tRel 7))),
     nr mvp_nfl_on irr nc_iirr (iredex ut1 (tUp Sort.type0 Sort.type1 polybox_nat) (pbx nmc_uset nmc_nat (tRel 7))))
    = (None, None, None, None).
  Proof. vm_compute. reflexivity. Qed.

  (** The same instance (no move) also replays (variance-free positions are
      equal), and agrees with the plain ι step. *)
  Example iirr_same :
    (nr mvp_nfl_on irr nc_iirr (iredex nmc_uset nmc_nat (pbx nmc_uset nmc_nat (tRel 7))),
     nr mvp_nfl_off irr nc_iota (iredex nmc_uset nmc_nat (pbx nmc_uset nmc_nat (tRel 7))))
    = (Some (tRel 7), Some (tRel 7)).
  Proof. vm_compute. reflexivity. Qed.
  (** ** Step (1c): [conv_upA_beta] ([NestedMvpNorm.nc_upab]), read only at
      the flag on.  [f : nat -> Set] lifted along its arity to [Type1]. *)
  Definition arS := tProd an Sort.type0 (Sort.super Sort.type0) nmc_nat (tSort Sort.type0).
  Definition uapp (P : term) (f a : term) :=
    match P with tProd na sA sB A B => tApp na sA sB A B f a | _ => f end.
  Definition upa_redex (a : term) := uapp (arity_up arS Sort.type1) (tUpA arS Sort.type1 (tRel 3)) a.

  Example upab_accept :
    (nr mvp_nfl_on irr nc_upab (upa_redex (tRel 0)),
     nr mvp_nfl_off irr nc_upab (upa_redex (tRel 0)),
     nr mvp_nfl_on irr nc_beta (upa_redex (tRel 0)))
    = (Some (tUp Sort.type0 Sort.type1 (uapp arS (tRel 3) (tRel 0))), None, None).
  Proof. vm_compute. reflexivity. Qed.

  (** Refused neighbours: the application annotated at the unlifted arity;
      a lift along a non-arity. *)
  Example upab_refuse :
    (nr mvp_nfl_on irr nc_upab (uapp arS (tUpA arS Sort.type1 (tRel 3)) (tRel 0)),
     nr mvp_nfl_on irr nc_upab (uapp (arity_up (tProd an Sort.type0 Sort.type0 nmc_nat nmc_nat) Sort.type1)
        (tUpA (tProd an Sort.type0 Sort.type0 nmc_nat nmc_nat) Sort.type1 (tRel 3)) (tRel 0)))
    = (None, None).
  Proof. vm_compute. reflexivity. Qed.

  (** Run 23, ruling 2: the elaborator inserts an arity lift [tUpA] for a
      function at [arS] expected at [arity_up arS Type1], erased by the
      pin; the gate's inference types it only under a [mvp_fasb] oracle,
      and the application of the lifted function then reduces by
      [nc_upab]. *)
  Definition gfa : context := [vass an (Sort.super Sort.type0) arS].
  Definition upa0 := tUpA arS Sort.type1 (tRel 0).
  Definition inf o t := mvp_infer_app (lookup_global (vpb_env irr)) mvp_poly_inst (orc:=o) gfa t.
  Example elab_upa :
    (NestedMvpElab.mvp_elab_coerce (tRel 0) (Some arS) (arity_up arS Sort.type1) == upa0,
     NestedMvpElab.mvp_pin_erase upa0 == tRel 0,
     NestedMvpElab.mvp_elab_coerce (tRel 0) (Some arS) arS == tRel 0)
    = (true, true, true).
  Proof. vm_compute. reflexivity. Qed.
  Example infer_upa :
    (option_map (fun T => T == arity_up arS Sort.type1) (inf (mvp_orc_fas orc_ok) upa0),
     inf orc_ok upa0, inf mvp_orc_none upa0,
     (* a lift to the same sort is typed (leq is reflexive); refused: a non-arity annotation *)
     inf (mvp_orc_fas orc_ok) (tUpA arS Sort.type0 (tRel 0)) == None,
     inf (mvp_orc_fas orc_ok) (tUpA (tProd an Sort.type0 Sort.type0 nmc_nat nmc_nat) Sort.type1 (tRel 0)) == None)
    = (Some true, None, None, false, true).
  Proof. vm_compute. reflexivity. Qed.
End ModelNestedUpIndTests.
