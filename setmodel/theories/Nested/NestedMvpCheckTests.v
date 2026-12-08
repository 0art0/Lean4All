(* Distributed under the terms of the MIT license. *)
(** The end-to-end target theorem on GuardTree = leaf | node (GuardBox GuardTree).

    Every checked restriction is discharged by computation; the only
    hypotheses are the well-formedness (and model) of the base environment
    containing GuardBox and the source typing [on_inductive] of GuardTree. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedSpec SupportedNestedSpec NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedMvpCompile NestedMvpCompileTests ModelNestedBlockRealization SetTheory NestedMvpTarget NestedMvpBodyCheck.
From Stdlib Require Import ssreflect ssrbool.
(* E2: the checks of this file are stated at the external inputs that refuse
   every lift ([mvp_orc_none]), i.e. at the gate as it was before E2. *)
#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

Lemma nmbc_fresh_source : fresh_global nm_source nmc_env.
Proof. repeat constructor; cbn; discriminate. Qed.

Lemma nmbc_fresh_target : fresh_global nmb_target nmc_env.
Proof. repeat constructor; cbn; discriminate. Qed.

Lemma nmbc_distinct : nm_source <> nmb_target.
Proof. discriminate. Qed.

Lemma nmbc_params : forallb is_assumption guard_tree_block.(ind_params) = true.
Proof. reflexivity. Qed.

Lemma nmbc_deps : mvp_deps_okb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. vm_compute; reflexivity. Qed.

(* Run 47: stated apart (it was an inline [ltac:(vm_compute; reflexivity)]
   argument below): [mvp_indexed_capb] now reads the flag record
   ([mvp_rx]), which has to be resolved before the computation. *)
Lemma nmbc_indexed : mvp_indexed_capb nmc_env nm_source nmb_target guard_tree_block = true.
Proof. vm_compute; reflexivity. Qed.

Section GuardTree.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (univs : ContextSet.t) (retro : Retroknowledge.t)
  (wfbase : wf (mk_global_env univs nmc_env retro))
  (hud : on_udecl univs guard_tree_block.(ind_universes))
  (source : on_inductive (lift_typing typing) (mk_global_env univs nmc_env retro, guard_tree_block.(ind_universes))
     nm_source guard_tree_block).

Theorem nmbc_guard_tree_target :
  wf (mk_global_env univs ((nmb_target, InductiveDecl nmc_out) :: nmc_env) retro) ×
  (on_inductive (lift_typing typing) (mk_global_env univs nmc_env retro, guard_tree_block.(ind_universes))
     nmb_target nmc_out ×
   (supported_decl nmb_target nmc_out /\ plain_decl nmb_target nmc_out) ×
   forall sel, iblock_shape nmc_out sel).
Proof.
  exact (mvp_compiled_target_environment univs retro nmc_env nm_source nmb_target guard_tree_block
    wfbase hud nmbc_fresh_source nmbc_fresh_target nmbc_distinct source nmc_source_ok nmc_block_ok
    nmbc_params nmbc_indexed nmc_fields_ok nmc_copies_valid nmc_order_ok nmc_copy_sorts (mvp_copy_okb_capb _ _ _ _ eq_refl nmc_copy_ok nmbc_deps) nmbc_deps (mvp_s2_keys_okb_off _ _ _ _ eq_refl)).
Qed.
End GuardTree.

Module NmbcModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import M := MvpCompiledTargetModel Z C.
Import M.T.

Theorem nmbc_guard_tree_model {cf : checker_flags} univs retro :
  wf (mk_global_env univs nmc_env retro) -> env_model (mk_global_env univs nmc_env retro) ->
  on_udecl univs guard_tree_block.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs nmc_env retro, guard_tree_block.(ind_universes))
    nm_source guard_tree_block ->
  wf (mk_global_env univs ((nmb_target, InductiveDecl nmc_out) :: nmc_env) retro) ×
  env_model (mk_global_env univs ((nmb_target, InductiveDecl nmc_out) :: nmc_env) retro).
Proof.
  intros wfbase model hud source.
  exact (mvp_compiled_target_model univs retro nmc_env nm_source nmb_target guard_tree_block
    wfbase model hud nmbc_fresh_source nmbc_fresh_target nmbc_distinct source nmc_source_ok nmc_block_ok
    nmbc_params nmbc_indexed nmc_fields_ok nmc_copies_valid nmc_order_ok nmc_copy_sorts (mvp_copy_okb_capb _ _ _ _ eq_refl nmc_copy_ok nmbc_deps) nmbc_deps).
Qed.
End NmbcModel.

(* ---- run 211: merged from NestedMvpInferXTests.v ---- *)
(** Run 15 (K'): verdict tests for [mvp_infer_x] on the M2 opaque key
    [fun j => match j with O => nat | S _ => nat end] (target reference
    replaced by [nat], as in the gate's abstracted form). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntaxTests NestedMvpCompileTests NestedMvpInfer NestedMvpInferX.

Definition r15_jcase (T : term) := tCase (mk_case_info (mkInd nmc_nat_name 0) 0 Relevant)
 {| puinst := []; psort := Sort.type1; pparams := []; pindices := [];
    pcontext := [vass nm_name Sort.type0 nmc_nat]; preturn := tSort Sort.type0 |}
 (tRel 0) [{| bcontext := []; bbody := T |}; {| bcontext := [vass nm_name Sort.type0 nmc_nat]; bbody := nmc_nat |}].
Definition r15_key (T : term) := tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (r15_jcase T).
Definition r15_key_ty := tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0).

Example r15_inferx_key :
  mvp_check_x (lookup_global nmc_mix_env) mvp_mono_inst mvp_sort_free [] (r15_key nmc_nat) r15_key_ty = true.
Proof. vm_compute. reflexivity. Qed.

(** With a hole variable [x : Type0] in place of the target reference. *)
Example r15_inferx_hole :
  mvp_check_x (lookup_global nmc_mix_env) mvp_mono_inst mvp_sort_free
    [vass nm_name Sort.type1 (tSort Sort.type0)] (r15_key (tRel 1)) (lift0 1 r15_key_ty) = true.
Proof. vm_compute. reflexivity. Qed.

(** A mistyped branch is refused. *)
Example r15_inferx_bad :
  mvp_check_x (lookup_global nmc_mix_env) mvp_mono_inst mvp_sort_free [] (r15_key (tRel 0)) r15_key_ty = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- run 211: merged from NestedMvpNormTests.v ---- *)
(** * Verdict tests for the reduction certificates of [NestedMvpNorm]

    Accepted steps and their refused neighbours.  The checker is not wired to
    the gate yet (item 3, option N-B, part (i)), so these tests only pin the
    replay function. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpNorm.

Definition tn_x : aname := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.
Definition tn_y : aname := {| binder_name := nNamed "y"; binder_relevance := Relevant |}.
Definition tn_i : aname := {| binder_name := nNamed "x"; binder_relevance := Irrelevant |}.
Definition tn_s : sort := Sort.sProp.
Definition tn_lk0 : kername -> option global_decl := fun _ => None.

(** The application node and the lambda agree on the domain, the codomain and
    the sort of the domain; the two binder NAMES differ. *)
Definition tn_redex (na' : aname) (A' : term) : term :=
  tApp tn_x tn_s tn_s (tRel 5) (tRel 6) (tLambda na' tn_s tn_s A' (tRel 6) (tRel 0)) (tRel 3).

Example tn_beta_accepted : mvp_nred tn_lk0 nc_beta (tn_redex tn_y (tRel 5)) = Some (tRel 3).
Proof. reflexivity. Qed.
(** Refused neighbours: another domain on the lambda; another relevance. *)
Example tn_beta_domain_refused : mvp_nred tn_lk0 nc_beta (tn_redex tn_y (tRel 4)) = None.
Proof. reflexivity. Qed.
Example tn_beta_relevance_refused : mvp_nred tn_lk0 nc_beta (tn_redex tn_i (tRel 5)) = None.
Proof. reflexivity. Qed.
(** A certificate that does not match the term is refused. *)
Example tn_beta_not_redex : mvp_nred tn_lk0 nc_beta (tRel 0) = None.
Proof. reflexivity. Qed.
Example tn_iota_not_redex : mvp_nred tn_lk0 nc_iota (tn_redex tn_y (tRel 5)) = None.
Proof. reflexivity. Qed.
Example tn_scrut_not_case : mvp_nred tn_lk0 (nc_scrut nc_id) (tRel 0) = None.
Proof. reflexivity. Qed.

(** Congruences: under a lift, in the function and the argument of an
    application, in an argument of an inductive node, in sequence. *)
Example tn_up : mvp_nred tn_lk0 (nc_up nc_beta) (tUp tn_s tn_s (tn_redex tn_y (tRel 5)))
  = Some (tUp tn_s tn_s (tRel 3)).
Proof. reflexivity. Qed.
Example tn_arg : mvp_nred tn_lk0 (nc_arg nc_beta) (tApp tn_x tn_s tn_s (tRel 1) (tRel 2) (tRel 7) (tn_redex tn_y (tRel 5)))
  = Some (tApp tn_x tn_s tn_s (tRel 1) (tRel 2) (tRel 7) (tRel 3)).
Proof. reflexivity. Qed.
Example tn_seq_refused : mvp_nred tn_lk0 (nc_seq nc_beta nc_beta) (tn_redex tn_y (tRel 5)) = None.
Proof. reflexivity. Qed.
Example tn_zeta : mvp_nred tn_lk0 nc_zeta (tLetIn tn_x tn_s (tRel 3) (tRel 5) (tRel 0) (tRel 6)) = Some (tRel 3).
Proof. reflexivity. Qed.

(** Delta needs a constant WITH a body in the environment. *)
Example tn_delta_unknown : mvp_nred tn_lk0 nc_delta (tConst (MPfile [], "c") []) = None.
Proof. reflexivity. Qed.
Definition tn_lk1 (body : option term) : kername -> option global_decl := fun _ =>
  Some (ConstantDecl {| cst_type := tRel 0; cst_body := body; cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false |}).
Example tn_delta_accepted : mvp_nred (tn_lk1 (Some (tRel 1))) nc_delta (tConst (MPfile [], "c") []) = Some (tRel 1).
Proof. reflexivity. Qed.
Example tn_delta_axiom_refused : mvp_nred (tn_lk1 None) nc_delta (tConst (MPfile [], "c") []) = None.
Proof. reflexivity. Qed.

(* ---- run 211: merged from ModelNestedUpIndATests.v ---- *)
(** Run 48: tests of the lift push through a telescope with an arity entry
    ([NestedMvpNorm.nc_upinda], [NestedMvpUpIndA.mvp_nupinda]), read only at
    the normaliser switch on.  The container is the constraint-free
    polymorphic
    [psig@{u v} (A : Type@{u}) (P : A -> Type@{v}) : Type@{max(u,v)}]
    (the telescope of [sigT]; no constructor is needed, the step reads the
    declaration's telescope, variance and sort only), declared with the
    variance [[Irrelevant; Irrelevant]].  The redex is
    [tUp Set Type1 (psig@{Set,Set} nat (fun _ : nat => nat))]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMvpCompileTests NestedMvpUpInd NestedMvpUpIndA NestedMvpNorm.
Import PCUICEnvironment.
Local Open Scope bs_scope.

Definition r48_lu : Universe.t := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition r48_lv : Universe.t := Universe.make (LevelExpr.make (Level.lvar 1)).
Definition r48_an : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition r48_ar (A : term) (su sv : sort) : term := tProd r48_an su (Sort.super sv) A (tSort sv).
Definition r48_psig_name : kername := (MPfile [], "psig").
Definition r48_psig_body (indices : context) : one_inductive_body :=
  {| ind_name := "psig"; ind_indices := indices; ind_sort := sType (Universe.sup r48_lu r48_lv);
     ind_type := tSort (sType (Universe.sup r48_lu r48_lv)); ind_type_sort := Sort.super (sType (Universe.sup r48_lu r48_lv));
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
(** [params] is in context order: the family first. *)
Definition r48_psig_params (dom : term) : context :=
  [vass r48_an (Sort.sort_of_product (sType r48_lu) (Sort.super (sType r48_lv))) (r48_ar dom (sType r48_lu) (sType r48_lv));
   vass r48_an (Sort.super (sType r48_lu)) (tSort (sType r48_lu))].
Definition r48_psig_decl (fin : recursivity_kind) (v : option (list Variance.t)) (cs : UnivConstraintSet.t) (dom : term) :=
  {| ind_finite := fin; ind_npars := 2; ind_npars_rec := 2; ind_params := r48_psig_params dom;
     ind_bodies := [r48_psig_body []]; ind_universes := Polymorphic_ctx ([nAnon; nAnon], cs); ind_variance := v |}.
Definition r48_irr2 := Some [Variance.Irrelevant; Variance.Irrelevant].
Definition r48_env := [(r48_psig_name, InductiveDecl (r48_psig_decl Finite r48_irr2 UnivConstraintSet.empty (tRel 0)))].
Definition r48_nrE (fl : mvp_nfl) (env : global_declarations) c t := mvp_nred (nfl := fl) (lookup_global env) c t.
Definition r48_nr (fl : mvp_nfl) c t := r48_nrE fl r48_env c t.

Definition r48_s0 : sort := sType nmc_uset.
Definition r48_ut1 : Universe.t := Universe.make LevelExpr.type1.
Definition r48_s1 : sort := sType r48_ut1.
Definition r48_fam : term := tLambda r48_an r48_s0 (Sort.super r48_s0) nmc_nat (tSort r48_s0) nmc_nat.
Definition r48_psig (u v : Universe.t) (A P : term) : term := tInd (mkInd r48_psig_name 0) [u; v] [A; P].
Definition r48_src_sort : sort := subst_instance_sort [nmc_uset; nmc_uset] (sType (Universe.sup r48_lu r48_lv)).
Definition r48_tgt_sort : sort := subst_instance_sort [nmc_uset; r48_ut1] (sType (Universe.sup r48_lu r48_lv)).
Definition r48_redex : term := tUp r48_src_sort r48_s1 (r48_psig nmc_uset nmc_uset nmc_nat r48_fam).
(** The family argument after the push: the arity lift of [fun _ => nat]. *)
Definition r48_fam_up : term := tUpA (r48_ar nmc_nat r48_s0 r48_s0) r48_s1 r48_fam.
Definition r48_pushed : term := r48_psig nmc_uset r48_ut1 nmc_nat r48_fam_up.

(** Accepted at the switch on only: without [keep] the lift is consumed,
    with [keep] an identity lift from the moved node's own sort stays (the
    node the compiler's run 41 rewrite needs). *)
Example r48_upinda_accepted :
  (option_map (fun t => t == r48_pushed) (r48_nr mvp_nfl_on (nc_upinda false [false; true]) r48_redex),
   option_map (fun t => t == tUp r48_tgt_sort r48_s1 r48_pushed) (r48_nr mvp_nfl_on (nc_upinda true [false; true]) r48_redex),
   r48_nr mvp_nfl_off (nc_upinda false [false; true]) r48_redex,
   r48_nr mvp_nfl_off (nc_upinda true [false; true]) r48_redex,
   (* the run 24 step refuses the arity entry *)
   r48_nr mvp_nfl_on (nc_upind [false; true]) r48_redex,
   mvp_nc_r23 (nc_upinda true [false; true]))
  = (Some true, Some true, None, None, None, false).
Proof. vm_compute. reflexivity. Qed.

(** With η ([nc_eta], run 44), the arity-lift β rule ([nc_upab]) and β, the
    family argument becomes a lambda over a lifted body:
    [fun x : nat => tUp Set Type1 nat], with the codomain annotation at the
    lifted sort. *)
Definition r48_eta_chain : mvp_nc := nc_seq nc_eta (nc_lam (nc_seq nc_upab (nc_up nc_beta))).
Definition r48_fam_lam : term := tLambda r48_an r48_s0 (Sort.super r48_s1) nmc_nat (tSort r48_s1) (tUp r48_s0 r48_s1 nmc_nat).
Example r48_upinda_eta :
  option_map (fun t => t == tUp r48_tgt_sort r48_s1 (r48_psig nmc_uset r48_ut1 nmc_nat r48_fam_lam))
    (r48_nr mvp_nfl_on (nc_seq (nc_upinda true [false; true]) (nc_up (nc_ind 1 r48_eta_chain))) r48_redex)
  = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Refused neighbours, all at the switch on: no variance; an [Invariant]
    moved position; a coinductive declaration; constraints that survive the
    instance; a mask that moves the domain universe too (the family's domain is
    then a lifted type, and the entry is no longer an arity lift); a mask
    that moves nothing (the target sort does not cover [Type1]); a mask of
    the wrong length; a source sort that is not the container's sort at the
    instance; a family whose declared domain is not the earlier sort
    argument (the telescope [P : nat -> Type@{v}], not movable). *)
Example r48_upinda_refused :
  (r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite None UnivConstraintSet.empty (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite (Some [Variance.Irrelevant; Variance.Invariant]) UnivConstraintSet.empty (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl CoFinite r48_irr2 UnivConstraintSet.empty (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite r48_irr2
       (UnivConstraintSet.singleton (r48_lu, UnivConstraintType.ConstraintType.Le, r48_lu)) (tRel 0)))]
     (nc_upinda true [false; true]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [true; true]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [false; false]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [true]) r48_redex,
   r48_nr mvp_nfl_on (nc_upinda true [false; true]) (tUp r48_s1 r48_s1 (r48_psig nmc_uset nmc_uset nmc_nat r48_fam)),
   r48_nrE mvp_nfl_on [(r48_psig_name, InductiveDecl (r48_psig_decl Finite r48_irr2 UnivConstraintSet.empty nmc_nat))]
     (nc_upinda true [false; true]) r48_redex)
  = (None, None, None, None, None, None, None, None, None).
Proof. vm_compute. reflexivity. Qed.
