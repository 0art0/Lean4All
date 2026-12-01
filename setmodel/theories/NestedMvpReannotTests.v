(* Distributed under the terms of the MIT license. *)
(** Tests of the untrusted re-annotation pass [NestedMvpReannot.v] (G7d-0):
    the hand-built faithful test blocks are fixed points, a block with
    placeholder annotations is mapped to the faithful one, and the pass is
    measured on the native typing block [typing_block] and its environment.

    The large normal forms are never read back: every example computes a
    boolean or a number.  (Reading back the re-annotated environment takes
    minutes and tens of gigabytes; computing on it takes seconds.) *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpILead SupportedNestedSpec SupportedDec ModelNestedNewInd ModelNestedGenv
  ModelNestedEnv ModelGenericBlockRealization ModelNestedEnvTests NestedMvpReannot.
Import PCUICEnvironment.

(** ** Fixed points: the faithful hand-built blocks and their environments *)
Definition ra_fixb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  (mvp_reannot_env rest == rest) && (mvp_reannot_block (lookup_global rest) kn md == md)
  && (mvp_block_defects (lookup_global rest) kn md == 0).

Example ra_mix_env_fix : (mvp_reannot_env nmc_mix_env == nmc_mix_env) = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_c3box_fix : ra_fixb nmc_mix_env c3box_name c3box_block = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_c3tree_fix : ra_fixb c3box_env nm_source c3tree_block = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_p2fbox_fix : ra_fixb nmc_mix_env p2fbox_name p2fbox_block = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_p2ftree_fix : ra_fixb p2fbox_env nm_source p2ftree_lam_block = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_pf2ftree_fix : ra_fixb pf2fbox_env nm_source pf2ftree_lam_block = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_kidx_fix :
  forallb (ra_fixb nmc_mix_env nm_source)
    [kidx_closed_block; kidx_mixed_block; kidx_cap_block; kidx_cap_succ_block; kidx_cap_two_block] = true.
Proof. vm_compute. reflexivity. Qed.
(** The blocks over the one-binder predicate boxes are fixed points as
    well, over their environment as it is ... *)
Definition ra_block_fixb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  (mvp_reannot_block (lookup_global rest) kn md == md) && (mvp_block_defects (lookup_global rest) kn md == 0).
Example ra_kidx_clam_fix :
  forallb (ra_block_fixb ctxbox_env nm_source) [kidx_clam_var_block; kidx_clam_const_block; kidx_clam_cap_block] = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_kidx_pbox_fix :
  forallb (ra_block_fixb pbox_env nm_source) [kidx_pbox_var_block; kidx_pbox_cap_block] = true.
Proof. vm_compute. reflexivity. Qed.
(** ... and over the re-annotated one.  That environment is NOT a fixed
    point: [pbox_param] carries the sort [Sort.type1] for [nat -> Type0],
    where the pass writes [Sort.sort_of_product Sort.type0 Sort.type1].  The
    parameter is the only declaration changed. *)
Example ra_pbox_env_changes : (mvp_reannot_env pbox_env == pbox_env) || (mvp_reannot_env ctxbox_env == ctxbox_env) = false.
Proof. vm_compute. reflexivity. Qed.
Definition pbox_param_f := {| nb_name := nm_name; nb_sort := Sort.sort_of_product Sort.type0 Sort.type1; nb_type := nb_type pbox_param |}.
Example ra_pbox_env :
  (mvp_reannot_env pbox_env
  == (pbox_name, InductiveDecl (nested_declaration_block pbox_name Monomorphic_ctx [pbox_param_f] [pbox_view] [])) :: nmc_mix_env) = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_kidx_pbox_fix_re :
  forallb (ra_block_fixb (mvp_reannot_env pbox_env) nm_source) [kidx_pbox_var_block; kidx_pbox_cap_block] = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_kidx_clam_fix_re :
  forallb (ra_block_fixb (mvp_reannot_env ctxbox_env) nm_source) [kidx_clam_var_block; kidx_clam_const_block; kidx_clam_cap_block] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Placeholders are replaced: the [p2box] shapes with the annotation
    [Sort.type1] on [nat -> Type0] and on [nat -> nat -> Type0] (which is not
    the inferred sort) are mapped to the faithful [p2fbox] shapes. *)
Definition p2p_view :=
 {| nbv_name := "p2fbox"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("pb2x", idx_arg (nfv_constant nmc_nat) (idx_arg (nfv_constant nmc_nat)
      (idx_arg (nfv_constant (p2_app 2 (tRel 1) (tRel 0))) (ncv_result [tRel 3]))))] |}.
Definition p2p_block := nested_declaration_block p2fbox_name Monomorphic_ctx [p2_param] [p2p_view] [].
Definition p2ptree_block := ptree_lam2_in p2fbox_name.

Example ra_p2p_differs : (p2p_block == p2fbox_block) || (p2ptree_block == p2ftree_lam_block) = false.
Proof. vm_compute. reflexivity. Qed.
Example ra_p2p_box : (mvp_reannot_block (lookup_global nmc_mix_env) p2fbox_name p2p_block == p2fbox_block) = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_p2p_tree : (mvp_reannot_block (lookup_global p2fbox_env) nm_source p2ptree_block == p2ftree_lam_block) = true.
Proof. vm_compute. reflexivity. Qed.
(** The whole environment at once, the placeholder box included. *)
Example ra_p2p_env :
  (mvp_reannot_env ((nm_source, InductiveDecl p2ptree_block) :: (p2fbox_name, InductiveDecl p2p_block) :: nmc_mix_env)
  == (nm_source, InductiveDecl p2ftree_lam_block) :: p2fbox_env) = true.
Proof. vm_compute. reflexivity. Qed.
(** The pass is not a type checker.  It reads the annotations of the
    components and never compares an argument with a domain: the ill-typed
    index argument of [kidx_illtyped_block] ([T nat]) carries no annotation,
    so that block is a fixed point without defect.  Rejecting it is the
    gate's work ([kidx_illtyped_rejected] in [ModelNestedEnvTests.v]). *)
Example ra_illtyped_fix : ra_block_fixb nmc_mix_env nm_source kidx_illtyped_block = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The native typing block *)
Definition ra_kn : kername := native_owner.(inductive_mind).
Definition ra_rest0 : global_declarations := typing_environment.(declarations).
Definition ra_rest : global_declarations := mvp_reannot_env ra_rest0.
Definition ra_typing : mutual_inductive_body := mvp_reannot_block (lookup_global ra_rest) ra_kn typing_block.

Fixpoint ra_env_defects (ds : global_declarations) : nat :=
  match ds with
  | [] => 0
  | d :: ds' =>
    match d.2 with
    | ConstantDecl cb => mvp_annot_defects (lookup_global ds') [] cb.(cst_type)
    | InductiveDecl m => mvp_block_defects (lookup_global ds') d.1 m
    end + ra_env_defects ds'
  end.

(** Same inductive up to annotations (an instance of
    [mvp_reannot_block_erase], computed). *)
Example ra_typing_same_shape : (annot_erase_block ra_typing == annot_erase_block typing_block) = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_env_same_shape : (annot_erase_env ra_rest == annot_erase_env ra_rest0) = true.
Proof. vm_compute. reflexivity. Qed.
(** Stable. *)
Example ra_typing_idem : (mvp_reannot_block (lookup_global ra_rest) ra_kn ra_typing == ra_typing) = true.
Proof. vm_compute. reflexivity. Qed.
Example ra_env_idem : (mvp_reannot_env ra_rest == ra_rest) = true.
Proof. vm_compute. reflexivity. Qed.
(** The measure: nodes and declarations whose annotation is not the one read
    on their components.  The two left in the block are the applications of
    [subst_instance_sort] in [type_Proj], whose type is a constant applied
    ([UnivSubst sort]), not syntactically a product. *)
Example ra_typing_defects :
  (mvp_block_defects (lookup_global ra_rest0) ra_kn typing_block,
   mvp_block_defects (lookup_global ra_rest) ra_kn ra_typing) = (793, 2).
(* (777, 2) before the string literal node (new constructor [type_Str] of [typing]). *)
(* (757, 2) before the merge of fully-annotated-syntax in run 152 (new constructor [type_Nat] of [typing] and their [Σ ⨾ Γ ⊢ t : T] premises). *)
(* (764, 2) before the fixpoint premises of [typing] became the curried [All_def_type_c] / [All_def_body_c]. *)
Proof. vm_compute. reflexivity. Qed.
(* 5038 before [wf_local] inside [typing] became the curried [All_local_env_c]. *)
Example ra_env_defects_count : (ra_env_defects ra_rest0, ra_env_defects ra_rest) = (5226, 7).
(* (5156, 7) before the string literal node (new constructors [type_Str], [conv_str_view] and the [tStr] cases of the environment). *)
(* (5139, 7) before the merge of fully-annotated-syntax in run 152 (new constructor [type_Nat] of [typing], the [tNat] literal and their [Σ ⨾ Γ ⊢ t : T] premises). *)
(* (5137, 7) before the constant field clause [field_atom] of [ind_movable]. *)
(* (5054, 7) before the fixpoint premises of [typing] became the curried [All_def_type_c] / [All_def_body_c]. *)
Proof. vm_compute. reflexivity. Qed.

(** ** Gate conjuncts whose value depends on the annotations

    The full per-conjunct table is in [NESTED_MODEL_HANDOFF.md] (G7d-0);
    the conjuncts that change with the annotations are pinned here.  On the
    placeholder block the sort checks of the copies fail and the capture
    sort check holds vacuously (every placeholder sort is [Sort.type0]); on
    the re-annotated block it is the other way round: the capture sorts of
    [ctx_inst] and [primitive_typing_hyps] are the real sorts of
    [global_env_ext] and [context], which are not syntactically the sort of
    the container. *)
Definition ra_tg0 := mvp_target_name ra_rest0 ra_kn.
Definition ra_tg := mvp_target_name ra_rest ra_kn.
Definition ra_cap_sortsb rest tg md : list bool :=
  map (fun k : mvp_key => match mvp_container rest k with
    | Some cmd => mvp_cap_sorts_okb (mvp_key_caps rest ra_kn tg md k) k.1.2 cmd
    | None => false end) (mvp_keys rest ra_kn tg md).
Definition ra_rec_sortsb rest tg md : list bool :=
  map (fun k : mvp_key => match mvp_container rest k with
    | Some cmd => mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)
    | None => false end) (mvp_keys rest ra_kn tg md).

Example ra_typing_copy_sorts :
  (mvp_copy_sorts_okb ra_rest0 ra_kn ra_tg0 typing_block, mvp_copy_sorts_okb ra_rest ra_kn ra_tg ra_typing) = (false, true).
Proof. vm_compute. reflexivity. Qed.
(** Run 17 (M3b): the parameter-open opaque key recogniser
    ([mvp_opq_arg_p]) adds three keys of the (refused) native block: the
    [All_local_env] key and the [case_side_conditions]/[case_branch_typing]
    keys, next to [ctx_inst] and [primitive_typing_hyps] (five keys instead
    of two; before run 17 the lists below were [([false; true], [true;
    true])] and [([true; true], [false; false])]). *)
Example ra_typing_rec_sorts :
  (ra_rec_sortsb ra_rest0 ra_tg0 typing_block, ra_rec_sortsb ra_rest ra_tg ra_typing) =
  ([false; false; true; true; false; false; true], [true; true; true; true; true; true; true]).
(* ([false; false; true; true; true], [true; true; true; true; true]) before the fixpoint premises of [typing] became the curried [All_def_type_c] / [All_def_body_c]. *)
Proof. vm_compute. reflexivity. Qed.
Example ra_typing_cap_sorts :
  (ra_cap_sortsb ra_rest0 ra_tg0 typing_block, ra_cap_sortsb ra_rest ra_tg ra_typing) = ([true; true; true; true; true; true; true], [false; false; false; false; false; false; false]).
(* ([true; true; true; true; true], [false; false; false; false; false]) before the fixpoint premises of [typing] became the curried [All_def_type_c] / [All_def_body_c]. *)
Proof. vm_compute. reflexivity. Qed.
