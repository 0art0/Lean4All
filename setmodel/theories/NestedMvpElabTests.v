(* Distributed under the terms of the MIT license. *)
(** Tests of the untrusted elaborator [NestedMvpElab.v] (E2 stage 4).

    - The faithful hand-built blocks need no lift: the pass is the
      re-annotation pass on them and they are fixed points.
    - Blocks written without lift, as a translation produces them, are
      mapped to the blocks with lifts that the capture gate accepts: a
      lifted index of a result (stage 1), a lifted closed key argument
      (stage 1b), a lambda key whose body is the block under a lift, with
      one and with two binders (stage 3).
    - The pin: the output is the input up to annotations and lifts
      ([mvp_pin_blockb], [mvp_pin_envb]), and the boolean separates two
      different blocks.
    - No lift from a sort to itself is emitted ([mvp_ups_trivial]).
    - The same booleans on the native typing block [typing_block] and its
      environment.

    The large normal forms are never read back: every example computes a
    boolean or a number, and the elaborated environment is a plain
    definition, never the result of an [Eval]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer ModelNestedGenv ModelNestedEnv ModelNestedEnvTests
  NestedMvpReannot NestedMvpElab.
Import PCUICEnvironment.

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

(** ** Fixed points: the faithful hand-built blocks and their environments *)
Definition el_fixb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  (mvp_elab_env rest == rest) && (mvp_elab_block (lookup_global rest) kn md == md).
Definition el_block_fixb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  mvp_elab_block (lookup_global rest) kn md == md.

Example el_mix_env_fix : (mvp_elab_env nmc_mix_env == nmc_mix_env) = true.
Proof. vm_compute. reflexivity. Qed.
Example el_c3_fix :
  (el_fixb nmc_mix_env c3box_name c3box_block, el_fixb c3box_env nm_source c3tree_block) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example el_p2f_fix :
  (el_fixb nmc_mix_env p2fbox_name p2fbox_block, el_fixb p2fbox_env nm_source p2ftree_lam_block,
   el_fixb pf2fbox_env nm_source pf2ftree_lam_block) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example el_kidx_fix :
  forallb (el_fixb nmc_mix_env nm_source)
    [kidx_closed_block; kidx_mixed_block; kidx_cap_block; kidx_cap_succ_block; kidx_cap_two_block] = true.
Proof. vm_compute. reflexivity. Qed.
Example el_kidx_clam_fix :
  forallb (el_block_fixb ctxbox_env nm_source) [kidx_clam_var_block; kidx_clam_const_block; kidx_clam_cap_block]
  && forallb (el_block_fixb pbox_env nm_source) [kidx_pbox_var_block; kidx_pbox_cap_block] = true.
Proof. vm_compute. reflexivity. Qed.
(** Where no lift is needed the pass is the re-annotation pass (here on
    environments that are not fixed points of it). *)
Example el_is_reannot :
  (mvp_elab_env pbox_env == mvp_reannot_env pbox_env, mvp_elab_env ctxbox_env == mvp_reannot_env ctxbox_env,
   mvp_elab_env up_env == up_env) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
(** Blocks that already carry their lifts are fixed points: nothing is
    added to a lifted term whose type is the expected one. *)
Example el_lifted_fix :
  (el_block_fixb up_env nm_source (up_idx_block up_nat up_nat),
   el_block_fixb up_env nm_source (up_tree_block up_nat up_set),
   el_block_fixb (k1_env Sort.type1) nm_source
     (k1_block k1box_name Sort.type1 (k1_lam Sort.type1 (k1_up k1_u)))) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

(** ** Lifts are inserted *)
Definition el_k1e := k1_env Sort.type1.
Definition el_k1_single := k1_block k1box_name Sort.type1 (k1_lam Sort.type1 (k1_up k1_u)).
Definition el_k1_multi := k1_block k1box2_name Sort.type1 (k1_lam2 Sort.type1 (k1_up k1_u)).
(** The same blocks without lift.  In the key lambda the codomain
    annotation is the one a translation writes, the type of the body. *)
Definition el_lam0 body := tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) body.
Definition el_lam00 body :=
  tLambda nm_name Sort.type0 (k1_fam_sort Sort.type0) nmc_nat (k1_fam Sort.type0) (el_lam0 body).
Definition el_k1_single0 := k1_block k1box_name Sort.type1 (el_lam0 k1_u).
Definition el_k1_multi0 := k1_block k1box2_name Sort.type1 (el_lam00 k1_u).
Definition el_block rest md := mvp_elab_block (lookup_global rest) nm_source md.

(** A result index and a closed key argument: [nat : Set] where a
    [Type1] is expected becomes [tUp Set Type1 nat]. *)
Example el_idx_lift :
  (el_block up_env (up_idx_block nmc_nat nmc_nat) == up_idx_block up_nat up_nat,
   el_block up_env (up_idx_block up_set nmc_nat) == up_idx_block up_set up_nat) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example el_key_lift :
  (el_block up_env (up_tree_block nmc_nat up_set) == up_tree_block up_nat up_set,
   el_block up_env (up_tree_block nmc_nat nmc_nat) == up_tree_block up_nat up_nat) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(** A lambda key whose body is the block, at a family of a larger sort:
    the lift goes under the binders (stage 3 shape). *)
Example el_k1_lift :
  (el_block el_k1e el_k1_single0 == el_k1_single, el_block el_k1e el_k1_multi0 == el_k1_multi,
   el_k1_single0 == el_k1_single) = (true, true, false).
Proof. vm_compute. reflexivity. Qed.
(** The lifts emitted: the candidate pairs of the oracle.  None is from a
    sort to itself. *)
Example el_k1_ups :
  (#|mvp_block_ups el_k1_single0|,
   mvp_block_ups (el_block el_k1e el_k1_single0) == [(Sort.type0, Sort.type1)],
   mvp_ups_trivial (mvp_block_ups (el_block el_k1e el_k1_multi0)))
  = (0, true, 0).
Proof. vm_compute. reflexivity. Qed.
(** Idempotence on these outputs. *)
Example el_idem :
  forallb (fun md => el_block el_k1e (el_block el_k1e md) == el_block el_k1e md) [el_k1_single0; el_k1_multi0]
  && forallb (fun md => el_block up_env (el_block up_env md) == el_block up_env md)
       [up_idx_block nmc_nat nmc_nat; up_tree_block nmc_nat nmc_nat] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The pin (D3): the output is the input up to annotations and lifts *)
Example el_pin :
  forallb (fun md => mvp_pin_blockb (el_block el_k1e md) md) [el_k1_single0; el_k1_multi0; el_k1_single]
  && forallb (fun md => mvp_pin_blockb (el_block up_env md) md)
       [up_idx_block nmc_nat nmc_nat; up_tree_block nmc_nat nmc_nat]
  && mvp_pin_envb (mvp_elab_env pbox_env) pbox_env = true.
Proof. vm_compute. reflexivity. Qed.
(** The boolean separates blocks that differ by more than annotations and
    lifts: another body under the lift, another container, an extra
    binder. *)
Example el_pin_separates :
  (mvp_pin_blockb el_k1_single el_k1_single0,
   mvp_pin_blockb el_k1_single (k1_block k1box_name Sort.type1 (el_lam0 (k1_list k1_u))),
   mvp_pin_blockb el_k1_single (k1_block k1pfbox_name Sort.type1 (el_lam0 k1_u)),
   mvp_pin_blockb el_k1_single el_k1_multi0) = (true, false, false, false).
Proof. vm_compute. reflexivity. Qed.

(** ** The native typing block

    Plain definitions (never the result of an [Eval]): each example
    recomputes the elaborated environment and reduces to a boolean or to
    numbers.  The whole section costs about 20 s and 1.1 GB. *)
Definition el_kn : kername := native_owner.(inductive_mind).
Definition el_rest0 : global_declarations := typing_environment.(declarations).
Definition el_rest : global_declarations := mvp_elab_env el_rest0.
Definition el_typing : mutual_inductive_body :=
  mvp_elab_block (lookup_global el_rest) el_kn typing_block.

(** The pin on the real block and on its environment. *)
Example el_typing_pin :
  (mvp_pin_blockb el_typing typing_block, mvp_pin_envb el_rest el_rest0) = (true, true).
Proof. vm_compute. reflexivity. Qed.

(** The lifts emitted (the candidate pairs of the oracle): none before,
    519 in the block and 2790 in the environment after (526 and 2786 before
    [wf_local] inside [typing] became the curried [All_local_env_c]; 522 and 2776 before
    run 46's head step on the type of an applied function, [mvp_elab_hd]:
    the arguments of a function whose type is a product only after
    unfolding its head constant were not coerced; 2765 before run 25's
    lifted lambda domains; 517 and 2515 before
    the rebase on cumulative inductives), none from a sort
    to itself. *)
Example el_typing_ups :
  (#|mvp_block_ups typing_block|, #|mvp_env_ups el_rest0|,
   #|mvp_block_ups el_typing|, mvp_ups_trivial (mvp_block_ups el_typing),
   #|mvp_env_ups el_rest|, mvp_ups_trivial (mvp_env_ups el_rest))
  = (0, 0, 432, 0, 2791, 0).
(* (0, 0, 425, 0, 2785, 0) before the string literal node (new constructor [type_Str] of [typing] and [conv_str_view] of [convSpec0]). *)
(* (0, 0, 418, 0, 2783, 0) before the merge of fully-annotated-syntax in run 152 (new constructor [type_Nat] of [typing], the [tNat] literal and their [Σ ⨾ Γ ⊢ t : T] premises). *)
(* (0, 0, 418, 0, 2698, 0) before run 117's eta step of the coercion ([mvp_elab_eta]): the functions that are not lambdas, used at a product with lifted domains in [convSpec0] and in two constants of [ReflectEq], were left uncoerced. *)
(* (0, 0, 469, 0, 2933, 0) before [BasicAst.def] was declared template. *)
(* (0, 0, 469, 0, 2911, 0) before the recursive field of the curried containers of [typing] came last. *)
(* (0, 0, 519, 0, 2790, 0) before the fixpoint premises of [typing] became the curried [All_def_type_c] / [All_def_body_c]. *)
Proof. vm_compute. reflexivity. Qed.

(** Run 23: the arity lifts [tUpA] the elaborator now inserts (a function
    at a smaller arity coerced to a larger one), counted in the types of
    the constructor arguments and indices of the block. *)
Definition el_block_upas (md : mutual_inductive_body) : nat :=
  fold_right (fun b n =>
    fold_right (fun c m =>
      fold_right (fun d k => mvp_upas d.(decl_type) + k) 0 c.(cstr_args)
      + fold_right (fun t k => mvp_upas t + k) 0 c.(cstr_indices) + m) 0 b.(ind_ctors) + n)
    0 md.(ind_bodies).
(* 14 before [wf_local] inside [typing] became the curried [All_local_env_c]. *)
Example el_typing_upas :
  (el_block_upas typing_block, el_block_upas el_typing) = (0, 0).
(* (0, 4) before the fixpoint premises of [typing] became the curried [All_def_type_c] / [All_def_body_c]. *)
Proof. vm_compute. reflexivity. Qed.

(** Idempotence on the real block and environment. *)
Example el_typing_idem :
  (mvp_elab_block (lookup_global el_rest) el_kn el_typing == el_typing,
   mvp_elab_env el_rest == el_rest) = (true, true).
Proof. vm_compute. reflexivity. Qed.

(** ** Bodies of constants (gate gaps after E2, step 2a)

    [mvp_elab_env_b] elaborates the body of a constant and coerces it to
    the elaborated type; [mvp_elab_env] leaves it alone.  A body at a
    smaller sort than the declared one gets a lift, also under the
    binders of a lambda; a body at the declared sort is unchanged. *)
Definition el_cb_name : kername := (MPfile [], "el_cb").
Definition el_cb_env (ty body : term) : global_declarations :=
  (el_cb_name, ConstantDecl (cva_const ty (Some body))) :: nmc_ln_env.
Definition el_cb_body (ds : global_declarations) : option term :=
  match lookup_global ds el_cb_name with
  | Some (ConstantDecl cb) => cb.(cst_body)
  | _ => None
  end.
Definition el_cb_fam : term := tProd nm_name Sort.type0 (Sort.super Sort.type1) nmc_nat (tSort Sort.type1).
Definition el_cb_lam : term := tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) nmc_nat.
Example el_cb_lift :
  (el_cb_body (mvp_elab_env (el_cb_env (tSort Sort.type1) nmc_nat)) == Some nmc_nat,
   el_cb_body (mvp_elab_env_b (el_cb_env (tSort Sort.type1) nmc_nat))
     == Some (tUp Sort.type0 Sort.type1 nmc_nat),
   el_cb_body (mvp_elab_env_b (el_cb_env (tSort Sort.type0) nmc_nat)) == Some nmc_nat,
   el_cb_body (mvp_elab_env_b (el_cb_env el_cb_fam el_cb_lam))
     == Some (tLambda nm_name Sort.type0 (Sort.super Sort.type1) nmc_nat (tSort Sort.type1)
                (tUp Sort.type0 Sort.type1 nmc_nat)))
  = (true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
(** The pin, the lifts counted with the bodies, idempotence, and the
    agreement of the two passes outside the bodies. *)
Example el_cb_facts :
  let e := el_cb_env el_cb_fam el_cb_lam in
  (mvp_pin_envb (mvp_elab_env_b e) e,
   #|mvp_env_ups (mvp_elab_env_b e)|, #|mvp_env_ups_b (mvp_elab_env_b e)|,
   mvp_ups_trivial (mvp_env_ups_b (mvp_elab_env_b e)),
   mvp_elab_env_b (mvp_elab_env_b e) == mvp_elab_env_b e,
   mvp_env_nobody (mvp_elab_env_b e) == mvp_env_nobody (mvp_elab_env e),
   mvp_elab_env_b e == mvp_elab_env e)
  = (true, 0, 1, 0, true, true, false).
Proof. vm_compute. reflexivity. Qed.

(** ** Run 46 (R-El1): the head step on the type of an applied function

    The computed type of the function is not syntactically a product: a
    constant whose body is a product ([el_hd_f : el_hd_ft]), a constant
    applied to an argument whose body is a product under a lambda
    ([el_hd_g : el_hd_fl Type1], as [subst_instance_sort : UnivSubst _] in
    the native block).  The annotations of the application are now read
    off the head reduct and the argument is coerced to its domain: [nat]
    where a [Type1] is expected becomes [tUp Set Type1 nat].  Before run 46
    the placeholder annotations of the input were kept and nothing was
    coerced.  With no body to unfold ([el_hd_h : el_hd_ax]) the
    application is kept as written, placeholder annotations included (only
    the whole body is lifted to the declared sort, as before). *)
Definition el_s1 : Sort.t := Sort.super Sort.type1.
Definition el_hd_ft_name : kername := (MPfile [], "el_hd_ft").
Definition el_hd_fl_name : kername := (MPfile [], "el_hd_fl").
Definition el_hd_ax_name : kername := (MPfile [], "el_hd_ax").
Definition el_hd_f_name : kername := (MPfile [], "el_hd_f").
Definition el_hd_g_name : kername := (MPfile [], "el_hd_g").
Definition el_hd_h_name : kername := (MPfile [], "el_hd_h").
Definition el_hd_ft : term := tProd nm_name el_s1 el_s1 (tSort Sort.type1) (tSort Sort.type1).
Definition el_hd_fl : term :=
  tLambda nm_name (Sort.super el_s1) el_s1 (tSort el_s1) (tSort el_s1)
    (tProd nm_name el_s1 el_s1 (tSort Sort.type1) (tRel 1)).
Definition el_hd_fl_ty : term :=
  tProd nm_name (Sort.super el_s1) (Sort.super el_s1) (tSort el_s1) (tSort el_s1).
Definition el_hd_gty : term :=
  tApp nm_name (Sort.super el_s1) (Sort.super el_s1) (tSort el_s1) (tSort el_s1)
    (tConst el_hd_fl_name []) (tSort Sort.type1).
Definition el_hd_env (body : term) : global_declarations :=
  (el_cb_name, ConstantDecl (cva_const (tSort Sort.type1) (Some body)))
  :: (el_hd_h_name, ConstantDecl (cva_const (tConst el_hd_ax_name []) None))
  :: (el_hd_g_name, ConstantDecl (cva_const el_hd_gty None))
  :: (el_hd_f_name, ConstantDecl (cva_const (tConst el_hd_ft_name []) None))
  :: (el_hd_ax_name, ConstantDecl (cva_const (tSort el_s1) None))
  :: (el_hd_fl_name, ConstantDecl (cva_const el_hd_fl_ty (Some el_hd_fl)))
  :: (el_hd_ft_name, ConstantDecl (cva_const (tSort el_s1) (Some el_hd_ft)))
  :: nmc_ln_env.
(** The application as a translation writes it, with placeholder
    annotations, and the expected output. *)
Definition el_hd_app0 (f : kername) : term :=
  tApp nm_name Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (tConst f []) nmc_nat.
Definition el_hd_app (f : kername) : term :=
  tApp nm_name el_s1 el_s1 (tSort Sort.type1) (tSort Sort.type1) (tConst f [])
    (tUp Sort.type0 Sort.type1 nmc_nat).
Definition el_hd_out (f : kername) : option term :=
  el_cb_body (mvp_elab_env_b (el_hd_env (el_hd_app0 f))).
Example el_hd_step :
  (el_hd_out el_hd_f_name == Some (el_hd_app el_hd_f_name),
   el_hd_out el_hd_g_name == Some (el_hd_app el_hd_g_name),
   el_hd_out el_hd_h_name == Some (tUp Sort.type0 Sort.type1 (el_hd_app0 el_hd_h_name)),
   let e := el_hd_env (el_hd_app0 el_hd_g_name) in
   (mvp_elab_env_b (mvp_elab_env_b e) == mvp_elab_env_b e, mvp_pin_envb (mvp_elab_env_b e) e,
    mvp_env_ups_b (mvp_elab_env_b e) == [(Sort.type0, Sort.type1)]))
  = (true, true, true, (true, true, true)).
Proof. vm_compute. reflexivity. Qed.

(** The same on the environment of the native typing block: 9464 lifts
    with the bodies (2786 in the types), none from a sort to itself (9359
    and 2776 before run 46's head step [mvp_elab_hd], which coerces the
    arguments of functions whose type is a product only after unfolding its
    head constant.  Since that step reads the bodies of constants, the two
    passes no longer agree outside the bodies: they differ on exactly two
    declarations, [convSpec0] and [symmetry], where the head constant is
    unfolded to its elaborated body by one pass and to its input body by
    the other; second component, [true] before run 46.  9358
    before run 35, whose one new lift is [unit] at the lifted sort
    instance of the type parameter of [option_default] in the body of
    [lift_sorting]; 9250
    and 2765 before run 25, which enters [match] branches and lifts lambda
    domains; 7808
    and 2515 before the rebase on cumulative inductives, on 891
    declarations, 768 constants with a body). *)
Definition el_rest_b : global_declarations := mvp_elab_env_b el_rest0.
(* 2786 and 9464 before [wf_local] inside [typing] became the curried [All_local_env_c]. *)
Example el_typing_bodies :
  (mvp_pin_envb el_rest_b el_rest0,
   mvp_env_nobody el_rest_b == mvp_env_nobody el_rest,
   #|mvp_env_ups el_rest_b|, #|mvp_env_ups_b el_rest_b|, mvp_ups_trivial (mvp_env_ups_b el_rest_b),
   mvp_elab_env_b el_rest_b == el_rest_b)
  = (true, false, 2791, 10375, 0, true).
(* (true, false, 2785, 10363, 0, true) before the string literal node (new constructors [type_Str], [conv_str_view] and the [tStr] cases of the environment). *)
(* (true, false, 2785, 10364, 0, true) before the merge of fully-annotated-syntax in run 157 (upstream d8d48258a..235a4d13e changes constant bodies of the environment of [typing]: one lift fewer in the bodies, none in the types). *)
(* (true, false, 2783, 10354, 0, true) before the merge of fully-annotated-syntax in run 152 (new constructor [type_Nat] of [typing], the [tNat] literal and their [Σ ⨾ Γ ⊢ t : T] premises). *)
(* (true, false, 2698, 9141, 0, true) before run 117's eta step of the coercion ([mvp_elab_eta]), which also acts in the bodies of the constants. *)
(* (true, false, 2933, 9611, 0, true) before [BasicAst.def] was declared template. *)
(* (true, false, 2911, 9589, 0, true) before the recursive field of the curried containers of [typing] came last. *)
(* (true, false, 2790, 9468, 0, true) before the fixpoint premises of [typing] became the curried [All_def_type_c] / [All_def_body_c]. *)
Proof. vm_compute. reflexivity. Qed.

(** ** The gate on elaborated blocks *)
Module NestedMvpElabTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import E := ModelNestedEnv.ModelNestedEnv Z C.

  (** Closed gate, capture gate without inputs, capture gate at the test
      oracle, [mvp_env_okb], [mvp_env_okb_x] at the test oracle. *)
  Definition el_verdicts env md :=
    (mvp_nested_okb (orc := mvp_orc_none) env nm_source md,
     mvp_nested_cap_okb (orc := mvp_orc_none) env nm_source md,
     mvp_nested_cap_okb (orc := up_orc) env nm_source md,
     mvp_env_okb ((nm_source, InductiveDecl md) :: env),
     mvp_env_okb_x (orc := up_orc) ((nm_source, InductiveDecl md) :: env)).

  (** Without lift the blocks are refused at every input; elaborated,
      they are accepted at the test oracle. *)
  Example el_k1_gate :
    (el_verdicts el_k1e el_k1_single0, el_verdicts el_k1e (el_block el_k1e el_k1_single0),
     el_verdicts el_k1e el_k1_multi0, el_verdicts el_k1e (el_block el_k1e el_k1_multi0))
    = ((false, false, false, false, false), (false, false, true, false, true),
       (false, false, false, false, false), (false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  Example el_up_gate :
    (el_verdicts up_env (up_idx_block nmc_nat nmc_nat), el_verdicts up_env (el_block up_env (up_idx_block nmc_nat nmc_nat)),
     el_verdicts up_env (up_tree_block nmc_nat nmc_nat), el_verdicts up_env (el_block up_env (up_tree_block nmc_nat nmc_nat)))
    = ((false, false, false, false, false), (false, false, true, false, true),
       (false, false, false, false, false), (false, false, true, false, true)).
  Proof. vm_compute. reflexivity. Qed.
  (** The decidable instance: the candidate pairs are the lifts of the
      elaborated block. *)
  Example el_k1_u_gate :
    (let md := el_block el_k1e el_k1_single0 in
     mvp_env_okb_u (up_genv ((nm_source, InductiveDecl md) :: el_k1e)) (mvp_block_ups md) [],
     mvp_env_okb_u (up_genv ((nm_source, InductiveDecl (el_block el_k1e el_k1_single0)) :: el_k1e)) [] [])
    = (true, false).
  Proof. vm_compute. reflexivity. Qed.
End NestedMvpElabTests.
