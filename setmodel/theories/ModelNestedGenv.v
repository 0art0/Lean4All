(* Distributed under the terms of the MIT license. *)
(** * M6, route (B): a global interpretation reading nested blocks
      through their compiled targets

    [genv_of] (ModelGlobal.v) gives a nested block the generic least fixed
    point of its own constructors, which is not adequate (see the handoff,
    "M6 direct route: closed").  [genv_nested] is the same recursion, except
    that a block which is not plain is read through its MVP-compiled target
    [mvp_compile rest kn tg md], under a virtual target name [tg] fresh for
    the environment before it: [mkInd kn i] denotes the target family [i]
    (an original), and constructors and branches are those of the target.
    The target name never escapes: it is only used inside [ind_of]/[ctor_of]
    /[branch_of] of the target block over the interpretation of [rest].

    [genv_nested] exists only to discharge [nmo_model] (NestedConsistency.v)
    and leaves [genv_of] and its proofs unchanged. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedSpec SupportedDec NestedMvpCompile
  ModelRealizedEnvironment.
Set Default Goal Selector "!".

(** ** A virtual target name, fresh for an environment *)

Fixpoint mp_depth (mp : modpath) : nat :=
  match mp with MPdot mp _ => S (mp_depth mp) | _ => 0 end.

Definition mvp_target_depth (decls : global_declarations) (kn : kername) : nat :=
  fold_right Nat.max (mp_depth kn.1) (map (fun d => mp_depth d.1.1) decls).

Definition mvp_target_name (decls : global_declarations) (kn : kername) : kername :=
  (Nat.iter (S (mvp_target_depth decls kn)) (fun mp => MPdot mp "mvp"%bs) (MPfile []), "target"%bs).

Lemma mp_depth_iter n : mp_depth (Nat.iter n (fun mp => MPdot mp "mvp"%bs) (MPfile [])) = n.
Proof. induction n as [|n IH]; cbn; [reflexivity|by rw IH]. Qed.

Lemma mvp_target_depth_kn decls kn : mp_depth kn.1 <= mvp_target_depth decls kn.
Proof. rw /mvp_target_depth. induction decls as [|d decls IH]; cbn; lia. Qed.

Lemma mvp_target_name_neq decls kn : mvp_target_name decls kn <> kn.
Proof.
  intros e. have h := f_equal (fun k : kername => mp_depth k.1) e.
  change (mp_depth (Nat.iter (S (mvp_target_depth decls kn)) (fun mp => MPdot mp "mvp"%bs) (MPfile [])) = mp_depth kn.1) in h.
  rw mp_depth_iter in h. have := mvp_target_depth_kn decls kn. lia.
Qed.

Lemma mvp_target_name_fresh decls kn : fresh_global (mvp_target_name decls kn) decls.
Proof.
  apply Forall_forall. intros d hd e.
  have hle : mp_depth d.1.1 <= mvp_target_depth decls kn.
  { rw /mvp_target_depth. clear e. induction decls as [|d' decls IH]; cbn in hd |- *; [easy|].
    destruct hd as [<-|hd]; [apply Nat.le_max_l|]. specialize (IH hd). etransitivity; [exact IH|apply Nat.le_max_r]. }
  have h := f_equal (fun k : kername => mp_depth k.1) e.
  change (mp_depth d.1.1 = mp_depth (Nat.iter (S (mvp_target_depth decls kn)) (fun mp => MPdot mp "mvp"%bs) (MPfile []))) in h.
  rw mp_depth_iter in h. lia.
Qed.

Module ModelNestedGenv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRealizedEnvironment.ModelRealizedEnvironment Z C.

(** ** The interpretation *)

(** A plain block extends [g] as in [genv_of]. *)
Definition block_step (g : genv) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  mk_genv g.(g_const) (ind_of g kn mdecl) (ctor_of g kn mdecl) (branch_of g kn mdecl).

(** A nested block [kn] with [nb] bodies is read through the target block
    [tg]/[mt]: [mkInd kn j] is the target family [mkInd tg j] when [j < nb],
    and empty otherwise (as an out-of-range name of a plain block), so the
    copies of the target ([j >= nb]) are not exposed under the source name. *)
Definition nested_step (g : genv) (kn tg : kername) (mt : mutual_inductive_body) (nb : nat) : genv :=
  let gt := block_step g tg mt in
  mk_genv g.(g_const)
    (fun ind u v args => if ind.(inductive_mind) == kn
       then (if ind.(inductive_ind) <? nb then gt.(g_ind) (mkInd tg ind.(inductive_ind)) u v args else ∅)
       else g.(g_ind) ind u v args)
    (fun ind k u v args => if ind.(inductive_mind) == kn
       then (if ind.(inductive_ind) <? nb then gt.(g_ctor) (mkInd tg ind.(inductive_ind)) k u v args else ∅)
       else g.(g_ctor) ind k u v args)
    (fun ind k u v pv cv => if ind.(inductive_mind) == kn
       then (if ind.(inductive_ind) <? nb then gt.(g_branch) (mkInd tg ind.(inductive_ind)) k u v pv cv else [])
       else g.(g_branch) ind k u v pv cv).

Definition plain_blockb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  supported_declb kn mdecl && plain_declb kn mdecl.

Fixpoint genv_nested (decls : global_declarations) : genv :=
  match decls with
  | [] => genv_of []
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_nested rest in
    mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl mdecl) :: rest =>
    let g := genv_nested rest in
    if plain_blockb kn mdecl then block_step g kn mdecl
    else let tg := mvp_target_name rest kn in nested_step g kn tg (mvp_compile rest kn tg mdecl) #|mdecl.(ind_bodies)|
  end.

(** On declarations without nested block, it is [genv_of]. *)
Lemma genv_nested_plain decls :
  Forall (fun d => match d.2 with InductiveDecl m => plain_blockb d.1 m | _ => true end) decls ->
  genv_nested decls = genv_of decls.
Proof.
  induction 1 as [|[kn [cb|m]] rest hd _ IH]; cbn in *; [reflexivity|by rw IH|].
  by rw hd IH.
Qed.

(** ** Instance agreement *)

Lemma const_step_ok g kn cb : genv_ok g -> genv_ok (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
Proof.
  intros IH. pose proof IH as IH'. destruct IH' as [hc [hi [hk hb]]].
  split; [|split; [|split]]; [|exact hi|exact hk|exact hb].
  intros c u1 u2 v1 v2 [hm hp]. unfold const_of, const_val. cbn.
  destruct (c == kn); [|now apply hc; split].
  destruct cst_body; [|destruct cst_quot; [|apply (fequal ZFchoice)]].
  2: { apply (quot_val_ext _ _ _ _ (fun _ _ => true)); [|easy|reflexivity].
       intros k t γ _. apply interp_agree; [exact IH|]; split; [exact hm|exact hp]. }
  all: apply interp_agree; [exact IH|]; split; [exact hm|exact hp].
Qed.

Lemma block_step_ok g kn mdecl : genv_ok g -> genv_ok (block_step g kn mdecl).
Proof.
  intros IH. have hbase := block_base_ok _ kn mdecl IH.
  pose proof hbase as hbase'. destruct hbase' as [hc [_ [hk hb]]].
  pose proof IH as IH'. destruct IH' as [hc0 [hi _]].
  split; [exact hc0|split; [|split; [exact hk|exact hb]]].
  intros ind u1 u2 v1 v2 args hu. cbn. unfold ind_of.
  destruct (inductive_mind ind == kn); [|now apply hi].
  destruct block_noocc.
  + destruct nth_error; [|reflexivity]. apply comp_ext.
    * apply ind_sem_agree, ind_agree_vagree; [exact IH|]. exact (vagree_inst _ _ _ _ hu).
    * intros x [h1 h2]. split; [exact (pars_fit_vagree _ _ _ _ _ IH (vagree_inst _ _ _ _ hu) h1)|exact h2].
    * intros x [h1 h2]. split; [|exact h2].
      exact (pars_fit_vagree _ _ _ _ _ IH (vagree_sym _ _ (vagree_inst _ _ _ _ hu)) h1).
  + exact (fib_vagree mdecl _ _ _ _ args (block_lfp_inv _ kn mdecl) (vagree_inst _ _ _ _ hu)).
Qed.

Lemma nested_step_ok g kn tg mt nb : genv_ok g -> genv_ok (nested_step g kn tg mt nb).
Proof.
  intros IH. destruct (block_step_ok g tg mt IH) as [_ [ti [tk tb]]]. destruct IH as [hc [hi [hk hb]]].
  split; [exact hc|split; [|split]]; cbn.
  - intros ind *. destruct (_ == kn); [destruct (_ <? nb); [apply ti|reflexivity]|apply hi].
  - intros ind *. destruct (_ == kn); [destruct (_ <? nb); [apply tk|reflexivity]|apply hk].
  - intros ind *. destruct (_ == kn); [destruct (_ <? nb); [apply tb|reflexivity]|apply hb].
Qed.

Lemma genv_nested_ok decls : genv_ok (genv_nested decls).
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn.
  - exact (genv_of_ok []).
  - exact (const_step_ok _ kn cb IH).
  - destruct plain_blockb; [exact (block_step_ok _ _ _ IH)|exact (nested_step_ok _ _ _ _ _ IH)].
Qed.

End ModelNestedGenv.
