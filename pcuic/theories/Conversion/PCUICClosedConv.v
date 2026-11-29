(* Distributed under the terms of the MIT license. *)
(* Stage 0 port of upstream Conversion/PCUICClosedConv.v.  Verbatim except for the
   dropped [Pcmp] argument of [weaken_env_prop] in [weaken_env_prop_closed]. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
     PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICClosed
     PCUICOnFreeVars PCUICTyping PCUICGlobalEnv PCUICWeakeningEnv
     PCUICEquality.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Definition closed_judgment (Γ : context) (j : judgment) :=
  Box (lift_wfb_term (closedn #|Γ|) j).

Lemma sorts_local_ctx_Pclosed Σ Γ Δ s :
  sorts_local_ctx (fun _ => closed_judgment) Σ Γ Δ s ->
  Alli (fun i d => Box (closed_decl (#|Γ| + i) d)) 0 (List.rev Δ).
Proof.
  induction Δ in s |- *; simpl; auto; try constructor.
  destruct a as [? [] ?]; intuition auto.
  - apply Alli_app_inv; eauto. constructor. simpl.
    rw List.length_rev. 2:constructor.
    destruct b as [b]. unfold lift_wfb_term in b.
    rw app_context_length Nat.add_comm in b.
    exact (box b).
  - destruct s as [|u us]; [destruct X|]. destruct X as [X b].
    apply Alli_app_inv; eauto. constructor. simpl.
    rw List.length_rev. 2:constructor.
    destruct b as [[b] _]. unfold lift_wfb_term in b.
    rw app_context_length Nat.add_comm in b.
    exact (box b).
Qed.

Lemma All_local_env_Pclosed Γ :
  All_local_env (closed_judgment) Γ ->
  Alli (fun i d => Box (closed_decl i d)) 0 (List.rev Γ).
Proof.
  induction Γ; simpl; auto; try constructor.
  intros all; depelim all; intuition auto.
  - apply Alli_app_inv; auto. constructor. simpl.
    rw List.length_rev. 2:constructor.
    assumption.
  - apply Alli_app_inv; auto. constructor. simpl.
    rw List.length_rev. 2:constructor.
    assumption.
Qed.

Lemma weaken_env_prop_closed {cf} {gc : GuardChecker} :
  weaken_env_prop (lift_typing typing) (fun _ => closed_judgment).
Proof. intros ?. auto. Qed.

(** Closedness does not read the environment, so it is weakenable between the
    ARITIES environments for the same reason it is weakenable at all. *)
Lemma weaken_arities_prop_gen_closed {cf} {gc : GuardChecker} R :
  weaken_arities_prop_gen (lift_typing typing) R
    (fun _ => closed_judgment).
Proof. intros ?. auto. Qed.

Definition weaken_arities_prop_closed {cf} {gc : GuardChecker} := weaken_arities_prop_gen_closed extends.
Definition weaken_arities_decls_prop_closed {cf} {gc : GuardChecker} :=
  weaken_arities_prop_gen_closed extends_decls.
Definition weaken_arities_strictly_decls_prop_closed {cf} {gc : GuardChecker} :=
  weaken_arities_prop_gen_closed strictly_extends_decls.


Lemma closedn_ctx_alpha {k ctx ctx'} :
  eq_context_upto_names ctx ctx' ->
  closedn_ctx k ctx = closedn_ctx k ctx'.
Proof.
  induction 1 in k |- *; simpl; auto.
  rw IHX. f_equal.
  rw (All2_length X).
  destruct r; cbn; now subst.
Qed.

Lemma closedn_All_local_env (ctx : list context_decl) :
  All_local_env (closed_judgment) ctx ->
    closedn_ctx 0 ctx.
Proof.
  induction 1 using All_local_env_ind1; auto.
  rw closedn_ctx_cons IHX //=.
  all: match goal with h : closed_judgment _ _ |- _ => exact (unbox h) end.
Qed.

(* [declared_minductive_closed_inds] is GONE with [inds].  It said that the
   substitution replacing a block's inductives, seen as variables of
   [arities_context], by [tInd] nodes is closed.  A fully applied [tInd] carries
   its arguments, so no substitution can produce one: a constructor's type NAMES
   its block instead, and there is no such substitution left to be closed. *)

Lemma closed_cstr_branch_context_gen {cf : checker_flags} {gc : GuardChecker} {Σ} {wfΣ : wf Σ} {c mdecl cdecl} :
  closed_inductive_decl mdecl ->
  closed_constructor_body mdecl cdecl ->
  closedn_ctx (context_assumptions mdecl.(ind_params)) (cstr_branch_context c mdecl cdecl).
Proof.
  intros cl clc.
  move/andP: cl => [] clpars _.
  move/andP: clc => [] /andP [] clargs clinds cltype.
  (* [cstr_branch_context] no longer substitutes the block's inductives away,
     so only the [expand_lets] step is left. *)
  rw /cstr_branch_context /=.
  eapply (closedn_ctx_expand_lets 0) => // /=.
Qed.

(** The indices of the type a saturated constructor node gets.  Each declared
    index is closed under the constructor's whole telescope; [expand_lets] takes
    it down to the telescope's assumptions, of which the node's arguments are
    exactly as many, and substituting them closes it in the ambient context. *)
(** The arguments of a saturated node are closed, read straight off the walk the
    rule carries: [type_Ind] and [type_Construct] both need exactly this. *)
Lemma closedn_args_of_ctx_inst {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  {Γ args Δ} :
  ctx_inst (fun Γ t T => (Σ ⨾ Γ ⊢ t : T) × Box (closedn #|Γ| t && closedn #|Γ| T))
    Γ args Δ ->
  forallb (closedn #|Γ|) args.
Proof.
  induction 1; cbn; auto.
  now move/andP: (unbox t0.2) => [] ->.
Qed.

Lemma closedn_cstr_node_indices {cf : checker_flags} {n ind mdecl cdecl u args} :
  closed_inductive_decl mdecl ->
  closed_constructor_body mdecl cdecl ->
  forallb (closedn n) args ->
  #|args| = context_assumptions (cstr_telescope ind mdecl cdecl u) ->
  forallb (closedn n) (cstr_node_indices ind mdecl cdecl u args).
Proof.
  intros cl clc hargs hlen.
  move/andP: cl => [] clpars _.
  move/andP: clc => [] /andP [] clargs clinds _.
  (* the telescope is closed, being the parameters followed by the arguments *)
  assert (cltel : closed_ctx (cstr_telescope ind mdecl cdecl u)).
  { rw /cstr_telescope closedn_ctx_app.
    apply/andP; split.
    - now rw closedn_subst_instance_context.
    - rw closedn_subst_instance_context. len. exact clargs. }
  rw /cstr_node_indices forallb_map.
  assert (clinds' : forallb (closedn (#|ind_params mdecl| + #|cstr_args cdecl|))
                      ((cstr_indices cdecl)@[u])).
  { rw forallb_map. eapply forallb_impl; [|exact clinds].
    intros t _ ht. now rw closedn_subst_instance. }
  eapply forallb_impl; [|exact clinds'].
  intros t _ clt.
  eapply closedn_subst0.
  1: now rw forallb_rev.
  (* the node's arguments are as many as the telescope's assumptions, which is
     the depth [expand_lets] leaves the index at *)
  rw List.length_rev hlen.
  eapply closed_upwards.
  2: instantiate (1 := 0 + 0 + context_assumptions (cstr_telescope ind mdecl cdecl u)); lia.
  rw (closedn_expand_lets_eq 0 _ 0) //.
  rw /cstr_telescope. len. now rw Nat.add_comm.
Qed.

Lemma closedn_All_local_closed:
  forall (cf : checker_flags) (gc : GuardChecker) (Σ : global_env_ext) (Γ : context) (wfΓ : wf_local Σ Γ),
    All_local_env_over (typing Σ) (fun Γ _ t T _ => Box (closedn #|Γ| t && closedn #|Γ| T)) Γ wfΓ ->
    closed_ctx Γ.
Proof.
  intros cf gc Σ Γ wfΓ al.
  induction al; try constructor;
  rw closedn_ctx_cons IHal /= /test_decl; cbn.
  - destruct Hs as [Hs]. now move/andP: Hs => [] /= -> _.
  - exact (unbox Hc).
Qed.


End AbstractPositivity.
