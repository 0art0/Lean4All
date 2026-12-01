(* Distributed under the terms of the MIT license. *)
(* Stage 0 port of upstream Conversion/PCUICOnFreeVarsConv.v, restricted to the parts
   that do not need PCUICRenameConv (stage 1).  Dropped: urename_on_free_vars_shift,
   urename_is_open_term, inst_case_{predicate,branch}_context_rename. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
     PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICClosed
     PCUICOnFreeVars PCUICTyping PCUICGlobalEnv PCUICWeakeningEnvConv PCUICClosedConv
     PCUICWeakeningEnvTyp PCUICInstDef PCUICRenameDef.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Lemma on_free_vars_rename P f t :
  on_free_vars P (rename f t) = on_free_vars (P ∘ f) t.
Proof.
  induction t in P, f |- * using term_forall_list_ind.

  all: cbn => //.

  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    all: eauto.
  (* Each annotated node puts one field under its binder, so one [shiftnP_shiftn]
     serves for all of them; a let and an application carry four terms. *)
  - by rw IHt1 IHt2 shiftnP_shiftn.
  - by rw IHt1 IHt2 IHt3 shiftnP_shiftn.
  - by rw IHt1 IHt2 IHt3 IHt4 shiftnP_shiftn.
  - by rw IHt1 IHt2 IHt3 IHt4 shiftnP_shiftn.
  (* The arguments of the two saturated nodes, walked like an evar's. *)
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    all: eauto.
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    all: eauto.
  - destruct X as (IHpar&IHind&ctx&IHret).
    f_equal.
    1: f_equal; erewrite forallb_map, All_forallb_eq_forallb ; tea ; eauto.
    f_equal.
    1: by rw IHret shiftnP_shiftn.
    f_equal.
    1: by rw length_map.
    f_equal.
    1: auto.
    erewrite forallb_map, All_forallb_eq_forallb ; tea.
    1: reflexivity.
    intros b [].
    f_equal.
    1: by rw length_map.
    by rw /PCUICSigmaCalculus.rename_branch /= e shiftnP_shiftn.
  (* A projection's parameters, then its scrutinee. *)
  - f_equal.
    + erewrite forallb_map, All_forallb_eq_forallb ; tea. all: eauto.
    + auto.
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    1: reflexivity.
    intros ? [? ebod].
    rw /test_def /=.
    f_equal.
    1: auto.
    by rw length_map ebod shiftnP_shiftn.
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    1: reflexivity.
    intros ? [? ebod].
    rw /test_def /=.
    f_equal.
    1: auto.
    by rw length_map ebod shiftnP_shiftn.
  - solve_all.
  - by rw IHt1 IHt2.
Qed.

Lemma shiftn_ext_cond (P : nat -> bool) f f' n :
  (forall i, P i -> f i = f' i) ->
  forall k,
  shiftnP n P k ->
  shiftn n f k = shiftn n f' k.
Proof.
  intros.
  unfold shiftn, shiftnP in H0 |- *.
  nat_compare_specs ; cbn in *.
  now f_equal.
Qed.

Lemma rename_ext_cond (P : nat -> bool) f f' t :
  ( forall i, P i -> f i = f' i ) ->
  on_free_vars P t ->
  rename f t = rename f' t.
Proof.
  intros H Ht.
  revert P f f' H Ht.
  elim t using term_forall_list_ind; cbn in |- *; intros; try easy.

  (* Two goals more than before: the saturated inductive type and the saturated
     constructor.  The case, the fixpoint and the cofixpoint are the three the
     generic block still leaves open. *)
  1-8,10,13:
    try rw H; try rw H0 ; try rw H1 ; try easy;
    solve [f_equal; solve_all; eauto using shiftn_ext_cond].

  - f_equal; solve_all.
    * eapply map_predicate_shift_eq_spec; solve_all; eauto using shiftn_ext_cond.
    * apply map_branch_shift_eq_spec; solve_all; eauto using shiftn_ext_cond.
  - f_equal.
    rw /test_def in Ht.
    solve_all ; eauto using shiftn_ext_cond.
  - f_equal.
    rw /test_def in Ht.
    solve_all ; eauto using shiftn_ext_cond.
  - f_equal; eauto.
  - move/andP: Ht => [? ?]; f_equal; eauto.
  - f_equal; eauto.
Qed.

Lemma rename_on_free_vars n t f :
  on_free_vars (shiftnP n xpred0) t -> rename (shiftn n f) t = t.
Proof.
  intros.
  erewrite rename_ext_cond ; tea.
  1: now apply rename_ren_id.
  intros i.
  now rw /shiftnP /shiftn orb_false_r => -> //=.
Qed.


(** [urename_on_free_vars_shift] and [urename_is_open_term] are DROPPED here:
    they need [urenaming_context], which lives in PCUICRenameConv (stage 1).
    They should be re-added once renaming is ported. *)

Lemma on_free_vars_ctx_inst_case_context
  P (Γ : list context_decl) (pars : list term)
  (puinst : Instance.t) (pctx : list context_decl) :
  forallb (on_free_vars (shiftnP #|Γ| P)) pars ->
  on_free_vars_ctx (closedP #|pars| xpredT) pctx ->
  on_free_vars_ctx P Γ ->
  on_free_vars_ctx P (Γ,,, inst_case_context pars puinst pctx).
Proof.
  intros. rw on_free_vars_ctx_app H1 /=.
  eapply on_free_vars_ctx_inst_case_context; trea; solve_all.
  rw test_context_k_closed_on_free_vars_ctx //.
Qed.


Lemma rename_context_on_free_vars f n l  :
on_free_vars_ctx (closedP n xpredT) l ->
rename_context (shiftn n f) l = l.
Proof.
  intro Hclosed.
  unfold on_free_vars_ctx in Hclosed.
  unfold rename_context, fold_context_k.
  induction l; eauto.
  cbn in *. rw alli_app in Hclosed. toProp Hclosed.
  destruct Hclosed as [H Hclosed].
  rw mapi_rec_app. rw List.distr_rev.
  rw IHl; eauto.
  cbn in *. f_equal.
  toProp Hclosed. destruct Hclosed as [Hclosed _].
  destruct a; unfold map_decl; cbn.
  unfold on_free_vars_decl in Hclosed.
  unfold test_decl in Hclosed.
  toProp Hclosed. cbn in Hclosed.
  destruct Hclosed as [Hbody Htype].
  f_equal.
  - destruct decl_body; eauto; cbn in *.
    f_equal. rw closedP_shiftnP in Hbody.
    rw shiftnP_add in Hbody. rw shiftn_add.
    apply rename_on_free_vars; eauto.
  - rw closedP_shiftnP in Htype.
    rw shiftnP_add in Htype. rw shiftn_add.
    apply rename_on_free_vars; eauto.
Defined.

(** [inst_case_predicate_context_rename] and [inst_case_branch_context_rename]
    are DROPPED here: they need [rename_inst_case_context] from PCUICRenameConv
    (stage 1).  They should be re-added once renaming is ported. *)
