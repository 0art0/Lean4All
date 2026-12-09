(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Typing.PCUICWeakeningTyp.
Require MetaRocq.PCUIC.PCUICSubstitution MetaRocq.PCUIC.PCUICSubslet.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpXOracle.

(* ---- run 212: merged from NestedMvpXOracleTyp.v ---- *)
Module NestedMvpXOracleTyp.
(** * Run 44 (B'): typing of an argument accepted by the open-argument oracle

    The oracle of [NestedMvpXOracle.v] types the lowered argument in the
    compact context of the usable domains.  Here the argument itself is
    typed in any context that types the variables of these domains: the
    compact context is closed, so the typing is weakened to the context of
    the field and the variables are substituted back. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICSubstitution MetaRocq.PCUIC.PCUICSubslet.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpXOracle.

(** ** From the compact context to the context of the field *)
Section Subst.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma mvp_xo_subslet_closed Γ (l : list term) (ps : context) :
  All2 (fun a p => p.(decl_body) = None × closedn 0 p.(decl_type) × Σ ;;; Γ |- a : p.(decl_type)) l ps ->
  subslet Σ Γ l ps.
Proof.
  induction 1 as [|a p l ps [hb [hc ha]] _ IH]; [constructor|].
  destruct p as [na [bd|] ty sp]; cbn in hb, hc, ha; [discriminate|].
  constructor; [exact IH|]. now rw subst_closedn.
Qed.

Lemma mvp_xo_rels_len n k : #|mvp_xo_rels n k| = k.
Proof. induction k in n |- *; cbn; [reflexivity|]. by rw IHk. Qed.

Lemma mvp_xo_closed_ctx (Γ0 : context) : (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) -> closedn_ctx 0 Γ0.
Proof.
  induction Γ0 as [|d Γ0 IH]; [reflexivity|]. intros h. rw closedn_ctx_cons.
  rw IH; [intros d' hd'; exact (h d' (or_intror hd'))|].
  destruct (h d (or_introl eq_refl)) as [hc hb]. rw /test_decl hb /=.
  exact (closed_upwards (0 + #|Γ0|) hc ltac:(lia)).
Qed.

Lemma mvp_xo_subslet Γ (Γ0 : context) : forall n,
  (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) ->
  (forall i d, nth_error Γ0 i = Some d -> Σ ;;; Γ |- tRel (n + i) : d.(decl_type)) ->
  subslet Σ Γ (mvp_xo_rels n #|Γ0|) Γ0.
Proof.
  intros n hc hr. apply mvp_xo_subslet_closed.
  induction Γ0 as [|d Γ0 IH] in n, hc, hr |- *; cbn; [constructor|].
  constructor.
  - destruct (hc d (or_introl eq_refl)) as [h1 h2]. repeat split; [exact h2|exact h1|].
    have := hr 0 d eq_refl. by rw Nat.add_0_r.
  - apply IH; [intros d' hd'; exact (hc d' (or_intror hd'))|].
    intros i d' hn. have := hr (S i) d' hn. by rw Nat.add_succ_r.
Qed.

Lemma mvp_xo_subst_typed Γ (Γ0 : context) n x0 A :
  Σ ;;; Γ0 |- x0 : A -> closedn #|Γ0| x0 -> closedn 0 A ->
  (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) ->
  wf_local Σ Γ ->
  (forall i d, nth_error Γ0 i = Some d -> Σ ;;; Γ |- tRel (n + i) : d.(decl_type)) ->
  Σ ;;; Γ |- subst (mvp_xo_rels n #|Γ0|) 0 x0 : A.
Proof.
  intros tx hcx hcA hc hw hr.
  have hw' : wf_local Σ ([] ,,, Γ) by rw app_context_nil_l.
  have tx' : Σ ;;; [] ,,, Γ0 |- x0 : A by rw app_context_nil_l.
  have h6 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := []) (Γ' := Γ0) (Γ'' := Γ) hw' tx'.
  rw app_context_nil_l (lift_closed _ _ _ hcx) (lift_closed _ _ _ (closed_upwards #|Γ0| hcA ltac:(lia)))
    (closed_ctx_lift _ _ _ (mvp_xo_closed_ctx Γ0 hc)) in h6.
  have hsub := mvp_xo_subslet Γ Γ0 n hc hr.
  have h := substitution (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := Γ) (Γ' := Γ0) (Δ := []) hsub h6.
  have h' := h pst. cbn in h'. rw (subst_closedn _ _ A hcA) in h'. exact h'.
Qed.
End Subst.
End NestedMvpXOracleTyp.

(* ---- run 212: host file NestedMvpBetaX.v ---- *)
(** * Run 122 (T2, class c6): the β-field test over an abstract open-argument
    oracle

    The β-field test of the capture gate, [mvp_beta_fieldb_w]
    (NestedMvpTarget.v, not edited), reads the open-argument oracle
    [mvp_xoko] (NestedMvpXOracle.v) through [mvp_beta_xokw].  Here the
    same test is written over an abstract oracle
    [xo : list term -> term -> term -> bool] (domains in scope, argument,
    domain of the argument):
    - [mvp_beta_xokx xo] is [mvp_beta_xokw] with [xo] for [mvp_xoko];
    - [mvp_beta_fieldb_x xo] is [mvp_beta_fieldb_w] over it; at
      [xo := mvp_xoko Σ ue] both are the gate's by conversion
      ([mvp_beta_xokx_w], [mvp_beta_fieldb_x_w]).
    [mvp_xs_subst_typed] is the substitution lemma of an oracle that types
    its argument in a closed compact context: the typing is moved to any
    context that types a list of terms at the types of the compact context
    (the general form of [mvp_xo_subst_typed], NestedMvpXOracleTyp.v).
    Nothing here is called by a gate. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses PCUICClosed PCUICWeakeningTyp PCUICSubstitution PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpTarget NestedMvpXOracle.
Import NestedMvpBetaX.NestedMvpXOracleTyp.
Set Default Goal Selector "!".

Section BetaX.
Context {orc : mvp_orc}.
Context (xo : list term -> term -> term -> bool).
Context (ue : option LevelSet.t) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Definition mvp_beta_xokx (doms : list term) (X x A : term) : bool :=
  if mvp_xokb ue Σ x A then true else if mvp_is_app X then xo doms x A else false.

Definition mvp_beta_fieldb_x (alt : nat -> term -> sort -> bool) (fd : option (list term)) (m : nat) (cd : list term)
  (k : mvp_key) (q : nat) (dc : context_decl) : bool :=
  let X := mvp_beta_spec k q dc.(decl_type) in
  match mvp_beta target X with
  | None => true
  | Some t' => mvp_beta_single target fd X &&
               mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokx (mvp_beta_fdoms fd cd q) X) (mvp_beta_fdoms fd cd q) X &&
               (negb (isSome (mvp_beta_src target X)) && mvp_beta_redb ue Σ target md (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
                alt q X (subst_instance k.1.2 dc.(decl_sort)))
  end.

Lemma mvp_beta_fieldb_x_some alt fd m cd k q dc t' : mvp_beta_fieldb_x alt fd m cd k q dc ->
  mvp_beta target (mvp_beta_spec k q dc.(decl_type)) = Some t' ->
  mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokx (mvp_beta_fdoms fd cd q) (mvp_beta_spec k q dc.(decl_type)))
    (mvp_beta_fdoms fd cd q) (mvp_beta_spec k q dc.(decl_type)) = true /\
  (negb (isSome (mvp_beta_src target (mvp_beta_spec k q dc.(decl_type)))) &&
   mvp_beta_redb ue Σ target md (m + q) t' (subst_instance k.1.2 dc.(decl_sort)) ||
   alt q (mvp_beta_spec k q dc.(decl_type)) (subst_instance k.1.2 dc.(decl_sort))) = true.
Proof. rw /mvp_beta_fieldb_x => h e. rw e in h. move/andP: h => [/andP [_ h1] h2]. split; assumption. Qed.
End BetaX.

(** At the gate's oracle the tests are the gate's. *)
Lemma mvp_beta_xokx_w {orc : mvp_orc} ue Σ :
  mvp_beta_xokx (mvp_xoko Σ ue) ue Σ = mvp_beta_xokw ue Σ.
Proof. reflexivity. Qed.

Lemma mvp_beta_fieldb_x_w {orc : mvp_orc} ue Σ target md :
  mvp_beta_fieldb_x (mvp_xoko Σ ue) ue Σ target md = mvp_beta_fieldb_w ue Σ target md.
Proof. reflexivity. Qed.

(** ** From the compact context to a context that types the selected variables *)
Section SubstS.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma mvp_xs_subst_typed Γ (Γ0 : context) (σ : list term) x0 A :
  Σ ;;; Γ0 |- x0 : A -> closedn #|Γ0| x0 -> closedn 0 A ->
  (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) ->
  wf_local Σ Γ ->
  All2 (fun a d => Σ ;;; Γ |- a : d.(decl_type)) σ Γ0 ->
  Σ ;;; Γ |- subst σ 0 x0 : A.
Proof.
  intros tx hcx hcA hc hw hr.
  have hw' : wf_local Σ ([] ,,, Γ) by rw app_context_nil_l.
  have tx' : Σ ;;; [] ,,, Γ0 |- x0 : A by rw app_context_nil_l.
  have h6 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := []) (Γ' := Γ0) (Γ'' := Γ) hw' tx'.
  rw app_context_nil_l (lift_closed _ _ _ hcx) (lift_closed _ _ _ (closed_upwards #|Γ0| hcA ltac:(lia)))
    (closed_ctx_lift _ _ _ (mvp_xo_closed_ctx Γ0 hc)) in h6.
  have hsub : subslet Σ Γ σ Γ0.
  { apply (mvp_xo_subslet_closed Σ).
    clear -hc hr. induction hr as [|a d σ Γ0 ha _ IH]; [constructor|]. constructor.
    - destruct (hc d (or_introl eq_refl)) as [h1 h2]. repeat split; assumption.
    - apply IH. intros d' hd'. exact (hc d' (or_intror hd')). }
  have h := substitution (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := Γ) (Γ' := Γ0) (Δ := []) hsub h6.
  have h' := h pst. cbn in h'. rw (subst_closedn _ _ A hcA) in h'. exact h'.
Qed.
End SubstS.
