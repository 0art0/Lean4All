(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the capture premises of the np block
    record in block form

    Lifts the per-body capture facts of ModelNestedTauCapNpC.v to the
    block-indexed shape taken by the section of ModelNestedTauNiBlockNp.v
    ([cap_shape], [bt_le], [bt_shape], [capix_val], [Cap_fixed], and the
    [Cap] facts): for a target block [btof] each of whose bodies has only
    constructors [mvp_np_tctor c] (result index and sort may depend on the
    body) with the moved parameters [gs] before the first occurrence.
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelTelescope ModelInductive.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpInfer NestedMvpIContainer NestedMvpTarget NestedMvpNonUniform NestedMvpNpCapSyn.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization ModelNestedTauCapNpC.

Set Default Goal Selector "!".

Module ModelNestedTauCapNpB (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCapNpC.ModelNestedTauCapNpC Z C.
Import L.
Import TauCapNpC.

Module TauCapNpB.

Section CapNpB.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (gs : context) (hgs : forallb is_assumption gs).
Context (u : Instance.t) (o : nat) (params : list nested_binder) (resf : nat -> nat) (sf : nat -> sort).
Context (hp : #|params| = mvp_npars md).
Context (bodies : list one_inductive_body) (btof : nat -> one_inductive_body)
  (hctb : forall j bj, nth_error bodies j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t ->
    exists c, t = mvp_np_tctor Σ kn target md gs target u o params (resf j) (sf j) c /\
     #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs))).

Let Cap := mvp_np_cap kn target md gs target u o.

Lemma np_cap_none_b : Forall (fun d => d.(decl_body) = None) Cap.
Proof. exact (np_cap_none kn target md gs u o). Qed.

Lemma np_cap_length_b : #|Cap| = #|gs|.
Proof. exact (np_cap_length kn target md gs u o). Qed.

Lemma np_cap_shape_b : forall j bj, nth_error bodies j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn #|gs| (List.rev t.(cstr_args)) = Cap.
Proof.
  intros j bj hj. exact (@np_cap_shape hxf Σ kn target md gs u o params (resf j) (sf j) (btof j) (hctb j bj hj)).
Qed.

Lemma np_bt_le_b : forall j bj, nth_error bodies j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|gs| <= #|t.(cstr_args)|.
Proof.
  intros j bj hj. exact (@np_bt_le hxf Σ kn target md gs u o params (resf j) (sf j) hp (btof j) (hctb j bj hj)).
Qed.

Lemma np_bt_shape_b : forall j bj, nth_error bodies j = Some bj ->
  forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
  context_assumptions t.(cstr_args) = #|t.(cstr_args)|.
Proof.
  intros j bj hj. exact (@np_bt_shape hxf Σ kn target md gs u o params (resf j) (sf j) (btof j) (hctb j bj hj)).
Qed.

Lemma np_capix_val_b (g : genv) (w : valuation) (γof : list ZFSet -> nat -> ZFSet) :
  forall j bj, nth_error bodies j = Some bj ->
  forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t -> forall gv rv, #|gv| = #|gs| ->
  map (interp g w (tenv g w (skipn #|gs| (List.rev t.(cstr_args))) (tenv g w Cap (γof Bs) gv) rv))
    (firstn #|gs| t.(cstr_indices)) ≡ gv.
Proof.
  intros j bj hj Bs.
  exact (@np_capix_val hxf Σ kn target md gs hgs u o params (resf j) (sf j) hp (btof j) (hctb j bj hj) g w (γof Bs)).
Qed.

Lemma np_Cap_fixed_b sel uv n :
  (forall d, In d gs -> no_ind_occ target (nested_map_names (mvp_rename kn target) d.(decl_type))) ->
  forall q d, nth_error Cap q = Some d -> classify_ifield target sel uv n (q + 0) d.(decl_type) = ik_fixed.
Proof. exact (np_Cap_fixed kn target md gs u o sel uv n). Qed.

End CapNpB.
End TauCapNpB.
End ModelNestedTauCapNpB.
