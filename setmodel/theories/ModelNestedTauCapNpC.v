(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the capture hypotheses at the
    np-compiled originals

    Composes the syntax of the np-compiled original constructors
    (NestedMvpNpCapSyn.v: [mvp_np_cap_shape], [mvp_np_capix],
    [mvp_np_cap_noocc]) with the model reductions (ModelNestedTauCapNp.v):
    for a target body all of whose constructors are [mvp_np_tctor c] with
    the moved parameters [gs] before the first occurrence, the captures
    [Cap := mvp_np_cap] satisfy [cap_shape], [capix_val], [Cap_fixed] (when
    the renamed [gs] do not mention the target) and the constructor shape
    premises [bt_le], [bt_shape] of [tau_sub_np].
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
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization ModelNestedTauSubNp.

Set Default Goal Selector "!".

Module ModelNestedTauCapNpC (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauSubNp.ModelNestedTauSubNp Z C.
Import L.
Import TauCapNp.

Module TauCapNpC.

Lemma ca_assumptions (Γ : context) : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|]. cbn. move/andP => [h1 h2].
  rewrite /is_assumption in h1. destruct (decl_body d); [discriminate|]. cbn. now rewrite IH.
Qed.

Section CapNpC.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (gs : context) (hgs : forallb is_assumption gs).
Context (u : Instance.t) (o : nat) (params : list nested_binder) (res : nat) (s : sort).
Context (hp : #|params| = mvp_npars md).
Context (bt : one_inductive_body)
  (hct : forall k t, nth_error bt.(ind_ctors) k = Some t -> exists c, t = mvp_np_tctor Σ kn target md gs target u o params res s c /\
     #|gs| <= mvp_first_occ Σ kn (List.rev (c.(cstr_args) ++ gs))).

Let Cap := mvp_np_cap kn target md gs target u o.

Lemma np_cap_none : Forall (fun d => d.(decl_body) = None) Cap.
Proof. exact (mvp_np_cap_none kn target md gs target u o). Qed.

Lemma np_cap_length : #|Cap| = #|gs|.
Proof. exact (mvp_np_cap_length kn target md gs target u o). Qed.

Lemma np_cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn #|gs| (List.rev t.(cstr_args)) = Cap.
Proof. intros k t ht. destruct (hct k t ht) as [c [-> hocc]]. exact (@mvp_np_cap_shape hxf Σ kn target md gs target u o params res s c hocc). Qed.

Lemma np_bt_le : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|gs| <= #|t.(cstr_args)|.
Proof.
  intros k t ht. destruct (hct k t ht) as [c [-> hocc]].
  rewrite (@mvp_np_tctor_args_length hxf Σ kn target md gs target u o params res s c hocc). lia.
Qed.

Lemma np_bt_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
  context_assumptions t.(cstr_args) = #|t.(cstr_args)|.
Proof.
  intros k t ht _. destruct (hct k t ht) as [c [-> _]].
  rewrite /mvp_np_tctor /nested_declaration_constructor /mvp_original_constructor /=.
  apply ca_assumptions. rewrite forallb_rev. apply mvp_fields_assumption_ctx.
Qed.

Lemma np_capix_val g w γ : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = #|gs| ->
  map (interp g w (tenv g w (skipn #|gs| (List.rev t.(cstr_args))) (tenv g w Cap γ gv) rv))
    (firstn #|gs| t.(cstr_indices)) ≡ gv.
Proof.
  intros k t ht gv rv hl. have hle := np_bt_le k t ht.
  destruct (hct k t ht) as [c [-> hocc]].
  apply capix_val_of_rels; [exact np_cap_none|exact np_cap_length|exact hl| |exact hle].
  exact (@mvp_np_capix hxf Σ kn target md gs hgs target u o params res s hp c hocc).
Qed.

Lemma np_Cap_fixed sel uv n :
  (forall d, In d gs -> no_ind_occ target (nested_map_names (mvp_rename kn target) d.(decl_type))) ->
  forall q d, nth_error Cap q = Some d -> classify_ifield target sel uv n (q + 0) d.(decl_type) = ik_fixed.
Proof. intros h. apply Cap_fixed_of_noocc. exact (mvp_np_cap_noocc kn target md gs target u o h). Qed.

End CapNpC.
End TauCapNpC.
End ModelNestedTauCapNpC.
