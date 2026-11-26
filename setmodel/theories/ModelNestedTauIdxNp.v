(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the index transfer hypothesis [idx_tr] of
    [ModelNestedTauNiBlockNp] from syntax: the target indices are the source
    indices followed by the moved parameters, renamed. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICInduction.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpNonUniform.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelFixOk ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpNonUniform NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNpCapSyn ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauParNp.

Module ModelNestedTauIdxNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauParNp.ModelNestedTauParNp Z C.
Import L. Import Tau. Import TauCopy. Import TauGenv. Import TauGenvNp. Import TauParNp.
Set Default Goal Selector "!".

Module TauIdxNp.

Lemma np_map_types_none F T : Forall (fun d => d.(decl_body) = None) (np_map_types F T).
Proof. rewrite /np_map_types. apply Forall_map, Forall_forall. intros; reflexivity. Qed.

Lemma np_map_types_length F T : #|np_map_types F T| = #|T|.
Proof. exact (length_map _ _). Qed.

Lemma np_map_types_rev F T : List.rev (np_map_types F T) = np_map_types F (List.rev T).
Proof. exact (eq_sym (map_rev _ _)). Qed.

Lemma np_map_types_app F T T' : np_map_types F (T ++ T') = np_map_types F T ++ np_map_types F T'.
Proof. exact (map_app _ _ _). Qed.

(** On assumption contexts, environments ignore the types. *)
Lemma tenv_map_types g1 v1 g2 v2 F T γ γ' bs :
  Forall (fun d => d.(decl_body) = None) T -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g1 v1 T γ bs i ≡ tenv g2 v2 (np_map_types F T) γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ e; exact e|].
  intros hn e. inversion hn as [|? ? hd hT]; subst. rewrite hd.
  exact (IH _ _ _ hT (scons_ext _ _ _ _ (eqS_refl _) e)).
Qed.

(** The indices of an np-compiled original body: the source indices followed
    by the moved parameters, renamed. *)
Lemma np_body_indices {hxf : mvp_hxf} Σ kn target md gs tg u o params j b :
  (nested_declaration_body tg u o params j (mvp_original_body Σ kn target md (mvp_np_body gs b))).(ind_indices) =
  np_map_types (nested_map_names (mvp_rename kn target)) (b.(ind_indices) ++ gs).
Proof.
  cbn [nested_declaration_body ind_indices]. rewrite /nested_body_indices /nested_binders_context /mvp_original_indices.
  cbn [mvp_original_body nbv_captures nbv_indices mvp_np_body ind_indices app].
  rewrite map_rev List.rev_involutive map_map /np_map_types. reflexivity.
Qed.

Section IdxNp.
Context (kn tg : kername) (md md' mt : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat)
  (gsrc Cap : context) (tgof : genv_target_of tg g0 gt)
  (hptel : mt.(ind_params) = md'.(ind_params))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars))
  (pa' : Forall (fun d => d.(decl_body) = None) md'.(ind_params))
  (pnoc : forall d, In d md'.(ind_params) -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (ga : Forall (fun d => d.(decl_body) = None) gsrc)
  (gnoc : forall d, In d gsrc -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type))
  (hcap : Cap = np_map_types (nested_map_names (mvp_rename kn tg)) (List.rev gsrc))
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params)).
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let F := nested_map_names (mvp_rename kn tg).

Lemma np_penv_md w As0 Gs : #|As0| = mt.(ind_npars) ->
  forall i, penv gn w md (As0 ++ Gs) i ≡ tenv gt w Cap (penv gt w mt As0) Gs i.
Proof.
  intros hl i. rewrite /penv /ptel hparams List.rev_app_distr.
  refine (trans (tenv_app _ _ _ _ _ _ i) _).
  have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
  { rewrite (TauSctorsNp.ca_none _ (Forall_rev pa')) List.length_rev. lia. }
  rewrite hca skipn_all_app hcap.
  apply tenv_map_types; [exact (Forall_rev ga)|]. intros j.
  refine (trans (tenv_args_app _ _ (List.rev md'.(ind_params)) _ As0 Gs ltac:(lia) j) _).
  exact (np_penv_eq kn tg md md' mt g0 gt caps tgof hptel pa' pnoc w As0 j).
Qed.

Lemma np_idx_tr w (bidx : context) As0 Gs Is :
  Forall (fun d => d.(decl_body) = None) bidx ->
  (forall d, In d bidx -> no_ind_occ kn d.(decl_type) /\ no_ind_occ tg d.(decl_type)) ->
  #|As0| = mt.(ind_npars) -> #|Gs| = #|gsrc| ->
  tsat gt w (List.rev (np_map_types F (bidx ++ gsrc))) (penv gt w mt As0) (Gs ++ Is) ->
  tsat gn w (List.rev bidx) (penv gn w md (As0 ++ Gs)) Is.
Proof.
  intros bn bno hl hG h.
  rewrite np_map_types_rev List.rev_app_distr np_map_types_app -hcap in h.
  have hcaC : context_assumptions Cap = #|Gs|.
  { rewrite hcap (TauSctorsNp.ca_none _ (np_map_types_none _ _)) np_map_types_length List.length_rev. lia. }
  have h2 := sndS (fstS (tsat_app _ _ _ _ _ _) h).
  rewrite hcaC skipn_all_app in h2.
  refine (tsat_map_types_bwd _ _ _ _ F _ _ _ _ (Forall_rev bn) _ _ h2).
  - intros d hd δ. destruct (bno d (proj2 (in_rev _ _) hd)) as [h1 h3]. exact (np_interp_ren kn tg md mt g0 gt caps tgof w δ _ h1 h3).
  - intros i. refine (trans (np_penv_md w As0 Gs hl i) _).
    exact (sym (tenv_args_app _ _ Cap _ Gs Is ltac:(lia) i)).
Qed.

End IdxNp.
End TauIdxNp.
End ModelNestedTauIdxNp.
