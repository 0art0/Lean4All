(* Distributed under the terms of the MIT license. *)
(** * CIC without inductive types

    With the positivity criterion [no_positivity], which rejects every
    block, a well-formed environment only declares constants and arity-only
    blocks (no constructors, no eliminations, exempted by
    [on_inductive_positive]).  This file builds the corresponding instance
    of [ModelSound.model_sound_rec]:

    - the inversion lemmas [wf_fixpoint_declared] / [wf_cofixpoint_declared]
      (a guarded (co)fixpoint is over a declared block of the right
      recursivity kind), hence no (co)fixpoint is typable;
    - [triv_ind_fix_interp]: every block denotes the empty set, so the
      inductive and (co)fixpoint obligations hold for any interpretation of
      the constants;
    - [triv_decl_facts]: the syntactic facts, given the scope of the
      parameters;
    - [consistency_no_inductives]: in an axiom-free environment checked
      with [no_positivity], no closed proof of [forall P : Prop, P] (or
      [SProp]); the constants are interpreted by [gconst_of], by induction
      on the environment ([consts_inv_all]).  Quotient constants need no
      separate hypothesis: they require a non-empty retroknowledge, which
      [PrimitiveFree] excludes.

    Nothing here depends on [Mutual] or [Nested]. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICGlobalEnv PCUICTelescopeWf PCUICAnnotatedSmash.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelInterp ModelTelescope
  ModelInductive ModelSound.

Definition no_positivity : PositivityCriterion := {| positive_inductive _ _ _ := False |}.

Definition no_positivity_stable : @PositivityStable no_positivity.
Proof. constructor. intros Σ Σ' φ kn md _ h. exact h. Defined.


(** No axiom: every constant without a body is a quotient constant (and
    there are none when the retroknowledge is empty). *)
Definition axiom_free (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with
                   | ConstantDecl cb => cb.(cst_quot) = None -> cb.(cst_body) <> None
                   | InductiveDecl _ => True
                   end) Σ.(declarations).

Section Inv.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma typed_ind_declared Γ i u args T :
  Σ ⨾ Γ ⊢ tInd i u args : T -> ∑ md id, declared_inductive Σ i md id.
Proof. intros h. depind h; eauto. Qed.

Lemma decompose_up_wf_local t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> wf_local Σ (decompose_prod_assum_up Γ t).1.
Proof.
  induction t; intros Γ T h; cbn; try exact (typing_wf_local h).
  all: match goal with
    | h : _ ⨾ _ ⊢ tProd _ _ _ _ ?B : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?B : T -> _ |- _ =>
        exact (IH _ _ (inversion_Prod_codom h))
    | h : _ ⨾ _ ⊢ tLetIn _ _ _ _ ?t _ : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?t : T -> _ |- _ =>
        let A := fresh in let hb := fresh in
        destruct (inversion_LetIn_body (wfΣ := wfΣ) h) as [A hb]; exact (IH _ _ hb)
    | h : _ ⨾ _ ⊢ tUp _ _ ?A : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?A : T -> _ |- _ =>
        let c := fresh in
        destruct (PCUICConversionBoundary.inversion_tUp h) as [c _]; exact (IH _ _ c)
    end.
Qed.
Lemma check_one_fix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_fix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Proof.
  intros hty. destruct d as [na ty b arg sd]. cbn in hty |- *.
  destruct (decompose_prod_assum_up [] ty) as [ctx T0] eqn:ed.
  destruct (nth_error (List.rev (smash_context [] ctx)) arg) as [argd|] eqn:en; [|discriminate].
  destruct (destInd (strip_up argd.(decl_type))) as [[[kn' i] u]|] eqn:ei; [|discriminate].
  intros [= <-].
  destruct hty as [_ [s [hs _]]]. cbn in hs.
  pose proof (decompose_up_wf_local _ _ _ hs) as hw.
  rw decompose_prod_assum_up_ctx ed in hw. cbn in hw.
  pose proof (annotated_wf_smash (wfΣ := wfΣ) hw) as hw'.
  apply All_local_env_app_inv in hw' as [_ hw'].
  assert (hl : arg < #|List.rev (smash_context [] ctx)|).
  { exact (nth_error_Some_length en). }
  rw (nth_error_rev _ _ hl) List.rev_involutive in en.
  pose proof (All_local_env_nth_error hw' en) as hd.
  destruct hd as [_ [s' [hs' _]]]. cbn in hs'.
  destruct (PCUICNormalCoreSize.strip_up_typed hs') as [T' ht].
  destruct (strip_up (decl_type argd)); cbn in ei; try discriminate. noconf ei.
  destruct (typed_ind_declared _ _ _ _ _ ht) as [md [id hd]]. now exists i, md, id.
Qed.
Lemma decompose_up_typed t : forall Γ T,
  Σ ⨾ Γ ⊢ t : T -> ∑ T', Σ ⨾ (decompose_prod_assum_up Γ t).1 ⊢ (decompose_prod_assum_up Γ t).2 : T'.
Proof.
  induction t; intros Γ T h; cbn; try (now exists T).
  all: match goal with
    | h : _ ⨾ _ ⊢ tProd _ _ _ _ ?B : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?B : T -> _ |- _ =>
        exact (IH _ _ (inversion_Prod_codom h))
    | h : _ ⨾ _ ⊢ tLetIn _ _ _ _ ?t _ : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?t : T -> _ |- _ =>
        let A := fresh in let hb := fresh in
        destruct (inversion_LetIn_body (wfΣ := wfΣ) h) as [A hb]; exact (IH _ _ hb)
    | h : _ ⨾ _ ⊢ tUp _ _ ?A : _, IH : forall Γ T, _ ⨾ Γ ⊢ ?A : T -> _ |- _ =>
        let c := fresh in
        destruct (PCUICConversionBoundary.inversion_tUp h) as [c _]; exact (IH _ _ c)
    end.
Qed.

Lemma check_one_cofix_declared Γ d kn :
  on_def_type (lift_typing1 (typing Σ)) Γ d -> check_one_cofix d = Some kn ->
  ∑ i md id, declared_inductive Σ (mkInd kn i) md id.
Proof.
  intros hty. destruct d as [na ty b arg sd]. cbn in hty |- *.
  destruct hty as [_ [s [hs _]]]. cbn in hs.
  destruct (decompose_up_typed _ _ _ hs) as [T1 h1].
  destruct (decompose_prod_assum_up [] ty) as [ctx T0] eqn:ed.
  rw decompose_prod_assum_up_ctx ed in h1. cbn in h1.
  destruct (PCUICNormalCoreSize.strip_up_typed h1) as [T' ht].
  destruct (strip_up T0); cbn; try discriminate. destruct ind as [kn' i].
  intros [= <-].
  destruct (typed_ind_declared _ _ _ _ _ ht) as [md [id hd]]. now exists i, md, id.
Qed.

Lemma map_option_out_cons_inv {A B} (f : A -> option B) l b bs :
  map_option_out (map f l) = Some (b :: bs) -> ∑ a l', (l = a :: l') × f a = Some b.
Proof.
  destruct l as [|a l']; cbn; [discriminate|].
  destruct (f a) eqn:e; [|discriminate].
  destruct map_option_out; [|discriminate]. intros [= -> _]. now exists a, l'.
Qed.

Lemma wf_fixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_fixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn Finite = true.
Proof.
  intros hty. unfold wf_fixpoint, wf_fixpoint_gen.
  move/andP => [_ h].
  destruct (map_option_out (map check_one_fix mfix)) as [[|kn inds]|] eqn:e; try discriminate.
  move/andP: h => [/andP [_ hk] _].
  destruct (map_option_out_cons_inv _ _ _ _ e) as [d [l' [-> hd]]].
  destruct (check_one_fix_declared _ _ _ ltac:(now depelim hty) hd) as [i [md [id hdi]]].
  now exists kn, i, md, id.
Qed.

Lemma wf_cofixpoint_declared Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_cofixpoint Σ mfix ->
  ∑ kn i md id, declared_inductive Σ (mkInd kn i) md id ×
    check_recursivity_kind (lookup_env Σ) kn CoFinite = true.
Proof.
  intros hty. unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map check_one_cofix mfix)) as [[|kn inds]|] eqn:e; try discriminate.
  move/andP => [_ hk].
  destruct (map_option_out_cons_inv _ _ _ _ e) as [d [l' [-> hd]]].
  destruct (check_one_cofix_declared _ _ _ ltac:(now depelim hty) hd) as [i [md [id hdi]]].
  now exists kn, i, md, id.
Qed.
End Inv.

(** ** Environments whose positivity criterion rejects every block *)
Section NoInd.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Existing Instance no_positivity.
#[local] Existing Instance no_positivity_stable.
Context (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma no_positivity_arities kn m : declared_minductive Σ kn m -> arities_decl m = m.
Proof.
  intros hd. destruct (on_inductive_positive (on_declared_minductive wfΣ hd)) as [e|[]]. exact e.
Qed.

Lemma no_positivity_body ind m id : declared_inductive Σ ind m id ->
  id.(ind_ctors) = [] /\ id.(ind_projs) = [] /\ id.(ind_kelim) = None /\ m.(ind_variance) = None.
Proof.
  intros [hm hn]. have e := no_positivity_arities _ _ hm.
  have eb : nth_error (ind_bodies (arities_decl m)) (inductive_ind ind) = Some id by rw e.
  cbn in eb. rw nth_error_map hn in eb. cbn in eb. injection eb as eb.
  rw -eb. repeat split. rw -e. reflexivity.
Qed.

Lemma no_positivity_recursivity kn i md id r :
  declared_inductive Σ (mkInd kn i) md id -> check_recursivity_kind (lookup_env Σ) kn r = false.
Proof.
  intros hd. have hd' := hd. destruct hd' as [hm hn].
  have hl := declared_minductive_to_gen (wfΣ := wfΣ) hm. unfold declared_minductive_gen in hl.
  destruct (no_positivity_body _ _ _ hd) as [_ [_ [hk _]]].
  unfold check_recursivity_kind. cbn in hl. rw hl.
  apply andb_false_intro2. apply negbTE. apply/negP. move/forallb_forall => h.
  have := h id (nth_error_In _ _ hn). rw hk. discriminate.
Qed.

Lemma no_positivity_fix Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_fixpoint Σ mfix -> False.
Proof.
  intros hty hw. destruct (wf_fixpoint_declared Σ wfΣ Γ mfix hty hw) as [kn [i [md [id [hd hk]]]]].
  rw (no_positivity_recursivity _ _ _ _ _ hd) in hk. discriminate.
Qed.

Lemma no_positivity_cofix Γ mfix :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> wf_cofixpoint Σ mfix -> False.
Proof.
  intros hty hw. destruct (wf_cofixpoint_declared Σ wfΣ Γ mfix hty hw) as [kn [i [md [id [hd hk]]]]].
  rw (no_positivity_recursivity _ _ _ _ _ hd) in hk. discriminate.
Qed.

Lemma no_positivity_quot c cb : Σ.1.(retroknowledge) = Retroknowledge.empty ->
  declared_constant Σ c cb -> cb.(cst_quot) = None.
Proof.
  intros hr hd. destruct (on_declared_constant wfΣ hd) as [_ [hq]].
  unfold on_quot_decl in hq. destruct (cst_quot cb) as [k|]; [|reflexivity].
  destruct hq as [_ [_ [hs _]]]. cbn in hs. unfold quot_schema in hs. rw hr in hs. discriminate.
Qed.

Lemma no_positivity_uniq kn m m' : declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m'.
Proof.
  intros h h'. have e := declared_minductive_to_gen (wfΣ := wfΣ) h.
  have e' := declared_minductive_to_gen (wfΣ := wfΣ) h'.
  unfold declared_minductive_gen in e, e'. rw e in e'. now injection e' as ->.
Qed.

End NoInd.

Module ModelNoInductives (Import Z : IZFU).
Include ModelSound.ModelSound Z.
Import L.

Set Default Goal Selector "!".

Lemma empty_in_interp_sort v s : ∅ ∈ interp_sort v s.
Proof. unfold interp_sort. destruct Sort.to_csort; first [apply empty_in_univ|apply empty_in_power]. Qed.

(** The constructors of the blocks of [Σ]: never applied when no block has
    any, but [ind_fix_interp] still fixes their value. *)
Definition triv_ctor (Σ : global_env) (ind : inductive) (k : nat) (u : Instance.t) (v : valuation)
    (args : list ZFSet) : ZFSet :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
    | Some idecl => ctor_sem mdecl idecl k u v args
    | None => ∅
    end
  | _ => ∅
  end.

Definition g_triv (Σ : global_env) (gconst : kername -> Instance.t -> valuation -> ZFSet) : genv :=
  mk_genv gconst (fun _ _ _ _ => ∅) (triv_ctor Σ) (fun _ _ _ _ _ _ => []).

Lemma g_triv_ok Σ gconst :
  (forall c u1 u2 v1 v2, inst_agree u1 u2 v1 v2 -> gconst c u1 v1 ≡ gconst c u2 v2) ->
  genv_ok (g_triv Σ gconst).
Proof.
  intros hc. refine (mkAndS hc (mkAndS (fun _ _ _ _ _ _ _ => eqS_refl _) (mkAndS _ (fun _ _ _ _ _ _ _ _ _ => eqS_refl _)))).
  intros ind k u1 u2 v1 v2 args _. cbn. unfold triv_ctor.
  reflexivity.
Qed.

Section Triv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Existing Instance no_positivity.
#[local] Existing Instance no_positivity_stable.

Lemma def_types_typing (Σ : global_env_ext) (g : genv) Γ mfix :
  All (on_def_type (lift_typing1 (fun Δ t T => ((Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)%type)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix.
Proof. intros h. eapply All_impl; [exact h|]. intros d hd. exact (lift_typing_impl hd (fun t T h => h.1)). Qed.

(** Every interpretation of the constants extends to one of all of [Σr]
    (any prefix of [Σ] serves), with nothing left to prove on the
    inductive side. *)
Theorem triv_ind_fix_interp_gen (Σr : global_env_ext) (Σ : global_env) gconst :
  wf Σr -> wf Σ -> (forall kn m, declared_minductive Σr kn m -> declared_minductive Σ kn m) ->
  ind_fix_interp Σr (g_triv Σ gconst).
Proof.
  intros wfr wfΣ hsub.
  pose proof (no_positivity_body Σr wfr) as hb.
  have hni : forall ind m id, declared_inductive Σr ind m id -> ~ ind_informative id.
  { intros ind m id hd [h|h]; destruct (hb _ _ _ hd) as [hc [_ [hk _]]]; contradiction. }
  have hnc : forall ind m id k cdecl, declared_inductive Σr ind m id -> nth_error id.(ind_ctors) k = Some cdecl -> False.
  { intros ind m id k cdecl hd hk. destruct (hb _ _ _ hd) as [hc _]. rw hc in hk. destruct k; discriminate. }
  constructor.
  - intros ind m id u v args hd hi. destruct (hni _ _ _ hd hi).
  - intros ind m id u v args x hd hi. destruct (hni _ _ _ hd hi).
  - intros. exact (empty_in_interp_sort _ _).
  - intros ind m id vr u u' v args hd hv. destruct (hb _ _ _ hd) as [_ [_ [_ e]]]. congruence.
  - intros ind k m id u v args [hm hn]. cbn. unfold triv_ctor.
    have hl := declared_minductive_to_gen (wfΣ := wfΣ) (hsub _ _ hm). unfold declared_minductive_gen in hl.
    rw hl hn. reflexivity.
  - intros ind k m id u v pv cv hd cdecl hk. destruct (hnc _ _ _ _ _ hd hk).
  - intros ind m id k cdecl u v pv hd hk. destruct (hnc _ _ _ _ _ hd hk).
  - intros ind m id s cdecl u v pv bs hd _ _ _ hk. destruct (hnc _ _ _ _ _ hd hk).
  - intros ind m id cdecl u v pv bs hd hp. destruct (hb _ _ _ hd) as [_ [e _]]. contradiction.
  - intros Γ mfix [_ [_ [hty [_ [hw _]]]]]. exfalso.
    exact (no_positivity_fix Σr wfr Γ mfix (def_types_typing _ _ _ _ hty) hw).
  - intros Γ mfix [_ [_ [hty [_ hw]]]].
    exact (no_positivity_cofix Σr wfr Γ mfix (def_types_typing _ _ _ _ hty) hw).
Qed.

Corollary triv_ind_fix_interp (Σ : global_env_ext) gconst :
  wf Σ -> ind_fix_interp Σ (g_triv Σ gconst).
Proof. intros wfΣ. exact (triv_ind_fix_interp_gen Σ Σ gconst wfΣ wfΣ (fun _ _ h => h)). Qed.

(** The syntactic facts: only the scope of the parameters is asked. *)
Theorem triv_decl_facts (Σ : global_env_ext) :
  wf Σ -> Σ.1.(retroknowledge) = Retroknowledge.empty ->
  (forall ind m id, declared_inductive Σ ind m id -> tclosed (declared_name Σ) 0 (List.rev m.(ind_params))) ->
  decl_facts Σ.
Proof.
  intros wfΣ hr hpar.
  pose proof (no_positivity_body Σ wfΣ) as hb.
  constructor.
  - intros ind m id hd. destruct (hb _ _ _ hd) as [hc _].
    destruct (on_declared_inductive (wfΣ := wfΣ) hd) as [hoi _].
    constructor.
    + exact (eq_sym (onNpars hoi)).
    + exact (hpar _ _ _ hd).
    + rw hc. constructor.
  - intros ind m id s k cdecl hd _ _ _ hk. destruct (hb _ _ _ hd) as [hc _]. rw hc in hk. destruct k; discriminate.
  - intros ind m id hd hirr. destruct (on_declared_inductive (wfΣ := wfΣ) hd) as [_ hob].
    pose proof (ind_relevance_compat hob) as h. rw hirr in h. exact (irrelevant_propositional _ h).
  - intros ind m id hd hp. destruct (hb _ _ _ hd) as [_ [e _]]. contradiction.
  - exact (no_positivity_uniq Σ wfΣ).
  - exact hr.
Qed.
End Triv.

(** ** Environment lemmas *)
Lemma declared_name_fresh univs retro kn rest c :
  fresh_global kn rest -> declared_name (mk_global_env univs rest retro) c -> c <> kn.
Proof.
  intros hfresh hc ->. unfold declared_name in hc. cbn in hc.
  apply existsb_exists in hc. destruct hc as [[c d] [hin e]]. cbn in e.
  apply eqb_eq in e. subst c.
  unfold fresh_global in hfresh. rw Forall_forall in hfresh.
  exact (hfresh _ hin eq_refl).
Qed.

(** The interpretation of the declarations before a fresh one agrees with
    the extended one on the names declared before it. *)
Lemma declared_cons_inv univs retro kn d rest c cb :
  fresh_global kn rest ->
  declared_constant (mk_global_env univs ((kn, d) :: rest) retro) c cb ->
  (c = kn /\ d = ConstantDecl cb) \/
  (c <> kn /\ declared_constant (mk_global_env univs rest retro) c cb).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma declared_name_cons univs retro kn d rest c :
  declared_name (mk_global_env univs rest retro) c ->
  declared_name (mk_global_env univs ((kn, d) :: rest) retro) c.
Proof. unfold declared_name. cbn. intros ->. now rw orb_true_r. Qed.

Lemma declared_minductive_cons_inv univs retro kn d rest c m :
  fresh_global kn rest ->
  declared_minductive (mk_global_env univs ((kn, d) :: rest) retro) c m ->
  (c = kn /\ d = InductiveDecl m) \/
  (c <> kn /\ declared_minductive (mk_global_env univs rest retro) c m).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma tclosed_impl (P Q : kername -> bool) k T :
  (forall c, P c -> Q c) -> tclosed P k T -> tclosed Q k T.
Proof.
  intros h. induction T as [|d T IH] in k |- *; cbn; [easy|].
  intros hd. apply andb_prop in hd as [hd h3]. apply andb_prop in hd as [h1 h2].
  rw (wfm_impl _ _ _ _ h h1) (IH _ h3).
  destruct (decl_body d); cbn in *; [now rw (wfm_impl _ _ _ _ h h2)|reflexivity].
Qed.


Lemma tclosed_app P k T1 T2 :
  tclosed P k (T1 ++ T2) = tclosed P k T1 && tclosed P (#|T1| + k) T2.
Proof.
  induction T1 as [|d T1 IH] in k |- *; cbn; [reflexivity|].
  rw IH Nat.add_succ_r. now rw !andb_assoc.
Qed.

(** The valuation a declaration is interpreted at satisfies the constraints
    of the declaration's universe declaration.  Only the environment's
    universes matter, so any well-formed environment with the same ones
    serves. *)
Lemma instance_valuation_satisfies {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ Σ0 : global_env) φ univs u v :
  wf Σ0 -> Σ0.(universes) = Σ.(universes) -> on_udecl Σ.(universes) univs ->
  consistent_instance_ext (Σ, φ) univs u ->
  satisfies v (global_ext_constraints (Σ, φ)) ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, univs)).
Proof.
  destruct Σ as [univs0 decls retro], Σ0 as [univs1 decls0 retro0]; cbn.
  intros wfΣ -> hud hu hv.
  change (satisfies (subst_instance_valuation u v)
            (global_ext_constraints (mk_global_env univs0 decls0 retro0, univs))).
  eapply satisfies_subst_instance; [|exact hv].
  eapply (consistent_instance_valid_constraints (mk_global_env univs0 decls0 retro0)); [|exact hu].
  split; [exact wfΣ|].
  destruct univs as [|ctx]; [intros x hx; cbn in hx; ucsets|].
  now apply on_udecl_on_udecl_prop.
Qed.

(** A type without constructors is empty, so it is in its sort. *)

(** The scope of a well-formed context, given the scope of typed terms. *)
Lemma wfl_tclosed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} (Σ : global_env_ext)
    (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> wfm (declared_name Σ.1) #|Γ| t) Γ :
  All_local_env (lift_typing typing Σ) Γ -> tclosed (declared_name Σ.1) 0 (List.rev Γ).
Proof.
  induction 1 as [|Γ na s t hΓ IH hj|Γ na s b t hΓ IH hj]; cbn; [reflexivity| |];
    rw tclosed_app IH List.length_rev Nat.add_0_r; cbn.
  - destruct (lift_sort hj) as [hty _]. now rw (hsnd _ _ _ hty).
  - destruct (lift_sort hj) as [hty hb]. now rw (hsnd _ _ _ hty) (hsnd _ _ _ hb).
Qed.

(** ** The interpretation of the constants *)

Fixpoint gconst_of (Σf : global_env) (decls : global_declarations) : kername -> Instance.t -> valuation -> ZFSet :=
  match decls with
  | [] => fun _ _ _ => ∅
  | (kn, ConstantDecl cb) :: rest => fun c u v =>
    if c == kn then
      match cb.(cst_body) with
      | Some b => interp (g_triv Σf (gconst_of Σf rest)) (subst_instance_valuation u v) (fun _ => ∅) b
      | None => ∅
      end
    else gconst_of Σf rest c u v
  | (_, InductiveDecl _) :: rest => gconst_of Σf rest
  end.

Lemma gconst_of_ok Σf decls c u1 u2 v1 v2 :
  inst_agree u1 u2 v1 v2 -> gconst_of Σf decls c u1 v1 ≡ gconst_of Σf decls c u2 v2.
Proof.
  induction decls as [|[kn [cb|m]] rest IH] in c, u1, u2, v1, v2 |- *; cbn; intros hu; [reflexivity| |exact (IH _ _ _ _ _ hu)].
  destruct (c == kn); [|exact (IH _ _ _ _ _ hu)]. destruct cst_body; [|reflexivity].
  apply interp_agree; [exact (g_triv_ok _ _ IH)|]. destruct hu as [hm hp]. split; [exact hm|intros n; exact (hp n)].
Qed.

Lemma gtriv_ok Σf decls : genv_ok (g_triv Σf (gconst_of Σf decls)).
Proof. apply g_triv_ok. intros. now apply gconst_of_ok. Qed.

Lemma g_triv_const Σf gc c u v : g_const (g_triv Σf gc) c u v = gc c u v.
Proof. reflexivity. Qed.

Lemma gconst_of_head Σf kn cb rest u v :
  gconst_of Σf ((kn, ConstantDecl cb) :: rest) kn u v =
  match cb.(cst_body) with
  | Some b => interp (g_triv Σf (gconst_of Σf rest)) (subst_instance_valuation u v) (fun _ => ∅) b
  | None => ∅
  end.
Proof. cbn. now rw eqb_refl. Qed.

Lemma gconst_of_fresh Σf kn d rest c u v :
  c <> kn -> gconst_of Σf ((kn, d) :: rest) c u v = gconst_of Σf rest c u v.
Proof. intros hc. destruct d; cbn; [|reflexivity]. destruct (eqb_spec c kn); [contradiction|reflexivity]. Qed.

Section Consts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Existing Instance no_positivity.
#[local] Existing Instance no_positivity_stable.

(** What holds of every prefix [Σr] of a constants-only environment [Σf]. *)
Record consts_inv (Σf Σr : global_env) : Type := {
  inv_wfm : forall c cb, declared_constant Σr c cb ->
    wfm (declared_name Σr) 0 cb.(cst_type) /\
    (forall b, cb.(cst_body) = Some b -> wfm (declared_name Σr) 0 b);
  inv_const : forall φ, const_interp (Σr, φ) (g_triv Σf (gconst_of Σf Σr.(declarations)));
  inv_params : forall ind m id, declared_inductive Σr ind m id ->
    tclosed (declared_name Σr) 0 (List.rev m.(ind_params)) }.

Lemma consts_sound (Σf Σr : global_env) φ :
  wf Σf -> wf Σr -> Σr.(retroknowledge) = Retroknowledge.empty ->
  (forall kn m, declared_minductive Σr kn m -> declared_minductive Σf kn m) ->
  consts_inv Σf Σr -> sound_par (Σr, φ) (g_triv Σf (gconst_of Σf Σr.(declarations))).
Proof.
  intros wff wfr hr hsub hi. apply model_sound_rec.
  - apply gtriv_ok.
  - exact (inv_const _ _ hi φ).
  - exact (triv_decl_facts (Σr, φ) wfr hr (inv_params _ _ hi)).
  - exact (triv_ind_fix_interp_gen (Σr, φ) Σf _ wfr wff hsub).
Qed.

Lemma consts_inv_all univs retro declsF decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  wf (mk_global_env univs declsF retro) ->
  on_global_decls (lift_typing typing) univs retro decls ->
  (forall d, In d decls -> In d declsF) ->
  axiom_free (mk_global_env univs decls retro) ->
  consts_inv (mk_global_env univs declsF retro) (mk_global_env univs decls retro).
Proof.
  set (Σf := mk_global_env univs declsF retro).
  intros hretro hu wff hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros hsub hax.
  { constructor.
    - intros c cb [].
    - intros φ. constructor; intros * hc; destruct hc.
    - intros ind m id [[] _]. }
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have hsub' : forall d, In d rest -> In d declsF by (intros d' h; exact (hsub d' (or_intror h))).
  specialize (IH hsub' (Forall_inv_tail hax)).
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  have hsnd := fun φ => consts_sound Σf (mk_global_env univs rest retro) φ wff wfr hretro (fun _ _ h => hsub' _ h) IH.
  have hquot : forall c cb, declared_constant (mk_global_env univs ((kn, d) :: rest) retro) c cb -> cst_quot cb = None.
  { intros c cb hc. exact (no_positivity_quot (Σf, Monomorphic_ctx) wff c cb hretro (hsub _ hc)). }
  set (g := g_triv Σf (gconst_of Σf rest)).
  set (g' := g_triv Σf (gconst_of Σf ((kn, d) :: rest))).
  assert (hok : genv_ok g) by exact (gtriv_ok _ _).
  assert (hok' : genv_ok g') by exact (gtriv_ok _ _).
  assert (hag : genv_agree (declared_name (mk_global_env univs rest retro)) g' g).
  { split; [|split; [|split]]; try (intros; reflexivity).
    intros c u v hc. cbn. destruct d as [cb|m]; [|reflexivity].
    destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  assert (hgenv : forall v γ k t, wfm (declared_name (mk_global_env univs rest retro)) k t ->
    interp g' v γ t ≡ interp g v γ t).
  { intros v γ k t ht. exact (interp_genv g' g v k t γ _ ht hag). }
  destruct d as [cb|m]; cbn.
  - unfold on_constant_decl in hon. destruct hon as [hon _]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    have hq : cst_quot cb = None by exact (hquot kn cb (or_introl eq_refl)).
    pose proof (Forall_inv hax) as hb0. cbn in hb0. specialize (hb0 hq).
    destruct (cst_body cb) as [b|] eqn:hb; [|now destruct hb0]. cbn in hbody'.
    destruct (fst (fst (hsnd (cst_universes cb))) [] _ _ hty) as [hwty _].
    destruct (fst (fst (hsnd (cst_universes cb))) [] _ _ hbody') as [hwb [hsem _]].
    constructor.
    + intros c cb' hc. destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> e]|[hne hc']].
      * injection e as <-. split; [exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwty)|].
        intros b' e. rw hb in e. injection e as <-. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwb).
      * destruct (inv_wfm _ _ IH c cb' hc') as [h1 h2]. split; [exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) h1)|].
        intros b' e. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (h2 b' e)).
    + intros φ. constructor.
      * intros c cb' u v γ hc hcu hv.
        destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> e]|[hne hc']].
        -- injection e as <-.
           pose proof (instance_valuation_satisfies (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
                         Σf φ (cst_universes cb) u v wff eq_refl hud hcu hv) as hv'.
           rw g_triv_const gconst_of_head hb.
           refine (transpS (fun X => _ ∈ X) _ (hsem _ (fun _ => ∅) hv' ttS)).
           refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hok'))).
           refine (trans _ (sym (hgenv _ γ 0 _ hwty))).
           apply (interp_closed _ _ 0 _ _ _ _ hwty). intros n hn. lia.
        -- rw g_triv_const (gconst_of_fresh _ _ _ _ _ _ _ hne).
           have h := ci_const _ _ (inv_const _ _ IH φ) c cb' u v γ hc' hcu hv.
           destruct (inv_wfm _ _ IH c cb' hc') as [hwty' _].
           refine (transpS (fun X => _ ∈ X) _ h).
           refine (trans (interp_subst_instance _ _ _ _ _ hok) _).
           refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hok'))).
           exact (sym (hgenv _ γ 0 _ hwty')).
      * intros c cb' b' u v γ hc hb'.
        destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> e]|[hne hc']].
        -- injection e as <-. rw hb in hb'. injection hb' as <-.
           rw g_triv_const gconst_of_head hb.
           refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hok'))).
           refine (trans _ (sym (hgenv _ γ 0 _ hwb))).
           apply (interp_closed _ _ 0 _ _ _ _ hwb). intros n hn. lia.
        -- rw g_triv_const (gconst_of_fresh _ _ _ _ _ _ _ hne).
           have h := ci_delta _ _ (inv_const _ _ IH φ) c cb' b' u v γ hc' hb'.
           destruct (inv_wfm _ _ IH c cb' hc') as [_ hwb'].
           refine (trans h _).
           refine (trans (interp_subst_instance _ _ _ _ _ hok) _).
           refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hok'))).
           exact (sym (hgenv _ γ 0 _ (hwb' b' hb'))).
      * intros c cb' k u v hc hk. rw (hquot _ _ hc) in hk. discriminate.
      * intros c cb' k hc hk. rw (hquot _ _ hc) in hk. discriminate.
      * intros c cb' u v hc hk. rw (hquot _ _ hc) in hk. discriminate.
    + intros ind m id [hm hn].
      destruct (declared_minductive_cons_inv _ _ _ _ _ _ _ hfresh hm) as [[_ e]|[_ hm']]; [discriminate e|].
      exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (inv_params _ _ IH ind m id (conj hm' hn))).
  - constructor.
    + intros c cb hc. destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate e|].
      destruct (inv_wfm _ _ IH c cb hc') as [h1 h2]. split; [exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) h1)|].
      intros b e. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (h2 b e)).
    + intros φ. have IHc := inv_const _ _ IH φ. constructor.
      * intros c cb u v γ hc hcu hv. destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate e|].
        exact (ci_const _ _ IHc c cb u v γ hc' hcu hv).
      * intros c cb b u v γ hc hb. destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate e|].
        exact (ci_delta _ _ IHc c cb b u v γ hc' hb).
      * intros c cb k u v hc hk. rw (hquot _ _ hc) in hk. discriminate.
      * intros c cb k hc hk. rw (hquot _ _ hc) in hk. discriminate.
      * intros c cb u v hc hk. rw (hquot _ _ hc) in hk. discriminate.
    + intros ind m' id [hm hn].
      destruct (declared_minductive_cons_inv _ _ _ _ _ _ _ hfresh hm) as [[_ e]|[_ hm']].
      * injection e as <-.
        pose proof (wfl_tclosed (mk_global_env univs rest retro, ind_universes m)
                     (fun Γ t T h => fst (fst (fst (hsnd (ind_universes m))) Γ t T h)) _ (onParams hon)) as hw.
        exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hw).
      * exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (inv_params _ _ IH ind m' id (conj hm' hn))).
Qed.

(** ** CIC without inductive types is consistent

    No closed proof of [forall P : s, P] for a propositional sort [s], in
    an axiom-free environment checked with the criterion rejecting every
    inductive block.  The model is [g_triv] over [gconst_of]: nothing is
    proved about inductive types beyond [triv_ind_fix_interp]. *)
Theorem consistency_no_inductives (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext no_positivity cf gc Σ -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros hretro.
  destruct Σ as [[univs decls retro] φ].
  intros [hwf hud] hax hs ht.
  have hwf' := hwf. destruct hwf' as [[hu] hdecls].
  have hi := consts_inv_all univs retro decls decls hretro hu hwf hdecls (fun _ h => h) hax.
  have hsp := consts_sound _ _ φ hwf hwf hretro (fun _ _ h => h) hi.
  destruct (fst (fst hsp) [] _ _ ht) as [_ [hsem _]].
  destruct hud as [[_ [_ [v hv]]]].
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h. rw hs in h.
  pose proof (propPi_app _ _ _ ∅ h (empty_in_interp_sort v s)) as hcontra. cbn in hcontra.
  destruct (ZFinempty _ hcontra).
Qed.

End Consts.
End ModelNoInductives.
