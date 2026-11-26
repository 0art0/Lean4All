(** * Run 135 (A4): the induction principle of the np source block read through τ

    The [ni_rec] core of the non-uniform source block.  The τ relation of a
    selected target block [mt] whose bodies (below [#|md.(ind_bodies)|])
    carry the capture telescope [Cap]: every τ point of a source body at
    target parameters [As] satisfies the predicate [P] of a [rec_step] of
    the source block, at the source parameters [As ++ Gs] and indices read
    from the point (the moved parameters [Gs] are the first [ncap] target
    indices).
    - [tau_rec_ih_gen_g]: [tau_rec_ih_gen] of [ModelNestedTauNewIndG] in the
      generic context (any selection, instance, source genv);
    - [ptel_np_join]: the source parameters [As ++ Gs] fit;
    - [tau_rec_np]: the [ni_rec] core.
    No axiom, no admitted statement. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelFixOk.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauNiNp.

Module ModelNestedTauRecNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNiNp.ModelNestedTauNiNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSubNp.
Set Default Goal Selector "!".

Module TauRecNp.

Section IhGen.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (gs : genv) (us : Instance.t) (ks : kername)
 (nb : nat).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.

Lemma tau_rec_ih_gen_g (P : nat -> list ZFSet -> ZFSet -> SProp) (R : nested_pred tau_point) :
  (forall j Is a a', R (j, (Is, (a, a'))) ->
     if j <? nb then P j (Bs ++ Is) a' else TrueS) ->
  forall Ts Tt ixs ixt q Es Et values values',
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt ixs ixt Es Et ->
  tau_fields g kt mt selt ut v R q Et Tt values values' ->
  forall p dd Δd ind' u' args' s', nth_error (List.rev Ts) p = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ks -> ind'.(inductive_ind) < nb ->
  #|Δd| ≡ 0 ∧
  P ind'.(inductive_ind)
    (map (interp gs ws (fun i => tenv gs ws Ts Es values' (S p + i))) args')
    (tenv gs ws Ts Es values' p).
Proof.
  intros hR Ts. induction Ts as [|d Ts IH];
    intros [|e Tt] ixs ixt q Es Et values values' ns nt corr flds p dd Δd ind' u' args' s' hp hdec hm hlt;
    cbn in corr; try (destruct corr; fail).
  - destruct p; discriminate hp.
  - revert hm. inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst. intros hm.
    destruct values as [|a values]; [destruct flds|]. destruct values' as [|a' values']; [destruct flds|].
    cbn in flds. destruct flds as [fa ftl]. destruct corr as [[fs fr] rest'].
    cbn [tenv]. rw bd. cbn [hd tl].
    cbn in hp.
    destruct (Nat.ltb_spec p #|Ts|) as [hlt'|hge].
    + rw nth_error_app1 in hp; [by rw List.length_rev|].
      assert (lk : sfield_link g kt mt selt v ut q Et e.(decl_type) a a').
      { unfold sfield_link. unfold tau_field in fa. revert fa.
        destruct (classify_ifield _ _ _ _ _ _); intros fa; [constructor|constructor|].
        destruct fa as [f1 f2]. split; [exact f2|exact f1]. }
      exact (IH Tt ixs ixt (S q) _ _ values values' ns' nt' (rest' a a' lk) ftl p dd Δd ind' u' args' s' hp hdec hm hlt).
    + rw nth_error_app2 in hp; [by rw List.length_rev|]. rw List.length_rev in hp.
      have ep : p = #|Ts|.
      { destruct (p - #|Ts|) as [|[|n]] eqn:ee; [lia|discriminate hp|discriminate hp]. }
      subst p. rw Nat.sub_diag in hp. cbn in hp. injection hp as e0. subst dd.
      pose proof (h := fr Δd ind' u' args' s' hdec hm). unfold tau_field in fa.
      revert h fa.
      destruct (classify_ifield _ _ _ _ _ _) as [j it|? ? ? ? ? ?|]; intros h fa; [|destruct h|destruct h].
      destruct h as [h0 [hj ha]].
      split; [exact h0|].
      pose proof (hq := hR _ _ _ _ fa).
      pose proof (hq' := transpS (fun j' => if j' <? nb
        then P j' (Bs ++ map (interp g wt Et) it) a' else TrueS) (sym hj) hq).
      cbn beta in hq'. rw (proj2 (Nat.ltb_lt _ _) hlt) in hq'.
      have e1 := tenv_shift gs ws Ts (scons a' Es) values' 0.
      rw Nat.add_0_r in e1. cbn in e1.
      assert (e2 : forall i, tenv gs ws Ts (scons a' Es) values' (S #|Ts| + i) ≡ Es i).
      { intros i. cbn [Nat.add]. rw -Nat.add_succ_r.
        exact (tenv_shift gs ws Ts (scons a' Es) values' (S i)). }
      assert (ea : map (interp gs ws (fun i => tenv gs ws Ts (scons a' Es) values' (S #|Ts| + i))) args'
         ≡ Bs ++ map (interp g wt Et) it).
      { refine (trans _ ha). apply ST.map_eqS. intros t _. exact (interp_ext _ _ _ _ _ e2). }
      exact (transpS (fun l => P _ l _) (sym ea) (transpS (fun z => P _ _ z) (sym e1) hq')).
Qed.
End IhGen.

Lemma ptel_np_join gs ws (md md' : mutual_inductive_body) (gsrc : context) ncap
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (hnp : md.(ind_npars) = #|md'.(ind_params)| + ncap) (As0 Gs : list ZFSet) :
  #|As0| = #|md'.(ind_params)| -> #|Gs| = ncap ->
  tsat gs ws (ptel md') junk As0 -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs ->
  tsat gs ws (ptel md) junk (As0 ++ Gs).
Proof.
  intros hA hG h1 h2.
  destruct (pars_fit_np_join gs ws md md' gsrc ncap hparams hpn hnp As0 Gs [] hA hG h1 h2) as [_ h].
  rewrite List.app_nil_r in h. rewrite firstn_all2 in h; [rewrite length_app; lia|]. exact h.
Qed.

Section RecNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (gs : genv) (md md' : mutual_inductive_body) (us : Instance.t) (ncap : nat) (gsrc : context)
 (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
 (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
 (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
 (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
 (ks : kername) (btof : nat -> one_inductive_body)
 (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
 (si : forall j, j < #|md.(ind_bodies)| -> selt j = true)
 (ci : forall j, j < #|md.(ind_bodies)| -> caps j = ncap)
 (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
 (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (hrec_lt : forall j bj k c q dd Δd ind' u' args' s', nth_error md.(ind_bodies) j = Some bj ->
    nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
    PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ks -> ind'.(inductive_ind) < #|md.(ind_bodies)|).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall j bj, nth_error md.(ind_bodies) j = Some bj -> forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t ->
    forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap (penv g wt mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (corr : forall j bj, nth_error md.(ind_bodies) j = Some bj -> forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    pars_fit g mt wt As0 -> tsat g wt Cap (penv g wt mt As0) Gs ->
    sctors_corr_np g kt mt selt v ut caps As0 gs md us ncap As0 Gs ks Cap bj.(ind_ctors) (btof j).(ind_ctors))
 (fit_bwd : forall As0, #|As0| = mt.(ind_npars) -> pars_fit g mt wt As0 -> tsat gs ws (ptel md') junk As0)
 (gs_bwd : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat g wt Cap (penv g wt mt As0) Gs -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs).

Theorem tau_rec_np (P : nat -> list ZFSet -> ZFSet -> SProp) : rec_step gs ks md us v P ->
  forall As, #|As| = mt.(ind_npars) -> pars_fit g mt wt As ->
  forall p, tau_rel g kt mt selt caps ut v As p ->
  if p.1 <? #|md.(ind_bodies)| then P p.1 (As ++ p.2.1) p.2.2.2 else TrueS.
Proof.
  intros hstep As hl hf.
  set (Q := fun p : tau_point =>
    if p.1 <? #|md.(ind_bodies)| then P p.1 (As ++ p.2.1) p.2.2.2 else TrueS).
  assert (hQ : nested_le (nested_lfp (tau_operator g kt mt selt caps ut v As)) Q); [|exact hQ].
  apply (nested_lfp_ind _ (tau_operator_mono g kt mt selt caps ut v As) Q).
  intros [i [Is [y y']]] step. unfold Q. cbn [fst snd].
  destruct (Nat.ltb_spec i #|md.(ind_bodies)|) as [hi|hi]; [|constructor].
  destruct (nth_error md.(ind_bodies) i) as [bi|] eqn:hbi; [|apply nth_error_None in hbi; lia].
  unfold tau_operator in step; cbn in step. rewrite (si i hi) (hbt i bi hbi) in step.
  destruct step as [k step]. destruct (nth_error (btof i).(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
  destruct step as [values [values' [fields [hi' [cx cy]]]]].
  have nt := proj2 (ibs_bodies _ _ sht i _ (hbt i bi hbi)) k ct tk (si i hi).
  rewrite (ctel_split ncap (btof i) Cap (cap_shape i bi hbi) k ct tk) in nt fields.
  destruct (Forall_app _ _ _ nt) as [_ ntr].
  destruct (tau_fields_split g kt mt selt ut v _ Cap Cap_none _ 0 _ values values' fields) as [f1 f2].
  rewrite Cap_length in f1 f2.
  destruct (tau_fields_fixed_inv g kt mt selt ut v _ Cap Cap_none 0 _ _ _ Cap_fixed f1) as [[hlv _] hsat].
  rewrite Cap_length in hlv. have hG := eqS_nat _ _ hlv.
  set (Gs := firstn ncap values) in *.
  have c' := sctors_corr_np_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k ct (corr i bi hbi As Gs hl hG hf hsat) tk.
  revert c'. destruct (nth_error bi.(ind_ctors) k) as [c|] eqn:fk; intro c'; [|destruct c'].
  destruct (sshape i bi k c hbi fk) as [ns ass].
  rewrite Nat.add_0_r in f2.
  pose proof (f2r := tau_fields_mono g kt mt selt ut v _ (tau_rel g kt mt selt caps ut v As) (fun p h => fstS h) _ _ _ _ _ f2).
  destruct (sfields_fwd Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi As hl hf
              gs us ks _ _ _ _ ncap _ _ (skipn ncap values) (skipn ncap values') ns ntr c' f2r) as [[len sat] hix].
  have hi2 := cindices_split g mt v ut As ncap (btof i) Cap Cap_none Cap_length (cap_shape i bi hbi) (capix_val i bi hbi As)
    k ct Gs (skipn ncap values) tk hG.
  rewrite -{1}(firstn_skipn ncap values) in hi'. fold Gs in hi'. have hi3 := trans (sym hi2) hi'.
  have pfit := ptel_np_join gs ws md md' gsrc ncap hparams hpn (eq_trans hnp (f_equal (fun n => n + ncap) (eq_sym hnpt)))
    As Gs (eq_trans hl (eq_sym hnpt)) hG (fit_bwd As hl hf) (gs_bwd As Gs hl hG hsat).
  assert (fits : ctor_fits gs ws md bi (As ++ Gs)
    (map (interp g wt (tenv g wt (skipn ncap (List.rev ct.(cstr_args))) (tenv g wt Cap (penv g wt mt As) Gs) (skipn ncap values)))
       (skipn ncap ct.(cstr_indices))) k (skipn ncap values')).
  { unfold ctor_fits. rewrite fk. split; [|split; [exact sat|exact hix]].
    rewrite ass. rewrite List.length_rev in len. exact len. }
  assert (hih : rec_ih gs ks us v ws P c (tenv gs ws (ctel c) (penv gs ws md (As ++ Gs)) (skipn ncap values'))).
  { intros q dd Δd ind' u' args' s' hq hbd hdec hm.
    have hlt := hrec_lt i bi k c q dd Δd ind' u' args' s' hbi fk hq hdec hm.
    have hq' : nth_error (List.rev (List.rev c.(cstr_args))) q = Some dd by rw rev_involutive.
    destruct (tau_rec_ih_gen_g g kt mt selt v ut caps As gs us ks #|md.(ind_bodies)| P _ (fun _ _ _ _ h => sndS h)
                (List.rev c.(cstr_args)) _ _ _ ncap _ _ (skipn ncap values) (skipn ncap values')
                ns ntr c' f2 q dd Δd ind' u' args' s' hq' hdec hm hlt) as [h0 hP].
    destruct Δd as [|x0 Δd'].
    - cbn. intros e0 he hmem. exact hP.
    - assert (ff : FalseS)
        by exact (transpS (fun n => match n with 0 => FalseS | S _ => TrueS end) h0 ttS).
      destruct ff. }
  have hnpl : #|As ++ Gs| = md.(ind_npars) by rewrite length_app hl hG hnp.
  pose proof (hP := hstep i bi k c (As ++ Gs) _ (skipn ncap values') hbi fk hnpl pfit fits hih).
  unfold ctor_val in hP. rewrite (hsort i bi hbi) in hP.
  rewrite (ci i hi) in cy.
  refine (transpS (fun z => P i (As ++ Is) z) (sym cy) _).
  refine (transpS (fun l => P i (As ++ l) _) hi3 _). rewrite app_assoc. exact hP.
Qed.
End RecNp.

End TauRecNp.
End ModelNestedTauRecNp.
