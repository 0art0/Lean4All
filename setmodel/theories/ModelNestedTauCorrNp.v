(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4/A5 (run 135): the constructor correspondence of
    the np block from the one of [md′] under the uniform step genv

    The section of ModelNestedTauNiBlockNp.v takes [corr], the np
    correspondence [sctors_corr_np] read with the np step genv
    [gn := nested_tau_step_at_np].  The uniform layer
    ([tau_sctors_corr], ModelNestedTauSourceG.v, instantiated at the
    transformed block [md′ = mvp_np_md md]) gives the uniform
    correspondence [sctors_corr] for [md′] read with any genv that has the
    same interpretation of inductives, e.g. the uniform step genv
    [nested_tau_step_at].  The two step genvs differ only on the
    constructors and the branches of [kn], which source field types do not
    mention.

    - [wfmi P t]: [t] mentions constants, constructors, cases and
      projections only at names in [P] (inductive types and variables are
      free);
    - [interp_genv_ind]: two genvs equal on all inductives and agreeing on
      [P] interpret [wfmi P] terms alike;
    - [sfields_corr_genv], [sctors_corr_genv]: the correspondence moves
      between such source genvs;
    - [sctors_corr_np_of_np_md_genv]: the np correspondence at [md] from the
      uniform one at [md′] read with another source genv.

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICInduction.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpNonUniform.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelFixOk ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauNiBlockNp.

Module ModelNestedTauCorrNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNiBlockNp.ModelNestedTauNiBlockNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauSourceNp.
Import TauSctorsNp.
Set Default Goal Selector "!".

Module TauCorrNp.

Fixpoint wfmi (P : kername -> bool) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort _ => true
  | tProd _ _ _ A B => wfmi P A && wfmi P B
  | tLambda _ _ _ A B t => wfmi P A && wfmi P B && wfmi P t
  | tLetIn _ _ b B t T => wfmi P b && wfmi P B && wfmi P t && wfmi P T
  | tApp _ _ _ A B u w => wfmi P A && wfmi P B && wfmi P u && wfmi P w
  | tConst _ _ => true
  | tInd ind _ args => forallb (wfmi P) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (wfmi P) args
  | tCase ci p c brs =>
    P ci.(ci_ind).(inductive_mind) && forallb (wfmi P) p.(pparams) && wfmi P c &&
    forallb (fun br => wfmi P br.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && wfmi P c
  | tFix mfix _ => forallb (fun d => wfmi P d.(dtype) && wfmi P d.(dbody)) mfix
  | tUp _ _ A => wfmi P A
  | tUpA T _ f => wfmi P T && wfmi P f
  | _ => true
  end.

Lemma interp_genv_ind_box g g' v t (P : kername -> bool) :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ->
  genv_agree P g g' ->
  Box (forall γ, wfmi P t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hc hi hg.
  induction t using term_forall_list_ind; constructor; intros γ ht;
    destruct hg as [_ [_ [hk hb]]]; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ ltac:(assumption)) (IHt4 γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _)).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h γ ltac:(assumption)).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. exact (h _ ltac:(assumption)).
  - destruct IHt as [IHt]. exact (IHt γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ ltac:(assumption)).
Qed.

Lemma interp_genv_ind g g' v t γ γ' (P : kername -> bool) :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ->
  genv_agree P g g' -> wfmi P t -> (forall n, γ n ≡ γ' n) -> interp g v γ t ≡ interp g' v γ' t.
Proof.
  intros hc hi hg ht he. destruct (interp_genv_ind_box g g' v t P hc hi hg) as [h].
  refine (trans (h γ ht) _). now apply interp_ext.
Qed.

Lemma wfmi_decompose P t s Δ ind u args s' :
  wfmi P t -> PCUICInductiveRenaming.decompose_prods t s = (Δ, tInd ind u args, s') -> forallb (wfmi P) args.
Proof.
  induction t in s, Δ |- *; intros ht hd; cbn in hd, ht;
    try (inversion hd; subst; exact ht); try (inversion hd; fail).
  all: first
    [ destruct (andb_prop _ _ ht) as [_ hB];
      destruct (PCUICInductiveRenaming.decompose_prods t2 _) as [[Δ' T] s0] eqn:e;
      injection hd as <- -> <-; exact (IHt2 _ _ hB e)
    | exact (IHt _ _ ht hd)
    | destruct (andb_prop _ _ ht) as [_ hf]; exact (IHt2 _ _ hf hd) ].
Qed.

Lemma genv_agree_sym P g g' : genv_agree P g g' -> genv_agree P g' g.
Proof.
  intros [hc [hi [hk hb]]]. split; [|split; [|split]]; intros; apply sym; auto.
Qed.

Section Transfer.
Context {cf : checker_flags} (g : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (gs1 gs2 : genv) (us : Instance.t)
  (ks : kername) (P : kername -> bool)
  (hC : forall c u v, gs1.(g_const) c u v ≡ gs2.(g_const) c u v)
  (hI : forall ind u v args, gs1.(g_ind) ind u v args ≡ gs2.(g_ind) ind u v args)
  (hA : genv_agree P gs1 gs2).
Let ws := subst_instance_valuation us v.

Lemma interp_gs12 t γ γ' : wfmi P t -> (forall n, γ n ≡ γ' n) -> interp gs1 ws γ t ≡ interp gs2 ws γ' t.
Proof. intros ht he. exact (interp_genv_ind gs1 gs2 ws t γ γ' P hC hI hA ht he). Qed.

Lemma map_interp_gs12 l γ γ' : forallb (wfmi P) l -> (forall n, γ n ≡ γ' n) ->
  map (interp gs1 ws γ) l ≡ map (interp gs2 ws γ') l.
Proof.
  intros hl he. apply map_eqS. apply forallb_All in hl. eapply All_impl; [exact hl|].
  intros a ha. constructor. exact (interp_gs12 a γ γ' ha he).
Qed.

Lemma sfield_sem_genv q Es1 Es2 Et ts tt : wfmi P ts -> (forall n, Es1 n ≡ Es2 n) ->
  sfield_sem g kt mt selt v ut caps Bs gs1 us q Es1 Et ts tt -> sfield_sem g kt mt selt v ut caps Bs gs2 us q Es2 Et ts tt.
Proof.
  intros ht he. unfold sfield_sem. destruct classify_ifield; intros h; try exact h;
    exact (trans (sym (interp_gs12 ts Es1 Es2 ht he)) h).
Qed.

Lemma sfield_rec_genv q Es1 Es2 Et ts tt : wfmi P ts -> (forall n, Es1 n ≡ Es2 n) ->
  sfield_rec g kt mt selt v ut Bs gs1 us ks q Es1 Et ts tt -> sfield_rec g kt mt selt v ut Bs gs2 us ks q Es2 Et ts tt.
Proof.
  intros ht he h Δ ind' u' args' s' hd hk. have h' := h Δ ind' u' args' s' hd hk.
  have ha := wfmi_decompose P ts Sort.sProp Δ ind' u' args' s' ht hd.
  revert h'. destruct classify_ifield; intros h'; try exact h'.
  destruct h' as [h1 [h2 h3]]. split; [exact h1|split; [exact h2|]].
  exact (trans (sym (map_interp_gs12 args' Es1 Es2 ha he)) h3).
Qed.

Lemma sfields_corr_genv (Ts : context) : forall q Tt ixs ixt Es1 Es2 Et,
  Forall (fun d => wfmi P d.(decl_type)) Ts -> forallb (wfmi P) ixs -> (forall n, Es1 n ≡ Es2 n) ->
  sfields_corr g kt mt selt v ut caps Bs gs1 us ks q Ts Tt ixs ixt Es1 Et ->
  sfields_corr g kt mt selt v ut caps Bs gs2 us ks q Ts Tt ixs ixt Es2 Et.
Proof.
  induction Ts as [|s Ts IH]; intros q [|t Tt] ixs ixt Es1 Es2 Et hT hix he; cbn; intros h; try exact h.
  - exact (trans (sym (map_interp_gs12 ixs Es1 Es2 hix he)) h).
  - have hs := Forall_inv hT. have hT' := Forall_inv_tail hT.
    destruct h as [[hc1 hc2] hr]. split; [split|].
    + exact (sfield_sem_genv q Es1 Es2 Et _ _ hs he hc1).
    + exact (sfield_rec_genv q Es1 Es2 Et _ _ hs he hc2).
    + intros a a' hl. refine (IH (S q) Tt ixs ixt (scons a' Es1) (scons a' Es2) (scons a Et) hT' hix _ (hr a a' hl)).
      apply scons_ext; [reflexivity|exact he].
Qed.

Lemma sctors_corr_genv (md : mutual_inductive_body) (As : list ZFSet) (Cs Ct : list constructor_body) :
  forallb is_assumption (ptel md) ->
  Forall (fun c => Forall (fun d => wfmi P d.(decl_type)) (List.rev c.(cstr_args)) /\ forallb (wfmi P) c.(cstr_indices)) Cs ->
  sctors_corr g kt mt selt v ut caps Bs gs1 md us As ks Cs Ct ->
  sctors_corr g kt mt selt v ut caps Bs gs2 md us As ks Cs Ct.
Proof.
  intros hp. revert Ct. induction Cs as [|c Cs IH]; intros [|t Ct] hCs; cbn; intros h; try exact h.
  destruct (Forall_inv hCs) as [ha hi]. destruct h as [h1 h2]. split; [|exact (IH Ct (Forall_inv_tail hCs) h2)].
  refine (sfields_corr_genv _ 0 _ _ _ _ _ _ ha hi _ h1).
  intros n. exact (tenv_assumptions_env gs1 ws gs2 ws (ptel md) (ptel md) junk junk As hp hp eq_refl (fun _ => ltac:(reflexivity)) n).
Qed.

End Transfer.

Lemma genv_agree_trans P g1 g2 g3 : genv_agree P g1 g2 -> genv_agree P g2 g3 -> genv_agree P g1 g3.
Proof.
  intros [hc [hi [hk hb]]] [hc' [hi' [hk' hb']]].
  split; [|split; [|split]]; intros; eapply trans; [now apply hc|now apply hc'| now apply hi|now apply hi'
    |now apply hk|now apply hk'|now apply hb|now apply hb'].
Qed.

Lemma tau_step_at_agree g gt kn tg mt caps nb :
  genv_agree (fun c => negb (kn == c)) (nested_tau_step_at g gt kn tg mt caps nb) g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rewrite eqb_refl in h|reflexivity]. }
  split; [intros; reflexivity|split; [|split]]; cbn.
  - intros ind u v args h. now rewrite (fr _ h).
  - intros ind k u v args h. now rewrite (fr _ h).
  - intros ind k u v pv cv h. now rewrite (fr _ h).
Qed.

(** The uniform step genv and the np step genv interpret the [kn]-constructor-free
    terms alike. *)
Lemma tau_step_np_agree g gt kn tg mt md caps :
  genv_agree (fun c => negb (kn == c)) (nested_tau_step_at g gt kn tg mt caps #|md.(ind_bodies)|)
    (TauGenvNp.nested_tau_step_at_np g gt kn tg mt md caps).
Proof.
  apply (genv_agree_trans _ _ g); [apply tau_step_at_agree|].
  apply genv_agree_sym. exact (TauGenvNp.np_step_agree g gt kn tg mt md caps).
Qed.

(** The np correspondence of a body of [md], read with the np step genv, from the
    uniform correspondence of the body of [md′ = mvp_np_md md], read with the
    uniform step genv. *)
Lemma sctors_corr_np_of_uniform {cf : checker_flags} (g0 gt : genv) (kn tg : kername) (mt : mutual_inductive_body)
  (selt : nat -> bool) (v : valuation) (ut : Instance.t) (caps : nat -> nat) (us : Instance.t)
  (md : mutual_inductive_body) (As0 Gs : list ZFSet) (Cap : context) (i : nat) (b : one_inductive_body)
  (Ct : list constructor_body) :
  mvp_np_okb md = true ->
  nth_error md.(ind_bodies) i = Some b ->
  #|As0| = #|(mvp_np_md md).(ind_params)| -> #|Gs| = mvp_np_k md ->
  Forall (fun d => d.(decl_body) = None) Cap -> #|Cap| = mvp_np_k md ->
  (forall q d, nth_error Cap q = Some d ->
    classify_ifield tg selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed) ->
  tsat gt (subst_instance_valuation ut v) Cap (penv gt (subst_instance_valuation ut v) mt As0) Gs ->
  Forall (fun t => firstn (mvp_np_k md) (List.rev t.(cstr_args)) = Cap /\ mvp_np_k md <= #|t.(cstr_indices)|) Ct ->
  forallb is_assumption (ptel (mvp_np_md md)) ->
  (forall b', nth_error (mvp_np_md md).(ind_bodies) i = Some b' ->
     Forall (fun c => Forall (fun d => wfmi (fun c => negb (kn == c)) d.(decl_type)) (List.rev c.(cstr_args)) /\
       forallb (wfmi (fun c => negb (kn == c))) c.(cstr_indices)) b'.(ind_ctors)) ->
  (forall b', nth_error (mvp_np_md md).(ind_bodies) i = Some b' ->
     sctors_corr gt tg mt selt v ut caps As0 (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
       (mvp_np_md md) us As0 kn b'.(ind_ctors) Ct) ->
  sctors_corr_np gt tg mt selt v ut caps As0 (TauGenvNp.nested_tau_step_at_np g0 gt kn tg mt md caps) md us
    (mvp_np_k md) As0 Gs kn Cap b.(ind_ctors) Ct.
Proof.
  intros hok hb hA hG cn cl cf' gsat hCt hpa hw0 hu.
  apply (sctors_corr_np_of_np_md gt _ tg mt selt v ut caps As0 us kn md As0 Gs Cap i b Ct hok hb hA hG cn cl cf' gsat hCt).
  intros b' hb'. have hw := hw0 b' hb'. have hc := hu b' hb'.
  refine (sctors_corr_genv gt tg mt selt v ut caps As0 (nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|)
    (TauGenvNp.nested_tau_step_at_np g0 gt kn tg mt md caps) us kn (fun c => negb (kn == c))
    (fun _ _ _ => ltac:(reflexivity)) (fun _ _ _ _ => ltac:(reflexivity)) (tau_step_np_agree g0 gt kn tg mt md caps) (mvp_np_md md) As0 _ _ hpa hw hc).
Qed.

End TauCorrNp.
End ModelNestedTauCorrNp.
