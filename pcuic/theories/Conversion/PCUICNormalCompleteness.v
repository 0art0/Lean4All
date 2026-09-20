(* Distributed under the terms of the MIT license. *)

(** Completeness of the comparison of normal forms, from the closure lemma
    (section 3.3 of [COMPLETENESS_PLAN.md]). The cases are proved one by one
    here, and assembled by induction on the declarative derivation once they
    are all available. The computation rules are weak-head steps, which
    normalization is deterministic under; the congruences of the formers go
    through related closures ([complete_app] of PCUICNormalDeep.v); the
    congruences of binders compare the two bodies in the two extended
    contexts, which the closure lemma relates. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin
  PCUICSubstitution PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICIndSpine
  PCUICGlobalEnv PCUICWeakeningTyp PCUICValidityDecl.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormalDet PCUICNormalSound
  PCUICNormalTransport PCUICNormalSource PCUICNormalClosure PCUICNormalEta PCUICNormalInst
  PCUICConvCheckProps
  PCUICNormalUnivDet PCUICAlgoConvSound PCUICNormalInjectivity PCUICNormalComplete
  PCUICAlgoConvCompleteness PCUICNormalSim PCUICNormalSimTyping
  PCUICNormalSimTerm PCUICNormalHeadRel PCUICNormalDeep.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).
Context (hob : ClosureObligations Σ).
Context (hCtorLF : ctor_args_let_free Σ).
Context (hopen : KOpenObligation (Σ := Σ)).

(** Reflexivity: normalization is deterministic. *)
Theorem complete_refl {Γ t A n n' nA nA' s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t n' A nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ. intros h h'. exact (deep_normal_unique h h').1. Qed.

(** The computation rules: a term and its weak-head reduct have the same
    normal form, whatever the step was. *)
Theorem complete_whred {Γ t u A n n' nA nA' s s'} :
  whred Σ Γ t u -> deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u n' A nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm gaps hHead.
  intros r h h'.
  pose proof (hu := whred_typing gaps hHead (deep_normal_typing _ _ _ _ _ _ h).2 r).
  exact (complete_refl (deep_normal_reduct gaps hu r h) h').
Qed.

Theorem complete_whred1 {Γ t u A n n' nA nA' s s'} :
  whred1 Σ Γ t u -> deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u n' A nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm gaps hHead. intro st. exact (complete_whred (whred1_whred st)). Qed.

(** Types: the product congruence. The normal form of a product is read off
    the normal forms of its domain and codomain, so no closure is needed. *)
Theorem complete_prod {Γ na na' A A' B B' n n' nA nA' nB nB' s s' sA sA' sB sB'} :
  na.(binder_relevance) = na'.(binder_relevance) ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A' nA' sA' -> normal_form_eqb Σ nA nA' = true ->
  deep_type Σ (Γ ,, vass na A) B nB sB -> deep_type Σ (Γ ,, vass na' A') B' nB' sB' ->
  normal_form_eqb Σ nB nB' = true ->
  deep_type Σ Γ (tProd na A B) n s -> deep_type Σ Γ (tProd na' A' B') n' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ.
  intros er hA hA' eA hB hB' eB D D'.
  destruct (deep_type_prod_inv D) as (nA0 & nB0 & sA0 & sB0 & -> & _ & hA0 & hB0).
  destruct (deep_type_prod_inv D') as (nA0' & nB0' & sA0' & sB0' & -> & _ & hA0' & hB0').
  cbn [normal_form_eqb]. rw er eqb_refl /=.
  pose proof (e1 := (deep_type_unique hA0 hA).1).
  pose proof (e2 := (deep_type_unique hA' hA0').1).
  pose proof (e3 := (deep_type_unique hB0 hB).1).
  pose proof (e4 := (deep_type_unique hB' hB0').1).
  rw (normal_form_eqb_trans _ _ _ _ e1 (normal_form_eqb_trans _ _ _ _ eA e2)).
  exact (normal_form_eqb_trans _ _ _ _ e3 (normal_form_eqb_trans _ _ _ _ eB e4)).
Qed.

(** The eta rule is the only one for a weak-head normal term at a product
    type: the normal form is the eta-long one. *)
Lemma deep_normal_fun_inv {Γ f n T nT s na A B} :
  deep_normal Σ Γ f n T nT s -> Sort.is_prop s = false -> whnf Σ Γ f ->
  whred Σ Γ T (tProd na A B) ->
  ∑ nA nB nb s1 s2, (n = nfLambda na.(binder_relevance) nA nB nb) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2 ×
    deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) nb B nB s2.
Proof using wfΣ.
  intros h p hw r. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r0 : normal_derivation _ (nj_red _ f ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r0 vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  match goal with rT : normal_derivation _ (nj_red _ T ?T1), vT : normal_derivation _ (nj_whnf _ ?T1) |- _ =>
    pose proof (deep_whnf_unique_det rT vT r (dn_whnf_prod Σ Γ na A B)) as ee; subst T1 end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: first
    [ solve [eexists _, _, _, _, _; split; [reflexivity|]; split; [eassumption|]; split; eassumption]
    | solve [exfalso; cbn in *; contradiction]
    | solve [exfalso; match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end] ].
Qed.

(** The eta-long body of an abstraction reduces to its body. *)
Lemma eta_body_beta {Γ na A b} :
  whred1 Σ Γ (tApp (lift0 1 (tLambda na A b)) (tRel 0)) b.
Proof using Type.
  cbn. pose proof (dn_beta Σ Γ na (lift0 1 A) (lift 1 1 b) (tRel 0)) as h.
  rw PCUICConvCheckProps.subst_rel0_lift_id in h. exact h.
Qed.

(** Terms at product types: the normal form is determined by the normal
    forms of the domain, of the codomain and of the eta-long body. This is
    the binder congruence: the two bodies are compared in the two extended
    contexts. *)
Theorem complete_eta {Γ f f' na na' A A' B B' T T' n n' nT nT' s s'
    nA nA' nB nB' sA sA' sB sB' nb nb'} :
  whred Σ Γ T (tProd na A B) -> whred Σ Γ T' (tProd na' A' B') ->
  na.(binder_relevance) = na'.(binder_relevance) ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A' nA' sA' -> normal_form_eqb Σ nA nA' = true ->
  deep_type Σ (Γ ,, vass na A) B nB sB -> deep_type Σ (Γ ,, vass na' A') B' nB' sB' ->
  normal_form_eqb Σ nB nB' = true ->
  deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) nb B nB sB ->
  deep_normal Σ (Γ ,, vass na' A') (tApp (lift0 1 f') (tRel 0)) nb' B' nB' sB' ->
  normal_form_eqb Σ nb nb' = true ->
  deep_normal Σ Γ f n T nT s -> deep_normal Σ Γ f' n' T' nT' s' ->
  Sort.is_prop s = false -> Sort.is_prop s' = false -> whnf Σ Γ f -> whnf Σ Γ f' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ.
  intros rT rT' er hA hA' eA hB hB' eB hb hb' eb D D' p p' vf vf'.
  destruct (deep_normal_fun_inv D p vf rT) as (nA0 & nB0 & nb0 & sA0 & sB0 & -> & hA0 & hB0 & hb0).
  destruct (deep_normal_fun_inv D' p' vf' rT')
    as (nA0' & nB0' & nb0' & sA0' & sB0' & -> & hA0' & hB0' & hb0').
  cbn [normal_form_eqb]. rw er eqb_refl /=.
  pose proof (e1 := (deep_type_unique hA0 hA).1).
  pose proof (e2 := (deep_type_unique hA' hA0').1).
  pose proof (e3 := (deep_type_unique hB0 hB).1).
  pose proof (e4 := (deep_type_unique hB' hB0').1).
  pose proof (e5 := (deep_normal_unique hb0 hb).1).
  pose proof (e6 := (deep_normal_unique hb' hb0').1).
  rw (normal_form_eqb_trans _ _ _ _ e1 (normal_form_eqb_trans _ _ _ _ eA e2)).
  rw (normal_form_eqb_trans _ _ _ _ e3 (normal_form_eqb_trans _ _ _ _ eB e4)).
  exact (normal_form_eqb_trans _ _ _ _ e5 (normal_form_eqb_trans _ _ _ _ eb e6)).
Qed.

(** The eta-long body of a term at a product type is typed at the
    codomain. *)
Lemma eta_body_typing {Γ na A B S f} :
  wf_local Σ (Γ ,, vass na A) -> typing Σ Γ (tProd na A B) (tSort S) ->
  typing Σ Γ f (tProd na A B) ->
  typing Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) B.
Proof using wfΣ.
  intros wfext hP hf.
  pose proof (hP' := PCUICWeakeningTyp.weakening Σ Γ [vass na A] (tProd na A B) (tSort S) wfΣ wfext hP).
  pose proof (hf' := PCUICWeakeningTyp.weakening Σ Γ [vass na A] f (tProd na A B) wfΣ wfext hf).
  cbn in hP', hf'.
  pose proof (hr0 := @type_Rel cf Σ (Γ ,, vass na A) 0 (vass na A) wfext eq_refl). cbn in hr0.
  pose proof (h := type_App Σ (Γ ,, vass na A) (lift0 1 f) na (lift0 1 A) (lift 1 1 B) S
    (tRel 0) hP' hf' hr0).
  rw PCUICConvCheckProps.subst_rel0_lift_id in h. exact h.
Qed.

(** The abstraction congruence: the eta-long body of an abstraction reduces
    to its body, so the two bodies decide the two normal forms. *)
Theorem complete_lambda {Γ nf nf' Af Af' bf bf' na na' A A' B B' T T' n n' nT nT' s s'
    nA nA' nB nB' sA sA' sB sB' nb nb' S S'} :
  whred Σ Γ T (tProd na A B) -> whred Σ Γ T' (tProd na' A' B') ->
  typing Σ Γ (tProd na A B) (tSort S) -> typing Σ Γ (tProd na' A' B') (tSort S') ->
  typing Σ Γ (tLambda nf Af bf) (tProd na A B) ->
  typing Σ Γ (tLambda nf' Af' bf') (tProd na' A' B') ->
  na.(binder_relevance) = na'.(binder_relevance) ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A' nA' sA' -> normal_form_eqb Σ nA nA' = true ->
  deep_type Σ (Γ ,, vass na A) B nB sB -> deep_type Σ (Γ ,, vass na' A') B' nB' sB' ->
  normal_form_eqb Σ nB nB' = true ->
  deep_normal Σ (Γ ,, vass na A) bf nb B nB sB ->
  deep_normal Σ (Γ ,, vass na' A') bf' nb' B' nB' sB' ->
  normal_form_eqb Σ nb nb' = true ->
  deep_normal Σ Γ (tLambda nf Af bf) n T nT s ->
  deep_normal Σ Γ (tLambda nf' Af' bf') n' T' nT' s' ->
  Sort.is_prop s = false -> Sort.is_prop s' = false ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm gaps.
  intros rT rT' hP hP' hf hf' er hA hA' eA hB hB' eB hb hb' eb D D' p p'.
  pose proof (wfext := typing_wf_local (deep_normal_typing _ _ _ _ _ _ hb).2).
  pose proof (wfext' := typing_wf_local (deep_normal_typing _ _ _ _ _ _ hb').2).
  pose proof (het := eta_body_typing wfext hP hf).
  pose proof (het' := eta_body_typing wfext' hP' hf').
  refine (complete_eta rT rT' er hA hA' eA hB hB' eB
    (deep_normal_expand gaps het (whred1_whred eta_body_beta) hb)
    (deep_normal_expand gaps het' (whred1_whred eta_body_beta) hb') eb D D' p p'
    (dn_whnf_lambda Σ Γ nf Af bf) (dn_whnf_lambda Σ Γ nf' Af' bf')).
Qed.

(** The projection congruence: the two projections are related closures
    because their scrutinees are. *)
Theorem complete_proj {Γ p c c' T T' nc nc' C C' nC nC' sC sC' n n' nT nT' s s'} :
  wf_local Σ Γ ->
  deep_normal Σ Γ c nc C nC sC -> deep_normal Σ Γ c' nc' C' nC' sC' ->
  normal_form_eqb Σ nc nc' = true -> normal_form_eqb Σ nC nC' = true ->
  clos_rel Σ Γ Γ T T' ->
  deep_normal Σ Γ (tProj p c) n T nT s -> deep_normal Σ Γ (tProj p c') n' T' nT' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w hc hc' ec eC hcT D D'.
  refine (closure_term hInj gaps htel hHead hirr hob hCtorLF hopen w w (ctx_rel_refl w) _ hcT D D').
  exact (cr_proj _ _ _ _ _ _ (clos_rel_of_equal_nf w hc hc' ec eC)).
Qed.

(** Sorts: their normal forms are the sorts themselves. *)
Theorem complete_sort {Γ s1 s2 n n' S S'} :
  normal_sort_eqb Σ s1 s2 = true ->
  deep_type Σ Γ (tSort s1) n S -> deep_type Σ Γ (tSort s2) n' S' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ.
  intros e D D'.
  destruct (deep_type_sort_inv D) as [-> _]. destruct (deep_type_sort_inv D') as [-> _].
  exact e.
Qed.

(** Proof irrelevance: two proofs of the same proposition have the normal
    form of that proposition. *)
Theorem complete_proof {Γ t u A n m nA nB s s'} :
  Sort.is_prop s = true -> Sort.is_prop s' = true ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A nB s' ->
  normal_form_eqb Σ n m = true.
Proof using wfΣ.
  intros p p' h h'.
  destruct s; try discriminate p. destruct s'; try discriminate p'.
  rw (deep_normal_prop h) (deep_normal_prop h'). cbn [normal_form_eqb].
  exact (deep_type_unique (deep_normal_boundary _ _ _ _ _ _ _ h)
    (deep_normal_boundary _ _ _ _ _ _ _ h')).1.
Qed.

(** Constants: two instances of one constant without a body, at universe
    instances the comparator accepts, are related closures. *)
Theorem complete_const {Γ c decl u u' T T' n n' nT nT' s s'} :
  wf_local Σ Γ -> declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  clos_rel Σ Γ Γ T T' ->
  deep_normal Σ Γ (tConst c u) n T nT s -> deep_normal Σ Γ (tConst c u') n' T' nT' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w hd cu cu' eu hcT D D'.
  refine (closure_term hInj gaps htel hHead hirr hob hCtorLF hopen w w (ctx_rel_refl w) _ hcT D D').
  exact (const_clos w w hd cu cu' eu).
Qed.

(** A spine along a rigid telescope is a product telescope: no let and no
    step can occur along it. *)
Lemma spine_prod_telescope {j} (h : normal_derivation Σ j) :
  forall Γ T args ns U, j = nj_spine Γ T args ns U -> rigid_pi_telescope T = true ->
  ∑ tys, PCUICRecordEta.prod_telescope (Σ := Σ) Γ T args tys U ×
    All2 (fun a A => (∑ sA, typing Σ Γ A (tSort sA)) -> typing Σ Γ a A) args tys.
Proof using wfΣ.
  induction h; intros Γ0 T0 args0 ns0 U0 ej hr; try discriminate ej; noconf ej.
  - exists []. split; constructor.
  - cbn in hr.
    destruct (IHh3 _ _ _ _ _ eq_refl (rigid_pi_subst _ _ _ hr)) as (tys & pt & ht).
    eexists (_ :: tys). split; [now constructor|].
    constructor; [|exact ht]. intros _. exact (deep_normal_typing _ _ _ _ _ _ h1).2.
  - exfalso. exact (rigid_not_let hr).
  - exfalso. match goal with st : normal_derivation _ (nj_step _ _ _) |- _ =>
      exact (rigid_no_step hr st) end.
Qed.

(** Inductive types: the two applied inductives have equal normal forms
    when their instances agree and their arguments are related closures.
    The two telescopes are instances of the declared arity at universe
    instances that agree, which the closure lemma walks. *)
Theorem complete_ind {Γ i u u' args args' mdecl idecl n n' s s'} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  All2 (clos_rel Σ Γ Γ) args args' ->
  deep_type Σ Γ (mkApps (tInd i u) args) n s ->
  deep_type Σ Γ (mkApps (tInd i u') args') n' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w hd eu hargs D D'.
  destruct (deep_type_ind_spine D) as (md & id & ns & s0 & hd0 & -> & D1).
  destruct (deep_type_ind_spine D') as (md' & id' & ns' & s0' & hd0' & -> & D1').
  destruct (declared_inductive_uniq hd hd0) as [<- <-].
  destruct (declared_inductive_uniq hd hd0') as [<- <-].
  (* the arity at the two instances *)
  destruct (PCUICIndSpine.ind_app_type_args hd
    (PCUICIndSpine.typing_ind_app_type (deep_type_typing _ _ _ _ _ D) i u args eq_refl)) as [cu _].
  destruct (PCUICIndSpine.ind_app_type_args hd
    (PCUICIndSpine.typing_ind_app_type (deep_type_typing _ _ _ _ _ D') i u' args' eq_refl))
    as [cu' _].
  destruct (on_declared_inductive hd) as [_ oib].
  destruct (onArity oib) as (_ & sA & hA & _). cbn in hA.
  pose proof (hAu := hA). pose proof (hAu' := hA).
  eapply (typing_subst_instance_decl Σ _ _ _ (inductive_mind i) (InductiveDecl mdecl) u) in hAu; tea.
  2: exact (PCUICValidityDecl.declared_minductive_lookup_env (wfΣ := wfΣ) (proj1 hd)).
  eapply (typing_subst_instance_decl Σ _ _ _ (inductive_mind i) (InductiveDecl mdecl) u') in hAu'; tea.
  2: exact (PCUICValidityDecl.declared_minductive_lookup_env (wfΣ := wfΣ) (proj1 hd)).
  cbn in hAu, hAu'.
  (* the two telescopes *)
  destruct (spine_prod_telescope D1 _ _ _ _ _ eq_refl (ind_type_rigid htel hd)) as (tys & pt & hall).
  destruct (spine_prod_telescope D1' _ _ _ _ _ eq_refl (ind_type_rigid htel hd)) as (tys' & pt' & hall').
  pose proof (hcmp := normal_instance_cmp eu).
  assert (harg : forall k a a' A A', nth_error args k = Some a -> nth_error args' k = Some a' ->
    nth_error tys k = Some A -> nth_error tys' k = Some A' -> arg_rel (Σ := Σ) Γ Γ A A' a a').
  { intros k a a' A A' ea ea' _ _. exact (ar_clos _ _ _ _ _ _ (All2_nth_error _ _ _ hargs ea ea')). }
  pose proof (walk := tele_rel_walk w w _ _ _ _ [] [] _ _ _ _ ids ids _ _ _ _
    (subst_ids _) (subst_ids _) (All2_length hargs) (ind_type_rigid htel hd)
    (uctx_refl _ []) (ueq_subst_instance _ _ hcmp) hAu hAu'
    (well_subst_nil w) (well_subst_nil w) (clos_sub_ids Σ Γ Γ) pt hall pt' hall' harg).
  pose proof (ens := closure_spine hInj gaps htel hHead hirr hob hCtorLF hopen w w
    (ctx_rel_refl w) walk D1 D1').
  cbn [normal_form_eqb]. now rw eqb_refl eu ens.
Qed.

(** Constructor spines: the two telescopes are instances of the declared
    constructor type at universe instances the comparator accepts. *)
Theorem complete_ctor_spine {Γ i k u u' mdecl idecl cdecl args args' ns ns' T T'} :
  wf_local Σ Γ -> declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  All2 (clos_rel Σ Γ Γ) args args' ->
  normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) u) args ns T) ->
  normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) u') args' ns' T') ->
  normal_form_eqb Σ ns ns' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w hdc cu cu' eu hargs D D'.
  pose proof (hC := type_Construct Σ [] i k u mdecl idecl cdecl localenv_nil hdc cu).
  pose proof (hC' := type_Construct Σ [] i k u' mdecl idecl cdecl localenv_nil hdc cu').
  destruct (PCUICValidityFull.validity_sort_full hC) as [sC hCt].
  destruct (PCUICValidityFull.validity_sort_full hC') as [sC' hCt'].
  pose proof (hrig := ctor_type_rigid (wfΣ := wfΣ) (u := u) htel hCtorLF hdc).
  pose proof (hrig' := ctor_type_rigid (wfΣ := wfΣ) (u := u') htel hCtorLF hdc).
  destruct (spine_prod_telescope D _ _ _ _ _ eq_refl hrig) as (tys & pt & hall).
  destruct (spine_prod_telescope D' _ _ _ _ _ eq_refl hrig') as (tys' & pt' & hall').
  pose proof (hcmp := normal_instance_cmp eu).
  assert (harg : forall j a a' A A', nth_error args j = Some a -> nth_error args' j = Some a' ->
    nth_error tys j = Some A -> nth_error tys' j = Some A' -> arg_rel (Σ := Σ) Γ Γ A A' a a').
  { intros j a a' A A' ea ea' _ _. apply ar_clos. exact (All2_nth_error _ _ _ hargs ea ea'). }
  pose proof (walk := tele_rel_walk w w _ _ _ _ [] [] _ _ _ _ ids ids _ _ _ _
    (subst_ids _) (subst_ids _) (All2_length hargs) hrig
    (uctx_refl _ []) (ueq_type_of_constructor _ _ _ _ hcmp) hCt hCt'
    (well_subst_nil w) (well_subst_nil w) (clos_sub_ids Σ Γ Γ) pt hall pt' hall' harg).
  exact (closure_spine hInj gaps htel hHead hirr hob hCtorLF hopen w w (ctx_rel_refl w) walk D D').
Qed.

(** Mutual fixpoints: related types and related bodies give blocks with
    equal normal forms. The two fixpoint contexts are related because the
    declared types are. *)
Theorem complete_mfix {Γ ds ds' nds nds'} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, fix_context ds) -> wf_local Σ (Γ ,,, fix_context ds') ->
  mfix_rel (Σ := Σ) Γ Γ (fix_context ds) (fix_context ds') ds ds' ->
  normal_derivation Σ (nj_mfix Γ (fix_context ds) ds nds) ->
  normal_derivation Σ (nj_mfix Γ (fix_context ds') ds' nds') ->
  normal_form_eqb Σ nds nds' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w wx wx' hm D D'.
  exact (closure_mfix hInj gaps htel hHead hirr hob hCtorLF hopen w w (ctx_rel_refl w) wx wx'
    (ctx_rel_fix_context (ctx_rel_refl w) wx wx' hm) hm D D').
Qed.

(** Cofixpoints: a cofixpoint that is not applied has the normal form of its
    block. *)
Theorem complete_cofix {Γ ds ds' idx G G' n n' nG nG' s s'} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, fix_context ds) -> wf_local Σ (Γ ,,, fix_context ds') ->
  mfix_rel (Σ := Σ) Γ Γ (fix_context ds) (fix_context ds') ds ds' ->
  Sort.is_prop s = false -> Sort.is_prop s' = false ->
  (forall na D C, whred Σ Γ G (tProd na D C) -> False) ->
  (forall na D C, whred Σ Γ G' (tProd na D C) -> False) ->
  (forall pr md id cd pd u0 args0, declared_projection Σ pr md id cd pd ->
    whred Σ Γ G (mkApps (tInd pr.(proj_ind) u0) args0) -> False) ->
  (forall pr md id cd pd u0 args0, declared_projection Σ pr md id cd pd ->
    whred Σ Γ G' (mkApps (tInd pr.(proj_ind) u0) args0) -> False) ->
  deep_normal Σ Γ (tCoFix ds idx) n G nG s ->
  deep_normal Σ Γ (tCoFix ds' idx) n' G' nG' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w wx wx' hm p p' hnp hnp' hnr hnr' D D'.
  change (tCoFix ds idx) with (mkApps (tCoFix ds idx) []) in D.
  change (tCoFix ds' idx) with (mkApps (tCoFix ds' idx) []) in D'.
  destruct (deep_normal_cofix_inv D p hnp)
    as [(decl & nds & ns & T & hnth & -> & Dm & Ds)|(pr & md & id & cd & pd & u0 & a0 & ns0 & hdp & _ & rr)];
    [|exfalso; exact (hnr _ _ _ _ _ _ _ hdp rr)].
  destruct (deep_normal_cofix_inv D' p' hnp')
    as [(decl' & nds' & ns' & T' & hnth' & -> & Dm' & Ds')|(pr & md & id & cd & pd & u0 & a0 & ns0 & hdp & _ & rr)];
    [|exfalso; exact (hnr' _ _ _ _ _ _ _ hdp rr)].
  rw (spine_nil_right Ds _ _ _ _ eq_refl) (spine_nil_right Ds' _ _ _ _ eq_refl).
  cbn [normal_form_eqb]. rw eqb_refl (complete_mfix w wx wx' hm Dm Dm'). reflexivity.
Qed.

(** The right derivation of a fixpoint that is not applied. *)
Lemma neutral_fix_right {j} (h : normal_derivation Σ j) :
  forall Γ ds idx n A s, j = nj_neutral Γ (tFix ds idx) n A s ->
  ∑ decl nds ns A0, (nth_error ds idx = Some decl) × (n = nfFix idx nds ns) ×
    normal_derivation Σ (nj_mfix Γ (fix_context ds) ds nds) ×
    normal_derivation Σ (nj_spine Γ decl.(dtype) [] ns A0).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try solve [solve_discr].
  Local Ltac fix_done :=
    eexists _, _, _, _; split; [eassumption|]; split; [reflexivity|]; split; eassumption.
  all: first
    [ solve [fix_done]
    | solve [match goal with e : mkApps (tFix _ _) ?args = tFix _ _ |- _ =>
        destruct args using rev_ind; [|rw mkApps_app in e; discriminate e];
        cbn in e; injection e as <- <- end;
        fix_done]
    | solve [match goal with e : tFix _ _ = mkApps (tFix _ _) ?args |- _ =>
        destruct args using rev_ind; [|rw mkApps_app in e; discriminate e];
        cbn in e; injection e as <- <- end;
        fix_done]
    | solve [match goal with IH : forall Γ ds idx n A s, nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
        destruct (IH _ _ _ _ _ _ eq_refl) as (decl & nds & ns & A0 & hnth & -> & Dm & Ds);
        exists decl, nds, ns, A0; split; [exact hnth|]; split; [reflexivity|]; split; eassumption end] ].
Qed.

(** The derivation of a fixpoint that is not applied, at a type that is
    neither a product nor a record type. *)
Lemma deep_normal_fix_inv {Γ ds idx n A nA s} :
  deep_normal Σ Γ (tFix ds idx) n A nA s -> Sort.is_prop s = false ->
  (forall na D C, whred Σ Γ A (tProd na D C) -> False) ->
  (forall pr md id cd pd u0 args0, declared_projection Σ pr md id cd pd ->
    whred Σ Γ A (mkApps (tInd pr.(proj_ind) u0) args0) -> False) ->
  ∑ decl nds ns A0, (nth_error ds idx = Some decl) × (n = nfFix idx nds ns) ×
    normal_derivation Σ (nj_mfix Γ (fix_context ds) ds nds) ×
    normal_derivation Σ (nj_spine Γ decl.(dtype) [] ns A0).
Proof using wfΣ.
  intros h p hnp hnr.
  assert (hw : whnf Σ Γ (tFix ds idx)).
  { apply dn_whnf_ne. destruct (unfold_fix ds idx) as [[narg fn]|] eqn:e.
    - exact (dn_whne_fix_short Σ Γ ds idx [] narg fn e (nth_error_nil narg)).
    - exact (dn_whne_fix_undef Σ Γ ds idx [] e). }
  unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r0 : normal_derivation _ (nj_red _ (tFix _ _) ?t),
    vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r0 vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - exfalso. match goal with rA : normal_derivation _ (nj_red _ A (tProd _ _ _)) |- _ =>
      eapply hnp; exact rA end.
  - exfalso. match goal with hdp : declared_projection _ _ _ _ _ _,
      rA : normal_derivation _ (nj_red _ A (mkApps (tInd _ _) _)) |- _ =>
      eapply hnr; [exact hdp|exact rA] end.
  - match goal with H : normal_derivation _ (nj_neutral _ (tFix _ _) _ _ _) |- _ =>
      exact (neutral_fix_right H _ _ _ _ _ _ eq_refl) end.
Qed.

(** Fixpoints: a fixpoint that is not applied has the normal form of its
    block, like a cofixpoint. *)
Theorem complete_fix {Γ ds ds' idx A A' n n' nA nA' s s'} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, fix_context ds) -> wf_local Σ (Γ ,,, fix_context ds') ->
  mfix_rel (Σ := Σ) Γ Γ (fix_context ds) (fix_context ds') ds ds' ->
  Sort.is_prop s = false -> Sort.is_prop s' = false ->
  (forall na D C, whred Σ Γ A (tProd na D C) -> False) ->
  (forall na D C, whred Σ Γ A' (tProd na D C) -> False) ->
  (forall pr md id cd pd u0 args0, declared_projection Σ pr md id cd pd ->
    whred Σ Γ A (mkApps (tInd pr.(proj_ind) u0) args0) -> False) ->
  (forall pr md id cd pd u0 args0, declared_projection Σ pr md id cd pd ->
    whred Σ Γ A' (mkApps (tInd pr.(proj_ind) u0) args0) -> False) ->
  deep_normal Σ Γ (tFix ds idx) n A nA s ->
  deep_normal Σ Γ (tFix ds' idx) n' A' nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm hInj gaps htel hCtorLF hHead hirr hob hopen.
  intros w wx wx' hm p p' hnp hnp' hnr hnr' D D'.
  destruct (deep_normal_fix_inv D p hnp hnr) as (decl & nds & ns & A0 & hnth & -> & Dm & Ds).
  destruct (deep_normal_fix_inv D' p' hnp' hnr') as (decl' & nds' & ns' & A0' & hnth' & -> & Dm' & Ds').
  rw (spine_nil_right Ds _ _ _ _ eq_refl) (spine_nil_right Ds' _ _ _ _ eq_refl).
  cbn [normal_form_eqb]. rw eqb_refl (complete_mfix w wx wx' hm Dm Dm'). reflexivity.
Qed.

End Completeness.
