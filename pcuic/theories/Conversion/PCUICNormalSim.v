(* Distributed under the terms of the MIT license. *)
(** One-step simulation between related closures.

   If the left closure, applied to a spine of related arguments, takes a
   weak-head step, the right one reduces to a closure related to the reduct
   ([COMPLETENESS_PLAN.md], section 3.2). The statement measures nothing. It
   is proved by induction on the closure of the HEAD: when the head is an
   instance of a neutral source, the variable at the head of the source is
   looked up in the substitution and the arguments of the source join the
   spine, so the left term does not change and the entry closure, a
   sub-derivation, takes over. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICClosed PCUICClosedTyp PCUICInstConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalSound PCUICNormalInst PCUICNormalClosure PCUICNormalEta.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section NeutralInversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The shape of a neutral is read off its normal form. *)
Lemma neutral_nfRel_inv {j} (h : normal_derivation Σ j) :
  forall Γ t i A s, j = nj_neutral Γ t (nfRel i) A s -> t = tRel i.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  - match goal with e : nfRel _ = nfRel _ |- _ => now injection e as -> end.
  - eauto.
Qed.

Lemma neutral_nfApp_inv {j} (h : normal_derivation Σ j) :
  forall Γ t nf nA nB nc T s, j = nj_neutral Γ t (nfApp nf nA nB nc) T s ->
  ∑ f a na A B S s1 s2,
    (t = tApp f a) ×
    normal_derivation Σ (nj_neutral Γ f nf (tProd na A B) S) ×
    normal_derivation Σ (nj_type Γ A nA s1) ×
    normal_derivation Σ (nj_type (Γ ,, vass na A) B nB s2) ×
    normal_derivation Σ (nj_normal Γ a nc A nA s1).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  - match goal with e : nfApp _ _ _ _ = nfApp _ _ _ _ |- _ => injection e as -> -> -> -> end.
    eexists _, _, _, _, _, _, _, _. split; [reflexivity|]. repeat split; eassumption.
  - eauto.
Qed.

(** A neutral whose normal form is a constant is that constant, and its
    type is a reduct of the declared one. *)
Lemma neutral_nfConst_inv {j} (h : normal_derivation Σ j) :
  forall Γ t c nu T s, j = nj_neutral Γ t (nfConst c nu) T s ->
  ∑ u decl, (t = tConst c u) × (nu = normal_instance u) × declared_constant Σ c decl ×
    whne Σ Γ (tConst c u) × whred Σ Γ (decl.(cst_type)@[u]) T.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  - match goal with e : nfConst _ _ = nfConst _ _ |- _ => injection e as <- <- end.
    eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [eassumption|].
    split; [eassumption|apply dn_red_refl].
  - match goal with IH : forall Γ t c nu T s, nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
      destruct (IH _ _ _ _ _ _ eq_refl) as (u0 & decl0 & -> & -> & hd & hne & r) end.
    eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [exact hd|].
    split; [exact hne|].
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    eapply PCUICNormalDet.whred_trans; eassumption.
Qed.

(** A neutral whose normal form is a projection is one. *)
Lemma neutral_nfProj_inv {j} (h : normal_derivation Σ j) :
  forall Γ t p nr nc T s, j = nj_neutral Γ t (nfProj p nr nc) T s ->
  ∑ c u args sr, (t = tProj p c) ×
    normal_derivation Σ (nj_neutral Γ c nc (mkApps (tInd p.(proj_ind) u) args) sr).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  - match goal with e : nfProj _ _ _ = nfProj _ _ _ |- _ => injection e as <- <- <- end.
    eexists _, _, _, _. split; [reflexivity|eassumption].
  - eauto.
Qed.

End NeutralInversion.

Section Sim.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Instances of arguments with equal normal forms are related closures:
    as sources if they are relevant, as proofs otherwise. *)
Lemma clos_rel_of_normal {Δ Δ' Ξ Ξ' σ σ' a a' n n' A A' nA nA' s s'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  deep_normal Σ Ξ a n A nA s -> deep_normal Σ Ξ' a' n' A' nA' s' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nA nA' = true ->
  clos_rel Σ Δ Δ' a.[σ] a'.[σ'].
Proof using wfΣ.
  intros w w' el hs hs' hr h h' e eA.
  assert (pr : forall Θ Θ0 τ b m B nB, wf_local Σ Θ -> Σ ;;; Θ ⊢ τ : Θ0 ->
    deep_normal Σ Θ0 b m B nB sProp -> proof_at Σ Θ b.[τ]).
  { intros Θ Θ0 τ b m B nB wΘ hτ hb.
    destruct (deep_normal_typing _ _ _ _ _ _ hb) as [hB hb'].
    exists B.[τ]. split; [exact (type_inst wΘ hτ hb')|exact (type_inst wΘ hτ hB)]. }
  destruct (Sort.is_prop s) eqn:p, (Sort.is_prop s') eqn:p'.
  - destruct s; try discriminate p. destruct s'; try discriminate p'.
    apply cr_proof; [exact (pr _ _ _ _ _ _ _ w hs h)|exact (pr _ _ _ _ _ _ _ w' hs' h')].
  - exfalso. destruct s; try discriminate p.
    pose proof (deep_normal_prop h) as ->. destruct n'; try discriminate e.
    pose proof (deep_normal_nfProof h') as ->. discriminate p'.
  - exfalso. destruct s'; try discriminate p'.
    pose proof (deep_normal_prop h') as ->. destruct n; try discriminate e.
    pose proof (deep_normal_nfProof h) as ->. discriminate p.
  - exact (cr_clos Σ Δ Δ' Ξ Ξ' a a' σ σ' el
      (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h h' e eA) hs hs' hr).
Qed.

(** Evaluation stacks: the eliminations a head is under, innermost first.
    An application carries its argument; a projection carries nothing. *)
Variant frame : Type :=
| fApp (a : term)
| fProj (p : projection).

Definition zip1 (t : term) (f : frame) : term :=
  match f with fApp a => tApp t a | fProj p => tProj p t end.

Definition zip (t : term) (π : list frame) : term := fold_left zip1 π t.

Lemma zip_apps t l : zip t (map fApp l) = mkApps t l.
Proof using Type. revert t. induction l as [|a l IH]; intro t; [reflexivity|]. cbn. apply IH. Qed.

Variant frame_rel (Δ Δ' : context) : frame -> frame -> Type :=
| fr_app a a' : clos_rel Σ Δ Δ' a a' -> frame_rel Δ Δ' (fApp a) (fApp a')
| fr_proj p : frame_rel Δ Δ' (fProj p) (fProj p).

Lemma clos_rel_zip {Δ Δ' F F' π π'} :
  clos_rel Σ Δ Δ' F F' -> All2 (frame_rel Δ Δ') π π' -> clos_rel Σ Δ Δ' (zip F π) (zip F' π').
Proof using Type.
  intros hF hπ. revert F F' hF. induction hπ as [|f f' π π' hf hπ IH]; intros F F' hF; [exact hF|].
  cbn. apply IH. destruct hf; [now apply cr_app|now apply cr_proj].
Qed.

Lemma whred1_zip {Γ f f'} π : whred1 Σ Γ f f' -> whred1 Σ Γ (zip f π) (zip f' π).
Proof using Type.
  revert f f'. induction π as [|fr π IH]; intros f f' h; [exact h|].
  cbn. apply IH. destruct fr; [exact (dn_app Σ Γ _ _ a h)|exact (dn_proj_c Σ Γ p _ _ h)].
Qed.

Lemma whred_zip {Γ f f'} π : whred Σ Γ f f' -> whred Σ Γ (zip f π) (zip f' π).
Proof using Type.
  unfold whred. intro h. remember (nj_red Γ f f') as j eqn:ej. revert f f' ej.
  induction h; intros ? ? ej; noconf ej.
  - apply dn_red_refl.
  - match goal with st : normal_derivation _ (nj_step _ _ _),
      IH : forall f f', nj_red _ _ _ = nj_red _ f f' -> _ |- _ =>
      eapply dn_red_step; [exact (whred1_zip π st)|exact (IH _ _ eq_refl)] end.
Qed.

(** A property of a head [F] against [F']: it holds of the two heads under
    any two stacks of related frames. The simulation and the presentation of
    weak-head normal forms are both of this form, and head lookups do not
    change the two terms it is about. *)
Definition spine_prop (P : term -> term -> Type) (Δ Δ' : context) (F F' : term) : Type :=
  forall π π', All2 (frame_rel Δ Δ') π π' -> P (zip F π) (zip F' π').

(** The variable at the head of a neutral normal form. *)
Fixpoint nf_head_var (n : normal_form) : option nat :=
  match n with
  | nfRel i => Some i
  | nfApp f _ _ _ => nf_head_var f
  | nfProj _ _ c => nf_head_var c
  | _ => None
  end.

(** A neutral normal form whose head is an atom, a variable or a constant,
    under applications and projections. *)
Fixpoint nf_atom (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ => true
  | nfApp f _ _ _ => nf_atom f
  | nfProj _ _ c => nf_atom c
  | _ => false
  end.

Lemma nf_head_var_atom {n y} : nf_head_var n = Some y -> nf_atom n = true.
Proof using Type. induction n; cbn; try discriminate; auto. Qed.

(** Extending a context by the instance of a domain. *)
Lemma wf_local_vass_inst {Δ Ξ σ na A} :
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> wf_local Σ (Ξ ,, vass na A) -> wf_local Σ (Δ ,, vass na A.[σ]).
Proof using wfΣ.
  intros w hs wext. destruct (All_local_env_tip wext) as [_ hj].
  destruct hj as (hb & s0 & hA & er). cbn in hA, er.
  constructor; [exact w|]. exact (hb, (s0; (type_inst w hs hA, er))).
Qed.

Lemma declared_constant_uniq {c decl decl'} :
  declared_constant Σ c decl -> declared_constant Σ c decl' -> decl = decl'.
Proof using wfΣ.
  intros h h'.
  unshelve eapply declared_constant_to_gen in h; tea.
  unshelve eapply declared_constant_to_gen in h'; tea.
  exact (PCUICGlobalEnv.declared_constant_inj _ _ h h').
Qed.

(** A neutral constant has no body, whatever the context. *)
Lemma whne_const_body {Γ c u decl} :
  whne Σ Γ (tConst c u) -> declared_constant Σ c decl -> decl.(cst_body) = None.
Proof using wfΣ.
  intros h hd. unfold whne in h. inversion h; subst; try solve [solve_discr].
  match goal with hd0 : declared_constant _ c _ |- _ =>
    now rw (declared_constant_uniq hd hd0) end.
Qed.

(** The declared type of a constant is closed. *)
Lemma cst_type_inst {c decl u} σ :
  declared_constant Σ c decl -> (decl.(cst_type)@[u]).[σ] = decl.(cst_type)@[u].
Proof using wfΣ.
  intro hd. apply inst_closed0. rw closedn_subst_instance.
  exact (declared_constant_closed_type hd).
Qed.

(** An instance of a neutral source whose head is a variable or a constant.
    For a variable, its entry takes over and the arguments of the source
    join the spine; only that entry is required to satisfy the property. For
    a constant, the leaf [Qconst] receives the spine. *)
Lemma sim_neutral (P : term -> term -> Type) {Δ Δ'} (w : wf_local Σ Δ) (w' : wf_local Σ Δ')
  (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ)
  (Qconst : forall c u u' decl l l', declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    All2 (frame_rel Δ Δ') l l' -> P (zip (tConst c u) l) (zip (tConst c u') l'))
  {j} (h : normal_derivation Σ j) :
  forall Ξ g n G s, j = nj_neutral Ξ g n G s -> nf_atom n = true ->
  forall Ξ' g' n' G' s', normal_derivation Σ (nj_neutral Ξ' g' n' G' s') ->
  normal_form_eqb Σ n n' = true ->
  forall σ σ', #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, nf_head_var n = Some y -> spine_prop P Δ Δ' (σ y) (σ' y)) ->
  spine_prop P Δ Δ' g.[σ] g'.[σ'].
Proof using wfΣ.
  induction h; intros Ξ0 g0 n0 G0 s0 ej; try discriminate ej; noconf ej;
    intros hat Ξ' g' n' G' s' h' eqn σ σ' el hs hs' hr hy; try discriminate hat.
  - (* variable *)
    destruct n'; try discriminate eqn. cbn in eqn.
    apply eqb_eq in eqn. subst.
    rw (neutral_nfRel_inv h' _ _ _ _ _ eq_refl). exact (hy _ eq_refl).
  - (* constant *)
    destruct n'; try discriminate eqn. cbn [normal_form_eqb] in eqn.
    move/andP: eqn => [ec eu]. apply eqb_eq in ec. subst.
    destruct (neutral_nfConst_inv h' _ _ _ _ _ _ eq_refl) as (u' & decl' & -> & -> & hd' & _).
    intros l l' hl. cbn. exact (Qconst _ _ _ _ l l' d (whne_const_body h d) eu hl).
  - (* application *)
    cbn in hat. destruct n'; try discriminate eqn. cbn [normal_form_eqb] in eqn.
    move/andP: eqn => [/andP [/andP [ef eA] eB] ea].
    destruct (neutral_nfApp_inv h' _ _ _ _ _ _ _ _ eq_refl)
      as (f' & a' & na0 & A' & B' & S' & s1' & s2' & -> & hf' & hA' & hB' & ha').
    pose proof (clos_rel_of_normal w w' el hs hs' hr h5 ha' ea eA) as hca.
    pose proof (IHh2 _ _ _ _ _ eq_refl hat _ _ _ _ _ hf' ef σ σ' el hs hs' hr hy) as IHf;
      intros l l' hl; cbn; apply (IHf (fApp a.[σ] :: l) (fApp a'.[σ'] :: l'));
      constructor; [exact (fr_app _ _ _ _ hca)|exact hl].
  - (* projection *)
    cbn in hat. destruct n'; try discriminate eqn. cbn [normal_form_eqb] in eqn.
    move/andP: eqn => [/andP [ep _] ec]. apply eqb_eq in ep. subst.
    destruct (neutral_nfProj_inv h' _ _ _ _ _ _ _ eq_refl) as (c' & u' & args' & sr' & -> & hc').
    pose proof (IHh4 _ _ _ _ _ eq_refl hat _ _ _ _ _ hc' ec σ σ' el hs hs' hr hy) as IHc.
    intros l l' hl. cbn.
    exact (IHc (fProj _ :: l) (fProj _ :: l') (All2_cons (fr_proj _ _ _) hl)).
  - (* retyping *)
    exact (IHh1 _ _ _ _ _ eq_refl hat _ _ _ _ _ h' eqn σ σ' el hs hs' hr hy).
Qed.

End Sim.
