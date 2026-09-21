(* Distributed under the terms of the MIT license. *)
(** Simulation for an instance of a term source.

   A weak-head neutral source at a product type absorbs the arguments of the
   spine one by one ([PCUICNormalEta.v]) until its type is not a product;
   there its normal form is a neutral one, the right source reduces to a
   neutral with the same head variable, and [sim_neutral] applies. The
   variable at the head of the source is never an absorbed one, so only the
   entries of the original substitution have to simulate. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormalDet PCUICNormalSound
  PCUICNormalRename PCUICNormalInjectivity PCUICNormalComplete PCUICAlgoConvSound
  PCUICNormalTransport PCUICNormalInst PCUICNormalClosure
  PCUICNormalSource PCUICNormalEta PCUICNormalSim PCUICNormalSimTyping.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

(** The variable at the head of a variable under applications and
    projections. *)
Fixpoint head_var (t : term) : option nat :=
  match t with
  | tRel i => Some i
  | tApp f _ => head_var f
  | tProj _ c => head_var c
  | _ => None
  end.

Lemma head_var_mkApps h l : head_var (mkApps h l) = head_var h.
Proof. revert h. induction l as [|a l IH]; intro h; [reflexivity|]. cbn. now rw IH. Qed.

Lemma head_var_not_fix {t y} : head_var t = Some y -> isFixApp t = false.
Proof.
  unfold isFixApp. induction t; cbn; try discriminate; try reflexivity.
  intro e. rw head_tapp. exact (IHt1 e).
Qed.

Lemma head_var_lift {t y} : head_var t = Some y -> head_var (lift0 1 t) = Some (S y).
Proof.
  induction t; cbn; try discriminate.
  - intro e. noconf e. reflexivity.
  - exact IHt1.
  - exact IHt.
Qed.

(** A term whose head is an atom: a variable or a constant. *)
Fixpoint atom_head (t : term) : bool :=
  match t with
  | tRel _ | tConst _ _ => true
  | tApp f _ => atom_head f
  | tProj _ c => atom_head c
  | _ => false
  end.

Lemma atom_head_mkApps h l : atom_head (mkApps h l) = atom_head h.
Proof. revert h. induction l as [|a l IH]; intro h; [reflexivity|]. cbn. now rw IH. Qed.

Lemma head_var_atom {t y} : head_var t = Some y -> atom_head t = true.
Proof. induction t; cbn; try discriminate; auto. Qed.

Lemma atom_false_head_var {t} : atom_head t = false -> head_var t = None.
Proof. induction t; cbn; try discriminate; auto. Qed.

Lemma atom_head_not_fix {t} : atom_head t = true -> isFixApp t = false.
Proof.
  unfold isFixApp. induction t; cbn; try discriminate; try reflexivity.
  intro e. rw head_tapp. exact (IHt1 e).
Qed.

Lemma atom_head_lift {t} : atom_head (lift0 1 t) = atom_head t.
Proof. induction t; cbn; try reflexivity; [exact IHt1|exact IHt]. Qed.

Lemma atom_head_zip h π : atom_head (zip h π) = atom_head h.
Proof.
  revert h. induction π as [|f π IH]; intro h; [reflexivity|]. cbn. rw IH. now destruct f.
Qed.

Lemma head_var_lift_inv {t y'} :
  head_var (lift0 1 t) = Some y' -> ∑ y, (y' = S y) × (head_var t = Some y).
Proof.
  induction t; cbn; try discriminate.
  - intro e. noconf e. eexists. split; reflexivity.
  - exact IHt1.
  - exact IHt.
Qed.

Section Shapes.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The head variable of a neutral is the one of its normal form. *)
Lemma neutral_head_var {j} (h : normal_derivation Σ j) :
  forall Γ t n A s y, j = nj_neutral Γ t n A s -> head_var t = Some y ->
  nf_head_var n = Some y.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try match goal with e : head_var _ = Some _ |- _ =>
    first [discriminate e|rw head_var_mkApps in e; discriminate e] end.
  all: cbn in *; eauto.
Qed.

(** The converse, and the same for atoms. *)
Lemma neutral_nf_head_var {j} (h : normal_derivation Σ j) :
  forall Γ t n A s y, j = nj_neutral Γ t n A s -> nf_head_var n = Some y ->
  head_var t = Some y.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try match goal with e : nf_head_var _ = Some _ |- _ => solve [discriminate e] end.
  all: cbn in *; eauto.
Qed.

Lemma neutral_atom {j} (h : normal_derivation Σ j) :
  forall Γ t n A s, j = nj_neutral Γ t n A s -> atom_head t = true -> nf_atom n = true.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try match goal with e : atom_head _ = true |- _ =>
    first [discriminate e|rw atom_head_mkApps in e; discriminate e] end.
  all: cbn in *; eauto.
Qed.

Lemma nf_atom_eqb {n n'} : normal_form_eqb Σ n n' = true -> nf_atom n = true -> nf_atom n' = true.
Proof using Type.
  revert n'. induction n; intros n' e ea; try discriminate ea;
    destruct n'; try discriminate e; cbn in *; try reflexivity.
  - move/andP: e => [/andP [/andP [ef _] _] _]. eauto.
  - move/andP: e => [_ ec]. eauto.
Qed.

Lemma nf_head_var_eqb {n n' y} :
  normal_form_eqb Σ n n' = true -> nf_head_var n = Some y -> nf_head_var n' = Some y.
Proof using Type.
  revert n' y. induction n; intros n' y e ey; try discriminate ey;
    destruct n'; try discriminate e; cbn in *.
  - apply eqb_eq in e. now subst.
  - move/andP: e => [/andP [/andP [ef _] _] _]. eauto.
  - move/andP: e => [_ ec]. eauto.
Qed.

(** A weak-head normal form whose normal form is an applied variable was
    normalized as a neutral. *)
Lemma normal_whnf_neutral {Γ t n A nA s} :
  normal_derivation Σ (nj_normal_whnf Γ t n A nA s) -> nf_atom n = true ->
  ∑ A' s', normal_derivation Σ (nj_neutral Γ t n A' s').
Proof using Type.
  intros h ey. inversion h; subst; try discriminate ey. now eexists _, _.
Qed.

End Shapes.

Section SimTerm.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).

(** Instances of accepted irrelevant-match steps: discharged with the
    irrelevant guards (milestone C). *)
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).

(** A projection of a proof is a proof ([ProofProjObligation]). *)
Context (hpp : ProofProjObligation (Σ := Σ)).

Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ').

(** What the simulation knows of the two terms: the left one is relevant, at
    a type that is not a product, and the right one is typed. *)
Definition sim_hyp (T T' : term) : Type := rigid_at (Σ := Σ) Δ T × (∑ A', typing Σ Δ' T' A').

Lemma whred_typing {Γ t u A} : typing Σ Γ t A -> whred Σ Γ t u -> typing Σ Γ u A.
Proof using wfΣ gaps hHead.
  intros ht r. unfold whred in r. remember (nj_red Γ t u) as j eqn:ej.
  revert t u ej ht. induction r; intros ? ? ej ht; noconf ej; [exact ht|].
  match goal with st : normal_derivation _ (nj_step _ _ _),
    IH : forall t u, nj_red _ _ _ = nj_red _ t u -> _ |- _ =>
    exact (IH _ _ eq_refl (whred1_typing gaps hHead ht st)) end.
Qed.

(** A record type has projections. *)
Lemma record_has_projs {p mdecl idecl cdecl pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  declared_inductive Σ p.(proj_ind) mdecl idecl × (idecl.(ind_projs) = [] -> False).
Proof using Type.
  intros [[hi _] [hp _]]. split; [exact hi|]. intro e. rw e in hp.
  destruct (proj_arg p); discriminate hp.
Qed.

(** A weak-head neutral source with a variable at its head is at a product
    type, or at a record type, or its normal form is the one of a neutral. *)
Lemma whne_term_cases {Ξ s n G nG srt} :
  whne Σ Ξ s -> atom_head s = true -> Sort.is_prop srt = false ->
  deep_normal Σ Ξ s n G nG srt ->
  (∑ na D C, whred Σ Ξ G (tProd na D C)) +
  (∑ p mdecl idecl cdecl pdecl u args, declared_projection Σ p mdecl idecl cdecl pdecl ×
    whred Σ Ξ G (mkApps (tInd p.(proj_ind) u) args)) +
  (∑ A s0, normal_derivation Σ (nj_neutral Ξ s n A s0)).
Proof using wfΣ.
  intros hne ey p h. unfold deep_normal in h.
  inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ s ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ne Σ _ _ hne)) as e; subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ G _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; first [discriminate ey|rw atom_head_mkApps in ey; discriminate ey]].
  - left; left. eexists _, _, _. eassumption.
  - left; right. eexists _, _, _, _, _, _, _. split; eassumption.
  - right. eexists _, _. eassumption.
Qed.

(** A relevant source whose normal form is an applied variable reduces to a
    neutral with that normal form. *)
Lemma term_neutral_red {Ξ s n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ s n G nG srt -> nf_atom n = true ->
  ∑ v A s0, whred Σ Ξ s v × normal_derivation Σ (nj_neutral Ξ v n A s0).
Proof using Type.
  intros p h ey. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ =>
    destruct (normal_whnf_neutral H ey) as (A0 & s0 & hn) end.
  eexists _, _, _. split; eassumption.
Qed.

(** What absorbing an argument provides: the related eta-bodies, which are
    relevant since the term that steps is, and the two extended
    substitutions, typed. *)
Lemma absorb_data {Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' na D C a a' l l'} :
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  whred Σ Ξ G (tProd na D C) ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' ->
  sim_hyp (zip s.[σ] (fApp a :: l)) (zip s'.[σ'] (fApp a' :: l')) ->
  ∑ na' D' C' nb nb' nC nC' s2 s2',
    (Sort.is_prop s2 = false) × (Sort.is_prop s2' = false) ×
    deep_normal Σ (Ξ ,, vass na D) (tApp (lift0 1 s) (tRel 0)) nb C nC s2 ×
    deep_normal Σ (Ξ' ,, vass na' D') (tApp (lift0 1 s') (tRel 0)) nb' C' nC' s2' ×
    (normal_form_eqb Σ nb nb' = true) × (normal_form_eqb Σ nC nC' = true) ×
    (Σ ;;; Δ ⊢ (a ⋅ σ) : (Ξ ,, vass na D)) × (Σ ;;; Δ' ⊢ (a' ⋅ σ') : (Ξ' ,, vass na' D')).
Proof using wfΣ norm hInj gaps htel hirr hpp w w'.
  intros p p' h h' e eG rG hs hs' hyp.
  destruct (nf_related_eta gaps p p' h h' e eG rG)
    as [na' D' C' nD nD' s1 s1' rG' hD hD' eD body].
  destruct hyp as [hrig [AT' hT']]. destruct (rigid_typing hrig) as [AT hT].
  cbn in hT, hT'.
  destruct (typing_zip_head hT) as [A1 hA1].
  destruct (typing_zip_head hT') as [A1' hA1'].
  pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
  pose proof (whred_inst w' hs' (hirr _ _ _ w' hs') rG') as rGi'. cbn in rGi, rGi'.
  pose proof (app_arg_typing hInj gaps htel hA1
    (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi) as ha.
  pose proof (app_arg_typing hInj gaps htel hA1'
    (type_inst w' hs' (deep_normal_typing _ _ _ _ _ _ h').2) rGi') as ha'.
  pose proof (hs1 := well_subst_cons (na := na) hs ha).
  pose proof (hs1' := well_subst_cons (na := na') hs' ha').
  destruct body as [(nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC)
                   |(nC & nC' & hb & hb' & eC)].
  - exists na', D', C', nb, nb', nC, nC', s2, s2'.
    exact (p2, (p2', (hb, (hb', (eb, (eC, (hs1, hs1'))))))).
  - (* The codomain is a proposition: the term would be a proof. *)
    exfalso. change (zip s.[σ] (fApp a :: l)) with (zip (tApp s.[σ] a) l) in hrig.
    rw (absorb_inst s σ a) in hrig, hT.
    destruct (deep_normal_typing _ _ _ _ _ _ hb) as [hCt hbt].
    assert (pf : proof_at Σ Δ (tApp (lift0 1 s) (tRel 0)).[a ⋅ σ])
      by (exists C.[a ⋅ σ]; split; [exact (type_inst w hs1 hbt)|exact (type_inst w hs1 hCt)]).
    exact (rigid_not_proof hInj gaps htel hrig (proof_zip hInj gaps htel hpp pf hT)).
Qed.

(** A relevant abstraction is normalized at a product type. *)
Lemma lambda_term_prod {Ξ na A b n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ (tLambda na A b) n G nG srt ->
  ∑ na1 D C, whred Σ Ξ G (tProd na1 D C).
Proof using wfΣ norm hInj gaps htel.
  intros p h. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tLambda na A b) ?t),
    v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_lambda Σ _ na A b)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ G _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - eexists _, _, _; eassumption.
  - exfalso; eapply (lambda_not_in_inductive hInj gaps htel); eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tLambda _ _ _) _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_whne H) as hw0; cbn in hw0; inversion hw0 end.
    all: solve_discr.
Qed.


Lemma beta_inst (σ : nat -> term) b a : (b.[up 1 σ]) {0 := a} = b.[a ⋅ σ].
Proof using Type.
  unfold subst1. rw subst0_inst inst_assoc. apply inst_ext.
  rw (up_Up σ) subst_consn_tip. now rw Up_comp.
Qed.

(** A type whose normal form is an applied variable reduces to a neutral
    with that normal form. *)
Lemma type_neutral_red {Ξ s n srt} :
  deep_type Σ Ξ s n srt -> nf_atom n = true ->
  ∑ v A s0, whred Σ Ξ s v × normal_derivation Σ (nj_neutral Ξ v n A s0).
Proof using Type.
  intros h ey. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
    inversion H; subst; try discriminate ey end.
  eexists _, _, _. split; eassumption.
Qed.


Lemma term_whnf_red {Ξ g n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ g n G nG srt -> ∑ v, whred Σ Ξ g v × whnf Σ Ξ v.
Proof using Type.
  intros p h. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  eexists. split; eassumption.
Qed.

Lemma type_whnf_red {Ξ g n srt} : deep_type Σ Ξ g n srt -> ∑ v, whred Σ Ξ g v × whnf Σ Ξ v.
Proof using Type.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  eexists. split; eassumption.
Qed.

(** Data: an inductive type, a constructor or a cofixpoint, applied. *)
Variant data_src : term -> Type :=
| ds_ind i u args : data_src (mkApps (tInd i u) args)
| ds_construct i k u args : data_src (mkApps (tConstruct i k u) args)
| ds_cofix mfix idx args : data_src (mkApps (tCoFix mfix idx) args).

(** The eta-body of data is data. *)
Lemma data_src_eta {s} : data_src s -> data_src (tApp (lift0 1 s) (tRel 0)).
Proof using Type.
  intros []; rw lift_mkApps; cbn;
    match goal with |- data_src (tApp (mkApps ?h ?l) ?a) =>
      change (tApp (mkApps h l) a) with (mkApps (mkApps h l) [a]); rw -mkApps_app end;
    constructor.
Qed.

(** The shape of the normal form of data. *)
Definition data_nf (n : normal_form) : bool :=
  match n with nfInd _ _ _ | nfConstruct _ _ _ _ | nfCoFix _ _ _ => true | _ => false end.

(** A relevant data source, at a type that does not reduce to a product:
    its normal form is one of data, and its type reduces to a sort or to an
    inductive type. *)
Lemma data_term_inv {Ξ v n G nG srt} :
  data_src v -> Sort.is_prop srt = false -> deep_normal Σ Ξ v n G nG srt ->
  (forall na D C, whred Σ Ξ G (tProd na D C) -> False) ->
  (data_nf n = true) ×
  ((∑ S, whred Σ Ξ G (tSort S)) + (∑ i u args, whred Σ Ξ G (mkApps (tInd i u) args))).
Proof using wfΣ.
  intros hd p h hnp.
  assert (hw : whnf Σ Ξ v) by (destruct hd; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]).
  assert (hhd : PCUICWeakHead.whnf_former (head v) = true) by (destruct hd; now rw head_mkApps).
  unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ v ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  - exfalso. inversion hd; solve_discr.
  - exfalso. inversion hd; solve_discr.
  - exfalso. eapply hnp. eassumption.
  - split; [reflexivity|]. left. eexists. eassumption.
  - split; [reflexivity|]. right. eexists _, _, _. eassumption.
  - split; [reflexivity|]. right. eexists _, _, _. eassumption.
  - split; [reflexivity|]. right. eexists _, _, _. eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ v _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee end.
    congruence.
Qed.

(** A projection of data is not weak-head normal. *)
Lemma data_proj_not_whnf {Γ pr s} : data_src s -> whnf Σ Γ (tProj pr s) -> False.
Proof using Type.
  intros hd h. unfold whnf in h. inversion h; subst; try solve [solve_discr].
  match goal with H : normal_derivation _ (nj_whne _ (tProj _ _)) |- _ => inversion H; subst end.
  all: try solve [solve_discr].
  match goal with H : normal_derivation _ (nj_whne _ s) |- _ =>
    pose proof (deep_whne_not_whnf_former H) as e end.
  destruct hd; rw head_mkApps in e; discriminate e.
Qed.

(** A reduction to a weak-head normal form from a term that is not one
    starts with a step. *)
Lemma whred_first_step {Γ t v} : whred Σ Γ t v -> whnf Σ Γ v -> (whnf Σ Γ t -> False) ->
  ∑ t1, whred1 Σ Γ t t1.
Proof using Type.
  intros r hv hn. unfold whred in r. inversion r; subst; [exact (False_rect _ (hn hv))|].
  eexists. eassumption.
Qed.

(** The step of a projection of data survives instantiation. *)
Lemma data_proj_step {Ξ pr s t1} σ : data_src s -> whred1 Σ Ξ (tProj pr s) t1 ->
  whred1 Σ Δ (tProj pr s).[σ] t1.[σ].
Proof using Type.
  intros hd st. unfold whred1 in st. inversion st; subst.
  - cbn [inst]. rw !inst_mkApps. cbn [inst].
    eapply dn_cofix_proj. eapply PCUICInstConv.inst_unfold_cofix. eassumption.
  - cbn [inst]. rw !inst_mkApps. cbn [inst].
    apply dn_proj. rw nth_error_map. match goal with e : nth_error _ _ = Some _ |- _ => now rw e end.
  - exfalso. destruct hd.
    + exact (deep_whred1_tInd (Γ := Ξ) ltac:(eassumption)).
    + exact (deep_whred1_tConstruct (Γ := Ξ) ltac:(eassumption)).
    + exact (deep_whred1_tCoFix (Γ := Ξ) ltac:(eassumption)).
Qed.

(** What absorbing a projection provides: the projections of the two
    sources, the right one after reducing it to its weak-head normal form,
    are related sources. They are relevant, since the term that steps is. *)
Lemma absorb_record {Ξ Ξ' s s' σ n n' G G' nG nG' srt srt' pr l T'} :
  whnf Σ Ξ s -> Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true ->
  (∑ S, whred Σ Ξ G (tSort S)) + (∑ i u args, whred Σ Ξ G (mkApps (tInd i u) args)) ->
  Σ ;;; Δ ⊢ σ : Ξ -> sim_hyp (zip s.[σ] (fProj pr :: l)) T' ->
  ∑ v' nk nk' Ak Ak' nAk nAk' sk sk',
    whred Σ Ξ' s' v' × (Sort.is_prop sk = false) × (Sort.is_prop sk' = false) ×
    deep_normal Σ Ξ (tProj pr s) nk Ak nAk sk × deep_normal Σ Ξ' (tProj pr v') nk' Ak' nAk' sk' ×
    (normal_form_eqb Σ nk nk' = true) × (normal_form_eqb Σ nAk nAk' = true).
Proof using wfΣ norm hInj gaps htel hirr hpp w.
  intros ws p p' h h' e hG hs [hrig _].
  destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
  destruct (typing_zip_head hT) as [A1 hA1].
  destruct (PCUICIotaTyping.inversion_Proj hA1)
    as (u0 & mdecl & idecl & cdecl & pdecl & args0 & hdp & hc & _).
  pose proof (hti := type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2).
  assert (rI : ∑ u args, whred Σ Ξ G (mkApps (tInd pr.(proj_ind) u) args)).
  { destruct hG as [[S rG]|(i & u & args & rG)];
      pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
    - cbn in rGi. exfalso.
      destruct (ind_types_agree hInj gaps htel hc hti whred_refl rGi (dn_whnf_sort Σ Δ _))
        as (u' & a' & e0).
      solve_discr.
    - rw inst_mkApps in rGi. cbn in rGi.
      destruct (ind_types_agree hInj gaps htel hc hti whred_refl rGi (dn_whnf_ind Σ Δ _ _ _))
        as (u' & a' & e0).
      apply (f_equal head) in e0. rw !head_mkApps in e0. cbn in e0. injection e0 as ->.
      now exists u, args. }
  destruct rI as (u & args & rG).
  destruct (record_fields ws p p' h h' e hdp rG)
    as (v' & nk & nk' & Ak & Ak' & nAk & nAk' & sk & sk' & rv' & hb & hb' & eb & eA).
  destruct (Sort.is_prop sk) eqn:pk.
  - (* The field is a proof: so would be the term that steps. *)
    exfalso. destruct sk; try discriminate pk.
    destruct (deep_normal_typing _ _ _ _ _ _ hb) as [hAt hbt].
    assert (pf : proof_at Σ Δ (tProj pr s).[σ])
      by (exists Ak.[σ]; split; [exact (type_inst w hs hbt)|exact (type_inst w hs hAt)]).
    change (zip s.[σ] (fProj pr :: l)) with (zip (tProj pr s).[σ] l) in hrig, hT.
    exact (rigid_not_proof hInj gaps htel hrig (proof_zip hInj gaps htel hpp pf hT)).
  - assert (pk' : Sort.is_prop sk' = false).
    { destruct (Sort.is_prop sk') eqn:q; [|reflexivity]. exfalso. destruct sk'; try discriminate q.
      pose proof (deep_normal_prop hb') as ->. destruct nk; try discriminate eb.
      pose proof (deep_normal_nfProof hb) as ->. discriminate pk. }
    exists v', nk, nk', Ak, Ak', nAk, nAk', sk, sk'. repeat split; assumption.
Qed.

Lemma is_prod_dec (G0 : term) :
  (∑ na D C, G0 = tProd na D C) + (forall na D C, G0 <> tProd na D C).
Proof using Type.
  destruct G0; try (right; intros; discriminate). left. now eexists _, _, _.
Qed.

(** The type of a relevant term has a weak-head normal form. *)
Lemma term_type_whnf {Ξ g n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ g n G nG srt -> ∑ G0, whred Σ Ξ G G0 × whnf Σ Ξ G0.
Proof using Type.
  intros p h. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  eexists. split; eassumption.
Qed.

(** The source of a canonical leaf: a weak-head normal form that is not a
    neutral, an abstraction being unapplied. *)
Variant canon (l : list frame) : term -> Type :=
| can_sort s : canon l (tSort s)
| can_prod na A B : canon l (tProd na A B)
| can_lam na A b : l = [] -> canon l (tLambda na A b).

(** * Analysis of a closure at a rigid type

    The induction on the closure of the head, with the lookup of head
    variables, the absorption of arguments at product types and the reduction
    of sources, for an abstract conclusion [Q] about the two terms. The
    leaves are hypotheses: the left term steps to a related one, the right
    term may be reduced, the head is a variable of the context, or the head
    is an instance of a canonical source. The one-step simulation and the
    presentation of weak-head normal forms are instances. *)
Section Analysis.
Variable Q : term -> term -> Type.
Let P (T T' : term) : Type := sim_hyp T T' -> Q T T'.

Hypothesis Qexp : forall T T' T1', whred Σ Δ' T' T1' -> Q T T1' -> Q T T'.
Hypothesis Qstep : forall T T1 T', whred1 Σ Δ T T1 -> clos_rel Σ Δ Δ' T1 T' -> Q T T'.
Hypothesis Qcanon : forall Ξ Ξ' v g' σ σ' l l', canon l v ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> P (zip v.[σ] l) (zip g'.[σ'] l').
(* A relevant data source at a type that is not a product: at a product type
   it absorbs the arguments of the spine first. *)
Hypothesis Qdata : forall Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt', data_src v ->
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ v n G nG srt -> deep_normal Σ Ξ' g' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  (forall na D C, whred Σ Ξ G (tProd na D C) -> False) ->
  (forall pr l0, l <> fProj pr :: l0) ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> P (zip v.[σ] l) (zip g'.[σ'] l').
(* A data source that is a type. *)
Hypothesis Qdata_type : forall Ξ Ξ' v g' σ σ' l l' n n' srt srt', data_src v ->
  deep_type Σ Ξ v n srt -> deep_type Σ Ξ' g' n' srt' -> normal_form_eqb Σ n n' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> P (zip v.[σ] l) (zip g'.[σ'] l').
Hypothesis Qrel : forall i l l', All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
  P (zip (tRel i) l) (zip (tRel i) l').
(* A weak-head neutral source whose head is not a variable: a constant
   without a body, a stuck match, projection or fixpoint. The entries of the
   substitution are available, for a source stuck on a variable. *)
(* A constant without a body at the head of a spine. *)
Hypothesis Qconst : forall c u u' decl l l', declared_constant Σ c decl ->
  decl.(cst_body) = None ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> P (zip (tConst c u) l) (zip (tConst c u') l').
(* A match and a fixpoint are congruences of the relation: the left term is
   not an instance of a source, and a step of a stuck match happens inside
   its scrutinee, whose simulation the induction provides. *)
Hypothesis Qcase : forall ci p p' c c' brs brs' l l',
  clos_rel Σ Δ Δ' (tCase ci p c brs) (tCase ci p' c' brs') ->
  (forall c1 X, clos_rel Σ Δ Δ' c1 X ->
    clos_rel Σ Δ Δ' (tCase ci p c1 brs) (tCase ci p' X brs')) ->
  spine_prop (Σ := Σ) P Δ Δ' c c' ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
  P (zip (tCase ci p c brs) l) (zip (tCase ci p' c' brs') l').
Hypothesis Qfix : forall mfix mfix' idx l l',
  clos_rel Σ Δ Δ' (tFix mfix idx) (tFix mfix' idx) ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
  P (zip (tFix mfix idx) l) (zip (tFix mfix' idx) l').
Hypothesis Qstuck : forall Ξ Ξ' v g' σ σ' l l', whne Σ Ξ v -> atom_head v = false ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> P (zip v.[σ] l) (zip g'.[σ'] l').

Lemma analysis_whne_term : forall l Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt',
  whne Σ Ξ s -> atom_head s = true ->
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, head_var s = Some y -> spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  forall l', All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> P (zip s.[σ] l) (zip s'.[σ'] l').
Proof.
  (* At a type that is not a product the source is a neutral: the right
     source reduces to a neutral with the same head. *)
  assert (HN : forall (l : list frame) (Ξ Ξ' : context) (s s' : term) (σ σ' : nat -> term)
    (n n' : normal_form) (G' : term) (nG' : normal_form) (srt' : Sort.t_ Universe.t) A0 s0,
    normal_derivation Σ (nj_neutral Ξ s n A0 s0) -> atom_head s = true ->
    Sort.is_prop srt' = false -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
    normal_form_eqb Σ n n' = true -> #|Ξ| = #|Ξ'| ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
    (forall y, head_var s = Some y -> spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
    forall (l' : list frame), All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
    P (zip s.[σ] l) (zip s'.[σ'] l')).
  { intros l Ξ Ξ' s s' σ σ' n n' G' nG' srt' A0 s0 hn ha p' h' e el hs hs' hr hy
      l' hl [hrig [AT' hT']].
    pose proof (neutral_atom hn _ _ _ _ _ eq_refl ha) as ean.
    destruct (term_neutral_red p' h' (nf_atom_eqb e ean)) as (v & A1 & s1 & rv & hv).
    pose proof (whred_zip l' (whred_inst w' hs' (hirr _ _ _ w' hs') rv)) as rr.
    pose proof (sim_neutral P w w' hirr Qconst hn _ _ _ _ _ eq_refl ean _ _ _ _ _ hv e
      σ σ' el hs hs' hr
      (fun y ey => hy y (neutral_nf_head_var hn _ _ _ _ _ _ eq_refl ey))) as sm.
    apply (Qexp _ _ _ rr). exact (sm l l' hl (hrig, (AT'; whred_typing hT' rr))). }
  induction l as [|fr l IH];
    intros Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' hne ha p p' h h' e eG el hs hs' hr hy
      l' hl hyp.
  all: destruct (whne_term_cases hne ha p h)
    as [[(na & D & C & rG)|(pr0 & mdecl & idecl & cdecl & pdecl & u & args & hd & rG)]|(A0 & s0 & hn)];
    [| |exact (HN _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn ha p' h' e el hs hs' hr hy l' hl hyp)].
  - (* An exhausted stack at a product type: the term has a product type. *)
    exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
    exact (rigid_not_product hInj gaps htel hyp.1
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi).
  - (* An exhausted stack at a record type: the term has a record type. *)
    exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
    rw inst_mkApps in rGi. cbn in rGi.
    destruct (record_has_projs hd) as [hi hne0]. apply hne0.
    exact (rigid_not_record hInj gaps htel hyp.1
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi hi).
  - (* At a product type. *)
    destruct l' as [|fr' l2']; [solve [depelim hl]|].
    assert (hfr : frame_rel (Σ := Σ) Δ Δ' fr fr') by now depelim hl.
    assert (hl2 : All2 (frame_rel (Σ := Σ) Δ Δ') l l2') by now depelim hl.
    destruct hfr as [a a' ca|pr].
    + (* The source absorbs the argument. *)
      destruct (absorb_data p p' h h' e eG rG hs hs' hyp)
        as (na' & D' & C' & nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC & hs1 & hs1').
      pose proof (wΞ1 := typing_wf_local (deep_normal_typing _ _ _ _ _ _ hb).2).
      assert (ha1 : atom_head (tApp (lift0 1 s) (tRel 0)) = true) by (cbn; now rw atom_head_lift).
      assert (hne1 : whne Σ (Ξ,, vass na D) (tApp (lift0 1 s) (tRel 0))).
      { apply dn_whne_app; [|apply atom_head_not_fix; now rw atom_head_lift].
        rw lift_rename.
        exact (normal_derivation_rename hne _ _ (nren_weaken (Γ := Ξ) (Ξ := [vass na D]) wΞ1)). }
      change (zip s.[σ] (fApp a :: l)) with (zip (tApp s.[σ] a) l) in hyp |- *.
      change (zip s'.[σ'] (fApp a' :: l2')) with (zip (tApp s'.[σ'] a') l2') in hyp |- *.
      rw (absorb_inst s σ a) in hyp |- *. rw (absorb_inst s' σ' a') in hyp |- *.
      refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne1 ha1 p2 p2' hb hb' eb eC _ hs1 hs1'
        (clos_sub_cons ca hr) _ l2' hl2 hyp).
      * cbn. now rw el.
      * intros y' ey'. cbn in ey'. destruct (head_var_lift_inv ey') as (y & -> & ey).
        exact (hy y ey).
    + (* A function is not projected. *)
      exfalso. destruct hyp as [hrig _]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
      destruct (typing_zip_head hT) as [A1 hA1].
      destruct (PCUICIotaTyping.inversion_Proj hA1) as (u0 & md & id & cd & pd & args0 & _ & hc & _).
      pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
      destruct (product_type_unique hInj gaps htel
        (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) hc rGi) as (na' & D' & C' & r' & _).
      pose proof (deep_whnf_unique_det r' (dn_whnf_prod Σ Δ _ _ _) (whred_refl (Σ := Σ))
        (dn_whnf_ind Σ Δ _ _ _)) as e0.
      solve_discr.
  - (* At a record type. *)
    destruct l' as [|fr' l2']; [solve [depelim hl]|].
    assert (hfr : frame_rel (Σ := Σ) Δ Δ' fr fr') by now depelim hl.
    assert (hl2 : All2 (frame_rel (Σ := Σ) Δ Δ') l l2') by now depelim hl.
    destruct hfr as [a a' ca|pr].
    + (* A record is not applied. *)
      exfalso. destruct hyp as [hrig _]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
      destruct (typing_zip_head hT) as [A1 hA1].
      destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
      pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
      rw inst_mkApps in rGi. cbn in rGi.
      destruct (product_type_unique hInj gaps htel hf
        (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) whred_refl) as (na' & D' & C' & r' & _).
      pose proof (deep_whnf_unique_det r' (dn_whnf_prod Σ Δ _ _ _) rGi (dn_whnf_ind Σ Δ _ _ _)) as e0.
      solve_discr.
    + (* Record eta: the projection is absorbed by the two sources. *)
      destruct (absorb_record (dn_whnf_ne Σ _ _ hne) p p' h h' e (inr (pr0.(proj_ind); (u; (args; rG)))) hs hyp)
        as (v' & nk & nk' & Ak & Ak' & nAk & nAk' & sk & sk' & rv' & pk & pk' & hb & hb' & eb & eA).
      pose proof (rr := whred_zip (fProj pr :: l2') (whred_inst w' hs' (hirr _ _ _ w' hs') rv')).
      apply (Qexp _ _ _ rr). destruct hyp as [hrig [AT' hT']].
      exact (IH _ _ (tProj pr s) (tProj pr v') _ _ _ _ _ _ _ _ _ _ (dn_whne_proj Σ _ pr s hne) ha
        pk pk' hb hb' eb eA el hs hs' hr hy l2' hl2 (hrig, (AT'; whred_typing hT' rr))).
Qed.

(** An instance of a relevant data source: at a product type it absorbs the
    first argument of the spine, and its eta-body is data again. *)
Lemma analysis_data_term : forall l Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt',
  data_src s ->
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  forall l', All2 (frame_rel (Σ := Σ) Δ Δ') l l' -> P (zip s.[σ] l) (zip s'.[σ'] l').
Proof.
  induction l as [|fr l IH];
    intros Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' hd p p' h h' e eG el hs hs' hr l' hl hyp.
  all: destruct (term_type_whnf p h) as (G0 & rG & vG);
    destruct (is_prod_dec G0) as [(na & D & C & ->)|hnp].
  all: try assert (hnpG : forall na D C, whred Σ Ξ G (tProd na D C) -> False)
    by (intros na D C r; exact (hnp _ _ _ (deep_whnf_unique_det rG vG r (dn_whnf_prod Σ _ na D C)))).
  - exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
    exact (rigid_not_product hInj gaps htel hyp.1
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi).
  - refine (Qdata _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd p p' h h' e eG hnpG _ el hs hs' hr hl hyp).
    intros; discriminate.
  - (* At a product type. *)
    destruct l' as [|fr' l2']; [solve [depelim hl]|].
    assert (hfr : frame_rel (Σ := Σ) Δ Δ' fr fr') by now depelim hl.
    assert (hl2 : All2 (frame_rel (Σ := Σ) Δ Δ') l l2') by now depelim hl.
    destruct hfr as [a a' ca|pr].
    + destruct (absorb_data p p' h h' e eG rG hs hs' hyp)
        as (na' & D' & C' & nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC & hs1 & hs1').
      change (zip s.[σ] (fApp a :: l)) with (zip (tApp s.[σ] a) l) in hyp |- *.
      change (zip s'.[σ'] (fApp a' :: l2')) with (zip (tApp s'.[σ'] a') l2') in hyp |- *.
      rw (absorb_inst s σ a) in hyp |- *. rw (absorb_inst s' σ' a') in hyp |- *.
      refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ (data_src_eta hd) p2 p2' hb hb' eb eC _ hs1 hs1'
        (clos_sub_cons ca hr) l2' hl2 hyp).
      cbn. now rw el.
    + (* A function is not projected. *)
      exfalso. destruct hyp as [hrig _]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
      destruct (typing_zip_head hT) as [A1 hA1].
      destruct (PCUICIotaTyping.inversion_Proj hA1) as (u0 & md & id & cd & pd & args0 & _ & hc & _).
      pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
      destruct (product_type_unique hInj gaps htel
        (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) hc rGi) as (na' & D' & C' & r' & _).
      pose proof (deep_whnf_unique_det r' (dn_whnf_prod Σ Δ _ _ _) (whred_refl (Σ := Σ))
        (dn_whnf_ind Σ Δ _ _ _)) as e0.
      solve_discr.
  - (* At another type. *)
    destruct l' as [|fr' l2']; [solve [depelim hl]|].
    assert (hfr : frame_rel (Σ := Σ) Δ Δ' fr fr') by now depelim hl.
    assert (hl2 : All2 (frame_rel (Σ := Σ) Δ Δ') l l2') by now depelim hl.
    destruct hfr as [a a' ca|pr].
    + refine (Qdata _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd p p' h h' e eG hnpG _ el hs hs' hr
        (All2_cons (fr_app _ _ _ _ ca) hl2) hyp).
      intros; discriminate.
    + (* Data under a projection: record eta. The projection of the left
         source takes its step, to a source related to the projection of the
         right one. *)
      assert (ws : whnf Σ Ξ s)
        by (destruct hd; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]).
      destruct (absorb_record ws p p' h h' e (data_term_inv hd p h hnpG).2 hs hyp)
        as (v' & nk & nk' & Ak & Ak' & nAk & nAk' & sk & sk' & rv' & pk & pk' & hb & hb' & eb & eA).
      pose proof (rr := whred_zip (fProj pr :: l2') (whred_inst w' hs' (hirr _ _ _ w' hs') rv')).
      apply (Qexp _ _ _ rr).
      destruct (term_whnf_red pk hb) as (v0 & r0 & wv0).
      destruct (whred_first_step r0 wv0 (data_proj_not_whnf hd)) as [t1 st].
      pose proof (hb1 := deep_normal_reduct gaps (whred1_typing gaps hHead
        (deep_normal_typing _ _ _ _ _ _ hb).2 st) (whred1_whred st) hb).
      change (zip s.[σ] (fProj pr :: l)) with (zip (tProj pr s).[σ] l).
      apply (Qstep _ _ _ (whred1_zip l (data_proj_step σ hd st))).
      change (zip v'.[σ'] (fProj pr :: l2')) with (zip (tProj pr v').[σ'] l2').
      apply clos_rel_zip; [|exact hl2].
      exact (cr_clos Σ Δ Δ' Ξ Ξ' _ _ σ σ' el
        (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ pk pk' hb1 hb' eb eA) hs hs' hr).
Qed.

(** An instance of a relevant term source. The source reduces to a weak-head
    normal form; a step of the source is a step of the instance, unless the
    substitution absorbs it. At its weak-head normal form, an applied
    abstraction takes its beta step, an applied variable hands over
    ([analysis_whne_term]), and the other formers are canonical leaves. The
    function fragment: the neutral weak-head normal forms of the source are
    applied variables. *)
Lemma analysis_term_red {j} (r : normal_derivation Σ j) :
  forall Ξ g v, j = nj_red Ξ g v -> whnf Σ Ξ v ->
  forall Ξ' g' σ σ' n n' G G' nG nG' srt srt',
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ g n G nG srt -> deep_normal Σ Ξ' g' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  spine_prop (Σ := Σ) P Δ Δ' g.[σ] g'.[σ'].
Proof.
  induction r; intros Ξ0 g0 v0 ej hv; try discriminate ej; noconf ej;
    intros Ξ' g' σ σ' n n' G G' nG nG' srt srt' p p' h h' e eG el hs hs' hr hent
      l l' hl hyp.
  2:{ (* The source steps. *)
    pose proof (deep_normal_reduct gaps (whred1_typing gaps hHead
      (deep_normal_typing _ _ _ _ _ _ h).2 r1) (whred1_whred r1) h) as h1.
    destruct (whred1_inst w hs (hirr _ _ _ w hs) r1) as [st|eq].
    - apply (Qstep _ _ _ (whred1_zip l st)). apply clos_rel_zip; [|exact hl].
      exact (cr_clos Σ Δ Δ' Γ Ξ' _ _ σ σ' el
        (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h1 h' e eG) hs hs' hr).
    - rw eq in hyp |- *.
      exact (IHr2 _ _ _ eq_refl hv Ξ' g' σ σ' _ _ _ _ _ _ _ _ p p' h1 h' e eG el
        hs hs' hr hent l l' hl hyp). }
  (* The source is weak-head normal. *)
  pose proof (hnf := nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h h' e eG).
  unfold whnf in hv. inversion hv; subst.
  - match goal with X : normal_derivation _ (nj_whne _ t) |- _ =>
      destruct (atom_head t) eqn:ha;
      [exact (analysis_whne_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ X ha p p' h h' e eG el hs hs' hr
        (fun y _ => hent y) l' hl hyp)
      |exact (Qstuck _ _ _ _ _ _ _ _ X ha hnf el hs hs' hr hent hl hyp)] end.
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_sort l s) hnf el hs hs' hr hl hyp).
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_prod l na A B) hnf el hs hs' hr hl hyp).
  - (* An abstraction: the step is the beta step, and the body is the
       eta-body of the source after its own beta step. *)
    destruct hl as [|fr fr' l l' hfr hl].
    1: exact (Qcanon _ _ _ _ _ _ _ _ (can_lam [] na A t0 eq_refl) hnf el hs hs' hr All2_nil hyp).
    destruct hfr as [a a' ca|pr].
    2:{ (* an abstraction is not projected *)
      exfalso. destruct hyp as [hrig _]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
      destruct (typing_zip_head hT) as [A1 hA1].
      destruct (PCUICIotaTyping.inversion_Proj hA1) as (u0 & md & id & cd & pd & args0 & _ & hc & _).
      exact (lambda_not_in_inductive hInj gaps htel hc). }
    + destruct (lambda_term_prod p h) as (na1 & D & C & rG).
      destruct (absorb_data p p' h h' e eG rG hs hs' hyp)
        as (na' & D' & C' & nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC & hs1 & hs1').
      assert (stb : whred1 Σ (Γ,, vass na1 D) (tApp (lift0 1 (tLambda na A t0)) (tRel 0)) t0).
      { cbn. pose proof (dn_beta Σ (Γ,, vass na1 D) na (lift 1 0 A) (lift 1 1 t0) (tRel 0)) as st.
        rw lift_subst_rel0 in st. exact st. }
      pose proof (deep_normal_reduct gaps (whred1_typing gaps hHead
        (deep_normal_typing _ _ _ _ _ _ hb).2 stb) (whred1_whred stb) hb) as hb1.
      pose proof (whred1_zip l (dn_beta Σ Δ na A.[σ] t0.[up 1 σ] a)) as st.
      rw beta_inst in st.
      apply (Qstep _ _ _ st).
      change (zip g'.[σ'] (fApp a' :: l')) with (zip (tApp g'.[σ'] a') l').
      rw (absorb_inst g' σ' a'). apply clos_rel_zip; [|exact hl].
      refine (cr_clos Σ Δ Δ' (Γ,, vass na1 D) (Ξ',, vass na' D') _ _ _ _ _
        (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p2 p2' hb1 hb' eb eC) hs1 hs1'
        (clos_sub_cons ca hr)).
      cbn. now rw el.
  - exact (analysis_data_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ds_ind i u args) p p' h h' e eG
      el hs hs' hr l' hl hyp).
  - exact (analysis_data_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ds_construct i k u args) p p' h h' e eG
      el hs hs' hr l' hl hyp).
  - exact (analysis_data_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ds_cofix mfix idx args) p p' h h' e eG
      el hs hs' hr l' hl hyp).
Qed.

(** An instance of a type source, as for terms. *)
Lemma analysis_type_red {j} (r : normal_derivation Σ j) :
  forall Ξ g v, j = nj_red Ξ g v -> whnf Σ Ξ v ->
  forall Ξ' g' σ σ' n n' srt srt',
  deep_type Σ Ξ g n srt -> deep_type Σ Ξ' g' n' srt' ->
  normal_form_eqb Σ n n' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  spine_prop (Σ := Σ) P Δ Δ' g.[σ] g'.[σ'].
Proof.
  induction r; intros Ξ0 g0 v0 ej hv; try discriminate ej; noconf ej;
    intros Ξ' g' σ σ' n n' srt srt' h h' e el hs hs' hr hent l l' hl hyp.
  2:{ pose proof (deep_type_reduct gaps (whred1_typing gaps hHead
        (deep_type_typing _ _ _ _ _ h) r1) (whred1_whred r1) h) as h1.
    destruct (whred1_inst w hs (hirr _ _ _ w hs) r1) as [st|eq].
    - apply (Qstep _ _ _ (whred1_zip l st)). apply clos_rel_zip; [|exact hl].
      exact (cr_clos Σ Δ Δ' Γ Ξ' _ _ σ σ' el (nfr_type Σ _ _ _ _ _ _ _ _ h1 h' e) hs hs' hr).
    - rw eq in hyp |- *.
      exact (IHr2 _ _ _ eq_refl hv Ξ' g' σ σ' _ _ _ _ h1 h' e el hs hs' hr hent
        l l' hl hyp). }
  pose proof (hnf := nfr_type Σ _ _ _ _ _ _ _ _ h h' e).
  (* A weak-head normal type that is an applied variable or an abstraction
     can only have been normalized as a neutral. *)
  assert (tyw : atom_head t = true \/ (exists na A b, t = tLambda na A b) ->
    ∑ A0 s0, normal_derivation Σ (nj_neutral Γ t n A0 s0)).
  { intros hy. pose proof h as h0. unfold deep_type in h0. inversion h0; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with r : normal_derivation _ (nj_red _ t ?u),
      v : normal_derivation _ (nj_whnf _ ?u) |- _ =>
      pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) hv) as ee; subst u end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
    4: now eexists _, _.
    all: exfalso; destruct hy as [hy|(na0 & A0 & b0 & hy)];
      first [discriminate hy|rw atom_head_mkApps in hy; discriminate hy|solve_discr]. }
  unfold whnf in hv. inversion hv; subst.
  - match goal with X : normal_derivation _ (nj_whne _ t) |- _ => rename X into hwne end.
    destruct (atom_head t) eqn:ha;
      [|exact (Qstuck _ _ _ _ _ _ _ _ hwne ha hnf el hs hs' hr hent hl hyp)].
    destruct (tyw (or_introl eq_refl)) as (A0 & s0 & hn).
    destruct hyp as [hrig [AT' hT']].
    pose proof (neutral_atom hn _ _ _ _ _ eq_refl ha) as ean.
    destruct (type_neutral_red h' (nf_atom_eqb e ean)) as (v & A1 & s1 & rv & hv1).
    pose proof (whred_zip l' (whred_inst w' hs' (hirr _ _ _ w' hs') rv)) as rr.
    pose proof (sim_neutral P w w' hirr Qconst hn _ _ _ _ _ eq_refl ean _ _ _ _ _ hv1 e
      σ σ' el hs hs' hr (fun y _ => hent y)) as sm.
    apply (Qexp _ _ _ rr). exact (sm l l' hl (hrig, (AT'; whred_typing hT' rr))).
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_sort l s) hnf el hs hs' hr hl hyp).
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_prod l na A B) hnf el hs hs' hr hl hyp).
  - exfalso.
    destruct (tyw (or_intror (ex_intro _ na (ex_intro _ A (ex_intro _ t0 eq_refl)))))
      as (A0 & s0 & hn).
    pose proof (normal_derivation_neutral_whne hn) as hw0. cbn in hw0. inversion hw0.
    all: solve_discr.
  - exact (Qdata_type _ _ _ _ _ _ _ _ _ _ _ _ (ds_ind i u args) h h' e el hs hs' hr hl hyp).
  - exact (Qdata_type _ _ _ _ _ _ _ _ _ _ _ _ (ds_construct i k u args) h h' e el hs hs' hr hl hyp).
  - exact (Qdata_type _ _ _ _ _ _ _ _ _ _ _ _ (ds_cofix mfix idx args) h h' e el hs hs' hr hl hyp).
Qed.

(** By induction on the closure of the head. The two contexts of the
    relation are those of the section, which the motive records: the
    congruences for a match and for a fixpoint relate terms under binders,
    and nothing is asked of the relation there. *)
Theorem analysis {F F'} : clos_rel Σ Δ Δ' F F' -> spine_prop (Σ := Σ) P Δ Δ' F F'.
Proof.
  intro h0.
  assert (gen : forall Δ0 Δ0' F0 F0', clos_rel Σ Δ0 Δ0' F0 F0' ->
    Δ0 = Δ -> Δ0' = Δ' -> spine_prop (Σ := Σ) P Δ Δ' F0 F0').
  { refine (clos_rel_mut Σ
      (fun Δ0 Δ0' F0 F0' (_ : clos_rel Σ Δ0 Δ0' F0 F0') =>
        Δ0 = Δ -> Δ0' = Δ' -> spine_prop (Σ := Σ) P Δ Δ' F0 F0')
      (fun _ _ _ _ (_ : clos_list _ _ _ _ _) => unit)
      (fun _ _ _ _ _ _ (_ : clos_brs _ _ _ _ _ _ _) => unit)
      (fun _ _ _ _ _ _ (_ : clos_mfix _ _ _ _ _ _ _) => unit)
      _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros Δ0 Δ0' i -> ->. exact (Qrel i).
    - (* an instance of a source *)
      intros Δ0 Δ0' Ξ Ξ' g g' σ σ' el hn hs hs' hr IH0 -> ->.
      pose proof (IH := fun x => IH0 x eq_refl eq_refl).
      destruct hn as [A A' n n' nA nA' s s' p p' h h' e eA|n n' s s' h h' e].
      + destruct (term_whnf_red p h) as (v & r & hv).
        exact (analysis_term_red r _ _ _ eq_refl hv _ _ _ _ _ _ _ _ _ _ _ _
          p p' h h' e eA el hs hs' hr IH).
      + destruct (type_whnf_red h) as (v & r & hv).
        exact (analysis_type_red r _ _ _ eq_refl hv _ _ _ _ _ _ _ _
          h h' e el hs hs' hr IH).
    - (* an application: the argument joins the spine *)
      intros Δ0 Δ0' f f' a a' hf IHf ha IHa -> ->.
      intros l l' hl.
      exact (IHf eq_refl eq_refl (fApp a :: l) (fApp a' :: l')
        (All2_cons (fr_app _ _ _ _ ha) hl)).
    - (* a projection joins the stack too *)
      intros Δ0 Δ0' pr c c' hc IHc -> ->. intros l l' hl.
      exact (IHc eq_refl eq_refl (fProj pr :: l) (fProj pr :: l')
        (All2_cons (fr_proj _ _ _) hl)).
    - (* a proof is not the head of a relevant term *)
      intros Δ0 Δ0' q q' hq hq' -> ->. intros l l' hl [hrig _]. exfalso.
      destruct (rigid_typing hrig) as [AT hT].
      exact (rigid_not_proof hInj gaps htel hrig (proof_zip hInj gaps htel hpp hq hT)).
    - (* a match *)
      intros Δ0 Δ0' ci p p' c c' brs brs' ht ht' hpars _ hinds _ eu ernames wp wp' hret _
        hscr IHscr hbrs _ -> ->.
      intros l l' hl.
      exact (Qcase ci p p' c c' brs brs' l l'
        (cr_case Σ Δ Δ' ci p p' c c' brs brs' ht ht' hpars hinds eu ernames wp wp' hret hscr hbrs)
        (fun c1 X h =>
          cr_case Σ Δ Δ' ci p p' c1 X brs brs' ht ht' hpars hinds eu ernames wp wp' hret h hbrs)
        (IHscr eq_refl eq_refl) hl).
    - (* a fixpoint *)
      intros Δ0 Δ0' mfix mfix' idx hm _ -> ->. intros l l' hl.
      exact (Qfix mfix mfix' idx l l' (cr_fix Σ Δ Δ' mfix mfix' idx hm) hl).
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt. }
  exact (gen _ _ _ _ h0 eq_refl eq_refl).
Qed.

End Analysis.

(** * The one-step simulation *)

Definition sim_concl (T T' : term) : Type :=
  forall T1, whred1 Σ Δ T T1 -> ∑ T1', whred Σ Δ' T' T1' × clos_rel Σ Δ Δ' T1 T1'.

Lemma zip_snoc t π f : zip t (π ++ [f]) = zip1 (zip t π) f.
Proof using Type. unfold zip. now rw fold_left_app. Qed.

(** A neutral constant under a stack is neutral. *)
Lemma whne_atom_zip {Γ f} π : whne Σ Γ f -> atom_head f = true -> whne Σ Γ (zip f π).
Proof using Type.
  revert f. induction π as [|fr π IH]; intros f hf ha; [exact hf|]. cbn. apply IH.
  - destruct fr as [a|pr]; [apply dn_whne_app; [exact hf|exact (atom_head_not_fix ha)]
                           |now apply dn_whne_proj].
  - now destruct fr.
Qed.

(** A step of a variable under a stack is the unfolding of a local
    definition. *)
Lemma whred1_zip_rel_inv {Γ i π T} :
  whred1 Σ Γ (zip (tRel i) π) T -> ∑ b, option_map decl_body (nth_error Γ i) = Some (Some b).
Proof using Type.
  revert T. induction π as [|fr π IH] using rev_ind; intros T h.
  - cbn in h. unfold whred1 in h. inversion h; subst; try solve [solve_discr]. now eexists.
  - rw zip_snoc in h. destruct fr as [a|pr]; cbn in h.
    + destruct (deep_whred1_tApp_inv h)
        as [[(na & A & b & e)|(mfix & idx & args & narg & fn & e & _)]|[f' h']].
      * apply (f_equal atom_head) in e. rw atom_head_zip in e. discriminate e.
      * apply (f_equal atom_head) in e. rw atom_head_zip atom_head_mkApps in e. discriminate e.
      * exact (IH _ h').
    + unfold whred1 in h. inversion h; subst.
      all: try match goal with e : mkApps _ _ = zip _ _ |- _ =>
        apply (f_equal atom_head) in e; rw atom_head_zip atom_head_mkApps in e; discriminate e end.
      all: try match goal with e : zip _ _ = mkApps _ _ |- _ =>
        apply (f_equal atom_head) in e; rw atom_head_zip atom_head_mkApps in e; discriminate e end.
      eapply IH. eassumption.
Qed.

(** The head of a stack is a match. *)
Fixpoint case_headed (t : term) : bool :=
  match t with
  | tCase _ _ _ _ => true
  | tApp f _ => case_headed f
  | tProj _ c => case_headed c
  | _ => false
  end.

Lemma atom_head_not_case {t} : atom_head t = true -> case_headed t = false.
Proof using Type. induction t; cbn; try discriminate; try reflexivity; auto. Qed.

Lemma mkApps_fix_not_app {mfix idx args f a} :
  isFixApp f = false -> mkApps (tFix mfix idx) args = tApp f a -> False.
Proof using Type.
  intros e0 e. apply (f_equal isFixApp) in e.
  unfold isFixApp in e, e0. rw head_mkApps in e. cbn in e. rw head_tapp in e. congruence.
Qed.

Lemma case_headed_not_fix {t} : case_headed t = true -> isFixApp t = false.
Proof using Type.
  unfold isFixApp. induction t; cbn; try discriminate; try reflexivity.
  intro e. rw head_tapp. exact (IHt1 e).
Qed.

(** A neutral may also be headed by a stuck fixpoint, which is neither an
    atom nor a match. The three predicates traverse the same spines of
    applications and projections and are pairwise exclusive. *)
Fixpoint fix_headed (t : term) : bool :=
  match t with
  | tFix _ _ => true
  | tApp f _ => fix_headed f
  | tProj _ c => fix_headed c
  | _ => false
  end.

Lemma fix_headed_mkApps t l : fix_headed (mkApps t l) = fix_headed t.
Proof using Type.
  revert t. induction l as [|a l IH]; intro t; [reflexivity|]. cbn. now rw IH.
Qed.

Lemma atom_head_not_fix_headed {t} : atom_head t = true -> fix_headed t = false.
Proof using Type. induction t; cbn; try discriminate; try reflexivity; auto. Qed.

Lemma case_headed_not_fix_headed {t} : case_headed t = true -> fix_headed t = false.
Proof using Type. induction t; cbn; try discriminate; try reflexivity; auto. Qed.

Lemma fix_headed_not_atom {t} : fix_headed t = true -> atom_head t = false.
Proof using Type. induction t; cbn; try discriminate; try reflexivity; auto. Qed.

Lemma fix_headed_not_case {t} : fix_headed t = true -> case_headed t = false.
Proof using Type. induction t; cbn; try discriminate; try reflexivity; auto. Qed.

Lemma case_headed_mkApps t l : case_headed (mkApps t l) = case_headed t.
Proof using Type.
  revert t. induction l as [|a l IH]; intro t; [reflexivity|]. cbn. now rw IH.
Qed.

Lemma case_headed_zip t π : case_headed (zip t π) = case_headed t.
Proof using Type.
  revert t. induction π as [|fr π IH]; intro t; [reflexivity|].
  cbn. rw IH. now destruct fr.
Qed.

(** A step of an application or of a projection whose head is a match is a
    step of that head. *)
Lemma whred1_tApp_case_cong {Γ f a v} :
  whred1 Σ Γ (tApp f a) v -> case_headed f = true -> ∑ f', whred1 Σ Γ f f' × (v = tApp f' a).
Proof using Type.
  unfold whred1. intros h hc. inversion h; subst.
  all: first
    [ solve [exfalso; rw case_headed_mkApps in hc; cbn in hc; discriminate hc]
    | solve [exfalso; cbn in hc; discriminate hc]
    | solve [eexists; split; [eassumption|reflexivity]] ].
Qed.

Lemma whred1_tProj_case_cong {Γ pr c v} :
  whred1 Σ Γ (tProj pr c) v -> case_headed c = true -> ∑ c', whred1 Σ Γ c c' × (v = tProj pr c').
Proof using Type.
  unfold whred1. intros h hc. inversion h; subst.
  all: first
    [ solve [exfalso; rw case_headed_mkApps in hc; cbn in hc; discriminate hc]
    | solve [exfalso; cbn in hc; discriminate hc]
    | solve [eexists; split; [eassumption|reflexivity]] ].
Qed.

(** A step of a match under a stack is a step of the match. *)
Lemma whred1_zip_case_inv {Γ ci p c brs π T} :
  whred1 Σ Γ (zip (tCase ci p c brs) π) T ->
  ∑ T0, whred1 Σ Γ (tCase ci p c brs) T0 × (T = zip T0 π).
Proof using Type.
  revert T. induction π as [|fr π IH] using rev_ind; intros T h.
  - cbn in h. exists T. split; [exact h|reflexivity].
  - rw zip_snoc in h. destruct fr as [a|pr]; cbn in h.
    + destruct (whred1_tApp_case_cong h ltac:(rw case_headed_zip; reflexivity))
        as (f' & h' & ->).
      destruct (IH _ h') as (T0 & h0 & ->). exists T0. split; [exact h0|].
      rw zip_snoc. reflexivity.
    + destruct (whred1_tProj_case_cong h ltac:(rw case_headed_zip; reflexivity))
        as (c'' & h' & ->).
      destruct (IH _ h') as (T0 & h0 & ->). exists T0. split; [exact h0|].
      rw zip_snoc. reflexivity.
Qed.

(** The three ways a match fires: an iota, the unfolding of a cofixpoint,
    or the irrelevant-match step. *)
Definition case_fires (Γ : context) ci (p : predicate term) (c : term)
    (brs : list (branch term)) (T : term) : Type :=
    (∑ k u args br indices Tm, (c = mkApps (tConstruct ci.(ci_ind) k u) args) ×
     (nth_error brs k = Some br) ×
     typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ×
     typing Σ Γ (tCase ci p c brs) Tm ×
     (inductive_relevance Σ ci.(ci_ind) = Some Relevant) ×
     (#|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat) ×
     (T = iota_red ci.(ci_npar) p args br))
  + (∑ mfix idx args narg fn Tm, (c = mkApps (tCoFix mfix idx) args) ×
     typing Σ Γ c Tm × (inductive_relevance Σ ci.(ci_ind) = Some Relevant) ×
     (unfold_cofix mfix idx = Some (narg, fn)) ×
     (T = tCase ci p (mkApps fn args) brs))
  + (∑ d : irrelevant_case_data Σ Γ ci p c brs, ∑ nl nr,
     normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ×
     normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ×
     (normal_form_eqb Σ nl nr = true) × (T = ic_reduct d)).

(** A step of a match is a step of its scrutinee, or the match fires. *)
Lemma whred1_tCase_inv {Γ ci p c brs T} :
  whred1 Σ Γ (tCase ci p c brs) T ->
  (∑ c1 Tc, typing Σ Γ c Tc × (inductive_relevance Σ ci.(ci_ind) = Some Relevant) ×
     whred1 Σ Γ c c1 × (T = tCase ci p c1 brs))
  + case_fires Γ ci p c brs T.
Proof using Type.
  unfold whred1. intro h. inversion h; subst.
  - right; left; left. eexists _, _, _, _, _, _.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|reflexivity].
  - right; right. eexists _, _, _. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|reflexivity].
  - right; left; right. eexists _, _, _, _, _, _. split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|reflexivity].
  - left. eexists _, _. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|reflexivity].
Qed.

(** The simulation for an instance of a stuck source whose head is neither a
    variable nor a constant. It is true and not yet proved: a match or a
    fixpoint stuck on a variable steps inside its principal argument or fires
    once the entry is a constructor (milestone D). *)
Definition SimStuckObligation : Type :=
  forall Ξ Ξ' v g' σ σ' l l', whne Σ Ξ v -> atom_head v = false ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) (fun T T' => sim_hyp T T' -> sim_concl T T') Δ Δ' (σ y) (σ' y)) ->
  All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
  sim_hyp (zip v.[σ] l) (zip g'.[σ'] l') -> sim_concl (zip v.[σ] l) (zip g'.[σ'] l').

(** The simulation for a match and for a fixpoint that are congruences of
    the relation. They are true and not yet proved: a stuck match steps
    inside its scrutinee, which the simulation of the scrutinee follows, or
    fires once the scrutinee is a constructor, which needs the presentation
    of the scrutinee (milestone D). *)
(** The scrutinee of a relevant match is at a rigid type: an inductive type
    that is not a record, since typing forbids a match on a record
    ([case_side_conditions] carries [no_projs]), and whose sort is not a
    proposition, since the inductive is relevant. *)
Lemma scrutinee_rigid {Γ ci p c brs A} :
  typing Σ Γ (tCase ci p c brs) A -> inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  rigid_at (Σ := Σ) Γ c.
Proof using wfΣ norm hInj gaps htel.
  intros ht hrel.
  destruct (PCUICIotaTyping.inversion_Case ht)
    as (indices & ps & mdecl & idecl & hdi & hret & hc & hside & hbrs & _).
  destruct hside.
  destruct (PCUICValidityFull.validity_sort_full hc) as [s0 hA0].
  assert (herel : idecl.(ind_relevance) = Relevant).
  { rw /inductive_relevance
      (PCUICAst.declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hdi)) in hrel.
    cbn in hrel. now injection hrel as <-. }
  exists (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)), s0.
  split; [exact hc|]. split; [exact hA0|]. split.
  - rw (ind_sort_prop hInj gaps hdi hA0).
    destruct (on_declared_inductive hdi) as [_ oib].
    pose proof (hcompat := ind_relevance_compat oib). rw herel in hcompat.
    destruct (ind_sort idecl); cbn in hcompat |- *; try reflexivity. discriminate hcompat.
  - split.
    + intros na D C r.
      pose proof (deep_whnf_unique_det (whred_refl (Σ := Σ)) (dn_whnf_ind Σ Γ _ _ _) r
        (dn_whnf_prod Σ Γ na D C)) as e. solve_discr.
    + intros i u args md id r hd.
      pose proof (deep_whnf_unique_det (whred_refl (Σ := Σ)) (dn_whnf_ind Σ Γ _ _ _) r
        (dn_whnf_ind Σ Γ i u args)) as e.
      apply (f_equal head) in e. rw !head_mkApps in e. cbn in e. injection e as <- _.
      destruct (declared_inductive_uniq hdi hd) as [_ <-]. assumption.
Qed.

(** Reduction in the scrutinee of a relevant match. *)
Lemma whred_case_c {Γ ci p brs c c1 T} :
  typing Σ Γ c T -> inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  whred Σ Γ c c1 -> whred Σ Γ (tCase ci p c brs) (tCase ci p c1 brs).
Proof using wfΣ gaps hHead.
  intros ht hrel r. unfold whred in r. remember (nj_red Γ c c1) as j eqn:ej.
  revert c c1 ej ht. induction r; intros c0 c1 ej ht; noconf ej; [apply dn_red_refl|].
  match goal with st : normal_derivation _ (nj_step _ _ _),
    IH : forall c c1, nj_red _ _ _ = nj_red _ c c1 -> _ |- _ =>
    eapply dn_red_step; [exact (dn_case Σ Γ ci p _ _ brs _ ht hrel st)|
      exact (IH _ _ eq_refl (whred1_typing gaps hHead ht st))] end.
Qed.

(** What is left of the simulation of a match once the step inside the
    scrutinee is accounted for: an iota, the unfolding of a cofixpoint, or
    the irrelevant-match step. All three fire, so they need the scrutinee's
    weak-head normal form on the right, which is the presentation. *)
Definition SimCaseFireObligation : Type :=
  forall ci p p' c c' brs brs' l l',
    clos_rel Σ Δ Δ' (tCase ci p c brs) (tCase ci p' c' brs') ->
    All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
    sim_hyp (zip (tCase ci p c brs) l) (zip (tCase ci p' c' brs') l') ->
    forall T0, case_fires Δ ci p c brs T0 ->
    ∑ X, whred Σ Δ' (zip (tCase ci p' c' brs') l') X × clos_rel Σ Δ Δ' (zip T0 l) X.

Definition SimCaseObligation : Type :=
  forall ci p p' c c' brs brs' l l',
    clos_rel Σ Δ Δ' (tCase ci p c brs) (tCase ci p' c' brs') ->
    (forall c1 X, clos_rel Σ Δ Δ' c1 X ->
      clos_rel Σ Δ Δ' (tCase ci p c1 brs) (tCase ci p' X brs')) ->
    spine_prop (Σ := Σ) (fun T T' => sim_hyp T T' -> sim_concl T T') Δ Δ' c c' ->
    All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
    sim_hyp (zip (tCase ci p c brs) l) (zip (tCase ci p' c' brs') l') ->
    sim_concl (zip (tCase ci p c brs) l) (zip (tCase ci p' c' brs') l').

(** The simulation of a match: a step inside the scrutinee is followed by
    the scrutinee's own simulation, and the relation is rebuilt by the
    congruence; the rest is the firing obligation. *)
Theorem sim_case_of_fire (hfire : SimCaseFireObligation) : SimCaseObligation.
Proof using wfΣ norm hInj gaps htel hHead.
  intros ci p p' c c' brs brs' l l' hc hrebuild hIH hl hyp T1 st.
  destruct (whred1_zip_case_inv st) as (T0 & st0 & ->).
  destruct (whred1_tCase_inv st0) as [(c1 & Tc & htc & hrel & stc & ->)|hfires].
  2: exact (hfire ci p p' c c' brs brs' l l' hc hl hyp T0 hfires).
  destruct hyp as [hrig [AT' hT']].
  destruct (rigid_typing hrig) as [AT hT].
  destruct (typing_zip_head hT) as [A1 hA1].
  destruct (typing_zip_head hT') as [A1' hA1'].
  destruct (PCUICIotaTyping.inversion_Case hA1')
    as (indices' & ps' & md' & id' & _ & _ & hc'ty & _ & _ & _).
  destruct (hIH [] [] All2_nil (scrutinee_rigid hA1 hrel, (_; hc'ty)) c1 stc)
    as (X & rX & hcX).
  exists (zip (tCase ci p' X brs') l'). split.
  - apply whred_zip. exact (whred_case_c hc'ty hrel rX).
  - exact (clos_rel_zip (hrebuild c1 X hcX) hl).
Qed.

Definition SimFixObligation : Type :=
  forall mfix mfix' idx l l',
    clos_rel Σ Δ Δ' (tFix mfix idx) (tFix mfix' idx) ->
    All2 (frame_rel (Σ := Σ) Δ Δ') l l' ->
    sim_hyp (zip (tFix mfix idx) l) (zip (tFix mfix' idx) l') ->
    sim_concl (zip (tFix mfix idx) l) (zip (tFix mfix' idx) l').

Context (hcase_fire : SimCaseFireObligation).
Context (hfix : SimFixObligation).
Context (hstuck : SimStuckObligation).

(** Local definitions of the two contexts are related. *)
Context (hctx : forall i b, option_map decl_body (nth_error Δ i) = Some (Some b) ->
  ∑ b', (option_map decl_body (nth_error Δ' i) = Some (Some b')) ×
    clos_rel Σ Δ Δ' (lift0 (S i) b) (lift0 (S i) b')).

Theorem sim {F F'} : clos_rel Σ Δ Δ' F F' ->
  spine_prop (Σ := Σ) (fun T T' => sim_hyp T T' -> sim_concl T T') Δ Δ' F F'.
Proof using wfΣ norm hInj gaps htel hHead hirr hpp w w' hcase_fire hfix hstuck hctx.
  apply (analysis sim_concl).
  - intros T T' T1' r q T1 hw. destruct (q T1 hw) as (X & r1 & c).
    exists X. exact (whred_trans r r1, c).
  - intros T T1 T' st hc T2 hw. rw (deep_whred1_det hw st).
    exists T'. exact (whred_refl, hc).
  - (* canonical sources do not step; under a frame they are ill-typed *)
    intros Ξ Ξ' v g' σ σ' l l' hcan _ _ _ _ _ _ [hrig _] T1 hw. exfalso.
    destruct (rigid_typing hrig) as [AT hT].
    destruct hcan as [s|na A B|na A b ->].
    + destruct l as [|[a|pr] l0]; cbn in hw, hT.
      * exact (deep_whred1_tSort hw).
      * destruct (typing_zip_head hT) as [A1 hA1].
        destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
        exact (sort_not_fun hInj gaps htel hf).
      * destruct (typing_zip_head hT) as [A1 hA1].
        destruct (PCUICIotaTyping.inversion_Proj hA1) as (u0 & md & id & cd & pd & args0 & _ & hc & _).
        exact (sort_not_in_inductive hInj gaps htel hc).
    + destruct l as [|[a|pr] l0]; cbn in hw, hT.
      * exact (deep_whred1_tProd hw).
      * destruct (typing_zip_head hT) as [A1 hA1].
        destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
        exact (prod_not_fun hInj gaps htel hf).
      * destruct (typing_zip_head hT) as [A1 hA1].
        destruct (PCUICIotaTyping.inversion_Proj hA1) as (u0 & md & id & cd & pd & args0 & _ & hc & _).
        exact (prod_not_in_inductive hInj gaps htel hc).
    + cbn in hw. exact (deep_whred1_tLambda hw).
  - (* data does not step; applied at a type that is not a product it is ill-typed *)
    intros Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt' hd p _ h _ _ _ hnpG hnproj _ hs _ _ _
      [hrig _] T1 hw.
    exfalso. destruct l as [|[a|pr] l0].
    + cbn in hw. destruct hd as [i u args|i k u args|mfix idx args]; rw inst_mkApps in hw; cbn in hw.
      * exact (deep_whred1_tInd hw).
      * exact (deep_whred1_tConstruct hw).
      * exact (deep_whred1_tCoFix hw).
    + destruct (rigid_typing hrig) as [AT hT].
      pose proof (hti := type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2).
      destruct (data_term_inv hd p h hnpG) as [_ [[S rG]|(i & u & args & rG)]];
        pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
      * cbn in rGi. refine (nonprod_not_applied hInj gaps htel hti rGi (dn_whnf_sort Σ Δ S) _ hT).
        intros; discriminate.
      * rw inst_mkApps in rGi. cbn in rGi.
        refine (nonprod_not_applied hInj gaps htel hti rGi (dn_whnf_ind Σ Δ _ _ _) _ hT).
        intros na D C e0. solve_discr.
    + exact (hnproj _ _ eq_refl).
  - (* an inductive type does not step, and is not under a frame *)
    intros Ξ Ξ' v g' σ σ' l l' n n' srt srt' hd h _ _ _ hs _ _ _ [hrig _] T1 hw.
    exfalso. pose proof (hti := type_inst w hs (deep_type_typing _ _ _ _ _ h)). cbn in hti.
    destruct l as [|[a|pr] l0].
    + cbn in hw. destruct hd as [i u args|i k u args|mfix idx args]; rw inst_mkApps in hw; cbn in hw.
      * exact (deep_whred1_tInd hw).
      * exact (deep_whred1_tConstruct hw).
      * exact (deep_whred1_tCoFix hw).
    + destruct (rigid_typing hrig) as [AT hT].
      refine (nonprod_not_applied hInj gaps htel hti whred_refl (dn_whnf_sort Σ Δ srt) _ hT).
      intros; discriminate.
    + destruct (rigid_typing hrig) as [AT hT].
      refine (sortlike_not_projected hInj gaps htel hti _ hT). left. now eexists.
  - (* a variable of the context unfolds its definition *)
    intros i l l' hl _ T1 hw.
    destruct (whred1_zip_rel_inv hw) as [b eb].
    destruct (hctx i b eb) as (b' & eb' & hb).
    pose proof (deep_whred1_det hw (whred1_zip l (dn_rel Σ Δ i b eb))) as ->.
    exists (zip (lift0 (S i) b') l'). split.
    + exact (whred1_whred (whred1_zip l' (dn_rel Σ Δ' i b' eb'))).
    + exact (clos_rel_zip hb hl).
  - (* a neutral constant under a stack does not step *)
    intros c u u' decl l l' hd hb _ _ _ T1 hw. exfalso.
    exact (deep_whne_nostep_det (whne_atom_zip l (dn_whne_const Σ Δ c u decl hd hb) eq_refl) hw).
  - exact (sim_case_of_fire hcase_fire).
  - exact hfix.
  - exact hstuck.
Qed.

(** What is known of the two terms is preserved by reduction. *)
Lemma sim_hyp_red {T T1 T' T1'} :
  sim_hyp T T' -> whred1 Σ Δ T T1 -> whred Σ Δ' T' T1' -> sim_hyp T1 T1'.
Proof using wfΣ gaps hHead.
  intros [(A & s & hA & hs & p & hn & hr) [A' hT']] st r. split.
  - exists A, s. exact (whred1_typing gaps hHead hA st, (hs, (p, (hn, hr)))).
  - exists A'. exact (whred_typing hT' r).
Qed.

(** The simulation along a reduction. *)
Lemma sim_red {j} (r : normal_derivation Σ j) :
  forall T W, j = nj_red Δ T W -> forall T', clos_rel Σ Δ Δ' T T' -> sim_hyp T T' ->
  ∑ T1', whred Σ Δ' T' T1' × clos_rel Σ Δ Δ' W T1' × sim_hyp W T1'.
Proof using wfΣ norm hInj gaps htel hHead hirr hpp w w' hcase_fire hfix hstuck hctx.
  induction r; intros T0 W0 ej; try discriminate ej; noconf ej; intros T' hc hyp.
  - exists T'. exact (whred_refl, (hc, hyp)).
  - destruct (sim hc [] [] All2_nil hyp _ r1) as (T1' & rr & hc1).
    destruct (IHr2 _ _ eq_refl T1' hc1 (sim_hyp_red hyp r1 rr)) as (T2' & rr2 & hc2 & hyp2).
    exists T2'. exact (whred_trans rr rr2, (hc2, hyp2)).
Qed.

End SimTerm.
