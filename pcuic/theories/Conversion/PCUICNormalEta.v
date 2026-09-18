(* Distributed under the terms of the MIT license. *)
(** The eta-body of a source at a product type.

   A relevant term at a product type has an eta-long normal form whose body
   is the normal form of the term applied to the bound variable. So such a
   source absorbs an argument: [tApp g.[σ] a] is the instance
   [(tApp (lift0 1 g) (tRel 0)).[a ⋅ σ]] of a source whose normal form is
   that body ([COMPLETENESS_PLAN.md], section 3.2, granularity forced by
   eta). The derivation stores the body for the weak-head normal form of the
   term; it is expanded along the lifted reduction. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec PCUICWeakeningTyp
  PCUICCumulTypingCore PCUICConvStatements.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalReduction PCUICNormalDet PCUICNormalSound PCUICNormalRename
  PCUICNormalTransport PCUICNormalFormEquality PCUICNormalInst PCUICNormalClosure.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (boundary : CumulTypingStatement Σ).

(** Reduction in the function position. *)
Lemma whred_app {Γ f f'} a : whred Σ Γ f f' -> whred Σ Γ (tApp f a) (tApp f' a).
Proof using Type.
  unfold whred. intro h. remember (nj_red Γ f f') as j eqn:ej. revert f f' ej.
  induction h; intros f0 f0' ej; noconf ej.
  - apply dn_red_refl.
  - eapply dn_red_step; [exact (dn_app Σ Γ _ _ a h1)|exact (IHh2 _ _ eq_refl)].
Qed.

Lemma whred1_mkApps {Γ f f'} l : whred1 Σ Γ f f' -> whred1 Σ Γ (mkApps f l) (mkApps f' l).
Proof using Type.
  revert f f'. induction l as [|a l IH]; intros f f' h; [exact h|].
  cbn. apply IH. exact (dn_app Σ Γ _ _ a h).
Qed.

Lemma whred_mkApps {Γ f f'} l : whred Σ Γ f f' -> whred Σ Γ (mkApps f l) (mkApps f' l).
Proof using Type.
  revert f f'. induction l as [|a l IH]; intros f f' h; [exact h|].
  cbn. apply IH. exact (whred_app a h).
Qed.

(** Reductions commute with well-typed substitutions. *)
Lemma whred_inst {Ξ Δ σ t u} :
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ ->
  whred Σ Ξ t u -> whred Σ Δ t.[σ] u.[σ].
Proof using wfΣ.
  intros w hs hi. unfold whred. intro h.
  remember (nj_red Ξ t u) as j eqn:ej. revert t u ej.
  induction h; intros ? ? ej; noconf ej.
  - apply dn_red_refl.
  - match goal with st1 : normal_derivation _ (nj_step _ _ _),
      IH : forall t u, nj_red _ _ _ = nj_red _ t u -> _ |- _ =>
      destruct (whred1_inst w hs hi st1) as [st|e];
      [eapply dn_red_step; [exact st|exact (IH _ _ eq_refl)]
      |rw e; exact (IH _ _ eq_refl)]
    end.
Qed.

Lemma lift_subst_rel0 B : (lift 1 1 B) {0 := tRel 0} = B.
Proof using Type.
  unfold subst1. change 1 with (Datatypes.S 0) at 2.
  rw (subst_reli_lift_id 0 0 B (le_n 0)). apply lift0_id.
Qed.

(** The eta-body is typed. *)
Lemma eta_body_typing {Γ na A B S f} :
  wf_local Σ (Γ ,, vass na A) ->
  typing Σ Γ (tProd na A B) (tSort S) -> typing Σ Γ f (tProd na A B) ->
  typing Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) B.
Proof using wfΣ.
  intros w hP hf.
  pose proof (weakening Σ Γ [vass na A] _ _ wfΣ w hP) as hP'.
  pose proof (weakening Σ Γ [vass na A] _ _ wfΣ w hf) as hf'.
  cbn in hP', hf'.
  refine (eq_rect _ (fun T => typing Σ _ _ T) _ _ (lift_subst_rel0 B)).
  eapply type_App; [exact hP'|exact hf'|].
  exact (type_Rel Σ _ 0 _ w eq_refl).
Qed.

(** The normal form of a neutral is not a product. *)
Lemma neutral_nf_not_prod {j} (h : normal_derivation Σ j) :
  forall Γ t r nA nB A s, j = nj_neutral Γ t (nfProd r nA nB) A s -> False.
Proof using Type.
  induction h; intros; try discriminate.
  match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end. eauto.
Qed.

Lemma neutral_nf_not_proof {j} (h : normal_derivation Σ j) :
  forall Γ t p A s, j = nj_neutral Γ t (nfProof p) A s -> False.
Proof using Type.
  induction h; intros; try discriminate.
  match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end. eauto.
Qed.

(** Only proofs have a proof as normal form, and proofs have no other. *)
Lemma deep_normal_nfProof {Γ t p A nA s} :
  deep_normal Σ Γ t (nfProof p) A nA s -> s = sProp.
Proof using Type.
  intro h. unfold deep_normal in h. inversion h; subst; [reflexivity|].
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  exfalso. match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    exact (neutral_nf_not_proof H _ _ _ _ _ eq_refl) end.
Qed.

Lemma deep_normal_prop {Γ t n A nA} :
  deep_normal Σ Γ t n A nA sProp -> n = nfProof nA.
Proof using Type.
  intro h. unfold deep_normal in h. inversion h; subst; [reflexivity|discriminate].
Qed.

(** Only product types have a product as normal form. *)
Lemma type_whnf_nfProd_inv {Γ T r nA nB s} :
  normal_derivation Σ (nj_type_whnf Γ T (nfProd r nA nB) s) ->
  ∑ na A B, (T = tProd na A B) × (r = na.(binder_relevance)).
Proof using Type.
  intro h. inversion h; subst.
  - eexists _, _, _; split; reflexivity.
  - exfalso. match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      exact (neutral_nf_not_prod H _ _ _ _ _ _ _ eq_refl) end.
Qed.

(** A relevant term at a product type has an eta-long normal form, and its
    body is the normal form of the term applied to the bound variable. *)
Lemma eta_body {Γ g n G nG s na A B} :
  deep_normal Σ Γ g n G nG s -> Sort.is_prop s = false ->
  whred Σ Γ G (tProd na A B) ->
  ∑ nA nB nb s1 s2,
    (n = nfLambda na.(binder_relevance) nA nB nb) ×
    (nG = nfProd na.(binder_relevance) nA nB) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2 ×
    deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 g) (tRel 0)) nb B nB s2.
Proof using wfΣ norm boundary.
  intros h hs rG.
  unfold deep_normal in h. inversion h; subst.
  1: discriminate hs.
  match goal with H : normal_derivation _ (nj_red_type _ _ ?T _) |- _ =>
    inversion H; subst;
    assert (eA : T = tProd na A B)
      by (match goal with r : normal_derivation _ (nj_red _ G T),
            v : normal_derivation _ (nj_whnf _ T) |- _ =>
            exact (deep_whnf_unique_det r v rG (dn_whnf_prod Σ Γ na A B)) end);
    subst T
  end.
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  2-4: solve [exfalso; solve_discr].
  2: solve [exfalso; assumption].
  match goal with
  | hb : normal_derivation _ (nj_normal _ (tApp _ _) ?nb _ ?nB ?s2),
    hA : normal_derivation _ (nj_type Γ A ?nA ?s1),
    hB : normal_derivation _ (nj_type (_ ,, _) B ?nB ?s2),
    hP : typing _ _ (tProd na A B) (tSort _), hgP : typing _ _ g (tProd na A B),
    r : normal_derivation _ (nj_red _ g _) |- _ =>
    exists nA, nB, nb, s1, s2; split; [reflexivity|split; [reflexivity|]];
    split; [exact hA|split; [exact hB|]];
    pose proof (w' := typing_wf_local (deep_normal_typing _ _ _ _ _ _ hb).2);
    eapply (deep_normal_expand boundary); [exact (eta_body_typing w' hP hgP)| |exact hb];
    apply whred_app; exact (whred_lift (Ξ := [vass na A]) w' r)
  end.
Qed.

(** The same, driven by the shape of the type's normal form: this is how the
    right-hand source of a related pair is known to be at a product type. *)
Lemma eta_body_nf {Γ g n G r nA nB s} :
  deep_normal Σ Γ g n G (nfProd r nA nB) s -> Sort.is_prop s = false ->
  ∑ na A B nb s1 s2,
    whred Σ Γ G (tProd na A B) × (r = na.(binder_relevance)) ×
    (n = nfLambda r nA nB nb) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2 ×
    deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 g) (tRel 0)) nb B nB s2.
Proof using wfΣ norm boundary.
  intros h hs.
  assert (rG : ∑ na A B, whred Σ Γ G (tProd na A B)).
  { unfold deep_normal in h. inversion h; subst.
    1: discriminate hs.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
    1: now eexists _, _, _.
    all: match goal with H : normal_derivation _ (nj_type_whnf _ _ (nfProd _ _ _) _) |- _ =>
      destruct (type_whnf_nfProd_inv H) as (na0 & A0 & B0 & e0 & _) end.
    1-3: exfalso; solve_discr.
    subst. exfalso. assumption. }
  destruct rG as (na & A & B & rG).
  destruct (eta_body h hs rG) as (nA0 & nB0 & nb & s1 & s2 & en & eG & hA & hB & hb).
  injection eG as -> -> ->. subst n. exists na, A, B, nb, s1, s2. repeat split; first [assumption|reflexivity].
Qed.

(** The eta-bodies of related term sources at a product type are related
    sources again, in the contexts extended by the two domains, unless the
    codomain is a proposition: then both bodies are proofs of propositions
    with equal normal forms. The domains are related as types. *)
Variant eta_related (Ξ Ξ' : context) (g g' : term) (na : aname) (D C : term) : Type :=
| eta_rel na' D' C' A' nD nD' s1 s1' :
    whred Σ Ξ' A' (tProd na' D' C') ->
    deep_type Σ Ξ D nD s1 -> deep_type Σ Ξ' D' nD' s1' ->
    normal_form_eqb Σ nD nD' = true ->
    (∑ nb nb' nC nC' s2 s2',
      (Sort.is_prop s2 = false) × (Sort.is_prop s2' = false) ×
      deep_normal Σ (Ξ ,, vass na D) (tApp (lift0 1 g) (tRel 0)) nb C nC s2 ×
      deep_normal Σ (Ξ' ,, vass na' D') (tApp (lift0 1 g') (tRel 0)) nb' C' nC' s2' ×
      (normal_form_eqb Σ nb nb' = true) × (normal_form_eqb Σ nC nC' = true)) +
    (∑ nC nC',
      deep_normal Σ (Ξ ,, vass na D) (tApp (lift0 1 g) (tRel 0)) (nfProof nC) C nC sProp ×
      deep_normal Σ (Ξ' ,, vass na' D') (tApp (lift0 1 g') (tRel 0)) (nfProof nC') C' nC' sProp ×
      (normal_form_eqb Σ nC nC' = true)) ->
    eta_related Ξ Ξ' g g' na D C.

Lemma nf_related_eta {Ξ Ξ' g g' A A' n n' nA nA' s s' na D C} :
  Sort.is_prop s = false -> Sort.is_prop s' = false ->
  deep_normal Σ Ξ g n A nA s -> deep_normal Σ Ξ' g' n' A' nA' s' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nA nA' = true ->
  whred Σ Ξ A (tProd na D C) ->
  eta_related Ξ Ξ' g g' na D C.
Proof using wfΣ norm boundary.
  intros p p' h h' e eA rA.
  destruct (eta_body h p rA) as (nD & nC & nb & s1 & s2 & -> & -> & hD & hC & hb).
  destruct nA'; try discriminate eA.
  destruct (eta_body_nf h' p') as (na' & D' & C' & nb' & s1' & s2' & rA' & -> & -> & hD' & hC' & hb').
  cbn [normal_form_eqb] in e, eA.
  move/andP: eA => [/andP [er eD] eC]. move/andP: e => [_ eb].
  eapply eta_rel with (na' := na') (D' := D') (C' := C') (A' := A');
    [exact rA'|exact hD|exact hD'|exact eD|].
  destruct (Sort.is_prop s2) eqn:p2.
  - right. destruct s2; try discriminate p2.
    pose proof (deep_normal_prop hb) as ->.
    destruct nb'; try discriminate eb.
    pose proof (deep_normal_nfProof hb') as ->.
    pose proof (deep_normal_prop hb') as e'. injection e' as ->.
    eexists _, _. split; [exact hb|split; [exact hb'|exact eC]].
  - left. assert (p2' : Sort.is_prop s2' = false).
    { destruct (Sort.is_prop s2') eqn:q; [|reflexivity]. exfalso.
      destruct s2'; try discriminate q.
      pose proof (deep_normal_prop hb') as ->.
      destruct nb; try discriminate eb.
      pose proof (deep_normal_nfProof hb) as ->. discriminate p2. }
    eexists _, _, _, _, _, _. exact (p2, (p2', (hb, (hb', (eb, eC))))).
Qed.

(** Absorbing an argument: the application of an instance is the instance of
    the eta-body under the substitution extended by the argument. *)
Lemma absorb_inst g σ a : tApp g.[σ] a = (tApp (lift0 1 g) (tRel 0)).[a ⋅ σ].
Proof using Type. cbn. f_equal. now sigma. Qed.

Lemma well_subst_cons {Δ Ξ σ na D a} :
  Σ ;;; Δ ⊢ σ : Ξ -> typing Σ Δ a D.[σ] -> Σ ;;; Δ ⊢ (a ⋅ σ) : (Ξ ,, vass na D).
Proof using Type.
  intros [ht hu] ha. split.
  - intros [|x] decl hn; cbn in hn.
    + noconf hn. cbn. eapply meta_conv; [exact ha|]. now sigma.
    + eapply meta_conv; [exact (ht x decl hn)|]. now sigma.
  - intros [|x] decl hn b hb; cbn in hn.
    + noconf hn. discriminate hb.
    + destruct (hu x decl hn b hb) as [(x' & decl' & e & hn' & eb & et)|e].
      * left. exists x', decl'. repeat split; [exact e|exact hn'| |].
        -- rw eb. f_equal.
        -- rw et. now sigma.
      * right. cbn. rw e. now sigma.
Qed.

(** Related sources at a product type absorb related arguments. *)
Lemma clos_rel_absorb {Δ Δ' Ξ Ξ' g g' σ σ' a a' na na' D D'} :
  #|Ξ| = #|Ξ'| ->
  nf_related Σ (Ξ ,, vass na D) (Ξ' ,, vass na' D')
    (tApp (lift0 1 g) (tRel 0)) (tApp (lift0 1 g') (tRel 0)) ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  typing Σ Δ a D.[σ] -> typing Σ Δ' a' D'.[σ'] -> clos_rel Σ Δ Δ' a a' ->
  clos_rel Σ Δ Δ' (tApp g.[σ] a) (tApp g'.[σ'] a').
Proof using Type.
  intros el hn hs hs' hr ha ha' hra. rw !absorb_inst.
  eapply (cr_clos Σ Δ Δ' (Ξ ,, vass na D) (Ξ' ,, vass na' D')).
  - cbn. now rw el.
  - exact hn.
  - exact (well_subst_cons hs ha).
  - exact (well_subst_cons hs' ha').
  - exact (clos_sub_cons hra hr).
Qed.

End Eta.
