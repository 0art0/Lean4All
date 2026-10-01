(* Distributed under the terms of the MIT license. *)
(** * Comparison soundness for the computational relation

    [PCUICNormalSound] proves comparison soundness for the CERTIFICATE
    relation, and reads every typing its conversions need off the certificates
    themselves.  The computational relation of [PCUICDeepNormal] carries no
    typing, and no map connects the two relations in either direction, so it
    needs a comparison soundness of its own.  The shape is the one the
    reduction layer of [PCUICComputationalNormalSound] already uses: typing is
    a HYPOTHESIS of each statement, and is propagated by inversion at each
    node.

    What is proved here is the type level of that development, namely the
    reduction bridge, which is where the two relations genuinely differ, and
    the sort and product nodes.  The architecture is the certificate one: a
    property per judgement indexed by the normal FORM, one step theorem per
    node, and a recursion on the form that glues them.  The term and neutral
    levels are the remaining work.

    The cores of the certificate development that build a conversion out of
    component conversions and typings are reused rather than copied, since they
    are relation-independent.  The two that were not,
    [normal_product_components_conv] and
    [normal_product_comparison_from_components], took a certificate derivation
    only in order to read a typing off it, and now take that typing instead, so
    both developments call them. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICAstUtils PCUICCases
  PCUICWfUniverses PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICConversionChain PCUICEndpointTyping PCUICClosedTyp PCUICTelescopeWf
  PCUICSigmaCalculus.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv
  PCUICDeepNormal PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalInjectivity PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalComparison.
Import ComputationalSoundness.

Section Comparison.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (hGuard : IrrelevantIotaGuardConversion Σ)
  (hProj : ProjectedFieldRetyping Σ).

(** ** The properties, indexed by the form

    They differ from their certificate counterparts in exactly one way: what
    the certificate reads off a derivation, the typing of each side and of each
    side's type, is a hypothesis here.  The contexts are related by the
    certificate development's bridge, which is relation-independent: comparing
    two products compares their codomains in two DIFFERENT extended
    contexts. *)
Definition CompTypeComparisonAt (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv A B (tSort S).

Definition CompNormalComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
    typing Σ Γ A (tSort s) -> typing Σ Δ B (tSort s') ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.

(** The weak-head layer of the normal judgement, asked exactly what the
    normal layer is: the reduction bridge below is what connects them. *)
Definition CompWhnfComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal_whnf Σ Γ t n A nA s -> deep_normal_whnf Σ Δ u m B mA s' ->
    typing Σ Γ A (tSort s) -> typing Σ Δ B (tSort s') ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.

(** A neutral node is asked less than a normal one, and this is where the
    computational relation departs from the certificate development.  A
    certificate's neutral node carries the typing of its own stored type, so its
    comparison concludes there; a computational one carries nothing, and every
    neutral rule reads what it needs off the TERM's typing by inversion, exactly
    as the reduction layer does.  So the property takes a target type for each
    side and concludes at the left one, and a consumer passes whichever type it
    has a typing for.  That is also what lets a normal node use it: the stored
    type of the node and the type of the neutral under it agree only up to
    conversion, and a computational derivation does not prove that, so the
    consumer never has to mention the neutral's own type. *)
Definition CompNeutralComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B s s' m T T',
    normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> typing Σ Δ u T' ->
    cumulSpec0 typing Σ Γ Conv t u T.

(** ** What the relation says about its own forms

    The two per-judgement readings the type level needs.  The judgement TYPE of
    the computational relation is not the certificate one, so the properties are
    restated here even though the forms they speak about are shared; what is
    reused is [neutral_nf], which is a function on forms. *)
Definition comp_neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => unit end.

Lemma normal_derivation_comp_neutral_nf {j} (h : normal_derivation Σ j) :
  comp_neutral_nf_property j.
Proof. induction h; cbn [comp_neutral_nf_property neutral_nf] in *; auto. Qed.

Definition comp_sort_index_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ (nfSort s) si | nj_type_whnf _ _ (nfSort s) si =>
      normal_sort_eqb Σ si (Sort.super s) = true
  | _ => unit
  end.

Lemma normal_derivation_comp_sort_index {j} (h : normal_derivation Σ j) :
  comp_sort_index_property j.
Proof.
  induction h; cbn [comp_sort_index_property] in *; try exact tt;
    try assumption.
  all: try (destruct nA; cbn in *; try exact tt;
    exfalso;
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf;
      cbn [comp_neutral_nf_property neutral_nf] in hf; discriminate hf
    end).
Qed.

(** ** Inverting the relation's type judgements

    None of these produce a typing, which is the whole difference with the
    certificate inversions: a computational node stores no typing premise. *)
Lemma comp_deep_type_split {Γ A n S} :
  deep_type Σ Γ A n S ->
  ∑ A', deep_red_type Σ Γ A A' S × deep_type_whnf Σ Γ A' n S.
Proof.
  intro h. unfold deep_type in h. depelim h.
  exists A'. split; assumption.
Qed.

Lemma comp_deep_type_whnf_product_inv {Γ T r sa sb nA nB S} :
  deep_type_whnf Σ Γ T (nfProd r sa sb nA nB) S ->
  ∑ na A B,
    T = tProd na sa sb A B ×
    na.(binder_relevance) = r ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ A nA sa ×
    deep_type Σ (Γ ,, vass na sa A) B nB sb.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - injection H as hr hsa hsb hnA hnB.
    subst sa sb nA nB.
    exists na, A, B. repeat split; try reflexivity; try eassumption;
      congruence.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfProd _ _ _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Lemma comp_deep_type_whnf_neutral_inv {Γ T n S} :
  neutral_nf n = true ->
  deep_type_whnf Σ Γ T n S ->
  ∑ s' U,
    deep_neutral Σ Γ T n (tSort s') U ×
    normal_sort_eqb Σ S s' = true.
Proof.
  intros hn h. unfold deep_type_whnf in h.
  depelim h; cbn [neutral_nf] in hn; try discriminate hn.
  exists s', S0. split; assumption.
Qed.

(** ** The reduction bridge

    A reduction of the computational relation is sound for conversion once the
    reduct's typing is available, which is what the layer below supplies, and
    the residual premises of the eliminators are properties of the
    environment. *)
Lemma comp_deep_red_type_conv {Γ A A' S T} :
  deep_red_type Σ Γ A A' S -> typing Σ Γ A T ->
  typing Σ Γ A' T × cumulSpec0 typing Σ Γ Conv A A' T.
Proof.
  intro h. unfold deep_red_type in h. depelim h. intro ht.
  match goal with
  | hr : normal_derivation _ (nj_red _ _ _) |- _ =>
    exact (whred_comparison_sound wfΣ hInj hGuard hProj hr ht)
  end.
Qed.

(** The step every type node begins with: both sides are reduced to their
    weak-head representatives, the two representatives are compared at the
    left sort, and the two reductions close the triangle.  The certificate
    development reads the typings of the representatives off the derivations;
    here they come from the reductions. *)
Lemma comp_type_reduction_step {Γ Δ A A' B n m S S'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_type Σ Γ A A' S ->
  deep_type_whnf Σ Γ A' n S ->
  deep_type Σ Δ B m S' ->
  typing Σ Γ A (tSort S) ->
  typing Σ Δ B (tSort S') ->
  normal_form_eqb Σ n m = true ->
  (forall Δ0 X p R, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type_whnf Σ Δ0 X p R -> typing Σ Δ0 X (tSort R) ->
    normal_form_eqb Σ n p = true ->
    cumulSpec0 typing Σ Γ Conv A' X (tSort S)) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hRed hA' hB htA htB e hWhnf.
  destruct (comp_deep_type_split hB) as [B' [hRedB hB'whnf]].
  destruct (comp_deep_red_type_conv hRedB htB) as [htB' cBB'].
  pose proof (hWhnf Δ B' m S' hm hB'whnf htB' e) as cA'B'.
  destruct (comp_deep_red_type_conv hRed htA) as [htA' cAA'].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA'B').2 as htB'Γ.
  assert (cB'B : cumulSpec0 typing Σ Γ Conv B' B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ htB'Γ cB'B) as cB'Br.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cA'B'|
    exact cB'Br].
Qed.

(** ** The sort node

    Both sides reduce to a sort, and the two sorts are compared by the form
    equality.  The trace to the atomic endpoint is the reduction layer's, with
    its residual premises discharged from the environment. *)
Lemma comp_type_sort_comparison {a} : CompTypeComparisonAt (nfSort a).
Proof.
  intros Γ Δ A B m S S' hm hA hB htA htB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof (normal_derivation_comp_sort_index hA) as eA.
  pose proof (normal_derivation_comp_sort_index hB) as eB.
  cbn [comp_sort_index_property] in eA, eB.
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super s) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    now apply normal_sort_eqb_spec. }
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eA|].
    eapply normal_sort_eqb_trans; [exact eSuper|].
    now apply normal_sort_eqb_sym. }
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hA
    (normal_derivation_reduction_check hGuard hProj hA) htA eq_refl) as ca.
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hB
    (normal_derivation_reduction_check hGuard hProj hB) htB eq_refl) as cb.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ca).2 as ha.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cb).2 as hb.
  pose proof (normal_ctx_bridge_typing wfΣ hm hb) as hbΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cb) as cbΓ.
  pose proof (typing_wf_sort wfΣ ha) as wS.
  pose proof (typing_wf_sort wfΣ hbΓ) as wS'.
  pose proof (typing_retype_sort_eqb wfΣ wS eSS' hbΓ) as hb'.
  pose proof (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort s)
    (tSort a) (tSort s) (tSort S) ha hb' eq_refl eq_refl e) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  apply cumul_Sym.
  exact (conv_retype_sort_eqb (typing_wf_local hbΓ) wS wS' eSS' cbΓ).
Qed.

(** ** The product node

    The two representatives are products.  Their binder annotations and stored
    sorts are compared by the form equality, their domains by the domain's own
    property, and their codomains by the codomain's, in the two contexts the
    bridge relates.  Every typing the product congruence needs is read off the
    left representative's typing. *)
Lemma comp_type_product_whnf_step {Γ Δ na sA sB A B S nA nB T r sa sb mA mB S'} :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  deep_type Σ Γ A nA sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  deep_type_whnf Σ Δ T (nfProd r sa sb mA mB) S' ->
  typing Σ Δ T (tSort S') ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd r sa sb mA mB) = true ->
  CompTypeComparisonAt nA ->
  CompTypeComparisonAt nB ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) T (tSort S).
Proof.
  intros hm hLeft hA hB eS hRight htRight e hDom hCod.
  destruct (comp_deep_type_whnf_product_inv hRight)
    as [na' [A' [B' [-> [er [eS' [hA' hB']]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eB].
  apply andb_true_iff in e0 as [e1 eA].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  (* the left product's own parts, read off its typing *)
  pose proof (inversion_Prod_codom hLeft) as hBty.
  pose proof (All_local_env_tip (typing_wf_local hBty)).2 as hj.
  (* the right product's parts, read off its typing *)
  pose proof (inversion_Prod_codom htRight) as hB'ty.
  pose proof (All_local_env_tip (typing_wf_local hB'ty)).2 as hj'.
  pose proof (hDom Γ Δ A A' mA sA sa hm hA hA' (ept_vass_typ hj)
    (ept_vass_typ hj') eA) as cA.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm (typing_wf_local hBty)
    (typing_wf_local hB'ty) eRel' cA eSA) as hm'.
  pose proof (hCod _ _ B B' mB sB sb hm' hB hB' hBty hB'ty eB) as cB.
  pose proof (normal_ctx_bridge_typing wfΣ hm htRight) as hRightΓ.
  exact (normal_product_comparison_from_components wfΣ hj hLeft hRightΓ hBty
    eRel' cA cB eSA eSB eS eS').
Qed.

Theorem comp_type_product_comparison {r sa sb nA nB} :
  CompTypeComparisonAt nA -> CompTypeComparisonAt nB ->
  CompTypeComparisonAt (nfProd r sa sb nA nB).
Proof.
  intros hDom hCod Γ Δ A B m S S' hm hA hB htA htB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_type_split hA) as [A' [hRed hA'whnf]].
  destruct (comp_deep_red_type_conv hRed htA) as [htA' _].
  destruct (comp_deep_type_whnf_product_inv hA'whnf)
    as [na [Dom [Cod [eA' [er [eS [hDomN hCodN]]]]]]].
  subst A'.
  eapply (comp_type_reduction_step hm hRed hA'whnf hB htA htB e).
  intros Δ0 X p R hm0 hX htX ep.
  destruct p; cbn [normal_form_eqb] in ep; try discriminate ep.
  eapply (comp_type_product_whnf_step hm0 htA' hDomN hCodN eS hX htX);
    [|exact hDom|exact hCod].
  rw er. exact ep.
Qed.

(** ** The term level

    The nodes below follow the same plan as the type level: an inversion that
    extracts the node's parts with no typing, the typings read off the
    hypotheses, and a relation-independent core to build the conversion. *)

(** A weak-head normal form is never a proof: the proof rule concludes at the
    normal judgement, not at the weak-head one.  This is what lets an inversion
    at a form other than [nfProof] discard the proof rule, and an inversion at
    [nfProof] discard the reduction rule. *)
Definition comp_proof_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_normal Γ t n A nA s => forall p, n = nfProof p ->
      deep_type Σ Γ A p sProp × nA = p × s = sProp
  | nj_normal_whnf _ _ n _ _ _ | nj_neutral _ _ n _ _ =>
      forall p, n = nfProof p -> False
  | _ => unit
  end.

Lemma normal_derivation_comp_proof {j} (h : normal_derivation Σ j) :
  comp_proof_prop j.
Proof.
  induction h; cbn [comp_proof_prop] in *; try exact tt;
    try (intros ? ?; congruence); try assumption.
  intros q eq0. injection eq0 as eq1. subst q.
  exact (h, (eq_refl, eq_refl)).
Qed.

Definition proof_form (n : normal_form) : bool :=
  match n with nfProof _ => true | _ => false end.

Lemma comp_not_proof_eqb {n m} :
  proof_form n = false -> normal_form_eqb Σ n m = true ->
  proof_form m = false.
Proof. destruct n, m; cbn [proof_form normal_form_eqb]; congruence. Qed.

Lemma comp_nfProof_eqb_shape {p m} :
  normal_form_eqb Σ (nfProof p) m = true -> ∑ q, m = nfProof q.
Proof.
  destruct m; cbn [normal_form_eqb]; try discriminate.
  intros _. eexists. reflexivity.
Qed.

(** ** The reduction bridge at the term level

    A normal node at a form other than [nfProof] reduces its type and its term
    and then normalizes the reduct.  The term's reduction is sound at ANY type
    the term has, since the reduction layer never looks at one, so the reduct's
    typing comes from the type's reduction and the hypotheses alone. *)
Lemma comp_deep_normal_red_inv {Γ t n A nA s} :
  proof_form n = false ->
  deep_normal Σ Γ t n A nA s ->
  ∑ t' A', deep_red_type Σ Γ A A' s × deep_red_term Σ Γ t t' A' s ×
    deep_normal_whnf Σ Γ t' n A' nA s.
Proof.
  intros hn h. unfold deep_normal in h. depelim h.
  - eexists; eexists. split; [eassumption|]. split; eassumption.
  - cbn [proof_form] in hn. discriminate hn.
Qed.

Lemma comp_deep_red_term_conv {Γ t t' A s T} :
  deep_red_term Σ Γ t t' A s -> typing Σ Γ t T ->
  typing Σ Γ t' T × cumulSpec0 typing Σ Γ Conv t t' T.
Proof.
  intro h. unfold deep_red_term in h. depelim h. intro ht.
  match goal with
  | hr : normal_derivation _ (nj_red _ _ _) |- _ =>
    exact (whred_comparison_sound wfΣ hInj hGuard hProj hr ht)
  end.
Qed.

(** The triangle the two reductions close.  This is the certificate
    development's [deep_normal_context_conversion_of_reducts] with the two
    reductions' soundness supplied rather than read off certificates, so the
    body is the same and mentions no relation. *)
Lemma comp_conversion_of_reducts {Γ Δ t u t' u' TL TR T} :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ t TL -> cumulSpec0 typing Σ Γ Conv t t' TL ->
  typing Σ Δ u TR -> cumulSpec0 typing Σ Δ Conv u u' TR ->
  cumulSpec0 typing Σ Γ Conv t' u' TL ->
  typing Σ Γ t T ->
  cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hm htTL cT huTR cW cMid hT.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cW) as cWΓ.
  pose proof (cumul_Trans typing Σ Γ Conv t t' u' TL
    (typing_closed_context htTL) cT cMid) as cTW'.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cTW').2 as hu'TL.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cWΓ).2 as hu'TR.
  pose proof (conversion_along_cumul_path Γ Conv u u' TR TL
    (typing_unique_path wfΣ Γ u' TR TL hu'TR hu'TL) cWΓ) as cWTL.
  pose proof (cumul_Trans typing Σ Γ Conv t u' u TL
    (typing_closed_context htTL) cTW'
    (cumul_Sym typing Σ Γ Conv u u' TL cWTL)) as cTWTL.
  exact (conversion_along_cumul_path Γ Conv t u TL T
    (typing_unique_path wfΣ Γ t TL T htTL hT) cTWTL).
Qed.

Theorem comp_normal_of_whnf {n} :
  proof_form n = false ->
  CompWhnfComparisonAt n -> CompNormalComparisonAt n.
Proof.
  intros hn hW Γ Δ t u A B m nA mA s s' T hm hnt hnu hA hB htA huB e hT.
  pose proof (comp_not_proof_eqb hn e) as hm'.
  destruct (comp_deep_normal_red_inv hn hnt) as [t' [A' [hrA [hrT hWt]]]].
  destruct (comp_deep_normal_red_inv hm' hnu) as [u' [B' [hrB [hrU hWu]]]].
  destruct (comp_deep_red_type_conv hrA hA) as [hA' cAA'].
  destruct (comp_deep_red_type_conv hrB hB) as [hB' cBB'].
  assert (htA' : typing Σ Γ t A')
    by (eapply type_Cumul; [exact htA|exact hA'|exact cAA']).
  assert (huB' : typing Σ Δ u B')
    by (eapply type_Cumul; [exact huB|exact hB'|exact cBB']).
  destruct (comp_deep_red_term_conv hrT htA') as [ht' ctt'].
  destruct (comp_deep_red_term_conv hrU huB') as [hu' cuu'].
  pose proof (hW Γ Δ t' u' A' B' m nA mA s s' A'
    hm hWt hWu hA' hB' ht' hu' e ht') as cMid.
  exact (comp_conversion_of_reducts hm htA' ctt' huB' cuu' cMid hT).
Qed.

(** ** The proof node

    Two proofs of two propositions with equal forms.  The propositions are
    compared by the type level, the right proof is retyped at the left
    proposition, and proof irrelevance concludes. *)
Theorem comp_normal_proof_comparison {p} :
  CompTypeComparisonAt p -> CompNormalComparisonAt (nfProof p).
Proof.
  intros hp Γ Δ t u A B m nA mA s s' T hm hnt hnu hA hB htA huB e hT.
  destruct (comp_nfProof_eqb_shape e) as [q ->].
  destruct (normal_derivation_comp_proof hnt p eq_refl) as [hAp [enA es]].
  destruct (normal_derivation_comp_proof hnu q eq_refl) as [hBq [emA es']].
  subst s s'.
  cbn [normal_form_eqb] in e.
  pose proof (hp Γ Δ A B q sProp sProp hm hAp hBq hA hB e) as cAB.
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as huBΓ.
  assert (huA : typing Σ Γ u A).
  { eapply type_Cumul; [exact huBΓ|exact hA|now apply cumul_Sym]. }
  assert (hirr : is_irrelevant typing Σ Γ A).
  { exists sProp. split; [exact hA|reflexivity]. }
  assert (cProof : cumulSpec0 typing Σ Γ Conv t u A)
    by now apply cumul_PI.
  exact (conversion_along_cumul_path Γ Conv t u A T
    (typing_unique_path wfΣ Γ t A T htA hT) cProof).
Qed.

(** ** A sort as a term *)
Lemma comp_deep_normal_whnf_sort_inv {Γ t a A nA s} :
  deep_normal_whnf Σ Γ t (nfSort a) A nA s ->
  ∑ S, (t = tSort a) × (A = tSort S) × (nA = nfSort S) ×
    normal_sort_eqb Σ S (Sort.super a) = true.
Proof.
  intro h. unfold deep_normal_whnf in h. depelim h; try discriminate.
  - match goal with H : nfSort _ = nfSort _ |- _ => injection H as eA end.
    subst a. exists S. repeat split; try reflexivity. assumption.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_sort_comparison {a} : CompWhnfComparisonAt (nfSort a).
Proof.
  intros Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_sort_inv ht) as [S [-> [-> [-> eS]]]].
  destruct (comp_deep_normal_whnf_sort_inv hu) as [S' [-> [-> [-> eS']]]].
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super s0) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    now apply normal_sort_eqb_spec. }
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eS|].
    eapply normal_sort_eqb_trans; [exact eSuper|].
    now apply normal_sort_eqb_sym. }
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as huBΓ.
  pose proof (typing_wf_sort wfΣ htA) as wS.
  pose proof (typing_retype_sort_eqb wfΣ wS eSS' huBΓ) as huS.
  pose proof (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort s0)
    (tSort a) (tSort s0) (tSort S) htA huS eq_refl eq_refl e) as cab.
  exact (conversion_along_cumul_path Γ Conv (tSort a) (tSort s0) (tSort S) T
    (typing_unique_path wfΣ Γ (tSort a) (tSort S) T htA hT) cab).
Qed.

(** ** A product as a term

    Its comparison is the type level's, carried to the term judgement: the
    product's own sort is the type both sides are normalized at, and the node
    holds exactly the parts the type rule holds. *)
Lemma comp_deep_type_of_whnf {Γ A n S} :
  whnf Σ Γ A -> deep_type_whnf Σ Γ A n S -> deep_type Σ Γ A n S.
Proof.
  intros hw h.
  eapply dn_type_red; [eapply dn_red_type; [apply dn_red_refl|exact hw]|exact h].
Qed.

Lemma comp_deep_normal_whnf_prod_inv {Γ t r sa sb nD nC A nA s} :
  deep_normal_whnf Σ Γ t (nfProd r sa sb nD nC) A nA s ->
  ∑ na Dom Cod S,
    (t = tProd na sa sb Dom Cod) × (na.(binder_relevance) = r) ×
    (A = tSort S) × (nA = nfSort S) ×
    isSortRel sa na.(binder_relevance) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ Dom nD sa ×
    deep_type Σ (Γ ,, vass na sa Dom) Cod nC sb.
Proof.
  intro h. unfold deep_normal_whnf in h. depelim h; try discriminate.
  - match goal with
    | H : nfProd _ _ _ _ _ = nfProd _ _ _ _ _ |- _ =>
      injection H as er esa esb eD eC
    end.
    subst r sa sb nD nC.
    exists na, A0, B, S.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (e, (e0, (h2, h3))))))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfProd _ _ _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_product_comparison {r sa sb nD nC} :
  CompTypeComparisonAt nD -> CompTypeComparisonAt nC ->
  CompWhnfComparisonAt (nfProd r sa sb nD nC).
Proof.
  intros hDom hCod Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_prod_inv ht)
    as [na [Dom [Cod [S [-> [er [-> [-> [hrel [eS [hD hC]]]]]]]]]]].
  destruct (comp_deep_normal_whnf_prod_inv hu)
    as [na' [Dom' [Cod' [S' [-> [er' [-> [-> [hrel' [eS' [hD' hC']]]]]]]]]]].
  subst r r0.
  pose proof (typing_wf_sort wfΣ htA) as wS.
  pose proof (typing_wf_sort wfΣ huB) as wS'.
  assert (hAt : deep_type Σ Γ (tProd na sa sb Dom Cod)
    (nfProd na.(binder_relevance) sa sb nD nC) S).
  { apply comp_deep_type_of_whnf; [apply dn_whnf_prod|].
    eapply dn_type_prod; [exact wS|exact hrel|exact eS|exact hD|exact hC]. }
  assert (hBt : deep_type Σ Δ (tProd na' domain_sort codomain_sort Dom' Cod')
    (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S').
  { apply comp_deep_type_of_whnf; [apply dn_whnf_prod|].
    eapply dn_type_prod; [exact wS'|exact hrel'|exact eS'|exact hD'|exact hC']. }
  pose proof (comp_type_product_comparison hDom hCod Γ Δ
    (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod')
    (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S S'
    hm hAt hBt htA huB e) as cProd.
  exact (conversion_along_cumul_path Γ Conv (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod') (tSort S) T
    (typing_unique_path wfΣ Γ (tProd na sa sb Dom Cod) (tSort S) T htA hT)
    cProd).
Qed.

(** ** A neutral term

    The neutral property concludes at whichever type its consumer has a typing
    for, so the node passes its own stored type and never has to relate it to
    the type the neutral derivation carries. *)
Lemma comp_deep_normal_whnf_neutral_inv {Γ t n A nA s} :
  neutral_nf n = true -> deep_normal_whnf Σ Γ t n A nA s ->
  ∑ A' s', deep_neutral Σ Γ t n A' s'.
Proof.
  intros hn h. unfold deep_normal_whnf in h.
  depelim h; cbn [neutral_nf] in hn; try discriminate hn.
  exists A', s'. assumption.
Qed.

Theorem comp_whnf_of_neutral {n} :
  neutral_nf n = true -> CompNeutralComparisonAt n -> CompWhnfComparisonAt n.
Proof.
  intros hn hNe Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hT.
  destruct (comp_deep_normal_whnf_neutral_inv hn ht) as [AL [sL hL]].
  destruct (comp_deep_normal_whnf_neutral_inv
    (neutral_nf_eqb Σ n m hn e) hu) as [AR [sR hR]].
  pose proof (hNe Γ Δ t u AL AR sL sR m A B hm hL hR e htA huB) as cMid.
  exact (conversion_along_cumul_path Γ Conv t u A T
    (typing_unique_path wfΣ Γ t A T htA hT) cMid).
Qed.

(** ** Eta for functions

    The node holds a function in weak-head normal form at a product, and what
    it normalizes is the function's ETA EXPANSION in the extended context.  The
    certificate development reads that expansion's typing off its derivation;
    here it is built from the function's own typing, which is what
    [comp_eta_expansion_typing] does. *)
Lemma comp_subst_rel0_lift_id (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof.
  unfold subst1. change 1 with (Datatypes.S 0) at 2.
  rw (subst_reli_lift_id 0 0 M (le_n 0)). apply lift0_id.
Qed.

Lemma comp_eta_expansion_typing {Γ na sA sB Dom Cod f S} :
  typing Σ Γ (tProd na sA sB Dom Cod) (tSort S) ->
  typing Σ Γ f (tProd na sA sB Dom Cod) ->
  typing Σ (Γ ,, vass na sA Dom)
    (tApp na sA sB (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0)) Cod.
Proof.
  intros hPi hf.
  pose proof (inversion_Prod_codom hPi) as tCod.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ)
    (Γ' := [vass na sA Dom]) (Γ'' := [vass na sA Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (weakening Σ Γ [vass na sA Dom] f (tProd na sA sB Dom Cod)
    wfΣ hw hf) as hfLift.
  cbn in hfLift.
  pose proof (type_Rel Σ _ 0 (vass na sA Dom) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (type_App Σ (Γ ,, vass na sA Dom) (lift0 1 f) na
    (lift0 1 Dom) (lift 1 1 Cod) sA sB (tRel 0)
    hjLift tCodLift hfLift hRel) as happ.
  rw comp_subst_rel0_lift_id in happ. exact happ.
Qed.

Lemma comp_deep_normal_whnf_lambda_inv {Γ f r sa sb nDom nCod nBody T nT S} :
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nDom nCod nBody) T nT S ->
  ∑ na Dom Cod,
    (T = tProd na sa sb Dom Cod) × (nT = nfProd r sa sb nDom nCod) ×
    (na.(binder_relevance) = r) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ Dom nDom sa ×
    deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ×
    deep_normal Σ (Γ ,, vass na sa Dom)
      (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
      nBody Cod nCod sb.
Proof.
  intro h. unfold deep_normal_whnf in h. depelim h; try discriminate.
  - match goal with
    | H : nfLambda _ _ _ _ _ _ = nfLambda _ _ _ _ _ _ |- _ =>
      injection H as er esa esb eD eC eB
    end.
    subst r sa sb nDom nCod nBody.
    exists na, A, B.
    exact (eq_refl, (eq_refl, (eq_refl, (e0, (h2, (h3, h4)))))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfLambda _ _ _ _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_lambda_comparison {r sa sb nDom nCod nBody} :
  CompTypeComparisonAt nDom -> CompTypeComparisonAt nCod ->
  CompNormalComparisonAt nBody ->
  CompWhnfComparisonAt (nfLambda r sa sb nDom nCod nBody).
Proof.
  intros hDomain hCodomain hBody
    Γ Δ f g A B m nA mA s s' T hm hl hr hA hB htA huB e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_lambda_inv hl)
    as [na [Dom [Cod [-> [-> [er [eS [hDom [hCod hBodyL]]]]]]]]].
  destruct (comp_deep_normal_whnf_lambda_inv hr)
    as [na' [Dom' [Cod' [-> [-> [er' [eS' [hDom' [hCod' hBodyR]]]]]]]]].
  subst r r0.
  apply andb_true_iff in e as [ePi eBody].
  apply andb_true_iff in ePi as [e0 eCod].
  apply andb_true_iff in e0 as [e1 eDom].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (inversion_Prod_codom hA) as tCod.
  pose proof (inversion_Prod_codom hB) as tCod'.
  pose proof (typing_wf_local tCod) as hwL.
  pose proof (typing_wf_local tCod') as hwR.
  pose proof (All_local_env_tip hwL).2 as hj.
  pose proof (All_local_env_tip hwR).2 as hj'.
  pose proof (hDomain Γ Δ Dom Dom' _ _ _ hm hDom hDom'
    (ept_vass_typ hj) (ept_vass_typ hj') eDom) as cDom.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm hwL hwR eRel' cDom eSA) as hmBody.
  pose proof (hCodomain _ _ Cod Cod' _ _ _ hmBody hCod hCod' tCod tCod' eCod)
    as cCod.
  pose proof (comp_eta_expansion_typing hA htA) as tBodyL.
  pose proof (comp_eta_expansion_typing hB huB) as tBodyR.
  pose proof (hBody _ _ _ _ Cod Cod' _ _ _ _ _ Cod
    hmBody hBodyL hBodyR tCod tCod' tBodyL tBodyR eBody tBodyL) as cBody.
  pose proof (normal_ctx_bridge_typing wfΣ hmBody tBodyR) as tActual.
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as tgΓ.
  pose proof (normal_ctx_bridge_typing wfΣ hm hB) as tPiΓ.
  pose proof (normal_lambda_eta_from_components wfΣ Γ na na' sa sb _ _
    Dom Dom' Cod Cod' f g s s' htA tgΓ hA tPiΓ tCod
    eRel' eSA eSB eS eS' cDom cCod tActual cBody) as cFin.
  exact (conversion_along_cumul_path Γ Conv f g (tProd na sa sb Dom Cod) T
    (typing_unique_path wfΣ Γ f (tProd na sa sb Dom Cod) T htA hT) cFin).
Qed.

(** ** The neutral level

    Three of the nine neutral nodes: a variable, a constant and an application.
    The six that are left, a projection, the three case nodes and a fixed point,
    all consume the argument, spine, context, branches or mfix levels, which are
    a level of their own and are not built yet.

    [dn_neutral_red] needs no node of its own.  It changes the type a neutral
    judgement records and leaves the term and the form alone, and the property
    concludes at a target type rather than at the recorded one, so each
    inversion below simply walks through it. *)
Definition comp_neutral_atom_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      (forall i, n = nfRel i -> t = tRel i) ×
      (forall c nu, n = nfConst c nu ->
        ∑ u, (t = tConst c u) × (nu = normal_instance u))
  | _ => unit
  end.

Lemma normal_derivation_comp_neutral_atom {j} (h : normal_derivation Σ j) :
  comp_neutral_atom_property j.
Proof.
  induction h; cbn [comp_neutral_atom_property] in *; try exact tt.
  all: try (split; intros; congruence).
  all: try assumption.
  split; [intros ? ec; congruence|].
  intros cc nn ec. injection ec as ec1 ec2. subst cc nn.
  exists u. exact (eq_refl, eq_refl).
Qed.

Theorem comp_neutral_rel_comparison {i} : CompNeutralComparisonAt (nfRel i).
Proof.
  intros Γ Δ t u A B s s' m T T' hm ht hu e htT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply Nat.eqb_eq in e. subst index.
  pose proof ((normal_derivation_comp_neutral_atom ht).1 i eq_refl) as et.
  pose proof ((normal_derivation_comp_neutral_atom hu).1 i eq_refl) as eu.
  subst t u. now apply cumul_Refl.
Qed.

Theorem comp_neutral_const_comparison {c nu} :
  CompNeutralComparisonAt (nfConst c nu).
Proof.
  intros Γ Δ t u A B s s' m T T' hm ht hu e htT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [ec ei].
  apply eqb_eq in ec. subst name.
  destruct ((normal_derivation_comp_neutral_atom ht).2 c nu eq_refl)
    as [uu [-> ->]].
  destruct ((normal_derivation_comp_neutral_atom hu).2 c m eq_refl)
    as [vv [-> ->]].
  apply normal_instance_eqb_spec in ei.
  destruct (ept_Const_consistent htT) as [declU [hdU cu]].
  destruct (ept_Const_consistent huT) as [declV [hdV cv]].
  assert (declV = declU) as ->.
  { pose proof hdU as hdUg. pose proof hdV as hdVg.
    unshelve eapply declared_constant_to_gen in hdUg, hdVg; tea.
    exact (declared_constant_inj declV declU hdVg hdUg). }
  assert (hCu : typing Σ Γ (tConst c uu) declU.(cst_type)@[uu]).
  { eapply type_Const; [exact (typing_wf_local htT)|exact hdU|exact cu]. }
  assert (cConst : cumulSpec0 typing Σ Γ Conv (tConst c uu) (tConst c vv)
    declU.(cst_type)@[uu]).
  { eapply cumul_Const; [exact (typing_wf_local htT)|exact hdU|exact cu|
      exact cv|exact ei]. }
  exact (conversion_along_cumul_path Γ Conv (tConst c uu) (tConst c vv)
    declU.(cst_type)@[uu] T
    (typing_unique_path wfΣ Γ (tConst c uu) declU.(cst_type)@[uu] T hCu htT)
    cConst).
Qed.

Lemma comp_neutral_app_inv {Γ t r sa sb nf nDom nCod nArg T s} :
  deep_neutral Σ Γ t (nfApp r sa sb nf nDom nCod nArg) T s ->
  ∑ na Dom Cod f a S Tf,
    (t = tApp na sa sb Dom Cod f a) × (na.(binder_relevance) = r) ×
    deep_neutral Σ Γ f nf Tf S ×
    deep_type Σ Γ Dom nDom sa ×
    deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ×
    deep_normal Σ Γ a nArg Dom nDom sa.
Proof.
  intro h. unfold deep_neutral in h.
  dependent induction h; eauto; try congruence.
  match goal with
  | H : nfApp _ _ _ _ _ _ _ = nfApp _ _ _ _ _ _ _ |- _ =>
    injection H as er esa esb enf enD enC enA
  end.
  subst r sa sb nf nDom nCod nArg.
  exists na, A, B, f, a, S, Tf.
  refine (eq_refl, (eq_refl, (_, (_, (_, _))))); eassumption.
Qed.

(** An application: its two annotation types, its head and its argument are
    each compared by their own property, and the construction is the certificate
    development's, which takes only comparisons and typings.  The typings come
    from inverting the node's typing, where a certificate reads them off the
    derivation. *)
Theorem comp_neutral_app_comparison {r sa sb nf nDom nCod nArg} :
  CompTypeComparisonAt nDom -> CompTypeComparisonAt nCod ->
  CompNeutralComparisonAt nf -> CompNormalComparisonAt nArg ->
  CompNeutralComparisonAt (nfApp r sa sb nf nDom nCod nArg).
Proof.
  intros hDomain hCodomain hFun hArgument
    Γ Δ t u A B s s' m T T' hm ht hu e htT huT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_neutral_app_inv ht)
    as [na [Dom [Cod [f [a [S [Tf [-> [er [hfN [hDomN [hCodN hArgN]]]]]]]]]]]].
  destruct (comp_neutral_app_inv hu)
    as [na' [Dom' [Cod' [g [b [S0 [Tg
      [-> [er' [hgN [hDomN' [hCodN' hArgN']]]]]]]]]]]].
  subst r r0.
  apply andb_true_iff in e as [e0 eArg].
  apply andb_true_iff in e0 as [e1 eCod].
  apply andb_true_iff in e1 as [e2 eDom].
  apply andb_true_iff in e2 as [e3 eFun].
  apply andb_true_iff in e3 as [e4 eSB].
  apply andb_true_iff in e4 as [eRel eSA].
  apply eqb_eq in eRel.
  destruct (inversion_App_parts htT) as (hj & hBty & hfT & haT).
  destruct (inversion_App_parts huT) as (hj' & hBty' & hgT & hbT).
  pose proof (hDomain Γ Δ Dom Dom' _ _ _ hm hDomN hDomN'
    (ept_vass_typ hj) (ept_vass_typ hj') eDom) as cA.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm (typing_wf_local hBty)
    (typing_wf_local hBty') eRel' cA eSA) as hmCod.
  pose proof (hCodomain _ _ Cod Cod' _ _ _ hmCod hCodN hCodN' hBty hBty' eCod)
    as cB.
  pose proof (hFun Γ Δ f g Tf Tg S S0 _ _ _ hm hfN hgN eFun hfT hgT) as cF.
  pose proof (hArgument Γ Δ a b Dom Dom' _ _ _ _ _ Dom hm hArgN hArgN'
    (ept_vass_typ hj) (ept_vass_typ hj') haT hbT eArg haT) as cArg.
  pose proof (type_App Σ Δ g na' Dom' Cod' _ _ b hj' hBty' hgT hbT) as huOwn.
  pose proof (normal_ctx_bridge_typing wfΣ hm huOwn) as huOwnΓ.
  exact (normal_app_comparison_step_of_result_conv wfΣ Γ na na' sa _ sb _
    Dom Dom' Cod Cod' f g a b T hj hBty cA cB cF cArg htT huOwnΓ
    eRel' eSA eSB).
Qed.

(** ** The term level, assembled for the nodes it covers *)
Corollary comp_normal_sort_comparison {a} : CompNormalComparisonAt (nfSort a).
Proof.
  apply comp_normal_of_whnf; [reflexivity|exact comp_whnf_sort_comparison].
Qed.

Corollary comp_normal_product_comparison {r sa sb nD nC} :
  CompTypeComparisonAt nD -> CompTypeComparisonAt nC ->
  CompNormalComparisonAt (nfProd r sa sb nD nC).
Proof.
  intros hD hC. apply comp_normal_of_whnf;
    [reflexivity|exact (comp_whnf_product_comparison hD hC)].
Qed.

Corollary comp_normal_lambda_comparison {r sa sb nDom nCod nBody} :
  CompTypeComparisonAt nDom -> CompTypeComparisonAt nCod ->
  CompNormalComparisonAt nBody ->
  CompNormalComparisonAt (nfLambda r sa sb nDom nCod nBody).
Proof.
  intros hD hC hB. apply comp_normal_of_whnf;
    [reflexivity|exact (comp_whnf_lambda_comparison hD hC hB)].
Qed.

Corollary comp_normal_of_neutral {n} :
  neutral_nf n = true -> CompNeutralComparisonAt n ->
  CompNormalComparisonAt n.
Proof.
  intros hn hNe. apply comp_normal_of_whnf;
    [destruct n; cbn [neutral_nf] in hn; try discriminate hn; reflexivity|].
  exact (comp_whnf_of_neutral hn hNe).
Qed.

End Comparison.
End ComputationalComparison.

Print Assumptions ComputationalComparison.comp_type_sort_comparison.
Print Assumptions ComputationalComparison.comp_type_product_comparison.
Print Assumptions ComputationalComparison.comp_normal_of_whnf.
Print Assumptions ComputationalComparison.comp_normal_proof_comparison.
Print Assumptions ComputationalComparison.comp_normal_sort_comparison.
Print Assumptions ComputationalComparison.comp_normal_product_comparison.
Print Assumptions ComputationalComparison.comp_normal_lambda_comparison.
Print Assumptions ComputationalComparison.comp_normal_of_neutral.
Print Assumptions ComputationalComparison.comp_neutral_rel_comparison.
Print Assumptions ComputationalComparison.comp_neutral_const_comparison.
Print Assumptions ComputationalComparison.comp_neutral_app_comparison.
