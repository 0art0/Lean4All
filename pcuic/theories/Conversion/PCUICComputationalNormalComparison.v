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
  PCUICSigmaCalculus PCUICCtxInst PCUICSubslet PCUICSubstitution
  PCUICContextSubst PCUICAnnotatedProjection PCUICProjectionConversion
  PCUICAnnotatedValidity PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICRenameTyp
  PCUICContextConversionTyp.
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

(** A type's sorting, as a consumer can supply it.  A node records a sort for
    the type it normalizes, and a typing gives a sort of its own: the two agree
    up to the sort comparison and no further, since a branch's recorded sort is
    compared to the predicate's and a declaration's is the declared one.  What
    every consumer does have is a typing at SOME sort comparable to the
    recorded one, which is also all any node needs: the one node that reads a
    recorded sort is proof irrelevance, and it needs only that the sort is
    propositional, which the comparison preserves. *)
Definition comp_sorted_at (Γ : context) (A : term) (s : sort) : Type :=
  ∑ s0, typing Σ Γ A (tSort s0) × normal_sort_eqb Σ s0 s = true.

Lemma comp_sorted_at_here {Γ A s} :
  typing Σ Γ A (tSort s) -> comp_sorted_at Γ A s.
Proof. intro h. exists s. exact (h, normal_sort_eqb_refl Σ s). Qed.

Lemma comp_sorted_at_eqb {Γ A s s'} :
  comp_sorted_at Γ A s -> normal_sort_eqb Σ s s' = true ->
  comp_sorted_at Γ A s'.
Proof.
  intros [s0 [h e0]] e. exists s0.
  exact (h, normal_sort_eqb_trans Σ _ _ _ e0 e).
Qed.

Definition CompNormalComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
    comp_sorted_at Γ A s -> comp_sorted_at Δ B s' ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.

(** The weak-head layer of the normal judgement, asked exactly what the
    normal layer is: the reduction bridge below is what connects them. *)
Definition CompWhnfComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal_whnf Σ Γ t n A nA s -> deep_normal_whnf Σ Δ u m B mA s' ->
    comp_sorted_at Γ A s -> comp_sorted_at Δ B s' ->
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
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  destruct (comp_deep_red_type_conv hrA hA0) as [hA' cAA'].
  destruct (comp_deep_red_type_conv hrB hB0) as [hB' cBB'].
  assert (htA' : typing Σ Γ t A')
    by (eapply type_Cumul; [exact htA|exact hA'|exact cAA']).
  assert (huB' : typing Σ Δ u B')
    by (eapply type_Cumul; [exact huB|exact hB'|exact cBB']).
  destruct (comp_deep_red_term_conv hrT htA') as [ht' ctt'].
  destruct (comp_deep_red_term_conv hrU huB') as [hu' cuu'].
  pose proof (hW Γ Δ t' u' A' B' m nA mA s s' A'
    hm hWt hWu (existT _ sA0 (hA', eA0)) (existT _ sB0 (hB', eB0))
    ht' hu' e ht') as cMid.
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
  assert (wP : wf_sort Σ sProp) by exact I.
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  pose proof (typing_retype_sort_eqb wfΣ wP
    (normal_sort_eqb_sym Σ _ _ eA0) hA0) as hA.
  pose proof (typing_retype_sort_eqb wfΣ wP
    (normal_sort_eqb_sym Σ _ _ eB0) hB0) as hB.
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
    (na.(binder_relevance) = r) × wf_sort Σ S ×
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
    exact (eq_refl, (eq_refl, (eq_refl, (w, (e0, (h2, (h3, h4))))))).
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
    as [na [Dom [Cod [-> [-> [er [wS [eS [hDom [hCod hBodyL]]]]]]]]]].
  destruct (comp_deep_normal_whnf_lambda_inv hr)
    as [na' [Dom' [Cod' [-> [-> [er' [wS' [eS' [hDom' [hCod' hBodyR]]]]]]]]]].
  subst r r0.
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  pose proof (typing_retype_sort_eqb wfΣ wS
    (normal_sort_eqb_sym Σ _ _ eA0) hA0) as hA.
  pose proof (typing_retype_sort_eqb wfΣ wS'
    (normal_sort_eqb_sym Σ _ _ eB0) hB0) as hB.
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
    hmBody hBodyL hBodyR (comp_sorted_at_here tCod) (comp_sorted_at_here tCod')
    tBodyL tBodyR eBody tBodyL) as cBody.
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
    (comp_sorted_at_here (ept_vass_typ hj))
    (comp_sorted_at_here (ept_vass_typ hj')) haT hbT eArg haT) as cArg.
  pose proof (type_App Σ Δ g na' Dom' Cod' _ _ b hj' hBty' hgT hbT) as huOwn.
  pose proof (normal_ctx_bridge_typing wfΣ hm huOwn) as huOwnΓ.
  exact (normal_app_comparison_step_of_result_conv wfΣ Γ na na' sa _ sb _
    Dom Dom' Cod Cod' f g a b T hj hBty cA cB cF cArg htT huOwnΓ
    eRel' eSA eSB).
Qed.

(** ** The argument level

    An argument list is walked along a TELESCOPE, and each argument is compared
    by the comparison soundness of its own form.  What the certificate reads off
    each argument's derivation, the typing of the argument and the sorting of
    its type at the sort the telescope's declaration records, has to be supplied
    here, and [ctx_inst] does not carry the sortings: its predicate does not see
    the declaration's sort.  So the walk below carries both, and it is what a
    consumer builds from the declared telescope it eliminates. *)
Inductive comp_args_typing (Γ : context) : list term -> context -> Type :=
| cat_nil : comp_args_typing Γ [] []
| cat_ass na s A a args Δ :
    typing Σ Γ A (tSort s) -> typing Σ Γ a A ->
    comp_args_typing Γ args (subst_telescope [a] 0 Δ) ->
    comp_args_typing Γ (a :: args) (vass na s A :: Δ)
| cat_def na s b A args Δ :
    comp_args_typing Γ args (subst_telescope [b] 0 Δ) ->
    comp_args_typing Γ args (vdef na s b A :: Δ).
Derive Signature for comp_args_typing.

(** Forgetting the sortings gives back the walk the congruences ask for. *)
Lemma comp_args_typing_ctx_inst {Γ args Ξ} :
  comp_args_typing Γ args Ξ -> ctx_inst (typing Σ) Γ args Ξ.
Proof.
  intro h. induction h.
  - constructor.
  - constructor; [eassumption|exact IHh].
  - constructor. exact IHh.
Qed.

(** The walk a consumer builds: a declared telescope's own well formedness
    supplies each declaration's sorting, and the instantiation supplies the
    arguments' typings.  The bookkeeping is the one [PCUICCtxInst] uses for
    telescopes, a substitution accumulated as the telescope is consumed from
    its outer end. *)
Lemma comp_args_typing_aux (tel : context) :
  forall Γ Δ ss args,
    wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
    subslet Σ Γ ss Δ ->
    ctx_inst (typing Σ) Γ args (subst_telescope ss 0 tel) ->
    comp_args_typing Γ args (subst_telescope ss 0 tel).
Proof.
  induction tel as [|[na [b|] T sd] tel ih];
    intros Γ Δ ss args hw hsub hc.
  - cbn in hc |- *. depelim hc. constructor.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vdef na sd b T)).
    { exact (All_local_env_app_inv hw).1. }
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (unlift_TermTyp hj) as hwb.
    pose proof (substitution (Δ := []) hsub hwb) as hbs. cbn in hbs.
    assert (hsub' : subslet Σ Γ (subst0 ss b :: ss) (Δ ,, vdef na sd b T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vdef na sd b T) (subst0 ss b :: ss) args hw hsub' hc)
      as ihres.
    rw subst_telescope_cons. cbn. constructor.
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel). exact ihres.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vass na sd T)).
    { exact (All_local_env_app_inv hw).1. }
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    destruct hj as [_ (sd' & hT & es & rel)]. cbn in es. subst sd'.
    pose proof (substitution (Δ := []) hsub hT) as hTs. cbn in hTs.
    assert (hsub' : subslet Σ Γ (i :: ss) (Δ ,, vass na sd T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [i] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vass na sd T) (i :: ss) inst hw hsub' hc) as ihres.
    rw subst_telescope_cons. cbn. constructor; [exact hTs|eassumption|].
    rw -(subst_app_telescope [i] ss 0 tel). exact ihres.
Qed.

Lemma comp_args_typing_of_ctx_inst {Γ Ξ args} :
  wf_local Σ (Γ ,,, Ξ) ->
  ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  comp_args_typing Γ args (List.rev Ξ).
Proof.
  intros hw hc.
  pose proof (comp_args_typing_aux (List.rev Ξ) Γ [] [] args) as h.
  rw subst_telescope_empty List.rev_involutive in h.
  cbn in h. apply h; [exact hw| |exact hc]. constructor.
Qed.

(** The two telescopes the eliminators walk, as instances of that
    construction.  A node's own typing is what supplies the instantiation, so
    this is all a consumer needs besides it. *)
Corollary comp_args_typing_ind_telescope {Γ i mdecl idecl u args} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  comp_args_typing Γ args (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intros hw hd hu hc.
  exact (comp_args_typing_of_ctx_inst (ept_ind_telescope hw hd hu).1 hc).
Qed.

Corollary comp_args_typing_cstr_telescope {Γ i k md id cd u args} :
  wf_local Σ Γ -> declared_constructor Σ (i, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  comp_args_typing Γ args (List.rev (cstr_telescope i md cd u)).
Proof.
  intros hw hd hu hc.
  exact (comp_args_typing_of_ctx_inst (ept_cstr_telescope hw hd hu) hc).
Qed.

(** The form of an argument list is a list of forms, one per argument, each of
    which has to be compared soundly in its own right. *)
Fixpoint comp_args_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons head tail =>
      CompNormalComparisonAt head × comp_args_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_args_nil_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args _ args _ n => args = [] -> n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_comp_args_nil {j} (h : normal_derivation Σ j) :
  comp_args_nil_property j.
Proof.
  induction h; cbn [comp_args_nil_property] in *; try exact tt.
  - intros _. reflexivity.
  - intro enil. discriminate enil.
  - exact IHh3.
Qed.

Lemma comp_args_nil_form {Γ Ξ n} : deep_args Σ Γ [] Ξ n -> n = nfNil.
Proof. intro h. exact (normal_derivation_comp_args_nil h eq_refl). Qed.

(** The joint inversion of the derivation and the walk at a non-empty argument
    list.  The two are peeled TOGETHER, so the type and the sort the walk
    supplies are the ones the derivation records, which is what the normal
    comparison of the argument needs.  Letting the telescope hold definitions
    is why this is one inversion and not two: a definition consumes a
    declaration without consuming an argument, in both walks at once. *)
Definition comp_args_cons_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args Ξ n =>
      forall a rest, args = a :: rest -> comp_args_typing Γ args Ξ ->
        ∑ nhead nrest A nA s Ξ',
          (n = nfCons nhead nrest) ×
          deep_normal Σ Γ a nhead A nA s ×
          typing Σ Γ A (tSort s) × typing Σ Γ a A ×
          deep_args Σ Γ rest Ξ' nrest × comp_args_typing Γ rest Ξ'
  | _ => unit
  end.

Lemma normal_derivation_comp_args_cons {j} (h : normal_derivation Σ j) :
  comp_args_cons_property j.
Proof.
  induction h; cbn [comp_args_cons_property] in *; try exact tt.
  - intros a rest ea. discriminate ea.
  - intros a0 rest ea hw. injection ea as <- <-. depelim hw.
    exists na', nargs, A, nA, s, (subst_telescope [a] 0 Δ).
    exact (eq_refl, (h2, (t, (t0, (h3, hw))))).
  - intros a rest ea hw. depelim hw. exact (IHh3 a rest ea hw).
Qed.

Lemma comp_args_cons_parts {Γ args Ξ n a rest} :
  args = a :: rest ->
  deep_args Σ Γ args Ξ n -> comp_args_typing Γ args Ξ ->
  ∑ nhead nrest A nA s Ξ',
    (n = nfCons nhead nrest) ×
    deep_normal Σ Γ a nhead A nA s ×
    typing Σ Γ A (tSort s) × typing Σ Γ a A ×
    deep_args Σ Γ rest Ξ' nrest × comp_args_typing Γ rest Ξ'.
Proof.
  intros ea h hw.
  exact (normal_derivation_comp_args_cons h a rest ea hw).
Qed.

(** The walk: two argument lists whose forms agree are compared pairwise, each
    pair at any type its left member has. *)
Theorem comp_args_pairwise {Γ Δ args args' Ξ Ξ' n m} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_args Σ Γ args Ξ n -> deep_args Σ Δ args' Ξ' m ->
  normal_form_eqb Σ n m = true ->
  comp_args_comparison_sound n ->
  comp_args_typing Γ args Ξ -> comp_args_typing Δ args' Ξ' ->
  All2 (fun a b => forall T, typing Σ Γ a T ->
    cumulSpec0 typing Σ Γ Conv a b T) args args'.
Proof.
  induction args as [|a rest ih] in args', Ξ, Ξ', n, m |- *;
    intros hm hn hn' e hsound hw hw'; destruct args' as [|b rest'].
  - constructor.
  - exfalso.
    pose proof (comp_args_nil_form hn) as ->.
    destruct (comp_args_cons_parts eq_refl hn' hw')
      as [nb [mrest [B [mB [sb [Θ' [-> _]]]]]]].
    discriminate e.
  - exfalso.
    pose proof (comp_args_nil_form hn') as ->.
    destruct (comp_args_cons_parts eq_refl hn hw)
      as [na [nrest [A [nA [sa [Θ [-> _]]]]]]].
    discriminate e.
  - destruct (comp_args_cons_parts eq_refl hn hw)
      as [na [nrest [A [nA [sa [Θ [-> [ha [hAs [haA [hrest hwrest]]]]]]]]]]].
    destruct (comp_args_cons_parts eq_refl hn' hw')
      as [nb [mrest [B [mB [sb [Θ' [-> [hb [hBs [hbB [hrest' hwrest']]]]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [eh et].
    cbn [comp_args_comparison_sound] in hsound.
    destruct hsound as [hhead htail].
    constructor.
    + intros T hT.
      exact (hhead Γ Δ a b A B nb nA mB sa sb T hm ha hb
        (comp_sorted_at_here hAs) (comp_sorted_at_here hBs) haA hbB eh hT).
    + exact (ih rest' Θ Θ' nrest mrest hm hrest hrest' et htail hwrest hwrest').
Qed.

(** The two forms the congruences want, built with the certificate
    development's assemblers, which take only a walk and a pairwise relation and
    so needed no change. *)
Corollary comp_args_cumul_ctx_inst {Γ Δ args args' Ξ Ξ' n m} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_args Σ Γ args Ξ n -> deep_args Σ Δ args' Ξ' m ->
  normal_form_eqb Σ n m = true ->
  comp_args_comparison_sound n ->
  comp_args_typing Γ args Ξ -> comp_args_typing Δ args' Ξ' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' Ξ.
Proof.
  intros hm hn hn' e hsound hw hw'.
  exact (cumul_ctx_inst_of_conv_pairs wfΣ Γ args args' Ξ
    (comp_args_typing_ctx_inst hw)
    (comp_args_pairwise hm hn hn' e hsound hw hw')).
Qed.

(** ** The projection node

    The parameters are compared by the argument level, the scrutinee by its own
    neutral property at the inductive type the node's typing gives it, and the
    rest is the certificate development's chain, whose steps take only typings
    and conversions.  Every typing the chain needs comes from
    [annotated_projection_inversion] on the node's own typing. *)
Lemma comp_neutral_proj_inv {Γ t p ni nparams sp nc T s} :
  deep_neutral Σ Γ t (nfProj p ni nparams sp nc) T s ->
  ∑ u params c md id cd pd Tc src,
    (t = tProj p u params sp c) × (ni = normal_instance u) ×
    declared_projection Σ p md id cd pd ×
    deep_args Σ Γ params
      (List.rev (subst_instance u (ind_params md : context))) nparams ×
    deep_neutral Σ Γ c nc Tc src.
Proof.
  intro h. unfold deep_neutral in h.
  dependent induction h; eauto; try congruence.
  match goal with
  | H : nfProj _ _ _ _ _ = nfProj _ _ _ _ _ |- _ =>
    injection H as ep ei eparams es enc
  end.
  subst.
  exists u, params, c, mdecl, idecl, cdecl, pdecl, Tc, src.
  refine (eq_refl, (eq_refl, (_, (_, _)))); eassumption.
Qed.

Theorem comp_neutral_proj_comparison {p u nparams sp nc} :
  comp_args_comparison_sound nparams -> CompNeutralComparisonAt nc ->
  CompNeutralComparisonAt (nfProj p (normal_instance u) nparams sp nc).
Proof.
  intros hpar hscrut Γ Δ t w A B s s' m T T' hm ht hw e htT hwT'.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eScrut].
  apply andb_true_iff in e0 as [e1 eSort].
  apply andb_true_iff in e1 as [e2 eParams].
  apply andb_true_iff in e2 as [eProj eInst].
  apply eqb_eq in eProj. subst projection.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_neutral_proj_inv ht)
    as [u0 [params [c [md [id [cd [pd [Tc [src
      [-> [eu0 [hd [hargs hc]]]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_neutral_proj_inv hw)
    as [v0 [params' [c' [md' [id' [cd' [pd' [Tc' [src'
      [-> [ev0 [hd' [hargs' hc']]]]]]]]]]]]].
  apply normal_instance_injective in ev0. subst v0.
  destruct (annotated_projection_unique hd hd') as [-> [-> [-> ->]]].
  (* the two nodes' typings supply everything the chain needs *)
  destruct (annotated_projection_inversion htT)
    as [mdL [idL [cdL [pdL [hdL [cuL [hct [hlen [hiL [hfieldL [hsort _]]]]]]]]]]].
  assert (mdL = md' /\ idL = id' /\ cdL = cd' /\ pdL = pd') as [-> [-> [-> ->]]].
  { pose proof hd' as hg. pose proof hdL as hg'.
    unshelve eapply declared_projection_to_gen in hg; tea.
    unshelve eapply declared_projection_to_gen in hg'; tea.
    pose proof (declared_projection_inj hg' hg). intuition congruence. }
  destruct (annotated_projection_inversion hwT')
    as [mdR [idR [cdR [pdR [hdR [cuR [hct' [hlen' [hiR0 [hfieldR [hsort' _]]]]]]]]]]].
  assert (mdR = md' /\ idR = id' /\ cdR = cd' /\ pdR = pd') as [-> [-> [-> ->]]].
  { pose proof hd' as hg. pose proof hdR as hg'.
    unshelve eapply declared_projection_to_gen in hg; tea.
    unshelve eapply declared_projection_to_gen in hg'; tea.
    pose proof (declared_projection_inj hg' hg). intuition congruence. }
  (* the scrutinees, compared at the left node's inductive type *)
  pose proof (hscrut Γ Δ c c' Tc Tc' src src' _ _ _ hm hc hc' eScrut hct hct')
    as cScrut.
  (* the parameters *)
  pose proof (ept_cstr_telescope (typing_wf_local hct)
    (declared_projection_constructor' hd') cuL) as hwparsL.
  assert (hwPL : wf_local Σ (Γ ,,, subst_instance u md'.(ind_params))).
  { unfold cstr_telescope in hwparsL. rw app_context_assoc in hwparsL.
    exact (All_local_env_app_inv hwparsL).1. }
  pose proof (ept_cstr_telescope (typing_wf_local hct')
    (declared_projection_constructor' hd') cuR) as hwparsR.
  assert (hwPR : wf_local Σ (Δ ,,, subst_instance v md'.(ind_params))).
  { unfold cstr_telescope in hwparsR. rw app_context_assoc in hwparsR.
    exact (All_local_env_app_inv hwparsR).1. }
  pose proof (comp_args_cumul_ctx_inst hm hargs hargs' eParams hpar
    (comp_args_typing_of_ctx_inst hwPL hiL)
    (comp_args_typing_of_ctx_inst hwPR hiR0)) as hTyped.
  destruct (cumul_ctx_inst_subslet hwPL hTyped)
    as [hiR [ss [ss' [hcs [hcs' hsub2]]]]].
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ params params' _ hTyped
    (fun t0 u0 A0 h => h.1)) as hConvArgs.
  pose proof (projection_scrutinee_right hd' hiR hConvArgs hct
    (cumul_typing wfΣ _ _ _ _ _ cScrut).2) as htcu'.
  (* the congruence, then the annotation *)
  assert (cStep : cumulSpec0 typing Σ Γ Conv
    (tProj p u params sp c) (tProj p u params' sp c')
    (subst0 (c :: List.rev params) (proj_type pd')@[u])).
  { eapply cumul_Proj;
      [exact hd'|apply compare_sort_refl|exact (typing_wf_sort wfΣ hfieldL)
      |apply cmp_universe_instance_refl; intro z; reflexivity
      |exact cuL|exact cuL|exact hlen|exact hfieldL|exact hConvArgs
      |exact cScrut|exact hsort]. }
  pose proof (declared_projection_sorting hd' htcu' hlen' hiR) as hM0su.
  assert (hM0sp : typing Σ Γ
    (subst0 (c' :: List.rev params') (proj_type pd')@[u]) (tSort sp)).
  { eapply (typing_retype_sort_eqb wfΣ);
      [exact (typing_wf_sort wfΣ hfieldL)| |exact hM0su].
    apply normal_sort_eqb_spec. now symmetry. }
  assert (htMid : typing Σ Γ (tProj p u params' sp c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])).
  { eapply type_Proj;
      [exact hd'|exact cuL|exact htcu'|exact hlen'|exact hiR|exact hM0sp
      |exact hsort]. }
  assert (hsu : eq_sort Σ (subst_instance_sort u (proj_sort pd')) field_sort).
  { etransitivity;
      [exact (compare_sort_instances_agree (proj_sort pd')
        (proj1 (normal_instance_eqb_spec Σ u v) eInst))|exact hsort']. }
  pose proof (normal_projection_field_instance_conv wfΣ hd'
    (proj1 (normal_instance_eqb_spec Σ u v) eInst) cuR
    htcu' hlen' hiR) as cMB.
  assert (htwΔ : typing Σ Δ (tProj p v params' field_sort c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[v])).
  { eapply type_Proj;
      [exact hd'|exact cuR|exact hct'|exact hlen'|exact hiR0|exact hfieldR
      |exact hsort']. }
  assert (htw : typing Σ Γ (tProj p v params' field_sort c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])).
  { eapply type_Cumul;
      [exact (normal_ctx_bridge_typing wfΣ hm htwΔ)|exact hM0su|].
    now apply cumul_Sym. }
  pose proof (cumul_typing wfΣ _ _ _ _ _ cStep) as [htA0 htMidA0].
  pose proof (typing_unique_path wfΣ Γ (tProj p u params' sp c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])
    (subst0 (c :: List.rev params) (proj_type pd')@[u])
    htMid htMidA0) as hpath.
  pose proof (typing_along_cumul_path Γ (tProj p v params' field_sort c')
    _ _ hpath htw) as htwA0.
  pose proof (normal_projection_annotation_alpha wfΣ Γ p u v params'
    sp field_sort c' (subst0 (c :: List.rev params) (proj_type pd')@[u])
    htMidA0 htwA0 eInst eSort) as cAlpha.
  pose proof (cumul_Trans typing Σ Γ Conv
    (tProj p u params sp c) (tProj p u params' sp c')
    (tProj p v params' field_sort c')
    (subst0 (c :: List.rev params) (proj_type pd')@[u])
    (typing_closed_context htA0) cStep cAlpha) as cFull.
  exact (conversion_along_cumul_path Γ Conv
    (tProj p u params sp c) (tProj p v params' field_sort c') _ T
    (typing_unique_path wfΣ Γ (tProj p u params sp c) _ T htA0 htT) cFull).
Qed.

(** ** The context level

    Two contexts whose forms agree extend the bridge, which is what lets a
    comparison go under the binders a case opens.  The typings each declaration
    needs are the ones the two contexts' own well formedness carries, so this
    level asks for nothing the certificate version does not already ask for. *)
Definition comp_context_inv_property (j : normalization_judgment) : Type :=
  match j with
  | nj_context Γ Δ n =>
      (Δ = [] -> n = nfNil) ×
      (forall na s A Θ, Δ = vass na s A :: Θ ->
        ∑ nA nΘ,
          (n = nfCons (nfAssum na.(binder_relevance) s nA) nΘ) ×
          deep_context Σ Γ Θ nΘ ×
          deep_type Σ (Γ ,,, Θ) A nA s) ×
      (forall na s b A Θ, Δ = vdef na s b A :: Θ ->
        ∑ nA nb nΘ,
          (n = nfCons (nfDef na.(binder_relevance) s nA nb) nΘ) ×
          deep_context Σ Γ Θ nΘ ×
          deep_type Σ (Γ ,,, Θ) A nA s ×
          deep_normal Σ (Γ ,,, Θ) b nb A nA s)
  | _ => unit
  end.

Lemma normal_derivation_comp_context_inv {j} (h : normal_derivation Σ j) :
  comp_context_inv_property j.
Proof.
  induction h; cbn [comp_context_inv_property] in *; try exact tt.
  - split; [reflexivity|]. split; intros; discriminate.
  - split; [intro eq0; discriminate eq0|].
    split.
    + intros na0 s0 A0 Θ eq0. injection eq0 as <- <- <- <-.
      exists nA, nΔ. exact (eq_refl, (h1, h2)).
    + intros; discriminate.
  - split; [intro eq0; discriminate eq0|].
    split.
    + intros; discriminate.
    + intros na0 s0 b0 A0 Θ eq0. injection eq0 as <- <- <- <- <-.
      exists nA, nb, nΔ. exact (eq_refl, (h1, (h2, h3))).
Qed.

Fixpoint comp_context_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfAssum _ _ nA) tail =>
      CompTypeComparisonAt nA × comp_context_comparison_sound tail
  | nfCons (nfDef _ _ nA nb) tail =>
      CompTypeComparisonAt nA × CompNormalComparisonAt nb ×
      comp_context_comparison_sound tail
  | _ => Empty_set
  end.

Theorem comp_context_bridge_ext Γ Δ Ξ0 Θ :
  forall Θ' nΘ nΘ',
  normal_ctx_move Σ Γ Ξ0 -> normal_ctx_data_eq Δ Ξ0 -> wf_local Σ Ξ0 ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ nΘ ->
  deep_context Σ Δ Θ' nΘ' ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  comp_context_comparison_sound nΘ ->
  ∑ Ξ, normal_ctx_move Σ (Γ ,,, Θ) (Ξ0 ,,, Ξ) ×
       normal_ctx_data_eq Θ' Ξ × wf_local Σ (Ξ0 ,,, Ξ).
Proof.
  induction Θ as [|d Θ ih];
    intros Θ' nΘ nΘ' hm0 he0 hw0 hwL hwR hL hR e hsound.
  - pose proof ((normal_derivation_comp_context_inv hL).1 eq_refl) as ->.
    destruct Θ' as [|d' Θ'].
    + exact (existT _ ([] : context) (hm0, (normal_ctx_data_eq_refl, hw0))).
    + destruct d' as [na' [b'|] A' s'].
      * destruct ((normal_derivation_comp_context_inv hR).2.2 na' s' b' A' Θ'
          eq_refl) as [nA' [nb' [nΘ0 [-> _]]]].
        discriminate e.
      * destruct ((normal_derivation_comp_context_inv hR).2.1 na' s' A' Θ'
          eq_refl) as [nA' [nΘ0 [-> _]]].
        discriminate e.
  - destruct d as [na [b|] A sd].
    + destruct ((normal_derivation_comp_context_inv hL).2.2 na sd b A Θ eq_refl)
        as [nA [nb [nΘ0 [-> [hΘ [hA hb]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl)
             as [nA' [nb' [nΘ0' [-> [hΘ' [hA' hb']]]]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eBody].
           apply andb_true_iff in e1 as [e2 eType].
           apply andb_true_iff in e2 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [comp_context_comparison_sound] in hsound.
           destruct hsound as [hTA [hNb hrest]].
           pose proof (All_local_env_tip hwL) as [hwLΘ hjL].
           pose proof (All_local_env_tip hwR) as [hwRΘ hjR].
           cbn in hjL, hjR.
           destruct hjL as [hbL [sdL [hAtyL [esL relL]]]].
           destruct hjR as [hbR [sdR [hAtyR [esR relR]]]].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hm0 he0 hw0 hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app; [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType) as cA.
           pose proof (hNb (Γ ,,, Θ) (Δ ,,, Θ') b b' A A' nb' nA nA' sd sd' A
             hmΘ hb hb' (comp_sorted_at_here hAtyL)
             (comp_sorted_at_here hAtyR) hbL hbR eBody hbL) as cb.
           destruct (normal_ctx_bridge_vdef_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA cb eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vdef na' sd b' A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> _]]].
           discriminate e.
    + destruct ((normal_derivation_comp_context_inv hL).2.1 na sd A Θ eq_refl)
        as [nA [nΘ0 [-> [hΘ hA]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl) as [nA' [nb' [nΘ0' [-> _]]]].
           discriminate e.
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> [hΘ' hA']]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eType].
           apply andb_true_iff in e1 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [comp_context_comparison_sound] in hsound.
           destruct hsound as [hTA hrest].
           pose proof (All_local_env_tip hwL) as [hwLΘ hjL].
           pose proof (All_local_env_tip hwR) as [hwRΘ hjR].
           cbn in hjL, hjR.
           destruct hjL as [_ (sdL & hAtyL & esL & relL)].
           destruct hjR as [_ (sdR & hAtyR & esR & relR)].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hm0 he0 hw0 hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app; [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType) as cA.
           destruct (normal_ctx_bridge_vass_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vass na' sd A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
Qed.

Theorem comp_context_bridge Γ Δ Θ :
  forall Θ' nΘ nΘ',
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ nΘ ->
  deep_context Σ Δ Θ' nΘ' ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  comp_context_comparison_sound nΘ ->
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros Θ' nΘ nΘ' [Ξ0 [hm0 [he0 hw0]]] hwL hwR hL hR e hsound.
  destruct (comp_context_bridge_ext Γ Δ Ξ0 Θ Θ' nΘ nΘ'
    hm0 he0 hw0 hwL hwR hL hR e hsound) as [Ξ [hmΞ [heΞ hwΞ]]].
  exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
  unfold app_context. apply All2_app; [exact heΞ|exact he0].
Qed.

(** ** The branch level

    Each branch's body is compared under the bridge its own branch context
    opens, and the typings the comparison needs are the ones a case node's
    typing already carries for every branch, which is why they are asked for in
    the shape [case_branch_typing] gives them. *)
Fixpoint comp_branches_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfBranch nctx _ nb) tail =>
      comp_context_comparison_sound nctx × CompNormalComparisonAt nb ×
      comp_branches_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_branches_inv_property (j : normalization_judgment) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      (ctors = [] -> brs = [] × n = nfNil) ×
      (forall cdecl ctors', ctors = cdecl :: ctors' ->
        ∑ br brs' s nctx nty nb nbs,
          (brs = br :: brs') ×
          (n = nfCons (nfBranch nctx nty nb) nbs) ×
          normal_sort_eqb Σ s p.(psort) = true ×
          deep_context Σ Γ
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1 nctx ×
          deep_type Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s ×
          deep_normal Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            br.(bbody) nb
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s ×
          deep_branches Σ Γ ci md id p (S k) ctors' brs' nbs)
  | _ => unit
  end.

Lemma normal_derivation_comp_branches_inv {j} (h : normal_derivation Σ j) :
  comp_branches_inv_property j.
Proof.
  induction h; cbn [comp_branches_inv_property] in *; try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros cdecl0 ctors0 eq0. injection eq0 as <- <-.
    exists br, brs, s, nctx, nty, nb, nbs.
    exact (eq_refl, (eq_refl, (e, (h1, (h2, (h3, h4)))))).
Qed.

(** The typings of the branches, in the shape [case_branch_typing] carries
    them: the branch context's well formedness, the body's typing and the
    branch type's sorting at the predicate's sort. *)
Definition comp_branch_typings (Γ : context) (ci : case_info)
    (md : mutual_inductive_body) (id : one_inductive_body)
    (p : predicate term) (ptm : term) (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)) : Type :=
  All2i (fun i cdecl br =>
    let brctxty := case_branch_type ci.(ci_ind) md id p br ptm i cdecl in
    wf_local Σ (Γ ,,, brctxty.1) ×
    typing Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
    typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort p.(psort)))
    k ctors brs.

Theorem comp_branches_comparison Γ Δ ci md id p p' :
  forall ctors k brs brs' nbs nbs',
  normal_ctx_bridge Σ Γ Δ ->
  deep_branches Σ Γ ci md id p k ctors brs nbs ->
  deep_branches Σ Δ ci md id p' k ctors brs' nbs' ->
  normal_form_eqb Σ nbs nbs' = true ->
  comp_branches_comparison_sound nbs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs' ->
  comp_branch_typings Γ ci md id p (case_predicate_term ci md id p) k
    ctors brs ->
  comp_branch_typings Δ ci md id p' (case_predicate_term ci md id p') k
    ctors brs' ->
  cumul_branches (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    Γ p brs brs'
    (case_branch_types ci md id p (case_predicate_term ci md id p) k ctors brs).
Proof.
  induction ctors as [|cdecl ctors ih];
    intros k brs brs' nbs nbs' hm hL hR e hsound halphaL halphaR htyL htyR.
  - destruct ((normal_derivation_comp_branches_inv hL).1 eq_refl) as [-> ->].
    destruct ((normal_derivation_comp_branches_inv hR).1 eq_refl) as [-> _].
    constructor.
  - destruct ((normal_derivation_comp_branches_inv hL).2 cdecl ctors eq_refl)
      as [br [brs0 [sL [nctx [nty [nb [nbs0
        [-> [-> [esL [hctx [hty [hbody hrest]]]]]]]]]]]]].
    destruct ((normal_derivation_comp_branches_inv hR).2 cdecl ctors eq_refl)
      as [br' [brs0' [sR [nctx' [nty' [nb' [nbs0'
        [-> [-> [esR [hctx' [hty' [hbody' hrest']]]]]]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eBody].
    apply andb_true_iff in e1 as [eCtx eType].
    cbn [comp_branches_comparison_sound] in hsound.
    destruct hsound as [hCtxSound [hBodySound hrestSound]].
    depelim halphaL. depelim halphaR.
    depelim htyL. depelim htyR.
    match goal with
    | H : (wf_local Σ (Γ ,,, _) × _)%type |- _ =>
      destruct H as [hwL [hbodyL htyLsort]]
    end.
    match goal with
    | H : (wf_local Σ (Δ ,,, _) × _)%type |- _ =>
      destruct H as [hwR [hbodyR htyRsort]]
    end.
    pose proof (comp_context_bridge Γ Δ _ _ nctx nctx'
      hm hwL hwR hctx hctx' eCtx hCtxSound) as hmBody.
    pose proof (hBodySound _ _ (bbody br) (bbody br') _ _ nb' nty nty' sL sR
      _ hmBody hbody hbody'
      (existT _ p.(psort) (htyLsort, normal_sort_eqb_sym Σ _ _ esL))
      (existT _ p'.(psort) (htyRsort, normal_sort_eqb_sym Σ _ _ esR))
      hbodyL hbodyR eBody hbodyL) as cBody.
    cbn [case_branch_types]. constructor.
    1:{ split.
      - transitivity (cstr_branch_context ci md cdecl); [exact a|now symmetry].
      - rw -(case_branch_context_eq (p := p) a). exact cBody. }
    exact (ih (S k) brs0 brs0' nbs0 nbs0' hm hrest hrest' eTail hrestSound
      halphaL halphaR htyL htyR).
Qed.

(** ** The case nodes

    A case node holds its parameters and indices, the context its predicate
    opens, its return type, its branches and its scrutinee, so its comparison
    draws on every level.  The assembly is the certificate development's
    [case_comparison_assembled], which takes only typings and conversions; what
    is done here is to produce the component comparisons and to read the
    typings off the node's own typing with [annotated_case_parts]. *)
Lemma comp_neutral_case_inv {Γ t ind npar r pso ni nparams nctx nret nbs nc
    T s md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  deep_neutral Σ Γ t
    (nfCase ind npar r pso ni nparams nctx nret nbs nc nfNil) T s ->
  ∑ ci p c brs md' id' si Tc,
    (t = tCase ci p c brs) ×
    (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) × (ci.(ci_relevance) = r) ×
    (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
    declared_inductive Σ ci.(ci_ind) md' id' ×
    (p.(psort) = s) ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md' id' p.(puinst))) nparams ×
    deep_context Σ Γ (case_predicate_context ci.(ci_ind) md' id' p) nctx ×
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
      p.(preturn) nret s ×
    deep_branches Σ Γ ci md' id' p 0 id'.(ind_ctors) brs nbs ×
    deep_neutral Σ Γ c nc Tc si.
Proof.
  intros hd hrel h. unfold deep_neutral in h.
  dependent induction h; eauto; try congruence.
  - injection H; intros; subst.
    exists ci, p, c, brs, mdecl, idecl, si, Tc.
    refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
      (d, ((ncc_sort _ _ _ _ _ _ n), (_, (_, (_, (_, _))))))))))));
      eassumption.
  - exfalso.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    injection H; intros; subst.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
Qed.

Theorem comp_neutral_case_comparison {ind npar rel pso ui
    nparams nctx nret nbs nc md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeComparisonAt nret ->
  comp_branches_comparison_sound nbs ->
  CompNeutralComparisonAt nc ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hbrsS hscrutS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT'.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  destruct (comp_neutral_case_inv hd hrel ht) as
    [ci [p [c [brs [mdL [idL [siL [TcL hLL]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [esL
    [hargsL [hctxL [hretL [hbrsL hcL]]]]]]]]]]]].
  destruct (comp_neutral_case_inv hd hrel hw) as
    [ci2 [p2 [c2 [brs2 [mdR [idR [siR [TcR hRR]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [esR
    [hargsR [hctxR [hretR [hbrsR hcR]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2 s s'.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  (* the two nodes' typings *)
  destruct (annotated_case_parts htT)
    as [psL [mdL' [idL' [hdL' [hretTL [htcL [hsideL hbrtL]]]]]]].
  assert (mdL' = md /\ idL' = id) as [-> ->].
  { pose proof hdL' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  destruct (annotated_case_parts hwT')
    as [psR [mdR' [idR' [hdR' [hretTR [htcR [hsideR hbrtR]]]]]]].
  assert (mdR' = md /\ idR' = id) as [-> ->].
  { pose proof hdR' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  (* the typing's predicate sort is the node's *)
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ epsTR].
  subst psL psR.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  (* the parameters and indices *)
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst hm hargsL hargsR eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)).
  (* the predicate context *)
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (comp_context_bridge_ext Γ Δ Ξ0 _ _ _ _
    hm0 he0 hw0 hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ (Γ ,,, case_predicate_context ind md id p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  (* the branches *)
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs).
  { destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs2).
  { destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbtyL : comp_branch_typings Γ (mk_case_info ind npar rel) md id p
    (case_predicate_term (mk_case_info ind npar rel) md id p) 0
    id.(ind_ctors) brs).
  { destruct hbrtL as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  assert (hbtyR : comp_branch_typings Δ (mk_case_info ind npar rel) md id p2
    (case_predicate_term (mk_case_info ind npar rel) md id p2) 0
    id.(ind_ctors) brs2).
  { destruct hbrtR as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  pose proof (cbrs := comp_branches_comparison Γ Δ _ md id p p2
    id.(ind_ctors) 0 brs brs2 nbs nbs2 hm hbrsL hbrsR eBrs hbrsS hbcL hbcR
    hbtyL hbtyR).
  pose proof (cscrut := hscrutS Γ Δ c c2 TcL TcR siL siR nc2 _ _
    hm hcL hcR eScrut htcL htcR).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  exact (conversion_retype wfΣ cstep htT).
Qed.

(** ** The case node on an inductive without constructors

    There are no branches to compare, and the scrutinee is at an IRRELEVANT
    inductive, so its comparison is proof irrelevance rather than anything the
    normalizer provides: the declaration's relevance is what the two scrutinees
    are compared by, once the right one is retyped at the left's inductive
    type, which the parameter comparison gives.  So this node asks nothing of
    the scrutinee's form. *)
Lemma comp_neutral_case_empty_inv {Γ t ind npar r pso ni nparams nctx nret nc
    T s md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ t
    (nfCase ind npar r pso ni nparams nctx nret nfNil nc nfNil) T s ->
  ∑ ci p c md' id',
    (t = tCase ci p c []) ×
    (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) × (ci.(ci_relevance) = r) ×
    (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
    declared_inductive Σ ci.(ci_ind) md' id' ×
    (id'.(ind_ctors) = []) × (p.(psort) = s) ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md' id' p.(puinst))) nparams ×
    deep_context Σ Γ (case_predicate_context ci.(ci_ind) md' id' p) nctx ×
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
      p.(preturn) nret s.
Proof.
  intros hd hrel h. unfold deep_neutral in h.
  dependent induction h; eauto; try congruence.
  - exfalso.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    injection H; intros; subst.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
  - injection H; intros; subst.
    exists ci, p, c, mdecl, idecl.
    refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
      (d, (_, ((ncc_sort _ _ _ _ _ _ n), (_, (_, _)))))))))));
      eassumption.
Qed.

Theorem comp_neutral_case_empty_comparison {ind npar rel pso ui
    nparams nctx nret nc md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeComparisonAt nret ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nfNil nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT'.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  pose proof (nfNil_eqb_shape (Σ := Σ) eBrs) as ->.
  destruct (comp_neutral_case_empty_inv hd hrel ht) as
    [ci [p [c [mdL [idL hLL]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [ectL [esL
    [hargsL [hctxL hretL]]]]]]]]]]].
  destruct (comp_neutral_case_empty_inv hd hrel hw) as
    [ci2 [p2 [c2 [mdR [idR hRR]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [ectR [esR
    [hargsR [hctxR hretR]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2 s s'.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  destruct (annotated_case_parts htT)
    as [psL [mdL' [idL' [hdL' [hretTL [htcL [hsideL hbrtL]]]]]]].
  assert (mdL' = md /\ idL' = id) as [-> ->].
  { pose proof hdL' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  destruct (annotated_case_parts hwT')
    as [psR [mdR' [idR' [hdR' [hretTR [htcR [hsideR hbrtR]]]]]]].
  assert (mdR' = md /\ idR' = id) as [-> ->].
  { pose proof hdR' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdg hx). intuition congruence. }
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ epsTR].
  subst psL psR.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst hm hargsL hargsR eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)).
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (comp_context_bridge_ext Γ Δ Ξ0 _ _ _ _
    hm0 he0 hw0 hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ (Γ ,,, case_predicate_context ind md id p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  (* the scrutinees are compared by irrelevance, which the declaration gives *)
  destruct (annotated_validity htcL) as [sI hI].
  pose proof (annotated_ind_node_sort wfΣ hdL hI) as hIsort.
  pose proof (annotated_ind_is_irrelevant wfΣ hdL hrel hI) as hirr.
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  assert (cInd : cumulSpec0 typing Σ Γ Conv
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ind p2.(puinst) (p2.(pparams) ++ p2.(pindices)))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind; [exact hwΓ|exact hdL|exact cuL|exact cuR|exact hu|
      exact hargsPlain]. }
  assert (htcR2 : typing Σ Γ c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { eapply type_Cumul; [exact htcR'|exact hIsort|now apply cumul_Sym]. }
  assert (cscrut : cumulSpec0 typing Σ Γ Conv c c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices))))
    by (eapply cumul_PI; [exact htcL|exact htcR2|exact hirr]).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    All3_nil cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  exact (conversion_retype wfΣ cstep htT).
Qed.

(** ** The case node of the irrelevant singleton rule

    The node carries the two type presentations its guard compared, and they
    are asked nothing: the congruence does not read them.  As at the node for
    an inductive without constructors, the scrutinee stands at an irrelevant
    inductive, so the two scrutinees are compared by irrelevance. *)
Lemma comp_neutral_case_irrel_inv {Γ t ind npar r pso ni nparams nctx nret
    nbs nc nl nr T s} :
  deep_neutral Σ Γ t
    (nfCase ind npar r pso ni nparams nctx nret nbs nc
      (nfCons nl (nfCons nr nfNil))) T s ->
  ∑ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs),
    (t = tCase ci p c brs) ×
    (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) × (ci.(ci_relevance) = r) ×
    (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
    (p.(psort) = s) ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams ×
    deep_context Σ Γ
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx ×
    deep_type Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
      p.(preturn) nret s ×
    deep_branches Σ Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
      [d.(ic_cdecl)] [d.(ic_branch)] nbs.
Proof.
  intro h. unfold deep_neutral in h.
  dependent induction h; eauto; try congruence.
  injection H; intros; subst.
  exists ci, p, c, brs, d.
  refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
    ((ncc_sort _ _ _ _ _ _ n), (_, (_, (_, _))))))))));
    eassumption.
Qed.

Theorem comp_neutral_case_irrel_comparison {ind npar rel pso ui
    nparams nctx nret nbs nc nl nr} :
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeComparisonAt nret ->
  comp_branches_comparison_sound nbs ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc (nfCons nl (nfCons nr nfNil))).
Proof.
  intros hparS hctxS hretS hbrsS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT'.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  destruct nts2; cbn [normal_form_eqb] in eTests; try discriminate.
  apply andb_true_iff in eTests as [eL eTests2].
  destruct nts2_2; cbn [normal_form_eqb] in eTests2; try discriminate.
  apply andb_true_iff in eTests2 as [eR eNil].
  destruct nts2_2_2; try discriminate eNil. clear eNil.
  destruct (comp_neutral_case_irrel_inv ht) as [ci [p [c [brs [dL hLL]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [esL
    [hargsL [hctxL [hretL hbrsL]]]]]]]]]].
  destruct (comp_neutral_case_irrel_inv hw) as [ci2 [p2 [c2 [brs2 [dR hRR]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [esR
    [hargsR [hctxR [hretR hbrsR]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof dL.(ic_declared) as hdL.
  pose proof dR.(ic_declared) as hdR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  rw eMd in hdR hbrsR hretR hctxR hargsR.
  rw eId in hdR hbrsR hretR hctxR hargsR.
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2 s s'.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eInst) as hu.
  pose proof dL.(ic_one_constructor) as eCtorsL.
  pose proof dR.(ic_one_constructor) as eCtorsR.
  rw eId eCtorsL in eCtorsR. injection eCtorsR as eCd.
  rw -eCd in hbrsR.
  pose proof dL.(ic_one_branch) as eBrL.
  pose proof dR.(ic_one_branch) as eBrR.
  rw -eBrL in hbrsL. rw -eBrR in hbrsR.
  (* the two nodes' typings *)
  destruct (annotated_case_parts htT)
    as [psL [mdL' [idL' [hdL' [hretTL [htcL [hsideL hbrtL]]]]]]].
  assert (mdL' = dL.(ic_mdecl) /\ idL' = dL.(ic_idecl)) as [-> ->].
  { pose proof hdL' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdLg hx). intuition congruence. }
  destruct (annotated_case_parts hwT')
    as [psR [mdR' [idR' [hdR' [hretTR [htcR [hsideR hbrtR]]]]]]].
  assert (mdR' = dL.(ic_mdecl) /\ idR' = dL.(ic_idecl)) as [-> ->].
  { pose proof hdR' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof (declared_inductive_inj hdLg hx). intuition congruence. }
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ epsTR].
  subst psL psR.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst hm hargsL hargsR eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)).
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (comp_context_bridge_ext Γ Δ Ξ0 _ _ _ _
    hm0 he0 hw0 hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p)
    (Δ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ
    (Γ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  (* the branches, along the single declared constructor *)
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl)) [dL.(ic_cdecl)] brs).
  { rw -eCtorsL. destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl)) [dL.(ic_cdecl)] brs2).
  { rw -eCtorsL. destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbtyL : comp_branch_typings Γ (mk_case_info ind npar rel)
    dL.(ic_mdecl) dL.(ic_idecl) p
    (case_predicate_term (mk_case_info ind npar rel)
      dL.(ic_mdecl) dL.(ic_idecl) p) 0 [dL.(ic_cdecl)] brs).
  { rw -eCtorsL. destruct hbrtL as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  assert (hbtyR : comp_branch_typings Δ (mk_case_info ind npar rel)
    dL.(ic_mdecl) dL.(ic_idecl) p2
    (case_predicate_term (mk_case_info ind npar rel)
      dL.(ic_mdecl) dL.(ic_idecl) p2) 0 [dL.(ic_cdecl)] brs2).
  { rw -eCtorsL. destruct hbrtR as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  pose proof (cbrs := comp_branches_comparison Γ Δ _ dL.(ic_mdecl)
    dL.(ic_idecl) p p2 [dL.(ic_cdecl)] 0 brs brs2 nbs nbs2
    hm hbrsL hbrsR eBrs hbrsS hbcL hbcR hbtyL hbtyR).
  (* the scrutinees, by irrelevance *)
  destruct (annotated_validity htcL) as [sI hI].
  pose proof (annotated_ind_node_sort wfΣ hdL hI) as hIsort.
  pose proof (annotated_ind_is_irrelevant wfΣ hdL dL.(ic_relevance) hI)
    as hirr.
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  assert (cInd : cumulSpec0 typing Σ Γ Conv
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ind p2.(puinst) (p2.(pparams) ++ p2.(pindices)))
    (tSort dL.(ic_idecl).(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind; [exact hwΓ|exact hdL|exact cuL|exact cuR|exact hu|
      exact hargsPlain]. }
  assert (htcR2 : typing Σ Γ c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { eapply type_Cumul; [exact htcR'|exact hIsort|now apply cumul_Sym]. }
  assert (cscrut : cumulSpec0 typing Σ Γ Conv c c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices))))
    by (eapply cumul_PI; [exact htcL|exact htcR2|exact hirr]).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  exact (conversion_retype wfΣ cstep htT).
Qed.

(** ** The spine level

    A spine carries a conversion of its two heads along, one application at a
    time.  The certificate's rule carries the typing of the head at the product
    its step stores; the computational rule does not, and that typing is
    recovered from the typing of the WHOLE application instead, by
    [annotated_mkApps_head] and [inversion_App_parts].  This is also why the
    walk is given the application's typing rather than the head's: the type a
    spine ends at is the node's recorded one, and nothing says the application
    is typed there. *)
Fixpoint comp_spine_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfArg _ _ _ nA nB narg) tail =>
      CompTypeComparisonAt nA × CompTypeComparisonAt nB ×
      CompNormalComparisonAt narg × comp_spine_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_spine_inv_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ h T args n A =>
      ((n = nfNil -> args = [] × A = T) ×
       (forall r sa sb nA nB narg rest,
        n = nfCons (nfArg r sa sb nA nB narg) rest ->
        ∑ a args0,
          (args = a :: args0) ×
          (r = a.(aa_name).(binder_relevance)) ×
          (sa = a.(aa_sdom)) × (sb = a.(aa_scod)) ×
          deep_type Σ Γ a.(aa_dom) nA a.(aa_sdom) ×
          deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
            a.(aa_cod) nB a.(aa_scod) ×
          deep_normal Σ Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom) ×
          deep_spine Σ Γ
            (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
              h a.(aa_arg))
            (a.(aa_cod){0 := a.(aa_arg)}) args0 rest A))%type
  | _ => unit
  end.

Lemma normal_derivation_comp_spine_inv {j} (h : normal_derivation Σ j) :
  comp_spine_inv_property j.
Proof.
  induction h; cbn [comp_spine_inv_property] in *; try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros r sa sb nA' nB' narg' rest eq0.
    injection eq0 as <- <- <- <- <- <-.
    exists a, args. subst rest.
    refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (_, (_, (_, _)))))));
      eassumption.
Qed.

Theorem comp_spine_comparison Γ Δ :
  forall nargs nargs' T T' A B args args' f g T0 T0' Tf,
  normal_ctx_bridge Σ Γ Δ ->
  deep_spine Σ Γ f T args nargs A ->
  deep_spine Σ Δ g T' args' nargs' B ->
  normal_form_eqb Σ nargs nargs' = true ->
  comp_spine_comparison_sound nargs ->
  typing Σ Γ (mkApps f args) T0 ->
  typing Σ Δ (mkApps g args') T0' ->
  cumulSpec0 typing Σ Γ Conv f g Tf ->
  cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g args') T0.
Proof.
  intro nargs. induction nargs;
    intros nargs' T T' A B args args' f g T0 T0' Tf
      hm hL hR e hsound htL0 htR0 cfg;
    cbn [comp_spine_comparison_sound] in hsound; try solve [destruct hsound].
  - destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct ((normal_derivation_comp_spine_inv hL).1 eq_refl) as [-> _].
    destruct ((normal_derivation_comp_spine_inv hR).1 eq_refl) as [-> _].
    cbn [mkApps] in htL0 |- *.
    exact (conversion_retype wfΣ cfg htL0).
  - destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct nargs1; try solve [destruct hsound].
    destruct hsound as [hDom [hCod [hArg hrest]]].
    destruct nargs'1; cbn [normal_form_eqb] in e; try discriminate.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eArg].
    apply andb_true_iff in e1 as [e2 eCod].
    apply andb_true_iff in e2 as [e3 eDom].
    apply andb_true_iff in e3 as [e4 eSB].
    apply andb_true_iff in e4 as [eRel eSA].
    apply eqb_eq in eRel.
    destruct ((normal_derivation_comp_spine_inv hL).2 _ _ _ _ _ _ _ eq_refl)
      as [a [args0 [-> [erL [esaL [esbL [hAL [hBL [hargL hspL]]]]]]]]].
    destruct ((normal_derivation_comp_spine_inv hR).2 _ _ _ _ _ _ _ eq_refl)
      as [b [args0' [-> [erR [esaR [esbR [hAR [hBR [hargR hspR]]]]]]]]].
    subst.
    cbn [mkApps] in htL0, htR0 |- *.
    (* each head is typed at the product its own node stores, which the
       application's typing supplies *)
    destruct (annotated_mkApps_head htL0) as [UL hUL].
    destruct (annotated_mkApps_head htR0) as [UR hUR].
    unfold mkApp in hUL, hUR.
    destruct (inversion_App_parts hUL) as (hjL & hBtyL & htfP & hargTyL).
    destruct (inversion_App_parts hUR) as (hjR & hBtyR & htgP & hargTyR).
    pose proof (cfgP := conversion_retype wfΣ cfg htfP).
    pose proof (hwL := typing_wf_local hBtyL).
    pose proof (hwR := typing_wf_local hBtyR).
    pose proof (cA := hDom Γ Δ _ _ _ _ _ hm hAL hAR
      (ept_vass_typ hjL) (ept_vass_typ hjR) eDom).
    pose proof (hmCod := normal_ctx_bridge_vass wfΣ hm hwL hwR erR cA eSA).
    pose proof (cB := hCod _ _ _ _ _ _ _ hmCod hBL hBR hBtyL hBtyR eCod).
    pose proof (cArg := hArg Γ Δ _ _ _ _ _ _ _ _ _ _ hm hargL hargR
      (comp_sorted_at_here (ept_vass_typ hjL))
      (comp_sorted_at_here (ept_vass_typ hjR))
      hargTyL hargTyR eArg hargTyL).
    assert (htfApp : typing Σ Γ (mkApp a f) ((aa_cod a){0 := aa_arg a})).
    { unfold mkApp. eapply type_App;
        [exact hjL|exact hBtyL|exact htfP|exact hargTyL]. }
    assert (htgApp : typing Σ Δ (mkApp b g) ((aa_cod b){0 := aa_arg b})).
    { unfold mkApp. eapply type_App;
        [exact hjR|exact hBtyR|exact htgP|exact hargTyR]. }
    pose proof (htgAppΓ := normal_ctx_bridge_typing wfΣ hm htgApp).
    pose proof (cStep := normal_app_comparison_step_of_result_conv wfΣ Γ
      (aa_name a) (aa_name b) (aa_sdom a) (aa_sdom b) (aa_scod a) (aa_scod b)
      (aa_dom a) (aa_dom b) (aa_cod a) (aa_cod b) f g (aa_arg a) (aa_arg b)
      ((aa_cod a){0 := aa_arg a})
      hjL hBtyL cA cB cfgP cArg htfApp htgAppΓ erR eSA eSB).
    exact (IHnargs2 _ _ _ _ _ _ _ _ _ _ _ _ hm hspL hspR eTail hrest
      htL0 htR0 cStep).
Qed.

(** ** The block level

    The declared types are compared in the ambient context and the bodies in
    the block's own, so the types come first: their comparison is what BUILDS
    the bridge the bodies are compared under.  The typings are the ones a
    fixed point's typing carries for its block. *)
Fixpoint comp_mfix_comparison_sound (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfMfix _ _ _ nty nb) tail =>
      CompTypeComparisonAt nty × CompNormalComparisonAt nb ×
      comp_mfix_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_mfix_inv_property (j : normalization_judgment) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      ((defs = [] -> n = nfNil) ×
       (forall d ds, defs = d :: ds ->
        ∑ nty nty_lift nb nds,
          (n = nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg)
            d.(dsort) nty nb) nds) ×
          deep_type Σ Γ d.(dtype) nty d.(dsort) ×
          deep_normal Σ (Γ ,,, Ξ) d.(dbody) nb
            (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort) ×
          deep_mfix Σ Γ Ξ ds nds))%type
  | _ => unit
  end.

Lemma normal_derivation_comp_mfix_inv {j} (h : normal_derivation Σ j) :
  comp_mfix_inv_property j.
Proof.
  induction h; cbn [comp_mfix_inv_property] in *; try exact tt.
  - split; [reflexivity|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros d0 ds0 eq0. injection eq0 as <- <-.
    exists nty, nty_lift, nb, nds.
    refine (eq_refl, (_, (_, _))); eassumption.
Qed.

Lemma comp_mfix_types_comparison Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds',
  normal_ctx_bridge Σ Γ Δ ->
  deep_mfix Σ Γ Ξ mfix nds ->
  deep_mfix Σ Δ Ξ' mfix' nds' ->
  normal_form_eqb Σ nds nds' = true ->
  comp_mfix_comparison_sound nds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) mfix' ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    normal_sort_eqb Σ d.(dsort) d'.(dsort) = true) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hm hL hR e hsound htyL htyR.
  - pose proof ((normal_derivation_comp_mfix_inv hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl)
      as [nty' [ntyl' [nb' [nds0' [-> _]]]]].
    discriminate e.
  - destruct ((normal_derivation_comp_mfix_inv hL).2 d ds eq_refl)
      as [nty [ntyl [nb [nds0 [-> [hty [hbody hrest]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_comp_mfix_inv hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl)
        as [nty' [ntyl' [nb' [nds0' [-> [hty' [hbody' hrest']]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel.
      cbn [comp_mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [_ hrestSound]].
      depelim htyL. depelim htyR.
      destruct o as [_ (sL0 & hdtyL & eL0 & _)]. cbn in hdtyL, eL0. subst sL0.
      destruct o0 as [_ (sR0 & hdtyR & eR0 & _)]. cbn in hdtyR, eR0. subst sR0.
      constructor;
        [|exact (ih ds' nds0 nds0' hm hrest hrest' eTail hrestSound htyL htyR)].
      exact (hTy Γ Δ _ _ nty' _ _ hm hty hty' hdtyL hdtyR eType,
        (eRel, eSort)).
Qed.

Theorem comp_mfix_comparison Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds',
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (Γ ,,, Ξ) (Δ ,,, Ξ') ->
  deep_mfix Σ Γ Ξ mfix nds ->
  deep_mfix Σ Δ Ξ' mfix' nds' ->
  normal_form_eqb Σ nds nds' = true ->
  comp_mfix_comparison_sound nds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) Ξ' Δ) mfix' ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    cumulSpec0 typing Σ (Γ ,,, Ξ) Conv d.(dbody) d'.(dbody)
      (lift0 #|Ξ| d.(dtype)) ×
    d.(rarg) = d'.(rarg) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hm hmΞ hL hR e hsound htyL htyR hbodL hbodR.
  - pose proof ((normal_derivation_comp_mfix_inv hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl)
      as [nty' [ntyl' [nb' [nds0' [-> _]]]]].
    discriminate e.
  - destruct ((normal_derivation_comp_mfix_inv hL).2 d ds eq_refl)
      as [nty [ntyl [nb [nds0 [-> [hty [hbody hrest]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_comp_mfix_inv hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl)
        as [nty' [ntyl' [nb' [nds0' [-> [hty' [hbody' hrest']]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel. apply eqb_eq in eRarg.
      cbn [comp_mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [hBody hrestSound]].
      depelim htyL. depelim htyR. depelim hbodL. depelim hbodR.
      destruct o as [_ (sL0 & hdtyL & eL0 & _)]. cbn in hdtyL, eL0. subst sL0.
      destruct o0 as [_ (sR0 & hdtyR & eR0 & _)]. cbn in hdtyR, eR0. subst sR0.
      pose proof (unlift_TermTyp o1) as hbL. cbn in hbL.
      pose proof (unlift_TermTyp o2) as hbR. cbn in hbR.
      pose proof (weakening Σ Γ Ξ d.(dtype) (tSort d.(dsort)) wfΣ
        (typing_wf_local hbL) hdtyL) as hliftL. cbn in hliftL.
      pose proof (weakening Σ Δ Ξ' d'.(dtype) (tSort d'.(dsort)) wfΣ
        (typing_wf_local hbR) hdtyR) as hliftR. cbn in hliftR.
      constructor;
        [|exact (ih ds' nds0 nds0' hm hmΞ hrest hrest' eTail hrestSound
            htyL htyR hbodL hbodR)].
      refine (hTy Γ Δ _ _ nty' _ _ hm hty hty' hdtyL hdtyR eType,
        (_, (eRarg, (eRel, _)))).
      * exact (hBody (Γ ,,, Ξ) (Δ ,,, Ξ') _ _ _ _ nb' ntyl ntyl' _ _ _
          hmΞ hbody hbody'
          (comp_sorted_at_here hliftL) (comp_sorted_at_here hliftR)
          hbL hbR eBody hbL).
      * now apply normal_sort_eqb_spec.
Qed.

(** ** The fixed point node *)
Lemma comp_neutral_fix_inv {Γ t idx nds nargs T s} :
  deep_neutral Σ Γ t (nfFix idx nds nargs) T s ->
  ∑ mfix decl args A',
    (t = mkApps (tFix mfix idx) args) ×
    nth_error mfix idx = Some decl ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs A'.
Proof.
  intro h. unfold deep_neutral in h.
  dependent induction h; eauto; try congruence.
  injection H; intros; subst.
  exists mfix, decl, args, A.
  refine (eq_refl, (_, (_, _))); eassumption.
Qed.

Theorem comp_neutral_fix_comparison {idx nds nargs} :
  comp_mfix_comparison_sound nds ->
  comp_spine_comparison_sound nargs ->
  CompNeutralComparisonAt (nfFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B s s' m T T' hm ht hw e htT hwT'.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (comp_neutral_fix_inv ht) as
    [mfix [decl [args [AL [-> [hnth [hmfL hspL]]]]]]].
  destruct (comp_neutral_fix_inv hw) as
    [mfix' [decl' [args' [AR [-> [hnth' [hmfR hspR]]]]]]].
  (* the two blocks' premises, from the two nodes' typings *)
  destruct (annotated_mkApps_head htT) as [UL hFixL].
  destruct (annotated_mkApps_head hwT') as [UR hFixR].
  destruct (typing_fix_block hFixL) as [hgL [htyL [hbodL hwfL]]].
  destruct (typing_fix_block hFixR) as [hgR [htyR [hbodR hwfR]]].
  pose proof (hwΓ := typing_wf_local htT).
  pose proof (hwΔ := typing_wf_local hwT').
  pose proof (hFixRΓ := normal_ctx_bridge_typing wfΣ hm
    (type_Fix Σ Δ mfix' idx decl' hwΔ hgR hnth' htyR hbodR hwfR)).
  destruct (typing_fix_block hFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ hwfRΓ]]].
  (* the two blocks, definition by definition *)
  pose proof (htypes := comp_mfix_types_comparison Γ Δ _ _
    mfix mfix' nds m1 hm hmfL hmfR eDefs hdefsS htyL htyR).
  pose proof (hbridge := normal_ctx_bridge_fix_context wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    htypes).
  pose proof (hblock := comp_mfix_comparison Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1
    hm hbridge hmfL hmfR eDefs hdefsS htyL htyR hbodL hbodR).
  pose proof (cFix := cumul_Fix typing Σ Γ Conv mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hblock).
  (* and the congruence is carried along the two spines *)
  exact (comp_spine_comparison Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) AL AR args args'
    (tFix mfix idx) (tFix mfix' idx) T T' _
    hm hspL hspR eArgs hargsS htT hwT' cFix).
Qed.

(** ** The applied inductive, as a type and as a term

    Its arguments are compared by the argument level, and the walk the
    congruence wants is the one the node's own typing records.  The node stores
    the declaration, the instance's consistency and the sort equation, so what
    is read off the typing is only the instantiation. *)
Lemma comp_deep_type_whnf_ind_inv {Γ T i nu nargs S} :
  deep_type_whnf Σ Γ T (nfInd i nu nargs) S ->
  ∑ u args mdecl idecl,
    (T = tInd i u args) × (nu = normal_instance u) ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - match goal with
    | H : nfInd _ _ _ = nfInd _ _ _ |- _ => injection H as ei enu enargs
    end.
    subst nu nargs i.
    exists u, args, mdecl, idecl.
    exact (eq_refl, (eq_refl, (d, (c, (e, h))))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfInd _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_type_ind_comparison {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompTypeComparisonAt (nfInd i (normal_instance u) nargs).
Proof.
  intros hat Γ Δ A B m S S' hm hA hB htA htB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [ei eInst].
  apply eqb_eq in ei. subst name.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_type_split hA) as [A' [hRedA hA'whnf]].
  destruct (comp_deep_type_split hB) as [B' [hRedB hB'whnf]].
  destruct (comp_deep_red_type_conv hRedA htA) as [htA' cAA'].
  destruct (comp_deep_red_type_conv hRedB htB) as [htB' cBB'].
  destruct (comp_deep_type_whnf_ind_inv hA'whnf)
    as [u0 [args [mdL [idL [-> [eu0 [hdL [cuL [eSL hargsL]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_deep_type_whnf_ind_inv hB'whnf)
    as [v0 [args' [mdR [idR [-> [ev0 [hdR [cuR [eSR hargsR]]]]]]]]].
  apply normal_instance_injective in ev0. subst v0.
  destruct (typing_ind_args htA' i u args eq_refl)
    as [mdL' [idL' [hdL' [cuL' hiL]]]].
  assert (mdL' = mdL /\ idL' = idL) as [-> ->].
  { pose proof hdL' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof hdL as hy. unshelve eapply declared_inductive_to_gen in hy; tea.
    pose proof (declared_inductive_inj hx hy). intuition congruence. }
  destruct (typing_ind_args htB' i v args' eq_refl)
    as [mdR' [idR' [hdR' [cuR' hiR]]]].
  assert (mdR' = mdR /\ idR' = idR) as [-> ->].
  { pose proof hdR' as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof hdR as hy. unshelve eapply declared_inductive_to_gen in hy; tea.
    pose proof (declared_inductive_inj hx hy). intuition congruence. }
  assert (mdR = mdL /\ idR = idL) as [-> ->].
  { pose proof hdL as hx. unshelve eapply declared_inductive_to_gen in hx; tea.
    pose proof hdR as hy. unshelve eapply declared_inductive_to_gen in hy; tea.
    pose proof (declared_inductive_inj hy hx). intuition congruence. }
  pose proof (hargs := comp_args_cumul_ctx_inst hm hargsL hargsR eArgs hat
    (comp_args_typing_ind_telescope (typing_wf_local htA') hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htB') hdR cuR hiR)).
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  pose proof (cMid := normal_ind_comparison_from_args wfΣ
    (typing_wf_local htA') hdL cuL cuR htA' eSL
    (proj1 (normal_instance_eqb_spec Σ u v) eInst) hargsPlain).
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cMid).2 as htB'Γ.
  assert (cB'B : cumulSpec0 typing Σ Γ Conv (tInd i v args') B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ htB'Γ cB'B) as cB'Br.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cMid|
    exact cB'Br].
Qed.

Lemma comp_deep_normal_whnf_ind_inv {Γ t i nu nargs A nA s} :
  deep_normal_whnf Σ Γ t (nfInd i nu nargs) A nA s ->
  ∑ u args mdecl idecl S,
    (t = tInd i u args) × (nu = normal_instance u) ×
    (A = tSort S) × (nA = nfSort S) ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h. unfold deep_normal_whnf in h.
  depelim h; try discriminate.
  - match goal with
    | H : nfInd _ _ _ = nfInd _ _ _ |- _ => injection H as ei enu enargs
    end.
    subst nu nargs i.
    exists u, args, mdecl, idecl, S.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (d, (c, (e, h2))))))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfInd _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_ind_comparison {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfInd i (normal_instance u) nargs).
Proof.
  intros hat Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_ind_inv ht)
    as [u0 [args [mdL [idL [S [-> [eu0 [-> [-> [hdL [cuL [eSL hargsL]]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_deep_normal_whnf_ind_inv hw)
    as [v [args' [mdR [idR [S' [-> [-> [-> [-> [hdR [cuR [eSR hargsR]]]]]]]]]]]].
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eInd eInst].
  apply eqb_eq in eInd. subst name.
  assert (hAt : deep_type Σ Γ (tInd i u args)
    (nfInd i (normal_instance u) nargs) S).
  { apply comp_deep_type_of_whnf; [apply dn_whnf_ind|].
    eapply dn_type_ind; [exact hdL|exact cuL|exact (typing_wf_sort wfΣ htA)
      |exact eSL|exact hargsL]. }
  assert (hBt : deep_type Σ Δ (tInd i v args')
    (nfInd i (normal_instance v) m2) S').
  { apply comp_deep_type_of_whnf; [apply dn_whnf_ind|].
    eapply dn_type_ind; [exact hdR|exact cuR|exact (typing_wf_sort wfΣ huB)
      |exact eSR|exact hargsR]. }
  assert (e : normal_form_eqb Σ (nfInd i (normal_instance u) nargs)
    (nfInd i (normal_instance v) m2) = true).
  { cbn [normal_form_eqb]. now rw eqb_refl eInst eArgs. }
  pose proof (comp_type_ind_comparison hat Γ Δ (tInd i u args) (tInd i v args')
    (nfInd i (normal_instance v) m2) S S' hm hAt hBt htA huB e) as cInd.
  exact (conversion_along_cumul_path Γ Conv (tInd i u args) (tInd i v args')
    (tSort S) T
    (typing_unique_path wfΣ Γ (tInd i u args) (tSort S) T htA hT) cInd).
Qed.

Corollary comp_normal_ind_comparison {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompNormalComparisonAt (nfInd i (normal_instance u) nargs).
Proof.
  intro hat. apply comp_normal_of_whnf;
    [reflexivity|exact (comp_whnf_ind_comparison hat)].
Qed.

(** ** The cofixpoint node

    A cofixpoint applied to a spine is a value at its inductive type, so this
    is the fixed point's argument at the weak-head layer: the two blocks compare
    definition by definition and the congruence is carried along the two
    spines. *)
Lemma comp_deep_normal_whnf_cofix_inv {Γ t idx nds nargs A nA s} :
  deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ mfix decl args TS,
    (t = mkApps (tCoFix mfix idx) args) ×
    nth_error mfix idx = Some decl ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ (tCoFix mfix idx) decl.(dtype) args nargs TS.
Proof.
  intro h. unfold deep_normal_whnf in h.
  depelim h; try discriminate.
  - match goal with
    | H : nfCoFix _ _ _ = nfCoFix _ _ _ |- _ => injection H as eidx eds eas
    end.
    subst nds nargs idx.
    exists mfix, decl, args, T.
    refine (eq_refl, (_, (_, _))); eassumption.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfCoFix _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_cofix_comparison {idx nds nargs} :
  comp_mfix_comparison_sound nds ->
  comp_spine_comparison_sound nargs ->
  CompWhnfComparisonAt (nfCoFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (comp_deep_normal_whnf_cofix_inv ht)
    as [mfix [decl [args [TS [-> [hnth [hmfL hspL]]]]]]].
  destruct (comp_deep_normal_whnf_cofix_inv hw)
    as [mfix' [decl' [args' [TS' [-> [hnth' [hmfR hspR]]]]]]].
  destruct (annotated_mkApps_head htA) as [UL hCoL].
  destruct (annotated_mkApps_head huB) as [UR hCoR].
  destruct (typing_cofix_block hCoL) as [hgL [htyL [hbodL hwfL]]].
  destruct (typing_cofix_block hCoR) as [hgR [htyR [hbodR hwfR]]].
  pose proof (hwΓ := typing_wf_local htA).
  pose proof (hwΔ := typing_wf_local huB).
  pose proof (hCoFixRΓ := normal_ctx_bridge_typing wfΣ hm
    (type_CoFix Σ Δ mfix' idx decl' hwΔ hgR hnth' htyR hbodR hwfR)).
  destruct (typing_cofix_block hCoFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ hwfRΓ]]].
  pose proof (htypes := comp_mfix_types_comparison Γ Δ _ _
    mfix mfix' nds m1 hm hmfL hmfR eDefs hdefsS htyL htyR).
  pose proof (hbridge := normal_ctx_bridge_fix_context wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    htypes).
  pose proof (hblock := comp_mfix_comparison Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1
    hm hbridge hmfL hmfR eDefs hdefsS htyL htyR hbodL hbodR).
  pose proof (cCoFix := cumul_CoFix typing Σ Γ Conv mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hblock).
  exact (comp_spine_comparison Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) TS TS' args args'
    (tCoFix mfix idx) (tCoFix mfix' idx) T B _
    hm hspL hspR eArgs hargsS hT huB cCoFix).
Qed.

Corollary comp_normal_cofix_comparison {idx nds nargs} :
  comp_mfix_comparison_sound nds ->
  comp_spine_comparison_sound nargs ->
  CompNormalComparisonAt (nfCoFix idx nds nargs).
Proof.
  intros hd hs. apply comp_normal_of_whnf;
    [reflexivity|exact (comp_whnf_cofix_comparison hd hs)].
Qed.

(** ** The constructor node

    The arguments are compared by the argument level along the constructor's
    telescope, and [cumul_Construct] concludes at the type the node's
    declaration computes, which uniqueness of typing carries to the type the
    consumer asks for.  The instantiation the walk needs is the one the node's
    typing records, which [constructor_telescope_typing] reads off it. *)
Lemma comp_deep_normal_whnf_construct_inv {Γ t i k u nargs A nA s md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal_whnf Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md' id' cd',
    (t = tConstruct i k u args) ×
    declared_constructor Σ (i, k) md' id' cd' ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md' cd' u)) nargs.
Proof.
  intros hd0 hp h. unfold deep_normal_whnf in h.
  depelim h; try discriminate.
  - match goal with
    | H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei ek enu enargs
    end.
    subst nargs i k.
    apply normal_instance_injective in enu. subst u.
    exists args, mdecl, idecl, cdecl.
    refine (eq_refl, (_, _)); eassumption.
  - (* the record rule builds the same form, and the declaration's eta flag
       tells the two apart *)
    exfalso.
    match goal with
    | H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei ek enu enargs
    end.
    subst.
    pose proof hd0 as hx. pose proof d as hy.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    unshelve eapply declared_constructor_to_gen in hy; tea.
    destruct (declared_constructor_inj hx hy) as [_ [-> _]]. congruence.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfConstruct _ _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_construct_comparison {i k u nargs md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfConstruct i k (normal_instance u) nargs).
Proof.
  intros hd0 hp hat Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_normal_whnf_construct_inv hd0 hp ht)
    as [args [mdL [idL [cdL [-> [hdL hargsL]]]]]].
  destruct (comp_deep_normal_whnf_construct_inv hd0 hp hw)
    as [args' [mdR [idR [cdR [-> [hdR hargsR]]]]]].
  (* the declarations are the one the hypothesis names *)
  pose proof hd0 as hd0g. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hd0g; tea.
  unshelve eapply declared_constructor_to_gen in hdLg; tea.
  unshelve eapply declared_constructor_to_gen in hdRg; tea.
  destruct (declared_constructor_inj hd0g hdLg) as [-> [-> ->]].
  destruct (declared_constructor_inj hd0g hdRg) as [-> [-> ->]].
  (* the two instantiations, from the two nodes' typings *)
  destruct (typing_construct_origin htA i k u args eq_refl)
    as [mdL' [idL' [cdL' [hdL' cuL]]]].
  destruct (typing_construct_origin huB i k v args' eq_refl)
    as [mdR' [idR' [cdR' [hdR' cuR]]]].
  assert (mdL' = md /\ idL' = id /\ cdL' = cdR) as [-> [-> ->]].
  { pose proof hdL' as hx.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    destruct (declared_constructor_inj hdLg hx) as [? [? ?]]. intuition. }
  assert (mdR' = md /\ idR' = id /\ cdR' = cdR) as [-> [-> ->]].
  { pose proof hdR' as hx.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    destruct (declared_constructor_inj hdLg hx) as [? [? ?]]. intuition. }
  pose proof (hiL := constructor_telescope_typing wfΣ hdL htA).
  pose proof (hiR := constructor_telescope_typing wfΣ hdR huB).
  pose proof (hargs := comp_args_cumul_ctx_inst hm hargsL hargsR eArgs hat
    (comp_args_typing_cstr_telescope (typing_wf_local htA) hdL cuL hiL)
    (comp_args_typing_cstr_telescope (typing_wf_local huB) hdR cuR hiR)).
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ _ _ _ hargs
    (fun t0 u0 A0 hx => hx.1)) as hargsPlain.
  assert (cNode : cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i md cdR u args)).
  { eapply cumul_Construct;
      [exact (typing_wf_local htA)|exact hdL|exact cuL|exact cuR
      |exact (proj1 (normal_instance_eqb_spec Σ u v) eInst)|exact hargsPlain]. }
  pose proof (cumul_typing wfΣ _ _ _ _ _ cNode).1 as hCanonical.
  exact (conversion_along_cumul_path Γ Conv
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i md cdR u args) T
    (typing_unique_path wfΣ Γ _ _ _ hCanonical hT) cNode).
Qed.

Corollary comp_normal_construct_comparison {i k u nargs md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  comp_args_comparison_sound nargs ->
  CompNormalComparisonAt (nfConstruct i k (normal_instance u) nargs).
Proof.
  intros hd0 hp hat. apply comp_normal_of_whnf;
    [reflexivity|exact (comp_whnf_construct_comparison hd0 hp hat)].
Qed.

(** ** Record eta

    The node compares two record values through their expansions, which are
    constructor nodes applied to the parameters and the projections.  One piece
    of bookkeeping is missing from the branch and is named here rather than
    assumed silently: that a record value's eta expansion walks its
    constructor's telescope.  The certificate development never needs it,
    because its argument walk carries that instantiation as a typing premise;
    the computational walk carries none, and the projections' own typings are
    available as a SUBSLET over the smashed fields
    ([PCUICAnnotatedProjection.projection_prefix_subslet]), so what remains is
    to turn that subslet into the telescope walk.  Every consumer of this node
    will discharge it once that is done. *)
Definition RecordEtaInstantiation : Type :=
  forall Γ ind md id cd u params x S,
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    typing Σ Γ (tInd ind u params) (tSort S) ->
    typing Σ Γ x (tInd ind u params) ->
    ctx_inst (typing Σ) Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md id u params x)
      (List.rev (cstr_telescope ind md cd u)).

Lemma comp_deep_normal_whnf_record_inv {Γ t ind u nargs A nA s md id cd} :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  deep_normal_whnf Σ Γ t (nfConstruct ind 0 (normal_instance u) nargs) A nA s ->
  ∑ params md' id' cd',
    (A = tInd ind u params) ×
    declared_constructor Σ (ind, 0) md' id' cd' ×
    deep_args Σ Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md' id' u params t)
      (List.rev (cstr_telescope ind md' cd' u)) nargs.
Proof.
  intros hd0 heta h. unfold deep_normal_whnf in h.
  depelim h; try discriminate.
  - (* the non-record constructor rule, ruled out by the eta flag *)
    exfalso.
    match goal with
    | H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei ek enu enargs
    end.
    subst.
    pose proof hd0 as hx. pose proof d as hy.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    unshelve eapply declared_constructor_to_gen in hy; tea.
    destruct (declared_constructor_inj hx hy) as [_ [-> _]]. congruence.
  - match goal with
    | H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei enu enargs
    end.
    subst nargs ind.
    apply normal_instance_injective in enu. subst u.
    exists params, mdecl, idecl, cdecl.
    refine (eq_refl, (_, _)); eassumption.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfConstruct _ _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_whnf_record_comparison {ind u nargs md id cd} :
  RecordEtaInstantiation ->
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfConstruct ind 0 (normal_instance u) nargs).
Proof.
  intros hEta hd heta hat
    Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_normal_whnf_record_inv hd heta ht)
    as [params [mdL [idL [cdL [-> [hdL hargsL]]]]]].
  destruct (comp_deep_normal_whnf_record_inv hd heta hw)
    as [params' [mdR [idR [cdR [-> [hdR hargsR]]]]]].
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [-> [-> ->]].
  destruct (declared_constructor_inj hdg hdRg) as [-> [-> ->]].
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  (* the two record types are sorted, by validity of the two scrutinees *)
  destruct (annotated_validity htA) as [SL hindL].
  destruct (annotated_validity huB) as [SR hindR].
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  destruct (typing_ind_args hindL ind u params eq_refl)
    as [mdA [idA [hdA [cu hpar]]]].
  destruct (typing_ind_args hindR ind v params' eq_refl)
    as [mdB [idB [hdB [cv hparVΔ]]]].
  pose proof (proj1 hd) as hdi.
  pose proof hdi as hdig. pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_inductive_to_gen in hdig, hdAg, hdBg; tea.
  destruct (declared_inductive_inj hdig hdAg) as [-> ->].
  destruct (declared_inductive_inj hdig hdBg) as [-> ->].
  (* the arguments of the two expansions, pairwise *)
  pose proof (hciL := hEta Γ ind md id cdR u params t SL hd heta hindL htA).
  pose proof (hciR := hEta Δ ind md id cdR v params' w SR hd heta hindR huB).
  pose proof (hpairs := comp_args_pairwise hm hargsL hargsR eArgs hat
    (comp_args_typing_cstr_telescope (typing_wf_local htA) hd cu hciL)
    (comp_args_typing_cstr_telescope (typing_wf_local huB) hd cv hciR)).
  (* their parameter prefix is the parameter comparison *)
  pose proof (record_params_length wfΣ hdi eindices hindL) as hlenL.
  pose proof (record_params_length wfΣ hdi eindices hindR) as hlenR.
  assert (hlen : #|params| = #|params'|) by (rw hlenL hlenR; reflexivity).
  pose proof (hparcmp := cumul_ctx_inst_of_conv_pairs wfΣ Γ params params' _
    hpar (All2_prefix hlen hpairs)).
  pose proof (htRΓ := normal_ctx_bridge_typing wfΣ hm huB).
  pose proof (record_scrutinee_retype wfΣ Γ ind md id u v params params' w
    hdi cu cv hu hpar hparcmp htRΓ) as htW.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ)
    (proj1 hdi)) as hnpars.
  rw -hnpars in hlenL hlenR.
  pose proof hparcmp as hparcmpP.
  pose proof hpar as hparU.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hm hparVΔ) as hparV.
  unfold ind_telescope in hparcmpP, hparU, hparV.
  rw eindices /= in hparcmpP hparU hparV.
  pose proof (record_params_reverse wfΣ Γ params params' _ hparcmpP)
    as hParBack.
  pose proof (record_projections_reverse wfΣ Γ ind md id cdR u v
    params params' w hd hlenL hlenR eInst hparU hparV hparcmpP
    htW htRΓ) as hProjBack.
  assert (hAdjust : All2
    (fun b a => forall U, typing Σ Γ b U -> cumulSpec0 typing Σ Γ Conv b a U)
    (params' ++ PCUICCumulativitySpec.record_projections ind md id v params' w)
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params w)).
  { apply All2_app; assumption. }
  assert (hAligned : All2
    (fun a b => forall U, typing Σ Γ a U -> cumulSpec0 typing Σ Γ Conv a b U)
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params t)
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params w)).
  { eapply All2_trans'; [|exact hpairs|exact hAdjust].
    intros a b c [hab hbc] U ha.
    pose proof (hab U ha) as cab.
    pose proof (hbc U (cumul_typing wfΣ _ _ _ _ _ cab).2) as cbc.
    exact (cumul_Trans typing Σ Γ Conv a b c U
      (typing_closed_context ha) cab cbc). }
  pose proof (typing_record_eta wfΣ hd heta hindL hciL) as hEtaL.
  pose proof (cumul_ctx_inst_of_conv_pairs wfΣ Γ _ _ _ hciL hAligned)
    as hCtorArgs.
  assert (cPrem : cumulSpec0 typing Σ Γ Conv
    (record_eta ind md id cdR u params t)
    (record_eta ind md id cdR u params w) (tInd ind u params)).
  { unfold record_eta.
    assert (cCtor : cumulSpec0 typing Σ Γ Conv
      (tConstruct ind 0 u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params t))
      (tConstruct ind 0 u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params w))
      (cstr_node_type ind md cdR u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params t))).
    { eapply cumul_Construct; [exact (typing_wf_local hEtaL)|exact hd|
        exact cu|exact cu|reflexivity|].
      eapply cumul_ctx_inst_impl; [exact hCtorArgs|].
      intros ? ? ? hx. exact hx.1. }
    exact (conversion_along_cumul_path Γ Conv _ _ _ _
      (typing_unique_path wfΣ Γ _ _ _
        (cumul_typing wfΣ _ _ _ _ _ cCtor).1 hEtaL) cCtor). }
  pose proof (cumul_η_record typing Σ Γ Conv t w ind md id cdR u params
    hd heta htA htW cPrem) as cEta.
  exact (conversion_along_cumul_path Γ Conv t w (tInd ind u params) T
    (typing_unique_path wfΣ Γ t (tInd ind u params) T htA hT) cEta).
Qed.

Corollary comp_normal_record_comparison {ind u nargs md id cd} :
  RecordEtaInstantiation ->
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  comp_args_comparison_sound nargs ->
  CompNormalComparisonAt (nfConstruct ind 0 (normal_instance u) nargs).
Proof.
  intros hEta hd heta hat. apply comp_normal_of_whnf;
    [reflexivity|exact (comp_whnf_record_comparison hEta hd heta hat)].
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
Print Assumptions ComputationalComparison.comp_args_pairwise.
Print Assumptions ComputationalComparison.comp_args_cumul_ctx_inst.
Print Assumptions ComputationalComparison.comp_args_typing_of_ctx_inst.
Print Assumptions ComputationalComparison.comp_neutral_proj_comparison.
Print Assumptions ComputationalComparison.comp_context_bridge.
Print Assumptions ComputationalComparison.comp_branches_comparison.
Print Assumptions ComputationalComparison.comp_neutral_case_comparison.
Print Assumptions ComputationalComparison.comp_neutral_case_empty_comparison.
Print Assumptions ComputationalComparison.comp_neutral_case_irrel_comparison.
Print Assumptions ComputationalComparison.comp_spine_comparison.
Print Assumptions ComputationalComparison.comp_mfix_comparison.
Print Assumptions ComputationalComparison.comp_neutral_fix_comparison.
Print Assumptions ComputationalComparison.comp_type_ind_comparison.
Print Assumptions ComputationalComparison.comp_normal_ind_comparison.
Print Assumptions ComputationalComparison.comp_normal_construct_comparison.
Print Assumptions ComputationalComparison.comp_normal_cofix_comparison.
Print Assumptions ComputationalComparison.comp_normal_record_comparison.
