(* Distributed under the terms of the MIT license. *)
(** * Comparison soundness for computational normalization

    Equal computational normal forms of well-typed terms at a common assigned
    type imply declarative conversion. The results assume [wf Σ], [DeepTypeCtorInjStatement],
    typings of the source terms, and sorting of their assigned types.

    The proof compares components by recursion on normal forms and transports
    their typings through annotated nodes. [comp_residuals] records the
    reduction premises used by these component comparisons. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICAstUtils PCUICCases
  PCUICWfUniverses PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICConversionChain PCUICConversionBoundary PCUICClosedTyp PCUICTelescopeWf
  PCUICSigmaCalculus PCUICCtxInst PCUICSubslet PCUICSubstitution
  PCUICContextSubst PCUICAnnotatedProjection PCUICProjectionConversion
  PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICRenameTyp
  PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv
  PCUICDeepNormal PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalInjectivity PCUICQuotReductRetyping PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalComparison.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import ComputationalSoundness.

Section Comparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Let hQuot : QuotReductRetyping Σ := quot_reduct_retyping wfΣ hNorm hInj hHeads.
(** Neither residual premise of the reduction layer is assumed here.  The
    irrelevant iota guard is discharged by the same induction that proves
    comparison soundness, since the two types it compares are normalized by the
    node that performs the step; the typing of a projected field is
    [projected_field_retyping], which speaks of no normalization at all. *)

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
    forall (hA : deep_type Σ Γ A n S) (hB : deep_type Σ Δ B m S'),
    typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
    normal_form_eqb Σ n m = true ->
    comp_residuals hA -> comp_residuals hB ->
    cumulSpec0 typing Σ Γ Conv A B (tSort S).

(** The residual walk, discharged from the environment's two properties.  It
    is what every consumer below passes while the threading is being carried
    out: a derivation's residuals are its own data, and until a node hands them
    back they come from the named premises instead. *)

(** Residuals travel along an equation between judgements, which is how an
    inversion can state a sub-derivation at the shape its consumer wants
    (the single declared constructor read as the declaration's constructor
    list, say) and still hand out that derivation's residuals. *)
Lemma comp_residuals_transport {j j'} (e : j = j') (h : normal_derivation Σ j) :
  comp_residuals h ->
  comp_residuals (eq_rect j (fun k => normal_derivation Σ k) h j' e).
Proof. destruct e. exact (fun r => r). Qed.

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
    forall (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Δ u m B mA s'),
    comp_sorted_at Γ A s -> comp_sorted_at Δ B s' ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T ->
    comp_residuals ht -> comp_residuals hu ->
    cumulSpec0 typing Σ Γ Conv t u T.

(** The weak-head layer of the normal judgement, asked exactly what the
    normal layer is: the reduction bridge below is what connects them. *)
Definition CompWhnfComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    forall (ht : deep_normal_whnf Σ Γ t n A nA s)
      (hu : deep_normal_whnf Σ Δ u m B mA s'),
    comp_sorted_at Γ A s -> comp_sorted_at Δ B s' ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T ->
    comp_residuals ht -> comp_residuals hu ->
    cumulSpec0 typing Σ Γ Conv t u T.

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
    forall (ht : deep_neutral Σ Γ t n A s) (hu : deep_neutral Σ Δ u m B s'),
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> typing Σ Δ u T' ->
    comp_residuals ht -> comp_residuals hu ->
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
Lemma comp_deep_type_split {Γ A n S} (h : deep_type Σ Γ A n S) :
  comp_residuals h ->
  ∑ A' (hr : deep_red_type Σ Γ A A' S) (hw : deep_type_whnf Σ Γ A' n S),
    comp_residuals hr × comp_residuals hw.
Proof.
  unfold deep_type in h. depelim h. cbn [comp_residuals].
  intros [r1 r2]. exists A', h1, h2. exact (r1, r2).
Qed.

(** The form is a variable here, with its shape as an equation, so that the
    elimination substitutes the derivation itself: the residuals the parts hand
    back are a function OF that derivation, and a form given as a constructor
    application leaves a transport behind instead. *)
Lemma comp_deep_type_whnf_product_inv {Γ T n S}
    (h : deep_type_whnf Σ Γ T n S) :
  forall r sa sb nA nB, n = nfProd r sa sb nA nB -> comp_residuals h ->
  ∑ na A B (hA : deep_type Σ Γ A nA sa)
    (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb),
    (T = tProd na sa sb A B) ×
    (na.(binder_relevance) = r) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    comp_residuals hA × comp_residuals hB.
Proof.
  unfold deep_type_whnf in h.
  depelim h; intros r sa sb nA0 nB0 en;
    cbn [comp_residuals]; try discriminate en.
  - injection en as hr hsa hsb hnA hnB.
    subst r sa sb nA0 nB0.
    intros [r1 r2].
    exists na, A, B, h1, h2.
    exact (eq_refl, (eq_refl, (e0, (r1, r2)))).
  - intros _. exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property] in hf. rw en in hf.
    cbn [neutral_nf] in hf. discriminate hf.
Qed.

Lemma comp_deep_type_whnf_neutral_inv {Γ T n S}
    (h : deep_type_whnf Σ Γ T n S) :
  neutral_nf n = true -> comp_residuals h ->
  ∑ A' U (hne : deep_neutral Σ Γ T n A' U), comp_residuals hne.
Proof.
  unfold deep_type_whnf in h.
  depelim h; intros hn; cbn [neutral_nf] in hn; try discriminate hn.
  cbn [comp_residuals]. intros [_ [_ r3]].
  eexists _, _, _. exact r3.
Qed.

(** ** The reduction bridge

    A reduction of the computational relation is sound for conversion once the
    reduct's typing is available, which is what the layer below supplies, and
    the residual premises of the eliminators are properties of the
    environment. *)
Lemma comp_deep_red_type_conv {Γ A A' S T} (h : deep_red_type Σ Γ A A' S) :
  comp_residuals h -> typing Σ Γ A T ->
  typing Σ Γ A' T × cumulSpec0 typing Σ Γ Conv A A' T.
Proof.
  unfold deep_red_type in h. depelim h.
  cbn [comp_residuals]. intros [hres _] ht.
  exact (comp_residuals_whred_sound wfΣ hNorm hInj _ hres ht).
Qed.

(** The step every type node begins with: both sides are reduced to their
    weak-head representatives, the two representatives are compared at the
    left sort, and the two reductions close the triangle.  The certificate
    development reads the typings of the representatives off the derivations;
    here they come from the reductions. *)
Lemma comp_type_reduction_step {Γ Δ A A' B n m S S'}
    (hRed : deep_red_type Σ Γ A A' S) (hA' : deep_type_whnf Σ Γ A' n S)
    (hB : deep_type Σ Δ B m S') :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ A (tSort S) ->
  typing Σ Δ B (tSort S') ->
  normal_form_eqb Σ n m = true ->
  comp_residuals hRed -> comp_residuals hB ->
  (forall Δ0 X p R (hX : deep_type_whnf Σ Δ0 X p R),
    normal_ctx_bridge Σ Γ Δ0 -> typing Σ Δ0 X (tSort R) ->
    normal_form_eqb Σ n p = true -> comp_residuals hX ->
    cumulSpec0 typing Σ Γ Conv A' X (tSort S)) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm htA htB e hresRed hresB hWhnf.
  destruct (comp_deep_type_split hB hresB)
    as [B' [hRedB [hB'whnf [hresRedB hresB'whnf]]]].
  destruct (comp_deep_red_type_conv hRedB hresRedB htB) as [htB' cBB'].
  pose proof (hWhnf Δ B' m S' hB'whnf hm htB' e hresB'whnf) as cA'B'.
  destruct (comp_deep_red_type_conv hRed hresRed htA) as [htA' cAA'].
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
  intros Γ Δ A B m S S' hm hA hB htA htB e hresL hresR.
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
  pose proof (deep_type_atomic_trace_sound wfΣ hNorm hInj hA
    (comp_residuals_reduction_check hA hresL) htA eq_refl) as ca.
  pose proof (deep_type_atomic_trace_sound wfΣ hNorm hInj hB
    (comp_residuals_reduction_check hB hresR) htB eq_refl) as cb.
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

(** ** The lift node

    Both sides reduce to a stuck lift; the codes compare at the source sort and
    the congruence rule for lifts concludes. *)
Lemma comp_deep_red_type_whnf {Γ A A' S} (h : deep_red_type Σ Γ A A' S) :
  comp_residuals h -> ∑ (hw : whnf Σ Γ A'), comp_residuals hw.
Proof.
  unfold deep_red_type in h. depelim h. cbn [comp_residuals].
  intros [_ r]. eexists. exact r.
Qed.

Lemma comp_up_whnf_inner {Γ s s' A} (hw : whnf Σ Γ (tUp s s' A)) :
  comp_residuals hw -> ∑ (hw' : whnf Σ Γ A), comp_residuals hw'.
Proof.
  unfold whnf in hw. intros r.
  remember (nj_whnf Γ (tUp s s' A)) as j eqn:ej.
  destruct hw; try discriminate ej; injection ej; intros; subst;
    cbn [comp_residuals] in r.
  all: try (match goal with H : tUp _ _ _ = mkApps _ ?l |- _ =>
      clear -H; destruct l as [|? ?] using rev_ind; [discriminate H|];
      rewrite PCUICAstUtils.mkApps_app in H; discriminate H end).
  all: try (match goal with H : mkApps _ ?l = tUp _ _ _ |- _ =>
      clear -H; destruct l as [|? ?] using rev_ind; [discriminate H|];
      rewrite PCUICAstUtils.mkApps_app in H; discriminate H end).
  - (* a lift is never neutral *)
    exfalso. match goal with H : normal_derivation _ (nj_whne _ _) |- _ =>
      clear -H; dependent destruction H end.
    all: try match goal with H : _ = mkApps _ ?l |- _ =>
      clear -H; destruct l as [|? ?] using rev_ind; [discriminate H|];
      rewrite PCUICAstUtils.mkApps_app in H; discriminate H end.
  - unshelve eexists; [apply dn_whnf_ne; eassumption|exact r].
  - unshelve eexists; [apply dn_whnf_ind|exact tt].
  - unshelve eexists; [apply dn_whnf_sort|exact tt].
Qed.

Lemma comp_deep_type_whnf_up_inv {Γ T n S}
    (h : deep_type_whnf Σ Γ T n S) :
  forall s s' nA, n = nfUp s s' nA -> comp_residuals h ->
  ∑ A (hA : deep_type_whnf Σ Γ A nA s),
    (T = tUp s s' A) × wf_sort Σ s' × normal_sort_eqb Σ S s' = true ×
    leq_sort (global_ext_constraints Σ) s s' × comp_residuals hA.
Proof.
  unfold deep_type_whnf in h.
  remember (nj_type_whnf Γ T n S) as j eqn:ej.
  revert Γ T n S ej.
  induction h; intros Γ0 T0 n0 S0 ej s0 s0' nA0 en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - match goal with H : nfUp _ _ _ = nfUp _ _ _ |- _ =>
      injection H as e1 e2 e3 end. subst.
    exists A, h. repeat split; assumption.
Qed.

Lemma comp_deep_type_of_whnf {Γ A nA S} (hw : whnf Σ Γ A)
    (h : deep_type_whnf Σ Γ A nA S) :
  comp_residuals hw -> comp_residuals h ->
  ∑ (hd : deep_type Σ Γ A nA S), comp_residuals hd.
Proof.
  intros rw rh.
  exists (dn_type_red Σ Γ A A nA S (dn_red_type Σ Γ A A S (dn_red_refl Σ Γ A) hw) h).
  cbn [comp_residuals]. exact ((tt, rw), rh).
Qed.

Theorem comp_type_up_comparison {s s' nA} :
  CompTypeComparisonAt nA -> CompTypeComparisonAt (nfUp s s' nA).
Proof.
  intros hIn Γ Δ A B m S S' hm hA hB htA htB e hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e eN]; apply andb_true_iff in e as [es es'].
  destruct (comp_deep_type_split hA hresL)
    as [A1 [hRedA [hA1w [hresRedA hresA1w]]]].
  destruct (comp_deep_type_split hB hresR)
    as [B1 [hRedB [hB1w [hresRedB hresB1w]]]].
  destruct (comp_deep_red_type_whnf hRedA hresRedA) as [hwA1 rwA1].
  destruct (comp_deep_red_type_whnf hRedB hresRedB) as [hwB1 rwB1].
  destruct (comp_deep_red_type_conv hRedA hresRedA htA) as [htA1 cAA1].
  destruct (comp_deep_red_type_conv hRedB hresRedB htB) as [htB1 cBB1].
  destruct (comp_deep_type_whnf_up_inv hA1w _ _ _ eq_refl hresA1w)
    as [A0 [hA0 [-> [_ [_ [_ rA0]]]]]].
  destruct (comp_deep_type_whnf_up_inv hB1w _ _ _ eq_refl hresB1w)
    as [B0 [hB0 [-> [_ [_ [_ rB0]]]]]].
  destruct (comp_up_whnf_inner hwA1 rwA1) as [hwA0 rwA0].
  destruct (comp_up_whnf_inner hwB1 rwB1) as [hwB0 rwB0].
  destruct (comp_deep_type_of_whnf hwA0 hA0 rwA0 rA0) as [hdA0 rdA0].
  destruct (comp_deep_type_of_whnf hwB0 hB0 rwB0 rB0) as [hdB0 rdB0].
  destruct (inversion_tUp htA1) as [htA0 [ws' hle]].
  destruct (inversion_tUp htB1) as [htB0 [wt' hleB]].
  pose proof (hIn Γ Δ A0 B0 _ _ _ hm hdA0 hdB0 htA0 htB0 eN rdA0 rdB0) as cIn.
  assert (cUp : cumulSpec0 typing Σ Γ Conv (tUp s s' A0) (tUp s0 s'0 B0) (tSort s')).
  { eapply cumul_Up; try eassumption.
    - exact (typing_wf_sort wfΣ htA0).
    - exact (typing_wf_sort wfΣ htB0).
    - now apply normal_sort_eqb_spec.
    - now apply normal_sort_eqb_spec. }
  pose proof (conversion_retype wfΣ cUp htA1) as cA1B1.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB1) as cBB1Γ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA1B1).2 as htB1Γ.
  assert (cB1B : cumulSpec0 typing Σ Γ Conv (tUp s0 s'0 B0) B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ htB1Γ cB1B) as cB1Br.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cAA1|].
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cA1B1|
    exact cB1Br].
Qed.

(** A stuck lift read as a term of a sort.  Its type may itself be a stuck
    lift ([dn_normal_at_up]), so the inversion peels those and reports no
    type. *)
Lemma comp_deep_normal_whnf_up_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall a a' nB, n = nfUp a a' nB -> comp_residuals h ->
  ∑ B (hw : whnf Σ Γ (tUp a a' B)) (hB : deep_type_whnf Σ Γ B nB a),
    (t = tUp a a' B) × comp_residuals hw × comp_residuals hB.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej a0 a0' nB0 en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate; cbn [comp_residuals] in hres.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - match goal with H : nfUp _ _ _ = nfUp _ _ _ |- _ =>
      injection H as e1 e2 e3 end. subst.
    destruct hres as [_ [rw rB]].
    exists A, h2, h3. exact (eq_refl, (rw, rB)).
  - destruct hres as [_ rr].
    exact (IHh2 _ _ _ _ _ _ eq_refl _ _ _ eq_refl rr).
Qed.

Theorem comp_whnf_up_comparison {s s' nA} :
  CompTypeComparisonAt nA -> CompWhnfComparisonAt (nfUp s s' nA).
Proof.
  intros hIn Γ Δ t w A B m nA0 mA s0 s0' T hm ht hw hA hB htA huB e hT
    hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e eN]; apply andb_true_iff in e as [es es'].
  destruct (comp_deep_normal_whnf_up_inv ht _ _ _ eq_refl hresL)
    as [A1 [hwA [hA1 [-> [rwA rA1]]]]].
  destruct (comp_deep_normal_whnf_up_inv hw _ _ _ eq_refl hresR)
    as [B1 [hwB [hB1 [-> [rwB rB1]]]]].
  destruct (comp_up_whnf_inner hwA rwA) as [hwA1 rwA1].
  destruct (comp_up_whnf_inner hwB rwB) as [hwB1 rwB1].
  destruct (comp_deep_type_of_whnf hwA1 hA1 rwA1 rA1) as [hdA1 rdA1].
  destruct (comp_deep_type_of_whnf hwB1 hB1 rwB1 rB1) as [hdB1 rdB1].
  destruct (inversion_tUp hT) as [htA1 [ws' hle]].
  destruct (inversion_tUp huB) as [htB1 [wt' hleB]].
  pose proof (hIn Γ Δ A1 B1 _ _ _ hm hdA1 hdB1 htA1 htB1 eN rdA1 rdB1) as cIn.
  assert (cUp : cumulSpec0 typing Σ Γ Conv (tUp s s' A1) (tUp s1 s'0 B1)
    (tSort s')).
  { eapply cumul_Up; try eassumption.
    - exact (typing_wf_sort wfΣ htA1).
    - exact (typing_wf_sort wfΣ htB1).
    - now apply normal_sort_eqb_spec.
    - now apply normal_sort_eqb_spec. }
  exact (conversion_retype wfΣ cUp hT).
Qed.

(** ** Comparison of type forms up to lifts

    The computational twins of [DeepTypeElUpperAt],
    [DeepTypeElContextComparisonAt] and [DeepTypeBothAt]: the typings of both
    sides are hypotheses, as for [CompTypeComparisonAt]. *)
Definition CompTypeElUpperAt (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    forall (hA : deep_type Σ Γ A n S) (hB : deep_type Σ Δ B m S'),
    typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
    normal_type_el_eqb Σ S n S' m = true ->
    comp_residuals hA -> comp_residuals hB ->
    (∑ c, leq_sort (global_ext_constraints Σ) c S ×
      leq_sort (global_ext_constraints Σ) c S') ×
    (forall U, wf_sort Σ U ->
      leq_sort (global_ext_constraints Σ) S U ->
      leq_sort (global_ext_constraints Σ) S' U ->
      cumulSpec0 typing Σ Γ Conv (tUp S U A) (tUp S' U B) (tSort U)).

Definition CompTypeElContextComparisonAt (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    forall (hA : deep_type Σ Γ A n S) (hB : deep_type Σ Δ B m S'),
    typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
    normal_type_el_eqb Σ S n S' m = true ->
    comp_residuals hA -> comp_residuals hB ->
    Chain Σ Γ A B.

Definition CompTypeBothAt (n : normal_form) : Type :=
  CompTypeComparisonAt n × CompTypeElUpperAt n.

(** A weak head normal type form is a tower of lifts over a core form; the
    tower collapses at any sort above its top. *)
Lemma comp_deep_type_whnf_strip_up_conv m :
  forall Γ B S (hw : whnf Σ Γ B) (hB : deep_type_whnf Σ Γ B m S),
  typing Σ Γ B (tSort S) -> comp_residuals hw -> comp_residuals hB ->
  ∑ B0 (hw0 : whnf Σ Γ B0)
    (hB0 : deep_type_whnf Σ Γ B0 (nf_strip_up m) (nf_core_sort S m)),
    typing Σ Γ B0 (tSort (nf_core_sort S m)) ×
    leq_sort (global_ext_constraints Σ) (nf_core_sort S m) S ×
    comp_residuals hw0 × comp_residuals hB0 ×
    (forall U, wf_sort Σ U -> leq_sort (global_ext_constraints Σ) S U ->
      cumulSpec0 typing Σ Γ Conv (tUp S U B) (tUp (nf_core_sort S m) U B0)
        (tSort U)).
Proof.
  induction m; intros Γ B S hw hB htB rw rB.
  all: try (cbn [nf_strip_up nf_core_sort]; exists B, hw, hB;
    split; [exact htB|split; [reflexivity|split; [exact rw|split; [exact rB|]]]];
    intros U wU lSU;
    exact (cumul_Refl typing Σ Γ Conv (tUp S U B) (tSort U)
      (type_Up Σ Γ B S U htB wU lSU))).
  cbn [nf_strip_up nf_core_sort].
  destruct (comp_deep_type_whnf_up_inv hB _ _ _ eq_refl rB)
    as [A [hA [-> [ws' [eS [lss' rA]]]]]].
  destruct (comp_up_whnf_inner hw rw) as [hwA rwA].
  destruct (inversion_tUp htB) as [tA _].
  destruct (IHm Γ A _ hwA hA tA rwA rA)
    as [B0 [hwB0 [hB0 [tB0 [lc [rwB0 [rB0 cA]]]]]]].
  pose proof (typing_wf_sort wfΣ tA) as ws.
  pose proof (typing_wf_sort wfΣ htB) as wS.
  assert (eSs' : compare_sort Σ Conv S s') by now apply normal_sort_eqb_spec.
  assert (lS : leq_sort (global_ext_constraints Σ) s' S).
  { apply eq_leq_sort. symmetry. exact eSs'. }
  exists B0, hwB0, hB0.
  split; [exact tB0|split; [|split; [exact rwB0|split; [exact rB0|]]]].
  - transitivity s; [exact lc|]. transitivity s'; [exact lss'|exact lS].
  - intros U wU lSU.
    pose proof (typing_closed_context htB) as hcl.
    assert (ls'U : leq_sort (global_ext_constraints Σ) s' U)
      by (transitivity S; assumption).
    assert (lsU : leq_sort (global_ext_constraints Σ) s U)
      by (transitivity s'; assumption).
    eapply cumul_Trans; [exact hcl| |].
    + exact (cumul_Up typing Σ Γ Conv (tUp s s' A) (tUp s s' A) S U s' U
        wS wU ws' wU eSs' (compare_sort_refl Σ Conv U) lSU ls'U
        (cumul_Refl typing Σ Γ Conv (tUp s s' A) (tSort S) htB)).
    + eapply cumul_Trans; [exact hcl| |].
      * exact (cumul_up_up typing Σ Γ Conv A s s' U tA ws' wU lss' ls'U).
      * exact (cA U wU lsU).
Qed.

(** A form compared strictly after erasing the other side's lifts. *)
Lemma comp_type_el_core_upper n :
  nf_el_core n = true -> CompTypeComparisonAt n -> CompTypeElUpperAt n.
Proof.
  intros hcore hStrict Γ Δ A B m S S' hm hA hB htA htB e resA resB.
  rw (el_gen_generic _ _ _ _ _ _ hcore) in e.
  apply andb_true_iff in e as [eS e].
  destruct (comp_deep_type_split hB resB)
    as [B' [hRedB [hBwh [rRedB rBwh]]]].
  destruct (comp_deep_red_type_conv hRedB rRedB htB) as [htB' cBB'].
  destruct (comp_deep_red_type_whnf hRedB rRedB) as [hwB' rwB'].
  destruct (comp_deep_type_whnf_strip_up_conv m Δ B' S' hwB' hBwh htB' rwB' rBwh)
    as [B0 [hwB0 [hB0 [htB0 [lc [rwB0 [rB0 cB]]]]]]].
  destruct (comp_deep_type_of_whnf hwB0 hB0 rwB0 rB0) as [hdB0 rdB0].
  pose proof (hStrict Γ Δ A B0 _ S _ hm hA hdB0 htA htB0 e resA rdB0) as cAB0.
  assert (eSc : compare_sort Σ Conv S (nf_core_sort S' m))
    by now apply normal_sort_eqb_spec.
  split.
  - exists S. split; [reflexivity|].
    transitivity (nf_core_sort S' m); [|exact lc].
    apply eq_leq_sort. exact eSc.
  - intros U wU lSU lS'U.
    pose proof (typing_wf_sort wfΣ htA) as wS.
    pose proof (typing_wf_sort wfΣ htB) as wS'.
    pose proof (typing_wf_sort wfΣ htB0) as wc.
    pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
    pose proof (normal_ctx_bridge_cumul wfΣ hm (cB U wU lS'U)) as cB'Γ.
    pose proof (typing_closed_context htA) as hcl.
    assert (lcU : leq_sort (global_ext_constraints Σ) (nf_core_sort S' m) U)
      by (transitivity S'; assumption).
    eapply cumul_Trans; [exact hcl| |].
    + exact (cumul_Up typing Σ Γ Conv A B0 S U _ U wS wU wc wU eSc
        (compare_sort_refl Σ Conv U) lSU lcU cAB0).
    + apply cumul_Sym.
      eapply cumul_Trans; [exact hcl| |exact cB'Γ].
      exact (cumul_Up typing Σ Γ Conv B B' S' U S' U wS' wU wS' wU
        (compare_sort_refl Σ Conv S') (compare_sort_refl Σ Conv U)
        lS'U lS'U cBB'Γ).
Qed.

(** A lift on the left: its body is compared at the body's sort. *)
Lemma comp_type_el_up_upper s s' n :
  CompTypeElUpperAt n -> CompTypeElUpperAt (nfUp s s' n).
Proof.
  intros hIn Γ Δ A B m S S' hm hA hB htA htB e resA resB.
  rw el_gen_up_l in e.
  destruct (comp_deep_type_split hA resA)
    as [A' [hRedA [hAwh [rRedA rAwh]]]].
  destruct (comp_deep_red_type_conv hRedA rRedA htA) as [htA' cAA'].
  destruct (comp_deep_red_type_whnf hRedA rRedA) as [hwA' rwA'].
  destruct (comp_deep_type_whnf_up_inv hAwh _ _ _ eq_refl rAwh)
    as [A0 [hA0 [-> [ws' [eS [lss' rA0]]]]]].
  destruct (comp_up_whnf_inner hwA' rwA') as [hwA0 rwA0].
  destruct (comp_deep_type_of_whnf hwA0 hA0 rwA0 rA0) as [hdA0 rdA0].
  destruct (inversion_tUp htA') as [tA0 _].
  destruct (hIn Γ Δ A0 B m s S' hm hdA0 hB tA0 htB e rdA0 resB)
    as [[c [lcs lcS']] cUp].
  pose proof (typing_wf_sort wfΣ htA) as wS.
  pose proof (typing_wf_sort wfΣ tA0) as ws.
  assert (eSs' : compare_sort Σ Conv S s') by now apply normal_sort_eqb_spec.
  assert (ls'S : leq_sort (global_ext_constraints Σ) s' S).
  { apply eq_leq_sort. symmetry. exact eSs'. }
  assert (lsS : leq_sort (global_ext_constraints Σ) s S)
    by (transitivity s'; assumption).
  split.
  - exists c. split; [transitivity s; assumption|exact lcS'].
  - intros U wU lSU lS'U.
    pose proof (typing_closed_context htA) as hcl.
    assert (ls'U : leq_sort (global_ext_constraints Σ) s' U)
      by (transitivity S; assumption).
    assert (lsU : leq_sort (global_ext_constraints Σ) s U)
      by (transitivity s'; assumption).
    eapply cumul_Trans; [exact hcl| |].
    + exact (cumul_Up typing Σ Γ Conv A (tUp s s' A0) S U S U wS wU wS wU
        (compare_sort_refl Σ Conv S) (compare_sort_refl Σ Conv U) lSU lSU cAA').
    + eapply cumul_Trans; [exact hcl| |].
      * exact (cumul_Up typing Σ Γ Conv (tUp s s' A0) (tUp s s' A0) S U s' U
          wS wU ws' wU eSs' (compare_sort_refl Σ Conv U) lSU ls'U
          (cumul_Refl typing Σ Γ Conv (tUp s s' A0) (tSort S) htA')).
      * eapply cumul_Trans; [exact hcl| |exact (cUp U wU lsU lS'U)].
        exact (cumul_up_up typing Σ Γ Conv A0 s s' U tA0 ws' wU lss' ls'U).
Qed.

(** The chain a comparison up to lifts yields. *)
Lemma comp_type_el_upper_chain n :
  CompTypeElUpperAt n -> CompTypeElContextComparisonAt n.
Proof.
  intros hUp Γ Δ A B m S S' hm hA hB htA htB e resA resB.
  destruct (hUp Γ Δ A B m S S' hm hA hB htA htB e resA resB)
    as [[c [lc lc']] cUp].
  pose proof (normal_ctx_bridge_typing wfΣ hm htB) as tB.
  destruct (leq_sort_sup_of_common _ c S S' lc lc') as [lS lS'].
  pose proof (wf_sort_sup (typing_wf_sort wfΣ htA) (typing_wf_sort wfΣ tB)) as wU.
  exact (chain_of_upper Γ A B S S' _ htA tB wU lS lS' (cUp _ wU lS lS')).
Qed.

(** A product: the domains and the codomains are compared up to lifts
    (note 37).  Both products lifted to a common upper sort push the lift into
    the codomain, where the codomains' comparison applies. *)
Lemma comp_type_el_prod_upper r sa sb nDom nCod :
  CompTypeElUpperAt nDom -> CompTypeElUpperAt nCod ->
  CompTypeElUpperAt (nfProd r sa sb nDom nCod).
Proof.
  intros hDomUp hCodomain Γ Δ A B m S S' hm hA hB htA htB e resA resB.
  destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ e)
    as [sa' [sb' [mDom [mCod [eStrip [eSA [eSB [eDom eCod]]]]]]]].
  destruct (comp_deep_type_split hA resA)
    as [A' [hRedA [hAwh [rRedA rAwh]]]].
  destruct (comp_deep_red_type_conv hRedA rRedA htA) as [htA' cAA'].
  destruct (comp_deep_type_whnf_product_inv hAwh _ _ _ _ _ eq_refl rAwh)
    as [na [Dom [Cod [hDom [hCod [-> [er [eS [rDom rCod]]]]]]]]].
  destruct (comp_deep_type_split hB resB)
    as [B' [hRedB [hBwh [rRedB rBwh]]]].
  destruct (comp_deep_red_type_conv hRedB rRedB htB) as [htB' cBB'].
  destruct (comp_deep_red_type_whnf hRedB rRedB) as [hwB' rwB'].
  destruct (comp_deep_type_whnf_strip_up_conv m Δ B' S' hwB' hBwh htB' rwB' rBwh)
    as [B0 [hwB0 [hB0 [htB0 [lc [rwB0 [rB0 cB]]]]]]].
  revert hB0 rB0. rw eStrip. intros hB0 rB0.
  destruct (comp_deep_type_whnf_product_inv hB0 _ _ _ _ _ eq_refl rB0)
    as [na' [Dom' [Cod' [hDom' [hCod' [-> [er' [eS' [rDom' rCod']]]]]]]]].
  apply eqb_eq in eSB.
  pose proof (inversion_Prod_codom htA') as tCod.
  pose proof (inversion_Prod_codom htB0) as tCod'.
  pose proof (typing_wf_local tCod) as hwL.
  pose proof (typing_wf_local tCod') as hwR.
  pose proof (All_local_env_tip hwL).2 as hj.
  pose proof (All_local_env_tip hwR).2 as hj'.
  destruct (hDomUp Γ Δ Dom Dom' mDom sa sa' hm hDom hDom'
    (conv_boundary_vass_typ hj) (conv_boundary_vass_typ hj') eDom rDom rDom')
    as [[cd [lcd lcd']] cUpDom].
  pose proof (comp_type_el_upper_chain nDom hDomUp Γ Δ Dom Dom' mDom sa sa' hm
    hDom hDom' (conv_boundary_vass_typ hj) (conv_boundary_vass_typ hj') eDom
    rDom rDom') as chDom.
  assert (eRel : eq_binder_annot na na').
  { unfold eq_binder_annot. rw er er'. reflexivity. }
  pose proof (normal_ctx_bridge_vass_chain wfΣ hm hwL hwR chDom) as hmCod.
  destruct (hCodomain _ _ Cod Cod' mCod sb sb' hmCod hCod hCod' tCod tCod'
    eCod rCod rCod') as [[c0 [lc0 lc0']] cUpCod].
  pose proof (typing_wf_sort wfΣ htA) as wS.
  pose proof (typing_wf_sort wfΣ htB) as wS'.
  pose proof (typing_wf_sort wfΣ htB0) as wc'.
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hj)) as wsa.
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hj')) as wsa'.
  pose proof (typing_wf_sort wfΣ tCod) as wsb.
  pose proof (typing_wf_sort wfΣ tCod') as wsb'.
  assert (eSP : compare_sort Σ Conv S (Sort.sort_of_product sa sb))
    by now apply normal_sort_eqb_spec.
  assert (eSP' : compare_sort Σ Conv (nf_core_sort S' m)
    (Sort.sort_of_product sa' sb')) by now apply normal_sort_eqb_spec.
  assert (lS : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa sb) S).
  { apply eq_leq_sort. symmetry. exact eSP. }
  assert (lS' : leq_sort (global_ext_constraints Σ)
    (Sort.sort_of_product sa' sb') S').
  { transitivity (nf_core_sort S' m); [|exact lc].
    apply eq_leq_sort. symmetry. exact eSP'. }
  pose proof (leq_sort_product (global_ext_constraints Σ) sa sb) as lsb.
  pose proof (leq_sort_product (global_ext_constraints Σ) sa' sb') as lsb'.
  split.
  - exists c0. split.
    + transitivity sb; [exact lc0|].
      transitivity (Sort.sort_of_product sa sb); assumption.
    + transitivity sb'; [exact lc0'|].
      transitivity (Sort.sort_of_product sa' sb'); assumption.
  - intros U wU lSU lS'U.
    pose proof (typing_closed_context htA) as hcl.
    assert (lPU : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa sb) U)
      by (transitivity S; assumption).
    assert (lPU' : leq_sort (global_ext_constraints Σ)
      (Sort.sort_of_product sa' sb') U) by (transitivity S'; assumption).
    assert (lsbU : leq_sort (global_ext_constraints Σ) sb U)
      by (transitivity (Sort.sort_of_product sa sb); assumption).
    assert (lsbU' : leq_sort (global_ext_constraints Σ) sb' U)
      by (transitivity (Sort.sort_of_product sa' sb'); assumption).
    assert (lcU : leq_sort (global_ext_constraints Σ) (nf_core_sort S' m) U)
      by (transitivity S'; assumption).
    pose proof (cumul_up_Prod typing Σ Γ Conv na Dom Cod sa sb U hj tCod wU lPU)
      as cL.
    assert (cLeft : cumulSpec0 typing Σ Γ Conv (tUp S U A)
      (tProd na sa U Dom (tUp sb U Cod)) (tSort U)).
    { eapply cumul_Trans; [exact hcl| |exact cL].
      exact (cumul_Up typing Σ Γ Conv A (tProd na sa sb Dom Cod) S U
        (Sort.sort_of_product sa sb) U wS wU (wf_sort_product wsa wsb) wU eSP
        (compare_sort_refl Σ Conv U) lSU lPU cAA'). }
    pose proof (normal_ctx_bridge_typing wfΣ hm htB0) as hProd'Γ.
    pose proof (annotated_prod_decl hProd'Γ) as hj'Γ.
    pose proof (inversion_Prod_codom hProd'Γ) as tCod'Γ.
    pose proof (cumul_up_Prod typing Σ Γ Conv na' Dom' Cod' sa' sb' U
      hj'Γ tCod'Γ wU lPU') as cR.
    assert (cRight : cumulSpec0 typing Σ Γ Conv (tUp S' U B)
      (tProd na' sa' U Dom' (tUp sb' U Cod')) (tSort U)).
    { eapply cumul_Trans; [exact hcl| |exact cR].
      eapply cumul_Trans; [exact hcl| |].
      - exact (cumul_Up typing Σ Γ Conv B B' S' U S' U wS' wU wS' wU
          (compare_sort_refl Σ Conv S') (compare_sort_refl Σ Conv U)
          lS'U lS'U (normal_ctx_bridge_cumul wfΣ hm cBB')).
      - eapply cumul_Trans; [exact hcl| |].
        + exact (normal_ctx_bridge_cumul wfΣ hm (cB U wU lS'U)).
        + exact (cumul_Up typing Σ Γ Conv (tProd na' sa' sb' Dom' Cod')
            (tProd na' sa' sb' Dom' Cod') (nf_core_sort S' m) U
            (Sort.sort_of_product sa' sb') U wc' wU (wf_sort_product wsa' wsb') wU
            eSP' (compare_sort_refl Σ Conv U) lcU lPU'
            (cumul_Refl typing Σ Γ Conv _ _ hProd'Γ)). }
    pose proof (prod_lifted_comparison wfΣ Γ na na' sa sa' sb sb' cd U
      Dom Dom' Cod Cod' hj hj'Γ eRel tCod chDom lcd lcd' cUpDom wU lPU lPU'
      (cUpCod U wU lsbU lsbU') (cumul_typing wfΣ _ _ _ _ _ cL).2
      (cumul_typing wfΣ _ _ _ _ _ cR).2) as cMidU.
    eapply cumul_Trans; [exact hcl|exact cLeft|].
    eapply cumul_Trans; [exact hcl|exact cMidU|].
    now apply cumul_Sym.
Qed.

(** The two comparisons of a sort, of a product, of a lift and of a form
    compared strictly after erasing the other side's lifts. *)
Lemma comp_type_core_both {n} :
  nf_el_core n = true -> CompTypeComparisonAt n -> CompTypeBothAt n.
Proof.
  intros hcore h. split; [exact h|exact (comp_type_el_core_upper n hcore h)].
Qed.

Lemma comp_type_sort_both {a} : CompTypeBothAt (nfSort a).
Proof. apply comp_type_core_both; [reflexivity|exact comp_type_sort_comparison]. Qed.

(** A strict comparison from the comparison up to lifts, at forms whose
    strict clause pins the two sorts together: the lifts to the shared sort
    are trivial and [cumul_up_refl] erases them on both sides. *)
Lemma comp_type_upper_comparison n :
  CompTypeElUpperAt n ->
  (forall Γ Δ A B m S S', normal_ctx_bridge Σ Γ Δ ->
    forall (hA : deep_type Σ Γ A n S) (hB : deep_type Σ Δ B m S'),
    normal_form_eqb Σ n m = true ->
    comp_residuals hA -> comp_residuals hB -> normal_sort_eqb Σ S S' = true) ->
  CompTypeComparisonAt n.
Proof.
  intros hUp hS Γ Δ A B m S S' hm hA hB tA tB0 e resA resB.
  pose proof (hS Γ Δ A B m S S' hm hA hB e resA resB) as eSS'.
  pose proof (normal_form_eqb_el Σ n m S S' e eSS') as el.
  destruct (hUp Γ Δ A B m S S' hm hA hB tA tB0 el resA resB) as [_ cUp].
  pose proof (normal_ctx_bridge_typing wfΣ hm tB0) as tB.
  pose proof (typing_wf_sort wfΣ tA) as wS.
  assert (eS : compare_sort Σ Conv S S') by now apply normal_sort_eqb_spec.
  assert (lS'S : leq_sort (global_ext_constraints Σ) S' S).
  { apply eq_leq_sort. symmetry. exact eS. }
  assert (lSS : leq_sort (global_ext_constraints Σ) S S) by reflexivity.
  assert (eSS : compare_sort Σ Conv S S) by reflexivity.
  assert (eS'S : compare_sort Σ Conv S' S) by (symmetry; exact eS).
  pose proof (cUp S wS lSS lS'S) as c.
  pose proof (cumul_up_refl typing Σ Γ Conv A S S tA wS eSS) as cA.
  pose proof (cumul_up_refl typing Σ Γ Conv B S' S tB wS eS'S) as cB.
  pose proof (typing_closed_context tA) as hcl.
  eapply cumul_Trans; [exact hcl|exact (cumul_Sym _ _ _ _ _ _ _ cA)|].
  eapply cumul_Trans; [exact hcl|exact c|exact cB].
Qed.

(** A product compared strictly: the clause pins the two product sorts
    together, each certificate pins its sort to its product sort, and the
    comparison up to lifts collapses at that sort (TO_REVIEW 1.12, note 23). *)
Theorem comp_type_product_comparison {r sa sb nA nB} :
  CompTypeElUpperAt nA -> CompTypeElUpperAt nB ->
  CompTypeComparisonAt (nfProd r sa sb nA nB).
Proof.
  intros hDom hCod.
  apply comp_type_upper_comparison;
    [exact (comp_type_el_prod_upper r sa sb nA nB hDom hCod)|].
  intros Γ Δ A B m S S' hm hA hB e resA resB.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e _].
  apply andb_true_iff in e as [e _].
  apply andb_true_iff in e as [e _].
  apply andb_true_iff in e as [_ eProd].
  destruct (comp_deep_type_split hA resA) as [A' [_ [hAwh [_ rAwh]]]].
  destruct (comp_deep_type_whnf_product_inv hAwh _ _ _ _ _ eq_refl rAwh)
    as [na [Dom [Cod [_ [_ [_ [_ [eS _]]]]]]]].
  destruct (comp_deep_type_split hB resB) as [B' [_ [hBwh [_ rBwh]]]].
  destruct (comp_deep_type_whnf_product_inv hBwh _ _ _ _ _ eq_refl rBwh)
    as [na' [Dom' [Cod' [_ [_ [_ [_ [eS' _]]]]]]]].
  eapply normal_sort_eqb_trans; [exact eS|].
  eapply normal_sort_eqb_trans; [exact eProd|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma comp_type_product_both {r sa sb nDom nCod} :
  CompTypeBothAt nDom -> CompTypeBothAt nCod ->
  CompTypeBothAt (nfProd r sa sb nDom nCod).
Proof.
  intros hDom hCod. split.
  - exact (comp_type_product_comparison hDom.2 hCod.2).
  - exact (comp_type_el_prod_upper r sa sb nDom nCod hDom.2 hCod.2).
Qed.

Lemma comp_type_up_both {s s' nA} :
  CompTypeBothAt nA -> CompTypeBothAt (nfUp s s' nA).
Proof.
  intros hA. split.
  - exact (comp_type_up_comparison hA.1).
  - exact (comp_type_el_up_upper s s' nA hA.2).
Qed.

(** ** The term level

    The nodes below follow the same plan as the type level: an inversion that
    extracts the node's parts with no typing, the typings read off the
    hypotheses, and a relation-independent core to build the conversion. *)

(** A weak-head normal form never has the erasure form [nfProof]: the
    proof rule concludes at the
    normal judgement, not at the weak-head one.  This is what lets an inversion
    at a form other than [nfProof] discard the proof rule, and an inversion at
    [nfProof] discard the reduction rule. *)
Definition comp_proof_prop {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_normal Γ t n A nA s => forall p, n = nfProof p -> comp_residuals h ->
      ∑ (hA : deep_type Σ Γ A p sSProp),
        (nA = p) × (s = sSProp) × comp_residuals hA
  | nj_normal_whnf _ _ n _ _ _ | nj_neutral _ _ n _ _ =>
      forall p, n = nfProof p -> False
  | _ => unit
  end.

Lemma normal_derivation_comp_proof {j} (h : normal_derivation Σ j) :
  comp_proof_prop h.
Proof.
  induction h; cbn [comp_proof_prop comp_residuals] in *; try exact tt;
    try (intros ? ?; congruence); try assumption.
  intros q eq0. injection eq0 as eq1. subst q.
  intros r. exists h. exact (eq_refl, (eq_refl, r)).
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
Lemma comp_deep_normal_red_inv {Γ t n A nA s} (h : deep_normal Σ Γ t n A nA s) :
  proof_form n = false -> comp_residuals h ->
  ∑ t' A' (hrA : deep_red_type Σ Γ A A' s) (hrT : deep_red_term Σ Γ t t' A' s)
    (hw : deep_normal_whnf Σ Γ t' n A' nA s),
    comp_residuals hrA × comp_residuals hrT × comp_residuals hw.
Proof.
  unfold deep_normal in h. depelim h; intro hn.
  - cbn [comp_residuals]. intros [r1 [r2 r3]].
    exists t', A', h1, h2, h3. exact (r1, (r2, r3)).
  - cbn [proof_form] in hn. discriminate hn.
Qed.

Lemma comp_deep_red_term_conv {Γ t t' A s T} (h : deep_red_term Σ Γ t t' A s) :
  comp_residuals h -> typing Σ Γ t T ->
  typing Σ Γ t' T × cumulSpec0 typing Σ Γ Conv t t' T.
Proof.
  unfold deep_red_term in h. depelim h.
  cbn [comp_residuals]. intros [hres _] ht.
  exact (comp_residuals_whred_sound wfΣ hNorm hInj _ hres ht).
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
  intros hn hW Γ Δ t u A B m nA mA s s' T hm hnt hnu hA hB htA huB e hT hresL hresR.
  pose proof (comp_not_proof_eqb hn e) as hm'.
  destruct (comp_deep_normal_red_inv hnt hn hresL)
    as [t' [A' [hrA [hrT [hWt [resrA [resrT resWt]]]]]]].
  destruct (comp_deep_normal_red_inv hnu hm' hresR)
    as [u' [B' [hrB [hrU [hWu [resrB [resrU resWu]]]]]]].
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  destruct (comp_deep_red_type_conv hrA resrA hA0) as [hA' cAA'].
  destruct (comp_deep_red_type_conv hrB resrB hB0) as [hB' cBB'].
  assert (htA' : typing Σ Γ t A')
    by (eapply type_Conv; [exact htA|exact hA'|exact cAA']).
  assert (huB' : typing Σ Δ u B')
    by (eapply type_Conv; [exact huB|exact hB'|exact cBB']).
  destruct (comp_deep_red_term_conv hrT resrT htA') as [ht' ctt'].
  destruct (comp_deep_red_term_conv hrU resrU huB') as [hu' cuu'].
  pose proof (hW Γ Δ t' u' A' B' m nA mA s s' A'
    hm hWt hWu (existT _ sA0 (hA', eA0)) (existT _ sB0 (hB', eB0))
    ht' hu' e ht' resWt resWu) as cMid.
  exact (comp_conversion_of_reducts hm htA' ctt' huB' cuu' cMid hT).
Qed.

(** ** The proof node

    Two proofs of two propositions with equal forms.  The propositions are
    compared by the type level, the right proof is retyped at the left
    proposition, and proof irrelevance concludes. *)
Theorem comp_normal_proof_comparison {p} :
  CompTypeComparisonAt p -> CompNormalComparisonAt (nfProof p).
Proof.
  intros hp Γ Δ t u A B m nA mA s s' T hm hnt hnu hA hB htA huB e hT
    hresL hresR.
  destruct (comp_nfProof_eqb_shape e) as [q ->].
  destruct (normal_derivation_comp_proof hnt p eq_refl hresL)
    as [hAp [enA [es resA]]].
  destruct (normal_derivation_comp_proof hnu q eq_refl hresR)
    as [hBq [emA [es' resB]]].
  subst s s'.
  cbn [normal_form_eqb] in e.
  destruct hA as [sA0 [hA0 eA0]]. destruct hB as [sB0 [hB0 eB0]].
  assert (esA : sA0 = sSProp).
  { apply normal_sort_eqb_spec in eA0.
    destruct sA0; cbn in eA0; [reflexivity|contradiction|contradiction]. }
  subst sA0.
  pose proof (wP := typing_wf_sort wfΣ hA0).
  pose proof (typing_retype_sort_eqb wfΣ wP
    (normal_sort_eqb_sym Σ _ _ eA0) hA0) as hAs.
  pose proof (typing_retype_sort_eqb wfΣ wP
    (normal_sort_eqb_sym Σ _ _ eB0) hB0) as hBs.
  pose proof (hp Γ Δ A B q sSProp sSProp hm hAp hBq hAs hBs e
    resA resB) as cAB.
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as huBΓ.
  assert (huA : typing Σ Γ u A).
  { eapply type_Conv; [exact huBΓ|exact hAs|now apply cumul_Sym]. }
  assert (hirr : is_irrelevant typing Σ Γ A).
  { exists sSProp. split; [exact hAs|constructor; reflexivity]. }
  assert (cProof : cumulSpec0 typing Σ Γ Conv t u A)
    by now apply cumul_PI.
  exact (conversion_along_cumul_path Γ Conv t u A T
    (typing_unique_path wfΣ Γ t A T htA hT) cProof).
Qed.

(** ** A sort as a term

    The type a sort is normalized at may be a stuck lift of a universe
    ([dn_normal_at_up]), so only the term is inverted; the comparison is
    made at the sorts' own universes and carried to [T]. *)
Lemma comp_deep_normal_whnf_sort_inv {Γ t a A nA s} :
  deep_normal_whnf Σ Γ t (nfSort a) A nA s -> t = tSort a.
Proof.
  intro h. pose proof (normal_derivation_atomic_whnf_origin _ h) as o.
  cbn [atomic_whnf_origin] in o. exact (eq_sym (o _ eq_refl)).
Qed.

Theorem comp_whnf_sort_comparison {a} : CompWhnfComparisonAt (nfSort a).
Proof.
  intros Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof (comp_deep_normal_whnf_sort_inv ht) as ->.
  pose proof (comp_deep_normal_whnf_sort_inv hu) as ->.
  pose proof (typing_wf_local hT) as wfΓ.
  pose proof (typing_sort_wf wfΣ hT) as wa.
  pose proof (typing_sort_wf wfΣ huB) as wb.
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super s0) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    now apply normal_sort_eqb_spec. }
  pose proof (type_Sort _ _ _ wfΓ wa) as hta.
  pose proof (typing_retype_sort_eqb wfΣ (wf_sort_super wa) eSuper
    (type_Sort _ _ _ wfΓ wb)) as htb.
  pose proof (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort s0)
    (tSort a) (tSort s0) _ hta htb eq_refl eq_refl e) as cab.
  exact (conversion_along_cumul_path Γ Conv (tSort a) (tSort s0) _ T
    (typing_unique_path wfΣ Γ (tSort a) _ T hta hT) cab).
Qed.

(** ** A product as a term

    Its comparison is the type level's, carried to the term judgement: the
    product's own sort is the type both sides are normalized at, and the node
    holds exactly the parts the type rule holds. *)

(** The type a product is normalized at may be a stuck lift of its universe
    ([dn_normal_at_up]), so the inversion peels those and does not report the
    type; the comparison below is made at the product's own sort. *)
Lemma comp_deep_normal_whnf_prod_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall r sa sb nD nC, n = nfProd r sa sb nD nC -> comp_residuals h ->
  ∑ na Dom Cod
    (hD : deep_type Σ Γ Dom nD sa)
    (hC : deep_type Σ (Γ ,, vass na sa Dom) Cod nC sb),
    (t = tProd na sa sb Dom Cod) × (na.(binder_relevance) = r) ×
    isSortRel sa na.(binder_relevance) ×
    comp_residuals hD × comp_residuals hC.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej r0 sa0 sb0 nD0 nC0 en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate en; cbn [comp_residuals] in hres;
    try solve [exfalso; congruence].
  - match goal with H : nfProd _ _ _ _ _ = nfProd _ _ _ _ _ |- _ =>
      injection H as er esa esb eD eC end. subst.
    destruct hres as [r1 [r2 r3]]. exists na, A, B, h2, h3.
    exact (eq_refl, (eq_refl, (e, (r2, r3)))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - destruct hres as [_ rr]. exact (IHh2 _ _ _ _ _ _ eq_refl _ _ _ _ _ eq_refl rr).
Qed.

Theorem comp_whnf_product_comparison {r sa sb nD nC} :
  CompTypeElUpperAt nD -> CompTypeElUpperAt nC ->
  CompWhnfComparisonAt (nfProd r sa sb nD nC).
Proof.
  intros hDom hCod Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_prod_inv ht _ _ _ _ _ eq_refl hresL)
    as [na [Dom [Cod [hD [hC [-> [er [hrel [resD resC]]]]]]]]].
  destruct (comp_deep_normal_whnf_prod_inv hu _ _ _ _ _ eq_refl hresR)
    as [na' [Dom' [Cod' [hD' [hC' [-> [er' [hrel' [resD' resC']]]]]]]]].
  subst r r0.
  set (S := Sort.sort_of_product sa sb).
  set (S' := Sort.sort_of_product domain_sort codomain_sort).
  pose proof (eS := normal_sort_eqb_refl Σ S).
  pose proof (eS' := normal_sort_eqb_refl Σ S').
  assert (htA' : typing Σ Γ (tProd na sa sb Dom Cod) (tSort S)).
  { eapply type_Prod; [exact (annotated_prod_decl hT)|exact (inversion_Prod_codom hT)]. }
  assert (huB' : typing Σ Δ (tProd na' domain_sort codomain_sort Dom' Cod') (tSort S')).
  { eapply type_Prod; [exact (annotated_prod_decl huB)|exact (inversion_Prod_codom huB)]. }
  clear htA huB hA hB. rename htA' into htA, huB' into huB.
  pose proof (typing_wf_sort wfΣ htA) as wS.
  pose proof (typing_wf_sort wfΣ huB) as wS'.
  destruct (comp_deep_type_of_whnf (dn_whnf_prod Σ Γ na sa sb Dom Cod)
    (dn_type_prod Σ Γ na sa sb Dom Cod S nD nC wS hrel eS hD hC)
    tt (resD, resC)) as [hAt resAt].
  destruct (comp_deep_type_of_whnf
    (dn_whnf_prod Σ Δ na' domain_sort codomain_sort Dom' Cod')
    (dn_type_prod Σ Δ na' domain_sort codomain_sort Dom' Cod' S' m1 m2
      wS' hrel' eS' hD' hC')
    tt (resD', resC')) as [hBt resBt].
  pose proof (comp_type_product_comparison hDom hCod Γ Δ
    (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod')
    (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S S'
    hm hAt hBt htA huB e resAt resBt) as cProd.
  exact (conversion_along_cumul_path Γ Conv (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod') (tSort S) T
    (typing_unique_path wfΣ Γ (tProd na sa sb Dom Cod) (tSort S) T htA hT)
    cProd).
Qed.

(** ** A neutral term

    The neutral property concludes at whichever type its consumer has a typing
    for, so the node passes its own stored type and never has to relate it to
    the type the neutral derivation carries. *)
Lemma comp_deep_normal_whnf_neutral_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  neutral_nf n = true -> comp_residuals h ->
  ∑ A' s' (hne : deep_neutral Σ Γ t n A' s'), comp_residuals hne.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej hn hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    cbn [neutral_nf] in hn; try discriminate hn; cbn [comp_residuals] in hres.
  - destruct hres as [_ [r2 _]]. exists A', s', h2. exact r2.
  - destruct hres as [_ rr]. exact (IHh2 _ _ _ _ _ _ eq_refl hn rr).
Qed.

Theorem comp_whnf_of_neutral {n} :
  neutral_nf n = true -> CompNeutralComparisonAt n -> CompWhnfComparisonAt n.
Proof.
  intros hn hNe Γ Δ t u A B m nA mA s s' T hm ht hu hA hB htA huB e hT hresL hresR.
  destruct (comp_deep_normal_whnf_neutral_inv ht hn hresL)
    as [AL [sL [hL resL]]].
  destruct (comp_deep_normal_whnf_neutral_inv hu
    (neutral_nf_eqb Σ n m hn e) hresR) as [AR [sR [hR resR]]].
  pose proof (hNe Γ Δ t u AL AR sL sR m A B hm hL hR e htA huB
    resL resR) as cMid.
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

Lemma comp_deep_normal_whnf_lambda_inv {Γ f n T nT S}
    (h : deep_normal_whnf Σ Γ f n T nT S) :
  forall r sa sb nDom nCod nBody, n = nfLambda r sa sb nDom nCod nBody ->
  comp_residuals h ->
  ∑ na Dom Cod (hDom : deep_type Σ Γ Dom nDom sa)
    (hCod : deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb)
    (hBody : deep_normal Σ (Γ ,, vass na sa Dom)
      (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
      nBody Cod nCod sb),
    (T = tProd na sa sb Dom Cod) × (nT = nfProd r sa sb nDom nCod) ×
    (na.(binder_relevance) = r) × wf_sort Σ S ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    comp_residuals hDom × comp_residuals hCod × comp_residuals hBody.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ f n T nT S) as j eqn:ej.
  revert Γ f n T nT S ej.
  induction h; intros Γ0 f0 n0 T0 nT0 S0 ej r0 sa0 sb0 nDom0 nCod0 nBody0 en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate en; cbn [comp_residuals] in hres;
    try solve [exfalso; congruence].
  - match goal with H : nfLambda _ _ _ _ _ _ = nfLambda _ _ _ _ _ _ |- _ =>
      injection H as er esa esb eD eC eB end. subst.
    destruct hres as [_ [r2 [r3 r4]]].
    exists na, A, B, h2, h3, h4.
    exact (eq_refl, (eq_refl, (eq_refl, (w, (e0, (r2, (r3, r4))))))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - (* a lambda's type is a product, and a lifted product is not a whnf *)
    exfalso. destruct hres as [_ rr].
    destruct (IHh2 _ _ _ _ _ _ eq_refl _ _ _ _ _ _ eq_refl rr)
      as [? [? [? [? [? [? [eA _]]]]]]].
    subst. depelim h1.
    all: try (match goal with H : normal_derivation _ (nj_whne _ (tUp _ _ _)) |- _ =>
      clear -H; dependent destruction H end;
      match goal with H : _ = mkApps _ _ |- _ =>
        destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead end).
    all: try match goal with H : tUp _ _ _ = mkApps _ ?l |- _ =>
      clear -H; destruct l as [|? ?] using rev_ind; [discriminate H|];
      rewrite PCUICAstUtils.mkApps_app in H; discriminate H end.
    clear -h1; dependent destruction h1.
    all: match goal with H : _ = mkApps _ ?l |- _ =>
      clear -H; destruct l as [|? ?] using rev_ind; [discriminate H|];
      rewrite PCUICAstUtils.mkApps_app in H; discriminate H end.
Qed.

Theorem comp_whnf_lambda_comparison {r sa sb nDom nCod nBody} :
  CompTypeElUpperAt nDom -> CompTypeBothAt nCod ->
  CompNormalComparisonAt nBody ->
  CompWhnfComparisonAt (nfLambda r sa sb nDom nCod nBody).
Proof.
  intros hDomain hCodomain hBody
    Γ Δ f g A B m nA mA s s' T hm hl hr hA hB htA huB e hT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  match type of hr with
  | deep_normal_whnf _ _ _ (nfLambda _ ?x ?y _ _ _) _ _ _ =>
      rename x into sa', y into sb'
  end.
  destruct (comp_deep_normal_whnf_lambda_inv hl _ _ _ _ _ _ eq_refl hresL)
    as [na [Dom [Cod [hDom [hCod [hBodyL
      [-> [-> [er [wS [eS [resDom [resCod resBody]]]]]]]]]]]]].
  destruct (comp_deep_normal_whnf_lambda_inv hr _ _ _ _ _ _ eq_refl hresR)
    as [na' [Dom' [Cod' [hDom' [hCod' [hBodyR
      [-> [-> [er' [wS' [eS' [resDom' [resCod' resBody']]]]]]]]]]]]].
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
  destruct (hDomain Γ Δ Dom Dom' _ _ _ hm hDom hDom'
    (conv_boundary_vass_typ hj) (conv_boundary_vass_typ hj') eDom resDom resDom')
    as [[cd [lcd lcd']] cUpDom].
  pose proof (comp_type_el_upper_chain nDom hDomain Γ Δ Dom Dom' _ _ _ hm hDom hDom'
    (conv_boundary_vass_typ hj) (conv_boundary_vass_typ hj') eDom resDom resDom')
    as chDom.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass_chain wfΣ hm hwL hwR chDom) as hmBody.
  destruct (hCodomain.2 _ _ Cod Cod' _ _ _ hmBody hCod hCod' tCod tCod' eCod
    resCod resCod') as [[c0 [lc0 lc0']] cUpCod].
  pose proof (comp_eta_expansion_typing hA htA) as tBodyL.
  pose proof (comp_eta_expansion_typing hB huB) as tBodyR.
  pose proof (hBody _ _ _ _ Cod Cod' _ _ _ _ _ Cod
    hmBody hBodyL hBodyR (comp_sorted_at_here tCod) (comp_sorted_at_here tCod')
    tBodyL tBodyR eBody tBodyL resBody resBody') as cBody.
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as tgΓ.
  pose proof (normal_ctx_bridge_typing wfΣ hm hB) as tPiΓ.
  pose proof (annotated_prod_decl tPiΓ) as hj'Γ.
  pose proof (inversion_Prod_codom tPiΓ) as tCod'Γ.
  (* The common upper sort of the two products. *)
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hj)) as wsa.
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hj')) as wsa'.
  pose proof (typing_wf_sort wfΣ tCod) as wsb.
  pose proof (typing_wf_sort wfΣ tCod') as wsb'.
  pose proof (leq_sort_product (global_ext_constraints Σ) sa sb) as lsb.
  pose proof (leq_sort_product (global_ext_constraints Σ) sa' sb') as lsb'.
  assert (lc0P : leq_sort (global_ext_constraints Σ) c0 (Sort.sort_of_product sa sb))
    by (transitivity sb; assumption).
  assert (lc0P' : leq_sort (global_ext_constraints Σ) c0
    (Sort.sort_of_product sa' sb')) by (transitivity sb'; assumption).
  destruct (leq_sort_sup_of_common _ c0 _ _ lc0P lc0P') as [lPU lPU'].
  set (U := Sort.sup (Sort.sort_of_product sa sb) (Sort.sort_of_product sa' sb'))
    in *.
  pose proof (wf_sort_sup (wf_sort_product wsa wsb) (wf_sort_product wsa' wsb'))
    as wU.
  change (wf_sort Σ U) in wU.
  assert (lsbU : leq_sort (global_ext_constraints Σ) sb U)
    by (transitivity (Sort.sort_of_product sa sb); assumption).
  assert (lsbU' : leq_sort (global_ext_constraints Σ) sb' U)
    by (transitivity (Sort.sort_of_product sa' sb'); assumption).
  pose proof (cUpCod U wU lsbU lsbU') as cCodU.
  (* The chain between the two products, through [U]. *)
  pose proof (typing_retype_sort_eqb wfΣ (wf_sort_product wsa wsb)
    (normal_sort_eqb_sym Σ _ _ eS) hA) as tPiP.
  pose proof (typing_retype_sort_eqb wfΣ (wf_sort_product wsa' wsb')
    (normal_sort_eqb_sym Σ _ _ eS') tPiΓ) as tPiP'.
  pose proof (cumul_up_Prod typing Σ Γ Conv na Dom Cod sa sb U hj tCod wU lPU)
    as cL.
  pose proof (cumul_up_Prod typing Σ Γ Conv na' Dom' Cod' sa' sb' U
    hj'Γ tCod'Γ wU lPU') as cR.
  pose proof (prod_lifted_comparison wfΣ Γ na na' sa sa' sb sb' cd U
    Dom Dom' Cod Cod' hj hj'Γ eRel' tCod chDom lcd lcd' cUpDom wU lPU lPU'
    cCodU (cumul_typing wfΣ _ _ _ _ _ cL).2
    (cumul_typing wfΣ _ _ _ _ _ cR).2) as cMidU.
  assert (chPi : Chain Σ Γ (tProd na sa sb Dom Cod)
    (tProd na' sa' sb' Dom' Cod')).
  { apply (chain_raise tPiP wU lPU).
    apply (chain_cons (existT _ U cL)).
    apply (chain_cons (existT _ U cMidU)).
    apply (chain_cons (existT _ U (cumul_Sym typing Σ Γ Conv _ _ _ cR))).
    apply (chain_lower tPiP' wU lPU').
    apply chain_nil. }
  pose proof (type_chain_with_sortings (chain_sym chPi)
    (chain_target_sortings_of wfΣ (chain_sym chPi)) g tgΓ) as tgLeft.
  (* The right node's body under the left binder, with the left annotations:
     the two applications of the weakened [g] to the bound variable. *)
  pose proof (weakening Σ Γ [vass na sa Dom] g _ wfΣ hwL tgLeft) as tgL1.
  pose proof (weakening Σ Γ [vass na sa Dom] g _ wfΣ hwL tgΓ) as tgR1.
  pose proof (weakening Σ Γ [vass na sa Dom] _ _ wfΣ hwL hA) as tPiL1.
  pose proof (weakening Σ Γ [vass na sa Dom] _ _ wfΣ hwL tPiΓ) as tPiR1.
  cbn in tgL1, tgR1, tPiL1, tPiR1.
  pose proof (annotated_prod_decl tPiL1) as hjL1.
  pose proof (annotated_prod_decl tPiR1) as hjR1.
  pose proof (inversion_Prod_codom tPiL1) as tCodL1.
  pose proof (inversion_Prod_codom tPiR1) as tCodR1.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hwL eq_refl) as hRel.
  cbn in hRel.
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na sa Dom]) hwL chDom)
    as chDom1.
  cbn in chDom1.
  pose proof (weakening_cumulSpec0 (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hwL (typing_closed_context tCod) cCodU)
    as cCodU1.
  cbn in cCodU1.
  pose proof (normal_ctx_bridge_vass_chain wfΣ (normal_ctx_bridge_refl hwL)
    (typing_wf_local tCodL1) (typing_wf_local tCodR1) chDom1)
    as hmCod1.
  pose proof (normal_ctx_bridge_typing wfΣ hmCod1 tCodR1) as tCodR1L.
  pose proof (chain_of_upper _ _ _ sb' sb U tCodR1L tCodL1 wU lsbU' lsbU
    (cumul_Sym typing Σ _ Conv _ _ _ cCodU1)) as chCod1.
  pose proof (normal_app_codomain_transport wfΣ _ _ na na' sa sa' sb sb'
    (lift0 1 Dom) (lift0 1 Dom') (lift 1 1 Cod) (lift 1 1 Cod')
    (lift0 1 g) (tRel 0) (normal_ctx_bridge_refl hwL) hmCod1
    hjL1 tCodL1 hjR1 tCodR1 tgL1 tgR1 hRel chCod1) as cTransport.
  rw normal_lift_subst_rel0 in cTransport.
  assert (cCanonical : cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod).
  { pose proof (cumul_typing wfΣ _ _ _ _ _ cBody).1 as tBody.
    eapply cumul_Trans; [exact (typing_closed_context tBody)|exact cBody|].
    now apply cumul_Sym. }
  assert (cFin : cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb Dom Cod)).
  { eapply cumul_η_fun; [exact hj|exact tCod|
      exact htA|exact tgLeft|exact cCanonical]. }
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
  intros Γ Δ t u A B s s' m T T' hm ht hu e htT huT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply Nat.eqb_eq in e. subst index.
  pose proof ((normal_derivation_comp_neutral_atom ht).1 i eq_refl) as et.
  pose proof ((normal_derivation_comp_neutral_atom hu).1 i eq_refl) as eu.
  subst t u. now apply cumul_Refl.
Qed.

Theorem comp_neutral_const_comparison {c nu} :
  CompNeutralComparisonAt (nfConst c nu).
Proof.
  intros Γ Δ t u A B s s' m T T' hm ht hu e htT huT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [ec ei].
  apply eqb_eq in ec. subst name.
  destruct ((normal_derivation_comp_neutral_atom ht).2 c nu eq_refl)
    as [uu [-> ->]].
  destruct ((normal_derivation_comp_neutral_atom hu).2 c m eq_refl)
    as [vv [-> ->]].
  apply normal_instance_eqb_spec in ei.
  destruct (conv_boundary_Const_consistent htT) as [declU [hdU cu]].
  destruct (conv_boundary_Const_consistent huT) as [declV [hdV cv]].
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

Definition comp_neutral_app_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall r sa sb nf nDom nCod nArg,
      n = nfApp r sa sb nf nDom nCod nArg -> comp_residuals h ->
      ∑ na Dom Cod f a S Tf
        (hf : deep_neutral Σ Γ f nf Tf S)
        (hDom : deep_type Σ Γ Dom nDom sa)
        (hCod : deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb)
        (hArg : deep_normal Σ Γ a nArg Dom nDom sa),
        (t = tApp na sa sb Dom Cod f a) × (na.(binder_relevance) = r) ×
        comp_residuals hf × comp_residuals hDom ×
        comp_residuals hCod × comp_residuals hArg
  | _ => unit
  end.

Lemma comp_neutral_app_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_app_inv_property h.
Proof.
  induction h; cbn [comp_neutral_app_inv_property comp_residuals] in *;
    try exact tt; try (intros ? ? ? ? ? ? ? en; discriminate en).
  - (* the application node *)
    intros rI saI sbI nfI nDomI nCodI nArgI en.
    injection en as er esa esb enf enD enC enA.
    subst rI saI sbI nfI nDomI nCodI nArgI.
    intros [r1 [r2 [r3 [r4 [r5 [r6 r7]]]]]].
    exists na, A, B, f, a, S, (tProd na' sA' sB' A' B'), h2, h4, h5, h6.
    exact (eq_refl, (eq_refl, (r2, (r4, (r5, r6))))).
  - (* a lowering of the stored type keeps the form *)
    intros rI saI sbI nfI nDomI nCodI nArgI en r1.
    exact (IHh rI saI sbI nfI nDomI nCodI nArgI en r1).
  - (* a reduction of the stored type keeps the form *)
    intros rI saI sbI nfI nDomI nCodI nArgI en [r1 r2].
    exact (IHh1 rI saI sbI nfI nDomI nCodI nArgI en r1).
Qed.

(** An application: its two annotation types, its head and its argument are
    each compared by their own property, and the construction is the certificate
    development's, which takes only comparisons and typings.  The typings come
    from inverting the node's typing, where a certificate reads them off the
    derivation. *)
Theorem comp_neutral_app_comparison {r sa sb nf nDom nCod nArg} :
  CompTypeElUpperAt nDom -> CompTypeBothAt nCod ->
  CompNeutralComparisonAt nf -> CompNormalComparisonAt nArg ->
  CompNeutralComparisonAt (nfApp r sa sb nf nDom nCod nArg).
Proof.
  intros hDomain hCodomain hFun hArgument
    Γ Δ t u A B s s' m T T' hm ht hu e htT huT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  match type of hu with
  | deep_neutral _ _ _ (nfApp _ ?x ?y _ _ _ _) _ _ =>
      rename x into sa', y into sb'
  end.
  destruct (comp_neutral_app_inv ht _ _ _ _ _ _ _ eq_refl hresL)
    as [na [Dom [Cod [f [a [S [Tf [hfN [hDomN [hCodN [hArgN
      [-> [er [resf [resDom [resCod resArg]]]]]]]]]]]]]]]].
  destruct (comp_neutral_app_inv hu _ _ _ _ _ _ _ eq_refl hresR)
    as [na' [Dom' [Cod' [g [b [S0 [Tg [hgN [hDomN' [hCodN' [hArgN'
      [-> [er' [resg [resDom' [resCod' resArg']]]]]]]]]]]]]]]].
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
  pose proof (comp_type_el_upper_chain nDom hDomain Γ Δ Dom Dom' _ _ _ hm hDomN hDomN'
    (conv_boundary_vass_typ hj) (conv_boundary_vass_typ hj') eDom resDom resDom') as chA.
  pose proof (normal_ctx_bridge_vass_chain wfΣ hm (typing_wf_local hBty)
    (typing_wf_local hBty') chA) as hmCod.
  pose proof (comp_type_el_upper_chain _ hCodomain.2 _ _ Cod Cod' _ _ _ hmCod
    hCodN hCodN' hBty hBty' eCod resCod resCod') as chB.
  pose proof (hFun Γ Δ f g Tf Tg S S0 _ _ _ hm hfN hgN eFun hfT hgT
    resf resg) as cF.
  pose proof (hArgument Γ Δ a b Dom Dom' _ _ _ _ _ Dom hm hArgN hArgN'
    (comp_sorted_at_here (conv_boundary_vass_typ hj))
    (comp_sorted_at_here (conv_boundary_vass_typ hj')) haT hbT eArg haT
    resArg resArg') as cArg.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cF).2 as hgL.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cArg).2 as hbA.
  assert (huL : typing Σ Γ (tApp na sa sb Dom Cod g b) (Cod {0 := b})).
  { eapply type_App; [exact hj|exact hBty|exact hgL|exact hbA]. }
  (* First the head and the argument, at the left node. *)
  pose proof (normal_app_comparison_step_of_result_conv wfΣ Γ na na
    sa sa sb sb Dom Dom Cod Cod f g a b T hj hBty
    (cumul_Refl typing Σ Γ Conv Dom (tSort sa) (unlift_TypUniv hj))
    (cumul_Refl typing Σ _ Conv Cod (tSort sb) hBty) cF cArg htT huL eq_refl
    (normal_sort_eqb_refl _ sa) (normal_sort_eqb_refl _ sb)) as c1.
  (* Then the node, whose codomain is related to the right one up to lifts. *)
  pose proof (normal_app_codomain_transport wfΣ Γ Δ na na' sa sa' sb sb'
    Dom Dom' Cod Cod' g b hm hmCod hj hBty hj' hBty'
    hgL hgT hbA (chain_sym chB)) as c2.
  pose proof (typing_unique_path wfΣ Γ _ _ _ huL
    (cumul_typing wfΣ _ _ _ _ _ c1).2) as hP.
  pose proof (conversion_along_cumul_path Γ Conv _ _ _ _ hP c2) as c2T.
  eapply cumul_Trans; [exact (typing_closed_context htT)|exact c1|exact c2T].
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
    destruct hj as [_ (sd' & hT & [[es rel]])]. cbn in es. subst sd'.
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
  exact (comp_args_typing_of_ctx_inst (conv_boundary_ind_telescope hw hd hu).1 hc).
Qed.

Corollary comp_args_typing_cstr_telescope {Γ i k md id cd u args} :
  wf_local Σ Γ -> declared_constructor Σ (i, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  comp_args_typing Γ args (List.rev (cstr_telescope i md cd u)).
Proof.
  intros hw hd hu hc.
  exact (comp_args_typing_of_ctx_inst (conv_boundary_cstr_telescope hw hd hu) hc).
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
  - exact IHh.
Qed.

Lemma comp_args_nil_form {Γ Ξ n} : deep_args Σ Γ [] Ξ n -> n = nfNil.
Proof. intro h. exact (normal_derivation_comp_args_nil h eq_refl). Qed.

(** The joint inversion of the derivation and the walk at a non-empty argument
    list.  The two are peeled TOGETHER, so the type and the sort the walk
    supplies are the ones the derivation records, which is what the normal
    comparison of the argument needs.  Letting the telescope hold definitions
    is why this is one inversion and not two: a definition consumes a
    declaration without consuming an argument, in both walks at once. *)
Definition comp_args_cons_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_args Γ args Ξ n =>
      forall a rest, args = a :: rest -> comp_args_typing Γ args Ξ ->
        comp_residuals h ->
        ∑ nhead nrest A nA s Ξ' (ha : deep_normal Σ Γ a nhead A nA s)
          (hrest : deep_args Σ Γ rest Ξ' nrest),
          (n = nfCons nhead nrest) ×
          typing Σ Γ A (tSort s) × typing Σ Γ a A ×
          comp_args_typing Γ rest Ξ' ×
          comp_residuals ha × comp_residuals hrest
  | _ => unit
  end.

Lemma normal_derivation_comp_args_cons {j} (h : normal_derivation Σ j) :
  comp_args_cons_property h.
Proof.
  induction h; cbn [comp_args_cons_property comp_residuals] in *; try exact tt.
  - intros a rest ea. discriminate ea.
  - intros a0 rest ea hw [_ [r2 r3]]. injection ea as <- <-. depelim hw.
    exists na', nargs, A, nA, s, (subst_telescope [a] 0 Δ), h2, h3.
    exact (eq_refl, (t, (t0, (hw, (r2, r3))))).
  - intros a rest ea hw r1. depelim hw.
    exact (IHh a rest ea hw r1).
Qed.

Lemma comp_args_cons_parts {Γ args Ξ n a rest}
    (h : deep_args Σ Γ args Ξ n) :
  args = a :: rest -> comp_args_typing Γ args Ξ -> comp_residuals h ->
  ∑ nhead nrest A nA s Ξ' (ha : deep_normal Σ Γ a nhead A nA s)
    (hrest : deep_args Σ Γ rest Ξ' nrest),
    (n = nfCons nhead nrest) ×
    typing Σ Γ A (tSort s) × typing Σ Γ a A ×
    comp_args_typing Γ rest Ξ' ×
    comp_residuals ha × comp_residuals hrest.
Proof.
  intros ea hw hres.
  exact (normal_derivation_comp_args_cons h a rest ea hw hres).
Qed.

(** The walk: two argument lists whose forms agree are compared pairwise, each
    pair at any type its left member has. *)
Theorem comp_args_pairwise {Γ Δ args args' Ξ Ξ' n m}
    (hn : deep_args Σ Γ args Ξ n) (hn' : deep_args Σ Δ args' Ξ' m) :
  normal_ctx_bridge Σ Γ Δ ->
  normal_form_eqb Σ n m = true ->
  comp_args_comparison_sound n ->
  comp_args_typing Γ args Ξ -> comp_args_typing Δ args' Ξ' ->
  comp_residuals hn -> comp_residuals hn' ->
  All2 (fun a b => forall T, typing Σ Γ a T ->
    cumulSpec0 typing Σ Γ Conv a b T) args args'.
Proof.
  induction args as [|a rest ih] in args', Ξ, Ξ', n, m, hn, hn' |- *;
    intros hm e hsound hw hw' hres hres'; destruct args' as [|b rest'].
  - constructor.
  - exfalso.
    pose proof (comp_args_nil_form hn) as ->.
    destruct (comp_args_cons_parts hn' eq_refl hw' hres')
      as [nb [mrest [B [mB [sb [Θ' [hb [hrest' [-> _]]]]]]]]].
    discriminate e.
  - exfalso.
    pose proof (comp_args_nil_form hn') as ->.
    destruct (comp_args_cons_parts hn eq_refl hw hres)
      as [na [nrest [A [nA [sa [Θ [ha [hrest [-> _]]]]]]]]].
    discriminate e.
  - destruct (comp_args_cons_parts hn eq_refl hw hres)
      as [na [nrest [A [nA [sa [Θ [ha [hrest
        [-> [hAs [haA [hwrest [resa resrest]]]]]]]]]]]]].
    destruct (comp_args_cons_parts hn' eq_refl hw' hres')
      as [nb [mrest [B [mB [sb [Θ' [hb [hrest'
        [-> [hBs [hbB [hwrest' [resb resrest']]]]]]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [eh et].
    cbn [comp_args_comparison_sound] in hsound.
    destruct hsound as [hhead htail].
    constructor.
    + intros T hT.
      exact (hhead Γ Δ a b A B nb nA mB sa sb T hm ha hb
        (comp_sorted_at_here hAs) (comp_sorted_at_here hBs) haA hbB eh hT
        resa resb).
    + exact (ih rest' Θ Θ' nrest mrest hrest hrest' hm et htail
        hwrest hwrest' resrest resrest').
Qed.

(** The two forms the congruences want, built with the certificate
    development's assemblers, which take only a walk and a pairwise relation and
    so needed no change. *)
Corollary comp_args_cumul_ctx_inst {Γ Δ args args' Ξ Ξ' n m}
    (hn : deep_args Σ Γ args Ξ n) (hn' : deep_args Σ Δ args' Ξ' m) :
  normal_ctx_bridge Σ Γ Δ ->
  normal_form_eqb Σ n m = true ->
  comp_args_comparison_sound n ->
  comp_args_typing Γ args Ξ -> comp_args_typing Δ args' Ξ' ->
  comp_residuals hn -> comp_residuals hn' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' Ξ.
Proof.
  intros hm e hsound hw hw' hres hres'.
  exact (cumul_ctx_inst_of_conv_pairs wfΣ Γ args args' Ξ
    (comp_args_typing_ctx_inst hw)
    (comp_args_pairwise hn hn' hm e hsound hw hw' hres hres')).
Qed.

(** ** The projection node

    The parameters are compared by the argument level, the scrutinee by its own
    neutral property at the inductive type the node's typing gives it, and the
    rest is the certificate development's chain, whose steps take only typings
    and conversions.  Every typing the chain needs comes from
    [annotated_projection_inversion] on the node's own typing. *)
Definition comp_neutral_proj_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall p ni nparams sp nc, n = nfProj p ni nparams sp nc ->
      comp_residuals h ->
      ∑ u params c md id cd pd Tc src
        (hargs : deep_args Σ Γ params
          (List.rev (subst_instance u (ind_params md : context))) nparams)
        (hc : deep_neutral Σ Γ c nc Tc src),
        (t = tProj p u params sp c) × (ni = normal_instance u) ×
        declared_projection Σ p md id cd pd ×
        comp_residuals hargs × comp_residuals hc
  | _ => unit
  end.

Lemma comp_neutral_proj_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_proj_inv_property h.
Proof.
  induction h; cbn [comp_neutral_proj_inv_property comp_residuals] in *;
    try exact tt; try (intros ? ? ? ? ? en; discriminate en).
  - (* the projection node *)
    intros pI niI nparamsI spI ncI en.
    injection en as ep ei eparams es enc. subst.
    intros [r1 [r2 [r3 [r4 [r5 [r6 r7]]]]]].
    exists u, params, c, mdecl, idecl, cdecl, pdecl, _, src, h3, h4.
    exact (eq_refl, (eq_refl, (d, (r3, r4)))).
  - (* a lowering of the stored type keeps the form *)
    intros; eapply IHh; eassumption.
  - (* a reduction of the stored type keeps the form *)
    intros pI niI nparamsI spI ncI en [r1 r2].
    exact (IHh1 pI niI nparamsI spI ncI en r1).
Qed.

Theorem comp_neutral_proj_comparison {p u nparams sp nc} :
  comp_args_comparison_sound nparams -> CompNeutralComparisonAt nc ->
  CompNeutralComparisonAt (nfProj p (normal_instance u) nparams sp nc).
Proof.
  intros hpar hscrut Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eScrut].
  apply andb_true_iff in e0 as [e1 eSort].
  apply andb_true_iff in e1 as [e2 eParams].
  apply andb_true_iff in e2 as [eProj eInst].
  apply eqb_eq in eProj. subst projection.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_neutral_proj_inv ht _ _ _ _ _ eq_refl hresL)
    as [u0 [params [c [md [id [cd [pd [Tc [src [hargs [hc
      [-> [eu0 [hd [resargs resc]]]]]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_neutral_proj_inv hw _ _ _ _ _ eq_refl hresR)
    as [v0 [params' [c' [md' [id' [cd' [pd' [Tc' [src' [hargs' [hc'
      [-> [ev0 [hd' [resargs' resc']]]]]]]]]]]]]]].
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
  pose proof (hscrut Γ Δ c c' Tc Tc' src src' _ _ _ hm hc hc' eScrut hct hct'
    resc resc') as cScrut.
  (* the parameters *)
  pose proof (conv_boundary_cstr_telescope (typing_wf_local hct)
    (declared_projection_constructor' hd') cuL) as hwparsL.
  assert (hwPL : wf_local Σ (Γ ,,, subst_instance u md'.(ind_params))).
  { unfold cstr_telescope in hwparsL. rw app_context_assoc in hwparsL.
    exact (All_local_env_app_inv hwparsL).1. }
  pose proof (conv_boundary_cstr_telescope (typing_wf_local hct')
    (declared_projection_constructor' hd') cuR) as hwparsR.
  assert (hwPR : wf_local Σ (Δ ,,, subst_instance v md'.(ind_params))).
  { unfold cstr_telescope in hwparsR. rw app_context_assoc in hwparsR.
    exact (All_local_env_app_inv hwparsR).1. }
  pose proof (comp_args_cumul_ctx_inst hargs hargs' hm eParams hpar
    (comp_args_typing_of_ctx_inst hwPL hiL)
    (comp_args_typing_of_ctx_inst hwPR hiR0)
    resargs resargs') as hTyped.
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
  { eapply type_Conv;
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
Definition comp_context_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_context Γ Δ n =>
      (Δ = [] -> n = nfNil) ×
      (forall na s A Θ, Δ = vass na s A :: Θ -> comp_residuals h ->
        ∑ nA nΘ (hΘ : deep_context Σ Γ Θ nΘ)
          (hA : deep_type Σ (Γ ,,, Θ) A nA s),
          (n = nfCons (nfAssum na.(binder_relevance) s nA) nΘ) ×
          comp_residuals hΘ × comp_residuals hA) ×
      (forall na s b A Θ, Δ = vdef na s b A :: Θ -> comp_residuals h ->
        ∑ nA nb nΘ (hΘ : deep_context Σ Γ Θ nΘ)
          (hA : deep_type Σ (Γ ,,, Θ) A nA s)
          (hb : deep_normal Σ (Γ ,,, Θ) b nb A nA s),
          (n = nfCons (nfDef na.(binder_relevance) s nA nb) nΘ) ×
          comp_residuals hΘ × comp_residuals hA × comp_residuals hb)
  | _ => unit
  end.

Lemma normal_derivation_comp_context_inv {j} (h : normal_derivation Σ j) :
  comp_context_inv_property h.
Proof.
  induction h; cbn [comp_context_inv_property comp_residuals] in *;
    try exact tt.
  - split; [reflexivity|]. split; intros; discriminate.
  - split; [intro eq0; discriminate eq0|].
    split.
    + intros na0 s0 A0 Θ eq0. injection eq0 as <- <- <- <-.
      intros [r1 r2]. exists nA, nΔ, h1, h2. exact (eq_refl, (r1, r2)).
    + intros; discriminate.
  - split; [intro eq0; discriminate eq0|].
    split.
    + intros; discriminate.
    + intros na0 s0 b0 A0 Θ eq0. injection eq0 as <- <- <- <- <-.
      intros [r1 [r2 r3]]. exists nA, nb, nΔ, h1, h2, h3.
      exact (eq_refl, (r1, (r2, r3))).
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
  forall Θ' nΘ nΘ' (hL : deep_context Σ Γ Θ nΘ) (hR : deep_context Σ Δ Θ' nΘ'),
  normal_ctx_move Σ Γ Ξ0 -> normal_ctx_data_eq Δ Ξ0 -> wf_local Σ Ξ0 ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  comp_context_comparison_sound nΘ ->
  comp_residuals hL -> comp_residuals hR ->
  ∑ Ξ, normal_ctx_move Σ (Γ ,,, Θ) (Ξ0 ,,, Ξ) ×
       normal_ctx_data_eq Θ' Ξ × wf_local Σ (Ξ0 ,,, Ξ).
Proof.
  induction Θ as [|d Θ ih];
    intros Θ' nΘ nΘ' hL hR hm0 he0 hw0 hwL hwR e hsound hresL hresR.
  - pose proof ((normal_derivation_comp_context_inv hL).1 eq_refl) as ->.
    destruct Θ' as [|d' Θ'].
    + exact (existT _ ([] : context) (hm0, (normal_ctx_data_eq_refl, hw0))).
    + destruct d' as [na' [b'|] A' s'].
      * destruct ((normal_derivation_comp_context_inv hR).2.2 na' s' b' A' Θ'
          eq_refl hresR) as [nA' [nb' [nΘ0 [hΘ' [hA' [hb' [-> _]]]]]]].
        discriminate e.
      * destruct ((normal_derivation_comp_context_inv hR).2.1 na' s' A' Θ'
          eq_refl hresR) as [nA' [nΘ0 [hΘ' [hA' [-> _]]]]].
        discriminate e.
  - destruct d as [na [b|] A sd].
    + destruct ((normal_derivation_comp_context_inv hL).2.2 na sd b A Θ eq_refl
        hresL) as [nA [nb [nΘ0 [hΘ [hA [hb [-> [resΘ [resA resb]]]]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl hresR)
             as [nA' [nb' [nΘ0' [hΘ' [hA' [hb'
               [-> [resΘ' [resA' resb']]]]]]]]].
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
           destruct hjL as [hbL [sdL [hAtyL [[esL relL]]]]].
           destruct hjR as [hbR [sdR [hAtyR [[esR relR]]]]].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hΘ hΘ' hm0 he0 hw0 hwLΘ hwRΘ eTail hrest
             resΘ resΘ') as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app; [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType resA resA') as cA.
           pose proof (hNb (Γ ,,, Θ) (Δ ,,, Θ') b b' A A' nb' nA nA' sd sd' A
             hmΘ hb hb' (comp_sorted_at_here hAtyL)
             (comp_sorted_at_here hAtyR) hbL hbR eBody hbL
             resb resb') as cb.
           destruct (normal_ctx_bridge_vdef_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA cb eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vdef na' sd b' A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl hresR)
             as [nA' [nΘ0' [hΘ' [hA' [-> _]]]]].
           discriminate e.
    + destruct ((normal_derivation_comp_context_inv hL).2.1 na sd A Θ eq_refl
        hresL) as [nA [nΘ0 [hΘ [hA [-> [resΘ resA]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl hresR)
             as [nA' [nb' [nΘ0' [hΘ' [hA' [hb' [-> _]]]]]]].
           discriminate e.
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl hresR)
             as [nA' [nΘ0' [hΘ' [hA' [-> [resΘ' resA']]]]]].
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
           destruct hjL as [_ (sdL & hAtyL & [[esL relL]])].
           destruct hjR as [_ (sdR & hAtyR & [[esR relR]])].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hΘ hΘ' hm0 he0 hw0 hwLΘ hwRΘ eTail hrest
             resΘ resΘ') as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app; [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType resA resA') as cA.
           destruct (normal_ctx_bridge_vass_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vass na' sd A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
Qed.

Theorem comp_context_bridge Γ Δ Θ :
  forall Θ' nΘ nΘ' (hL : deep_context Σ Γ Θ nΘ) (hR : deep_context Σ Δ Θ' nΘ'),
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  comp_context_comparison_sound nΘ ->
  comp_residuals hL -> comp_residuals hR ->
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros Θ' nΘ nΘ' hL hR [Ξ0 [hm0 [he0 hw0]]] hwL hwR e hsound hresL hresR.
  destruct (comp_context_bridge_ext Γ Δ Ξ0 Θ Θ' nΘ nΘ' hL hR
    hm0 he0 hw0 hwL hwR e hsound hresL hresR) as [Ξ [hmΞ [heΞ hwΞ]]].
  exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
  unfold app_context. apply All2_app; [exact heΞ|exact he0].
Qed.

(** The predicate context comparison also gives a context conversion over the
    left base, which the branch walk reads. *)
Theorem comp_context_conv Γ Δ Θ :
  forall Θ' nΘ nΘ' (hL : deep_context Σ Γ Θ nΘ) (hR : deep_context Σ Δ Θ' nΘ'),
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  comp_context_comparison_sound nΘ ->
  comp_residuals hL -> comp_residuals hR ->
  ∑ Ξ, conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Ξ) ×
       normal_ctx_data_eq Θ' Ξ × wf_local Σ (Γ ,,, Ξ).
Proof.
  induction Θ as [|d Θ ih];
    intros Θ' nΘ nΘ' hL hR hm hwL hwR e hsound hresL hresR.
  - pose proof ((normal_derivation_comp_context_inv hL).1 eq_refl) as ->.
    destruct Θ' as [|d' Θ'].
    + exists ([] : context).
      exact (cumul_ctx_pb_refl hwL, (normal_ctx_data_eq_refl, hwL)).
    + destruct d' as [na' [b'|] A' s'].
      * destruct ((normal_derivation_comp_context_inv hR).2.2 na' s' b' A' Θ'
          eq_refl hresR) as [nA' [nb' [nΘ0 [hΘ' [hA' [hb' [-> _]]]]]]].
        discriminate e.
      * destruct ((normal_derivation_comp_context_inv hR).2.1 na' s' A' Θ'
          eq_refl hresR) as [nA' [nΘ0 [hΘ' [hA' [-> _]]]]].
        discriminate e.
  - destruct d as [na [b|] A sd].
    + destruct ((normal_derivation_comp_context_inv hL).2.2 na sd b A Θ eq_refl
        hresL) as [nA [nb [nΘ0 [hΘ [hA [hb [-> [resΘ [resA resb]]]]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl hresR)
             as [nA' [nb' [nΘ0' [hΘ' [hA' [hb'
               [-> [resΘ' [resA' resb']]]]]]]]].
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
           destruct hjL as [hbL [sdL [hAtyL [[esL relL]]]]].
           destruct hjR as [hbR [sdR [hAtyR [[esR relR]]]]].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hΘ hΘ' hm hwLΘ hwRΘ eTail hrest
             resΘ resΘ') as [Ξ [hcΞ [heΞ hwΞ]]].
           pose proof (hmΘ := comp_context_bridge Γ Δ Θ Θ' nΘ0 nΘ0' hΘ hΘ'
             hm hwLΘ hwRΘ eTail hrest resΘ resΘ').
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType resA resA') as cA.
           pose proof (hNb (Γ ,,, Θ) (Δ ,,, Θ') b b' A A' nb' nA nA' sd sd' A
             hmΘ hb hb' (comp_sorted_at_here hAtyL)
             (comp_sorted_at_here hAtyR) hbL hbR eBody hbL
             resb resb') as cb.
           pose proof (cumul_typing wfΣ _ _ _ _ _ cA).2 as hA'L.
           pose proof (cumul_typing wfΣ _ _ _ _ _ cb).2 as hb'L.
           pose proof (hcΞ' := conv_ctx_sym hwLΘ hwΞ hcΞ).
           assert (hwΞ' : wf_local Σ (Γ ,,, Ξ ,, vdef na' sd b' A')).
           { apply All_local_env_snoc; [exact hwΞ|].
             cbn. split.
             - apply (context_conversion_typing hcΞ' hwΞ).
               eapply type_Conv; [exact hb'L|exact hA'L|].
               eapply cumulSpec0_change_pb; exact cA.
             - exists sd. split; [exact (context_conversion_typing hcΞ' hwΞ hA'L)|].
               constructor. split; [reflexivity|]. cbn. rw -eRel. exact relL. }
           exists (Ξ ,, vdef na' sd b' A'). split; [|split].
           ++ constructor; [exact hcΞ|].
              eapply all_decls_alpha_vdef; [exact eRel|apply compare_sort_refl| |].
              ** split; [exact cb|exact hb'L].
              ** split; [exact cA|exact hA'L].
           ++ apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
           ++ exact hwΞ'.
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl hresR)
             as [nA' [nΘ0' [hΘ' [hA' [-> _]]]]].
           discriminate e.
    + destruct ((normal_derivation_comp_context_inv hL).2.1 na sd A Θ eq_refl
        hresL) as [nA [nΘ0 [hΘ [hA [-> [resΘ resA]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_comp_context_inv hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_comp_context_inv hR).2.2
             na' sd' b' A' Θ' eq_refl hresR)
             as [nA' [nb' [nΘ0' [hΘ' [hA' [hb' [-> _]]]]]]].
           discriminate e.
        -- destruct ((normal_derivation_comp_context_inv hR).2.1
             na' sd' A' Θ' eq_refl hresR)
             as [nA' [nΘ0' [hΘ' [hA' [-> [resΘ' resA']]]]]].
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
           destruct hjL as [_ (sdL & hAtyL & [[esL relL]])].
           destruct hjR as [_ (sdR & hAtyR & [[esR relR]])].
           cbn in esL, esR. subst sdL sdR.
           destruct (ih Θ' nΘ0 nΘ0' hΘ hΘ' hm hwLΘ hwRΘ eTail hrest
             resΘ resΘ') as [Ξ [hcΞ [heΞ hwΞ]]].
           pose proof (hmΘ := comp_context_bridge Γ Δ Θ Θ' nΘ0 nΘ0' hΘ hΘ'
             hm hwLΘ hwRΘ eTail hrest resΘ resΘ').
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' hAtyL hAtyR eType resA resA') as cA.
           pose proof (cumul_typing wfΣ _ _ _ _ _ cA).2 as hA'L.
           pose proof (hcΞ' := conv_ctx_sym hwLΘ hwΞ hcΞ).
           assert (hwΞ' : wf_local Σ (Γ ,,, Ξ ,, vass na' sd A')).
           { apply All_local_env_snoc; [exact hwΞ|].
             cbn. split; [exact tt|].
             exists sd. split; [exact (context_conversion_typing hcΞ' hwΞ hA'L)|].
             constructor. split; [reflexivity|]. cbn. rw -eRel. exact relL. }
           exists (Ξ ,, vass na' sd A'). split; [|split].
           ++ constructor; [exact hcΞ|].
              eapply all_decls_alpha_vass; [exact eRel|apply compare_sort_refl|].
              split; [exact cA|exact hA'L].
           ++ apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
           ++ exact hwΞ'.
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

Definition comp_branches_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      (ctors = [] -> brs = [] × n = nfNil) ×
      (forall cdecl ctors', ctors = cdecl :: ctors' -> comp_residuals h ->
        ∑ br brs' s nctx nty nb nbs
          (hctx : deep_context Σ Γ
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1 nctx)
          (hty : deep_type Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s)
          (hbody : deep_normal Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            br.(bbody) nb
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s)
          (hrest : deep_branches Σ Γ ci md id p (S k) ctors' brs' nbs),
          (brs = br :: brs') ×
          (n = nfCons (nfBranch nctx nty nb) nbs) ×
          normal_sort_eqb Σ s p.(psort) = true ×
          comp_residuals hctx × comp_residuals hty ×
          comp_residuals hbody × comp_residuals hrest)
  | _ => unit
  end.

Lemma normal_derivation_comp_branches_inv {j} (h : normal_derivation Σ j) :
  comp_branches_inv_property h.
Proof.
  induction h; cbn [comp_branches_inv_property comp_residuals] in *;
    try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros cdecl0 ctors0 eq0. injection eq0 as <- <-.
    intros [r1 [r2 [r3 r4]]].
    exists br, brs, s, nctx, nty, nb, nbs, h1, h2, h3, h4.
    exact (eq_refl, (eq_refl, (e, (r1, (r2, (r3, r4)))))).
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
  forall ctors k brs brs' nbs nbs' sx sy
    (hL : deep_branches Σ Γ ci md id p k ctors brs nbs)
    (hR : deep_branches Σ Δ ci md id p' k ctors brs' nbs'),
  normal_ctx_bridge Σ Γ Δ ->
  comp_residuals hL -> comp_residuals hR ->
  branches_el_gen (normal_form_eqb Σ) Σ sx nbs sy nbs' = true ->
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
    intros k brs brs' nbs nbs' sx sy hL hR hm hresL hresR e hsound
      halphaL halphaR htyL htyR.
  - destruct ((normal_derivation_comp_branches_inv hL).1 eq_refl) as [-> ->].
    destruct ((normal_derivation_comp_branches_inv hR).1 eq_refl) as [-> _].
    constructor.
  - destruct ((normal_derivation_comp_branches_inv hL).2 cdecl ctors eq_refl
      hresL) as [br [brs0 [sL [nctx [nty [nb [nbs0
        [hctx [hty [hbody [hrest
          [-> [-> [esL [resctx [resty [resbody resrest]]]]]]]]]]]]]]]]].
    destruct ((normal_derivation_comp_branches_inv hR).2 cdecl ctors eq_refl
      hresR) as [br' [brs0' [sR [nctx' [nty' [nb' [nbs0'
        [hctx' [hty' [hbody' [hrest'
          [-> [-> [esR [resctx' [resty' [resbody' resrest']]]]]]]]]]]]]]]]].
    rw branches_el_gen_cons in e. cbn [branch_el_gen] in e.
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
    pose proof (comp_context_bridge Γ Δ _ _ nctx nctx' hctx hctx'
      hm hwL hwR eCtx hCtxSound resctx resctx') as hmBody.
    pose proof (hBodySound _ _ (bbody br) (bbody br') _ _ nb' nty nty' sL sR
      _ hmBody hbody hbody'
      (existT _ p.(psort) (htyLsort, normal_sort_eqb_sym Σ _ _ esL))
      (existT _ p'.(psort) (htyRsort, normal_sort_eqb_sym Σ _ _ esR))
      hbodyL hbodyR eBody hbodyL resbody resbody') as cBody.
    cbn [case_branch_types]. constructor.
    1:{ split.
      - transitivity (cstr_branch_context ci md cdecl); [exact a|now symmetry].
      - rw -(case_branch_context_eq (p := p) a). exact cBody. }
    exact (ih (S k) brs0 brs0' nbs0 nbs0' sx sy hrest hrest' hm resrest resrest'
      eTail hrestSound halphaL halphaR htyL htyR).
Qed.

(** ** The case nodes

    A case node holds its parameters and indices, the context its predicate
    opens, its return type, its branches and its scrutinee, so its comparison
    draws on every level.  The assembly is the certificate development's
    [case_comparison_assembled], which takes only typings and conversions; what
    is done here is to produce the component comparisons and to read the
    typings off the node's own typing with [annotated_case_parts]. *)
Definition comp_neutral_case_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall ind npar r pso ni nparams nctx nret nbs nc md id,
      declared_inductive Σ ind md id -> id.(ind_relevance) = Relevant ->
      n = nfCase ind npar r pso ni nparams nctx nret nbs nc nfNil ->
      comp_residuals h ->
      ∑ ci p c brs md' id' si Tc
        (hargs : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
          (List.rev (ind_telescope md' id' p.(puinst))) nparams)
        (hctx : deep_context Σ Γ
          (case_predicate_context ci.(ci_ind) md' id' p) nctx)
        (hret : deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
          p.(preturn) nret p.(psort))
        (hbrs : deep_branches Σ Γ ci md' id' p 0 id'.(ind_ctors) brs nbs)
        (hc : deep_neutral Σ Γ c nc Tc si),
        (t = tCase ci p c brs) ×
        (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) ×
        (ci.(ci_relevance) = r) ×
        (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
        declared_inductive Σ ci.(ci_ind) md' id' ×
        comp_residuals hargs × comp_residuals hctx × comp_residuals hret ×
        comp_residuals hbrs × comp_residuals hc
  | _ => unit
  end.

Lemma comp_neutral_case_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_case_inv_property h.
Proof.
  induction h; cbn [comp_neutral_case_inv_property comp_residuals] in *;
    try exact tt;
    try (intros ? ? ? ? ? ? ? ? ? ? ? ? hd hrel en; congruence).
  - (* the case node itself *)
    intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en.
    injection en as ei enp er eps eni epar ectx eret ebrs enc.
    subst indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI.
    intros [r1 [r2 [r3 [r4 [r5 [r6 [r7 r8]]]]]]].
    pose proof (ncc_sort _ _ _ _ _ _ n) as eps. subst ps.
    exists ci, p, c, brs, mdecl, idecl, si, Tc, h2, h3, h4, h5, h7.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
      (d, (r2, (r3, (r4, (r5, r7)))))))))))%type.
  - (* the node at an inductive without constructors is excluded by the
         declaration's relevance *)
    intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en. exfalso.
    injection en as ei enp er eps eni epar ectx eret ebrs enc.
    subst indI nparI rI psoI niI nparamsI nctxI nretI ncI.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
  - (* a lowering of the stored type keeps the form *)
    intros; eapply IHh; eassumption.
  - (* a reduction of the stored type keeps the form *)
    intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en [r1 r2].
    exact (IHh1 indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI mdI idI
      hd hrel en r1).
Qed.

Theorem comp_neutral_case_comparison {ind npar rel pso ui
    nparams nctx nret nbs nc md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeBothAt nret ->
  comp_branches_comparison_sound nbs ->
  CompNeutralComparisonAt nc ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hbrsS hscrutS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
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
  destruct (comp_neutral_case_inv ht _ _ _ _ _ _ _ _ _ _ _ _ hd hrel eq_refl
    hresL) as
    [ci [p [c [brs [mdL [idL [siL [TcL
      [hargsL [hctxL [hretL [hbrsL [hcL hLL]]]]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL
    [resargsL [resctxL [resretL [resbrsL rescL]]]]]]]]]]].
  destruct (comp_neutral_case_inv hw _ _ _ _ _ _ _ _ _ _ _ _ hd hrel eq_refl
    hresR) as
    [ci2 [p2 [c2 [brs2 [mdR [idR [siR [TcR
      [hargsR [hctxR [hretR [hbrsR [hcR hRR]]]]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR
    [resargsR [resctxR [resretR [resbrsR rescR]]]]]]]]]]].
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
  subst ui2 pso pso2.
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
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ epsTR].
  subst psL psR.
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
  pose proof (hargs := comp_args_cumul_ctx_inst hargsL hargsR hm eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)
    resargsL resargsR).
  (* the predicate context *)
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exact (comp_context_bridge Γ Δ _ _ _ _ hctxL hctxR
      hm hwLp hwRp eCtx hctxS resctxL resctxR). }
  (* Both predicates are raised to the supremum of their sorts. *)
  destruct (hretS.2 _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet resretL resretR)
    as [[cmin [lcL lcR]] hupper].
  set (U := Sort.sup (psort p) (psort p2)).
  pose proof (hU := wf_sort_sup (typing_wf_sort wfΣ hretTL)
    (typing_wf_sort wfΣ hretTR')).
  destruct (leq_sort_sup_of_common _ cmin (psort p) (psort p2) lcL lcR)
    as [hleL hleR].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (cret := hupper U hU hleL hleR).
  destruct (comp_context_conv Γ Δ _ _ _ _ hctxL hctxR
    hm hwLp hwRp eCtx hctxS resctxL resctxR) as [Ξ [cconv [heΞ hwΓΞ]]].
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
    id.(ind_ctors) 0 brs brs2 nbs nbs2 _ _ hbrsL hbrsR hm resbrsL resbrsR
    eBrs hbrsS hbcL hbcR hbtyL hbtyR).
  pose proof (cscrut := hscrutS Γ Δ c c2 TcL TcR siL siR nc2 _ _
    hm hcL hcR eScrut htcL htcR rescL rescR).
  destruct (raised_case_parts Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed)
    as [hretUL [hsideUL hbrtUL]].
  destruct (raised_case_parts Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed)
    as [hretUR [hsideUR hbrtUR]].
  assert (eU : compare_sort Σ Conv U U) by (cbn; reflexivity).
  pose proof (cstep := case_comparison_assembled wfΣ
    (p := lift_predicate p U) (p' := lift_predicate p2 U)
    hwΓ hdL hretUL hsideUL hbrtUL htcL hretUR hsideUR hbrtUR htcR' eU eU hu hargs
    cscrut cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  pose proof (hTL := raised_case_typing Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed).
  pose proof (hTR := raised_case_typing Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed).
  pose proof (hcaseL := type_Case Σ Γ _ p c brs _ _ md id hdL hretTL htcL hsideL hbrtL
    (case_type_sorting (wfΣ := wfΣ) hdL hretTL hsideL htcL)).
  pose proof (hcaseR := type_Case Σ Γ _ p2 c2 brs2 _ _ md id hdL hretTR' htcR' hsideR' hbrtR'
    (case_type_sorting (wfΣ := wfΣ) hdL hretTR' hsideR' htcR')).
  pose proof (c1 := cumul_case_up typing Σ Γ Conv _ p c brs U _ hU
    hleL hTL hcaseL).
  pose proof (c2' := conversion_retype wfΣ cstep hTL).
  pose proof (hTR2 := snd (cumul_typing wfΣ _ _ _ _ _ c2')).
  pose proof (c3 := cumul_case_up typing Σ Γ Conv _ p2 c2 brs2 U _ hU
    hleR hTR hcaseR).
  pose proof (c3' := conversion_retype wfΣ c3 hTR2).
  pose proof (hcl := typing_closed_context hcaseL).
  pose proof (cAll := cumul_Trans typing Σ Γ Conv _ _ _ _ hcl
    (cumul_Sym typing Σ Γ Conv _ _ _ c1)
    (cumul_Trans typing Σ Γ Conv _ _ _ _ hcl c2' c3')).
  exact (conversion_retype wfΣ cAll htT).
Qed.

(** ** The case node on an inductive without constructors

    There are no branches to compare, and the scrutinee is at an IRRELEVANT
    inductive, so its comparison is proof irrelevance rather than anything the
    normalizer provides: the declaration's relevance is what the two scrutinees
    are compared by, once the right one is retyped at the left's inductive
    type, which the parameter comparison gives.  So this node asks nothing of
    the scrutinee's form. *)
Definition comp_neutral_case_empty_inv_property {j}
    (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall ind npar r pso ni nparams nctx nret nc md id,
      declared_inductive Σ ind md id -> id.(ind_relevance) = Irrelevant ->
      n = nfCase ind npar r pso ni nparams nctx nret nfNil nc nfNil ->
      comp_residuals h ->
      ∑ ci p c md' id'
        (hargs : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
          (List.rev (ind_telescope md' id' p.(puinst))) nparams)
        (hctx : deep_context Σ Γ
          (case_predicate_context ci.(ci_ind) md' id' p) nctx)
        (hret : deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
          p.(preturn) nret p.(psort)),
        (t = tCase ci p c []) ×
        (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) ×
        (ci.(ci_relevance) = r) ×
        (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
        declared_inductive Σ ci.(ci_ind) md' id' ×
        (id'.(ind_ctors) = []) ×
        comp_residuals hargs × comp_residuals hctx × comp_residuals hret
  | _ => unit
  end.

Lemma comp_neutral_case_empty_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_case_empty_inv_property h.
Proof.
  induction h; cbn [comp_neutral_case_empty_inv_property comp_residuals] in *;
    try exact tt;
    try (intros ? ? ? ? ? ? ? ? ? ? ? hd hrel en; congruence).
  1:{ (* the node at an inductive WITH constructors is excluded by the
           declaration's relevance *)
      intros indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
        hd hrel en. exfalso.
      injection en; intros; subst.
      pose proof hd as hd1. pose proof d as hd2.
      unshelve eapply declared_inductive_to_gen in hd1; tea.
      unshelve eapply declared_inductive_to_gen in hd2; tea.
      destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence. }
  1:{ (* the node itself *)
      intros indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
        hd hrel en.
      injection en; intros; subst.
      destruct X as [r1 [r2 [r3 r4]]].
      lazymatch goal with H : normal_case_constraints _ _ _ ?ps0 _ _ |- _ =>
        pose proof (ncc_sort _ _ _ _ _ _ H) as eps; subst ps0 end.
      exists ci, p, c, mdecl, idecl, h1, h2, h3.
      exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
        (d, (e, (r1, (r2, r3))))))))))%type. }
  1:{ (* a lowering of the stored type keeps the form *)
    intros; eapply IHh; eassumption. }
  (* a reduction of the stored type keeps the form *)
  intros indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
    hd hrel en [r1 r2].
  exact (IHh1 indI nparI rI psoI niI nparamsI nctxI nretI ncI mdI idI
    hd hrel en r1).
Qed.

Theorem comp_neutral_case_empty_comparison {ind npar rel pso ui
    nparams nctx nret nc md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeBothAt nret ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nfNil nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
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
  destruct (comp_neutral_case_empty_inv ht _ _ _ _ _ _ _ _ _ _ _ hd hrel
    eq_refl hresL) as
    [ci [p [c [mdL [idL [hargsL [hctxL [hretL hLL]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [ectL
    [resargsL [resctxL resretL]]]]]]]]]].
  destruct (comp_neutral_case_empty_inv hw _ _ _ _ _ _ _ _ _ _ _ hd hrel
    eq_refl hresR) as
    [ci2 [p2 [c2 [mdR [idR [hargsR [hctxR [hretR hRR]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [ectR
    [resargsR [resctxR resretR]]]]]]]]]].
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
  subst ui2 pso pso2.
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
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ epsTR].
  subst psL psR.
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst hargsL hargsR hm eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)
    resargsL resargsR).
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exact (comp_context_bridge Γ Δ _ _ _ _ hctxL hctxR
      hm hwLp hwRp eCtx hctxS resctxL resctxR). }
  (* Both predicates are raised to the supremum of their sorts. *)
  destruct (hretS.2 _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet resretL resretR)
    as [[cmin [lcL lcR]] hupper].
  set (U := Sort.sup (psort p) (psort p2)).
  pose proof (hU := wf_sort_sup (typing_wf_sort wfΣ hretTL)
    (typing_wf_sort wfΣ hretTR')).
  destruct (leq_sort_sup_of_common _ cmin (psort p) (psort p2) lcL lcR)
    as [hleL hleR].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (cret := hupper U hU hleL hleR).
  destruct (comp_context_conv Γ Δ _ _ _ _ hctxL hctxR
    hm hwLp hwRp eCtx hctxS resctxL resctxR) as [Ξ [cconv [heΞ hwΓΞ]]].
  (* the scrutinees are compared by irrelevance, which the declaration gives *)
  destruct (annotated_typing_boundary htcL) as [sI hI].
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
  { eapply type_Conv; [exact htcR'|exact hIsort|now apply cumul_Sym]. }
  assert (cscrut : cumulSpec0 typing Σ Γ Conv c c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices))))
    by (eapply cumul_PI; [exact htcL|exact htcR2|exact hirr]).
  destruct (raised_case_parts Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed)
    as [hretUL [hsideUL hbrtUL]].
  destruct (raised_case_parts Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed)
    as [hretUR [hsideUR hbrtUR]].
  assert (eU : compare_sort Σ Conv U U) by (cbn; reflexivity).
  pose proof (cstep := case_comparison_assembled wfΣ
    (p := lift_predicate p U) (p' := lift_predicate p2 U)
    hwΓ hdL hretUL hsideUL hbrtUL htcL hretUR hsideUR hbrtUR htcR' eU eU hu hargs
    cscrut All3_nil cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  pose proof (hTL := raised_case_typing Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed).
  pose proof (hTR := raised_case_typing Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed).
  pose proof (hcaseL := type_Case Σ Γ _ p c [] _ _ md id hdL hretTL htcL hsideL hbrtL
    (case_type_sorting (wfΣ := wfΣ) hdL hretTL hsideL htcL)).
  pose proof (hcaseR := type_Case Σ Γ _ p2 c2 [] _ _ md id hdL hretTR' htcR' hsideR' hbrtR'
    (case_type_sorting (wfΣ := wfΣ) hdL hretTR' hsideR' htcR')).
  pose proof (c1 := cumul_case_up typing Σ Γ Conv _ p c [] U _ hU
    hleL hTL hcaseL).
  pose proof (c2' := conversion_retype wfΣ cstep hTL).
  pose proof (hTR2 := snd (cumul_typing wfΣ _ _ _ _ _ c2')).
  pose proof (c3 := cumul_case_up typing Σ Γ Conv _ p2 c2 [] U _ hU
    hleR hTR hcaseR).
  pose proof (c3' := conversion_retype wfΣ c3 hTR2).
  pose proof (hcl := typing_closed_context hcaseL).
  pose proof (cAll := cumul_Trans typing Σ Γ Conv _ _ _ _ hcl
    (cumul_Sym typing Σ Γ Conv _ _ _ c1)
    (cumul_Trans typing Σ Γ Conv _ _ _ _ hcl c2' c3')).
  exact (conversion_retype wfΣ cAll htT).
Qed.

(** ** The case node of the irrelevant singleton rule

    The node carries the two type presentations its guard compared, and they
    are asked nothing: the congruence does not read them.  As at the node for
    an inductive without constructors, the scrutinee stands at an irrelevant
    inductive, so the two scrutinees are compared by irrelevance. *)
Definition comp_neutral_case_irrel_inv_property {j}
    (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall ind npar r pso ni nparams nctx nret nbs nc nl nr,
      n = nfCase ind npar r pso ni nparams nctx nret nbs nc
        (nfCons nl (nfCons nr nfNil)) ->
      comp_residuals h ->
      ∑ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs)
        (md' : mutual_inductive_body) (id' : one_inductive_body)
        (hargs : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
          (List.rev (ind_telescope md' id' p.(puinst))) nparams)
        (hctx : deep_context Σ Γ
          (case_predicate_context ci.(ci_ind) md' id' p) nctx)
        (hret : deep_type Σ
          (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
          p.(preturn) nret p.(psort))
        (hbrs : deep_branches Σ Γ ci md' id' p 0 id'.(ind_ctors) brs nbs),
        (t = tCase ci p c brs) ×
        (ci.(ci_ind) = ind) × (ci.(ci_npar) = npar) ×
        (ci.(ci_relevance) = r) ×
        (p.(psort) = pso) × (ni = normal_instance p.(puinst)) ×
        (md' = d.(ic_mdecl)) × (id' = d.(ic_idecl)) ×
        comp_residuals hargs × comp_residuals hctx × comp_residuals hret ×
        comp_residuals hbrs
  | _ => unit
  end.

Lemma comp_neutral_case_irrel_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_case_irrel_inv_property h.
Proof.
  induction h; cbn [comp_neutral_case_irrel_inv_property comp_residuals] in *;
    try exact tt;
    try (intros ? ? ? ? ? ? ? ? ? ? ? ? ? en; congruence).
  1:{ (* the node itself.  Its branch walk stands at the single declared
           constructor and the single branch, which the data's two equations
           turn into the declaration's constructor list and the node's own
           branches. *)
      intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI nlI nrI en.
      injection en; intros; subst.
      destruct X as [r1 [r2 [r3 [r4 [r5 [r6 r7]]]]]].
      assert (eb : nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
          [d.(ic_cdecl)] [d.(ic_branch)] nbsI
        = nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
          d.(ic_idecl).(ind_ctors) brs nbsI).
      { pose proof d.(ic_one_branch) as ebr.
        pose proof d.(ic_one_constructor) as ect.
        rw -ebr. rw ect. reflexivity. }
      lazymatch goal with H : normal_case_constraints _ _ _ ?ps0 _ _ |- _ =>
        pose proof (ncc_sort _ _ _ _ _ _ H) as eps; subst ps0 end.
      exists ci, p, c, brs, d, d.(ic_mdecl), d.(ic_idecl), h3, h4, h5.
      exists (eq_rect _ (fun k => normal_derivation Σ k) h6 _ eb).
      exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (r3, (r4, (r5, comp_residuals_transport eb h6 r6)))))))))))%type. }
  1:{ (* a lowering of the stored type keeps the form *)
    intros; eapply IHh; eassumption. }
  (* a reduction of the stored type keeps the form *)
  intros indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI nlI nrI
    en [r1 r2].
  exact (IHh1 indI nparI rI psoI niI nparamsI nctxI nretI nbsI ncI nlI nrI
    en r1).
Qed.

Theorem comp_neutral_case_irrel_comparison {ind npar rel pso ui
    nparams nctx nret nbs nc nl nr} :
  comp_args_comparison_sound nparams ->
  comp_context_comparison_sound nctx ->
  CompTypeBothAt nret ->
  comp_branches_comparison_sound nbs ->
  CompNeutralComparisonAt
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc (nfCons nl (nfCons nr nfNil))).
Proof.
  intros hparS hctxS hretS hbrsS
    Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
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
  destruct (comp_neutral_case_irrel_inv ht _ _ _ _ _ _ _ _ _ _ _ _ eq_refl
    hresL) as [ci [p [c [brs [dL [mdLv [idLv
      [hargsL [hctxL [hretL [hbrsL hLL]]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [-> [->
    [resargsL [resctxL [resretL resbrsL]]]]]]]]]]].
  destruct (comp_neutral_case_irrel_inv hw _ _ _ _ _ _ _ _ _ _ _ _ eq_refl
    hresR) as [ci2 [p2 [c2 [brs2 [dR [mdRv [idRv
      [hargsR [hctxR [hretR [hbrsR hRR]]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [emdR [eidR
    [resargsR [resctxR [resretR resbrsR]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof dL.(ic_declared) as hdL.
  pose proof dR.(ic_declared) as hdR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  rw eMd in emdR. rw eId in eidR. subst mdRv idRv.
  rw eMd in hdR. rw eId in hdR.
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eInst) as hu.
  pose proof dL.(ic_one_constructor) as eCtorsL.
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
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ epsTL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ epsTR].
  subst psL psR.
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof hsideL as hsL2. destruct hsL2 as [_ _ cuL _ _ _ _ hiL _ _ _].
  pose proof hsideR as hsR2. destruct hsR2 as [_ _ cuR _ _ _ _ hiR _ _ _].
  pose proof (hargs := comp_args_cumul_ctx_inst hargsL hargsR hm eParams hparS
    (comp_args_typing_ind_telescope hwΓ hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htcR) hdR cuR hiR)
    resargsL resargsR).
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p)
    (Δ ,,, case_predicate_context ind dL.(ic_mdecl) dL.(ic_idecl) p2)).
  { exact (comp_context_bridge Γ Δ _ _ _ _ hctxL hctxR
      hm hwLp hwRp eCtx hctxS resctxL resctxR). }
  (* Both predicates are raised to the supremum of their sorts. *)
  destruct (hretS.2 _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR hretTL hretTR eRet resretL resretR)
    as [[cmin [lcL lcR]] hupper].
  set (U := Sort.sup (psort p) (psort p2)).
  pose proof (hU := wf_sort_sup (typing_wf_sort wfΣ hretTL)
    (typing_wf_sort wfΣ hretTR')).
  destruct (leq_sort_sup_of_common _ cmin (psort p) (psort p2) lcL lcR)
    as [hleL hleR].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (cret := hupper U hU hleL hleR).
  destruct (comp_context_conv Γ Δ _ _ _ _ hctxL hctxR
    hm hwLp hwRp eCtx hctxS resctxL resctxR) as [Ξ [cconv [heΞ hwΓΞ]]].
  (* the branches, along the single declared constructor *)
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl))
    dL.(ic_idecl).(ind_ctors) brs).
  { destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind dL.(ic_mdecl) cdecl))
    dL.(ic_idecl).(ind_ctors) brs2).
  { destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbtyL : comp_branch_typings Γ (mk_case_info ind npar rel)
    dL.(ic_mdecl) dL.(ic_idecl) p
    (case_predicate_term (mk_case_info ind npar rel)
      dL.(ic_mdecl) dL.(ic_idecl) p) 0 dL.(ic_idecl).(ind_ctors) brs).
  { destruct hbrtL as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  assert (hbtyR : comp_branch_typings Δ (mk_case_info ind npar rel)
    dL.(ic_mdecl) dL.(ic_idecl) p2
    (case_predicate_term (mk_case_info ind npar rel)
      dL.(ic_mdecl) dL.(ic_idecl) p2) 0 dL.(ic_idecl).(ind_ctors) brs2).
  { destruct hbrtR as [_ hall]. unfold comp_branch_typings.
    eapply All2i_impl; [exact hall|]. intros i cdecl br hx. exact hx.2. }
  pose proof (cbrs := comp_branches_comparison Γ Δ _ dL.(ic_mdecl)
    dL.(ic_idecl) p p2 dL.(ic_idecl).(ind_ctors) 0 brs brs2 nbs nbs2 _ _
    hbrsL hbrsR hm resbrsL resbrsR eBrs hbrsS hbcL hbcR hbtyL hbtyR).
  (* the scrutinees, by irrelevance *)
  destruct (annotated_typing_boundary htcL) as [sI hI].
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
  { eapply type_Conv; [exact htcR'|exact hIsort|now apply cumul_Sym]. }
  assert (cscrut : cumulSpec0 typing Σ Γ Conv c c2
    (tInd ind p.(puinst) (p.(pparams) ++ p.(pindices))))
    by (eapply cumul_PI; [exact htcL|exact htcR2|exact hirr]).
  destruct (raised_case_parts Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed)
    as [hretUL [hsideUL hbrtUL]].
  destruct (raised_case_parts Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed)
    as [hretUR [hsideUR hbrtUR]].
  assert (eU : compare_sort Σ Conv U U) by (cbn; reflexivity).
  pose proof (cstep := case_comparison_assembled wfΣ
    (p := lift_predicate p U) (p' := lift_predicate p2 U)
    hwΓ hdL hretUL hsideUL hbrtUL htcL hretUR hsideUR hbrtUR htcR' eU eU hu hargs
    cscrut cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  pose proof (hTL := raised_case_typing Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed).
  pose proof (hTR := raised_case_typing Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed).
  pose proof (hcaseL := type_Case Σ Γ _ p c brs _ _ (ic_mdecl dL) (ic_idecl dL) hdL hretTL htcL hsideL hbrtL
    (case_type_sorting (wfΣ := wfΣ) hdL hretTL hsideL htcL)).
  pose proof (hcaseR := type_Case Σ Γ _ p2 c2 brs2 _ _ (ic_mdecl dL) (ic_idecl dL) hdL hretTR' htcR' hsideR' hbrtR'
    (case_type_sorting (wfΣ := wfΣ) hdL hretTR' hsideR' htcR')).
  pose proof (c1 := cumul_case_up typing Σ Γ Conv _ p c brs U _ hU
    hleL hTL hcaseL).
  pose proof (c2' := conversion_retype wfΣ cstep hTL).
  pose proof (hTR2 := snd (cumul_typing wfΣ _ _ _ _ _ c2')).
  pose proof (c3 := cumul_case_up typing Σ Γ Conv _ p2 c2 brs2 U _ hU
    hleR hTR hcaseR).
  pose proof (c3' := conversion_retype wfΣ c3 hTR2).
  pose proof (hcl := typing_closed_context hcaseL).
  pose proof (cAll := cumul_Trans typing Σ Γ Conv _ _ _ _ hcl
    (cumul_Sym typing Σ Γ Conv _ _ _ c1)
    (cumul_Trans typing Σ Γ Conv _ _ _ _ hcl c2' c3')).
  exact (conversion_retype wfΣ cAll htT).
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
      CompTypeElUpperAt nA × CompTypeElUpperAt nB ×
      CompNormalComparisonAt narg × comp_spine_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_spine_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_spine Γ hd T args n A =>
      ((n = nfNil -> args = [] × A = T) ×
       (forall r sa sb nA nB narg rest,
        n = nfCons (nfArg r sa sb nA nB narg) rest -> comp_residuals h ->
        ∑ a args0 C (hA : deep_type Σ Γ a.(aa_dom) nA a.(aa_sdom))
          (hB : deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
            a.(aa_cod) nB a.(aa_scod))
          (harg : deep_normal Σ Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom))
          (hsp : deep_spine Σ Γ
            (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
              hd a.(aa_arg)) C args0 rest A),
          (args = a :: args0) ×
          (r = a.(aa_name).(binder_relevance)) ×
          (sa = a.(aa_sdom)) × (sb = a.(aa_scod)) ×
          comp_residuals hA × comp_residuals hB ×
          comp_residuals harg × comp_residuals hsp))%type
  | _ => unit
  end.

Lemma normal_derivation_comp_spine_inv {j} (h : normal_derivation Σ j) :
  comp_spine_inv_property h.
Proof.
  induction h; cbn [comp_spine_inv_property comp_residuals] in *;
    try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros r sa sb nA0 nB0 narg0 rest eq0.
    injection eq0 as <- <- <- <- <- <-.
    intros [r1 [r2 [r3 [r4 [r5 [r6 [r7 r8]]]]]]]. subst rest.
    exists a, args, _, h3, h4, h5, h9.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (r2, (r3, (r4, r8))))))).
Qed.

Theorem comp_spine_comparison Γ Δ :
  forall nargs nargs' T T' A B args args' f g T0 T0' Tf
    (hL : deep_spine Σ Γ f T args nargs A)
    (hR : deep_spine Σ Δ g T' args' nargs' B),
  normal_ctx_bridge Σ Γ Δ ->
  comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nargs nargs' = true ->
  comp_spine_comparison_sound nargs ->
  typing Σ Γ (mkApps f args) T0 ->
  typing Σ Δ (mkApps g args') T0' ->
  cumulSpec0 typing Σ Γ Conv f g Tf ->
  cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g args') T0.
Proof.
  intro nargs. induction nargs;
    intros nargs' T T' A B args args' f g T0 T0' Tf hL hR
      hm hresL hresR e hsound htL0 htR0 cfg;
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
    destruct ((normal_derivation_comp_spine_inv hL).2 _ _ _ _ _ _ _ eq_refl
      hresL) as [a [args0 [CL [hAL [hBL [hargL [hspL
        [-> [erL [esaL [esbL [resAL [resBL [resargL resspL]]]]]]]]]]]]]].
    destruct ((normal_derivation_comp_spine_inv hR).2 _ _ _ _ _ _ _ eq_refl
      hresR) as [b [args0' [CR [hAR [hBR [hargR [hspR
        [-> [erR [esaR [esbR [resAR [resBR [resargR resspR]]]]]]]]]]]]]].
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
    pose proof (chA := comp_type_el_upper_chain _ hDom Γ Δ _ _ _ _ _ hm hAL hAR
      (conv_boundary_vass_typ hjL) (conv_boundary_vass_typ hjR) eDom resAL resAR).
    pose proof (hmCod := normal_ctx_bridge_vass_chain wfΣ hm hwL hwR chA).
    (* the codomains are compared up to lifts, which yields a chain under the
       left binder *)
    pose proof (chB := comp_type_el_upper_chain _ hCod _ _ _ _ _ _ _ hmCod
      hBL hBR hBtyL hBtyR eCod resBL resBR).
    pose proof (cArg := hArg Γ Δ _ _ _ _ _ _ _ _ _ _ hm hargL hargR
      (comp_sorted_at_here (conv_boundary_vass_typ hjL))
      (comp_sorted_at_here (conv_boundary_vass_typ hjR))
      hargTyL hargTyR eArg hargTyL resargL resargR).
    pose proof (cumul_typing wfΣ _ _ _ _ _ cfgP).2 as hgL.
    pose proof (cumul_typing wfΣ _ _ _ _ _ cArg).2 as hbA.
    assert (htfApp : typing Σ Γ (mkApp a f) ((aa_cod a){0 := aa_arg a})).
    { unfold mkApp. eapply type_App;
        [exact hjL|exact hBtyL|exact htfP|exact hargTyL]. }
    assert (huL : typing Σ Γ (tApp (aa_name a) (aa_sdom a) (aa_scod a)
      (aa_dom a) (aa_cod a) g (aa_arg b)) ((aa_cod a){0 := aa_arg b})).
    { eapply type_App; [exact hjL|exact hBtyL|exact hgL|exact hbA]. }
    (* first the head and the argument, at the left node *)
    pose proof (c1 := normal_app_comparison_step_of_result_conv wfΣ Γ
      (aa_name a) (aa_name a) (aa_sdom a) (aa_sdom a) (aa_scod a) (aa_scod a)
      (aa_dom a) (aa_dom a) (aa_cod a) (aa_cod a) f g (aa_arg a) (aa_arg b)
      ((aa_cod a){0 := aa_arg a}) hjL hBtyL
      (cumul_Refl typing Σ Γ Conv (aa_dom a) (tSort (aa_sdom a))
        (unlift_TypUniv hjL))
      (cumul_Refl typing Σ _ Conv (aa_cod a) (tSort (aa_scod a)) hBtyL)
      cfgP cArg htfApp huL eq_refl
      (normal_sort_eqb_refl _ _) (normal_sort_eqb_refl _ _)).
    (* then the node, whose codomain is related to the right one up to lifts *)
    pose proof (c2 := normal_app_codomain_transport wfΣ Γ Δ
      (aa_name a) (aa_name b) (aa_sdom a) (aa_sdom b) (aa_scod a) (aa_scod b)
      (aa_dom a) (aa_dom b) (aa_cod a) (aa_cod b) g (aa_arg b)
      hm hmCod hjL hBtyL hjR hBtyR hgL htgP hbA (chain_sym chB)).
    pose proof (hP := typing_unique_path wfΣ Γ _ _ _ huL
      (cumul_typing wfΣ _ _ _ _ _ c1).2).
    pose proof (c2T := conversion_along_cumul_path Γ Conv _ _ _ _ hP c2).
    assert (cStep : cumulSpec0 typing Σ Γ Conv (mkApp a f) (mkApp b g)
      ((aa_cod a){0 := aa_arg a})).
    { unfold mkApp. eapply cumul_Trans;
        [exact (typing_closed_context htfApp)|exact c1|exact c2T]. }
    exact (IHnargs2 _ _ _ _ _ _ _ _ _ _ _ _ hspL hspR hm resspL resspR
      eTail hrest htL0 htR0 cStep).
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
      CompTypeBothAt nty × CompNormalComparisonAt nb ×
      comp_mfix_comparison_sound tail
  | _ => Empty_set
  end.

Definition comp_mfix_inv_property {j} (h : normal_derivation Σ j) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      ((defs = [] -> n = nfNil) ×
       (forall d ds, defs = d :: ds -> comp_residuals h ->
        ∑ nty nty_lift nb nds
          (hty : deep_type Σ Γ d.(dtype) nty d.(dsort))
          (hbody : deep_normal Σ (Γ ,,, Ξ) d.(dbody) nb
            (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort))
          (hrest : deep_mfix Σ Γ Ξ ds nds),
          (n = nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg)
            d.(dsort) nty nb) nds) ×
          comp_residuals hty × comp_residuals hbody ×
          comp_residuals hrest))%type
  | _ => unit
  end.

Lemma normal_derivation_comp_mfix_inv {j} (h : normal_derivation Σ j) :
  comp_mfix_inv_property h.
Proof.
  induction h; cbn [comp_mfix_inv_property comp_residuals] in *;
    try exact tt.
  - split; [reflexivity|intros; discriminate].
  - split; [intro eq0; discriminate eq0|].
    intros d0 ds0 eq0. injection eq0 as <- <-.
    intros [r1 [r2 r3]].
    exists nty, nty_lift, nb, nds, h1, h2, h3.
    exact (eq_refl, (r1, (r2, r3))).
Qed.

Lemma comp_mfix_types_comparison Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds'
    (hL : deep_mfix Σ Γ Ξ mfix nds) (hR : deep_mfix Σ Δ Ξ' mfix' nds'),
  normal_ctx_bridge Σ Γ Δ ->
  comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nds nds' = true ->
  comp_mfix_comparison_sound nds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) mfix' ->
  All2 (fun d d' => mfix_types_up Σ Γ d d' × Chain Σ Γ d.(dtype) d'.(dtype))
    mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hL hR hm hresL hresR e hsound htyL htyR.
  - pose proof ((normal_derivation_comp_mfix_inv hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
      as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest' [-> _]]]]]]]].
    discriminate e.
  - destruct ((normal_derivation_comp_mfix_inv hL).2 d ds eq_refl hresL)
      as [nty [ntyl [nb [nds0 [hty [hbody [hrest
        [-> [resty [resbody resrest]]]]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_comp_mfix_inv hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
        as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest'
          [-> [resty' [resbody' resrest']]]]]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel. apply eqb_eq in eRarg.
      cbn [comp_mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [_ hrestSound]].
      depelim htyL. depelim htyR.
      destruct o as [_ (sL0 & hdtyL & [[eL0 _]])]. cbn in hdtyL, eL0. subst sL0.
      destruct o0 as [_ (sR0 & hdtyR & [[eR0 _]])]. cbn in hdtyR, eR0. subst sR0.
      constructor;
        [|exact (ih ds' nds0 nds0' hrest hrest' hm resrest resrest' eTail
            hrestSound htyL htyR)].
      destruct (hTy.2 Γ Δ _ _ nty' _ _ hm hty hty' hdtyL hdtyR eType
        resty resty') as [[c [lc lc']] hU].
      pose proof (hB := normal_ctx_bridge_typing wfΣ hm hdtyR).
      pose proof (w := wf_sort_sup (typing_wf_sort wfΣ hdtyL) (typing_wf_sort wfΣ hB)).
      destruct (leq_sort_sup_of_common _ c _ _ lc lc') as [l l'].
      pose proof (cU := hU _ w l l').
      exact ((w, (l, (l', (cU, (eRel, eRarg))))),
        chain_of_upper Γ _ _ _ _ _ hdtyL hB w l l' cU).
Qed.

Theorem comp_mfix_comparison Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds'
    (hL : deep_mfix Σ Γ Ξ mfix nds) (hR : deep_mfix Σ Δ Ξ' mfix' nds'),
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (Γ ,,, Ξ) (Δ ,,, Ξ') ->
  comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nds nds' = true ->
  comp_mfix_comparison_sound nds ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) Ξ' Δ) mfix' ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ (Γ ,,, Ξ) Conv d.(dbody) d'.(dbody)
      (lift0 #|Ξ| d.(dtype))) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hL hR hm hmΞ hresL hresR e hsound
      htyL htyR hbodL hbodR.
  - pose proof ((normal_derivation_comp_mfix_inv hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
      as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest' [-> _]]]]]]]].
    discriminate e.
  - destruct ((normal_derivation_comp_mfix_inv hL).2 d ds eq_refl hresL)
      as [nty [ntyl [nb [nds0 [hty [hbody [hrest
        [-> [resty [resbody resrest]]]]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_comp_mfix_inv hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_comp_mfix_inv hR).2 d' ds' eq_refl hresR)
        as [nty' [ntyl' [nb' [nds0' [hty' [hbody' [hrest'
          [-> [resty' [resbody' resrest']]]]]]]]]].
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
      destruct o as [_ (sL0 & hdtyL & [[eL0 _]])]. cbn in hdtyL, eL0. subst sL0.
      destruct o0 as [_ (sR0 & hdtyR & [[eR0 _]])]. cbn in hdtyR, eR0. subst sR0.
      pose proof (unlift_TermTyp o1) as hbL. cbn in hbL.
      pose proof (unlift_TermTyp o2) as hbR. cbn in hbR.
      pose proof (weakening Σ Γ Ξ d.(dtype) (tSort d.(dsort)) wfΣ
        (typing_wf_local hbL) hdtyL) as hliftL. cbn in hliftL.
      pose proof (weakening Σ Δ Ξ' d'.(dtype) (tSort d'.(dsort)) wfΣ
        (typing_wf_local hbR) hdtyR) as hliftR. cbn in hliftR.
      constructor;
        [|exact (ih ds' nds0 nds0' hrest hrest' hm hmΞ resrest resrest' eTail
            hrestSound htyL htyR hbodL hbodR)].
      exact (hBody (Γ ,,, Ξ) (Δ ,,, Ξ') _ _ _ _ nb' ntyl ntyl' _ _ _
        hmΞ hbody hbody'
        (comp_sorted_at_here hliftL) (comp_sorted_at_here hliftR)
        hbL hbR eBody hbL resbody resbody').
Qed.

(** ** The fixed point node *)
Definition comp_neutral_fix_inv_property {j} (h : normal_derivation Σ j)
  : Type :=
  match j with
  | nj_neutral Γ t n T s =>
      forall idx nds nargs, n = nfFix idx nds nargs -> comp_residuals h ->
      ∑ mfix decl args A'
        (hmf : deep_mfix Σ Γ (fix_context mfix) mfix nds)
        (hsp : deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs A'),
        (t = mkApps (tFix mfix idx) args) ×
        nth_error mfix idx = Some decl ×
        comp_residuals hmf × comp_residuals hsp
  | _ => unit
  end.

Lemma comp_neutral_fix_inv {j} (h : normal_derivation Σ j) :
  comp_neutral_fix_inv_property h.
Proof.
  induction h; cbn [comp_neutral_fix_inv_property comp_residuals] in *;
    try exact tt; try (intros ? ? ? en; discriminate en).
  - (* the fixed point node itself *)
    intros idx0 nds0 nargs0 en. injection en as eidx ends enargs.
    subst nds0 nargs0 idx0. intros [r1 [r2 [r3 r4]]].
    exists mfix, decl, args, A, h2, h3.
    exact (eq_refl, (e, (r2, r3))).
  - (* a lowering of the stored type keeps the form *)
    intros; eapply IHh; eassumption.
  - (* a reduction of the stored type keeps the form *)
    intros idx0 nds0 nargs0 en [r1 r2].
    exact (IHh1 idx0 nds0 nargs0 en r1).
Qed.

Theorem comp_neutral_fix_comparison {idx nds nargs} :
  comp_mfix_comparison_sound nds ->
  comp_spine_comparison_sound nargs ->
  CompNeutralComparisonAt (nfFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B s s' m T T' hm ht hw e htT hwT' hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (comp_neutral_fix_inv ht _ _ _ eq_refl hresL) as
    [mfix [decl [args [AL [hmfL [hspL [-> [hnth [resmfL resspL]]]]]]]]].
  destruct (comp_neutral_fix_inv hw _ _ _ eq_refl hresR) as
    [mfix' [decl' [args' [AR [hmfR [hspR [-> [hnth' [resmfR resspR]]]]]]]]].
  (* the two blocks' premises, from the two nodes' typings *)
  destruct (annotated_mkApps_head htT) as [UL hFixL].
  destruct (annotated_mkApps_head hwT') as [UR hFixR].
  destruct (typing_fix_block hFixL) as [hgL [htyL [hbodL [hwfL hobL]]]].
  destruct (typing_fix_block hFixR) as [hgR [htyR [hbodR [hwfR hobR]]]].
  pose proof (hwΓ := typing_wf_local htT).
  pose proof (hwΔ := typing_wf_local hwT').
  pose proof (hFixRΓ := normal_ctx_bridge_typing wfΣ hm
    (type_Fix Σ Δ mfix' idx decl' hwΔ hgR hnth' htyR hbodR hwfR hobR)).
  destruct (typing_fix_block hFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ [hwfRΓ hobRΓ]]]].
  (* the two blocks, definition by definition *)
  pose proof (htypes := comp_mfix_types_comparison Γ Δ _ _
    mfix mfix' nds m1 hmfL hmfR hm resmfL resmfR eDefs hdefsS htyL htyR).
  pose proof (hbridge := normal_ctx_bridge_fix_context_chain wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    (All2_impl htypes (fun _ _ p => p.2))).
  pose proof (hblock := comp_mfix_comparison Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1 hmfL hmfR
    hm hbridge resmfL resmfR eDefs hdefsS htyL htyR hbodL hbodR).
  pose proof (cFix := fix_up_assembly Σ wfΣ Γ mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hobL hobRΓ
    (All2_impl htypes (fun _ _ p => p.1)) hblock).
  (* and the congruence is carried along the two spines *)
  exact (comp_spine_comparison Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) AL AR args args'
    (tFix mfix idx) (tFix mfix' idx) T T' _ hspL hspR
    hm resspL resspR
    eArgs hargsS htT hwT' cFix).
Qed.

(** ** The applied inductive, as a type and as a term

    Its arguments are compared by the argument level, and the walk the
    congruence wants is the one the node's own typing records.  The node stores
    the declaration, the instance's consistency and the sort equation, so what
    is read off the typing is only the instantiation. *)
Lemma comp_deep_type_whnf_ind_inv {Γ T n S}
    (h : deep_type_whnf Σ Γ T n S) :
  forall i nu nargs, n = nfInd i nu nargs -> comp_residuals h ->
  ∑ u args mdecl idecl
    (hargs : deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs),
    (T = tInd i u args) × (nu = normal_instance u) ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    comp_residuals hargs.
Proof.
  unfold deep_type_whnf in h.
  depelim h; intros i0 nu nargs' en; cbn [comp_residuals];
    try discriminate en.
  - injection en as ei enu enargs.
    subst i0 nu nargs'.
    intro r1.
    exists u, args, mdecl, idecl, h.
    exact (eq_refl, (eq_refl, (d, (c, (e, r1))))).
  - intros _. exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property] in hf. rw en in hf.
    cbn [neutral_nf] in hf. discriminate hf.
Qed.

Theorem comp_type_ind_comparison {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompTypeComparisonAt (nfInd i (normal_instance u) nargs).
Proof.
  intros hat Γ Δ A B m S S' hm hA hB htA htB e hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [ei eInst].
  apply eqb_eq in ei. subst name.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_type_split hA hresL)
    as [A' [hRedA [hA'whnf [hresRedA hresWA]]]].
  destruct (comp_deep_type_split hB hresR)
    as [B' [hRedB [hB'whnf [hresRedB hresWB]]]].
  destruct (comp_deep_red_type_conv hRedA hresRedA htA) as [htA' cAA'].
  destruct (comp_deep_red_type_conv hRedB hresRedB htB) as [htB' cBB'].
  destruct (comp_deep_type_whnf_ind_inv hA'whnf _ _ _ eq_refl hresWA)
    as [u0 [args [mdL [idL [hargsL [-> [eu0 [hdL [cuL [eSL hresArgsL]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_deep_type_whnf_ind_inv hB'whnf _ _ _ eq_refl hresWB)
    as [v0 [args' [mdR [idR [hargsR [-> [ev0 [hdR [cuR [eSR hresArgsR]]]]]]]]]].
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
  pose proof (hargs := comp_args_cumul_ctx_inst hargsL hargsR hm eArgs hat
    (comp_args_typing_ind_telescope (typing_wf_local htA') hdL cuL hiL)
    (comp_args_typing_ind_telescope (typing_wf_local htB') hdR cuR hiR)
    hresArgsL hresArgsR).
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

Lemma comp_type_ind_both {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompTypeBothAt (nfInd i (normal_instance u) nargs).
Proof.
  intro h. apply comp_type_core_both; [reflexivity|].
  exact (comp_type_ind_comparison h).
Qed.

Lemma comp_deep_normal_whnf_ind_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall i nu nargs, n = nfInd i nu nargs -> comp_residuals h ->
  ∑ u args mdecl idecl S
    (hargs : deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs),
    (t = tInd i u args) × (nu = normal_instance u) ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    comp_residuals hargs.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej iI nuI nargsI en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate en; cbn [comp_residuals] in hres;
    try solve [exfalso; congruence].
  - match goal with H : nfInd _ _ _ = nfInd _ _ _ |- _ =>
      injection H as ei enu enargs end. subst.
    destruct hres as [r1 r2]. exists u, args, mdecl, idecl, S, h2.
    exact (eq_refl, (eq_refl, (d, (c, (e, r2))))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - destruct hres as [_ rr]. exact (IHh2 _ _ _ _ _ _ eq_refl _ _ _ eq_refl rr).
Qed.

Theorem comp_whnf_ind_comparison {i u nargs} :
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfInd i (normal_instance u) nargs).
Proof.
  intros hat Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_normal_whnf_ind_inv ht _ _ _ eq_refl hresL)
    as [u0 [args [mdL [idL [S0 [hargsL
      [-> [eu0 [hdL [cuL [_ resargsL]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (comp_deep_normal_whnf_ind_inv hw _ _ _ eq_refl hresR)
    as [v [args' [mdR [idR [S0' [hargsR
      [-> [-> [hdR [cuR [_ resargsR]]]]]]]]]]].
  set (S := idL.(ind_sort)@[u]).
  set (S' := idR.(ind_sort)@[v]).
  pose proof (eSL := normal_sort_eqb_refl Σ S).
  pose proof (eSR := normal_sort_eqb_refl Σ S').
  pose proof (annotated_ind_node_sort wfΣ hdL hT) as htA0.
  pose proof (annotated_ind_node_sort wfΣ hdR huB) as huB0.
  clear htA huB. rename htA0 into htA, huB0 into huB.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eInd eInst].
  apply eqb_eq in eInd. subst name.
  destruct (comp_deep_type_of_whnf (dn_whnf_ind Σ Γ i u args)
    (dn_type_ind Σ Γ i u args mdL idL S nargs hdL cuL
      (typing_wf_sort wfΣ htA) eSL hargsL)
    tt resargsL) as [hAt resAt].
  destruct (comp_deep_type_of_whnf (dn_whnf_ind Σ Δ i v args')
    (dn_type_ind Σ Δ i v args' mdR idR S' m2 hdR cuR
      (typing_wf_sort wfΣ huB) eSR hargsR)
    tt resargsR) as [hBt resBt].
  assert (e : normal_form_eqb Σ (nfInd i (normal_instance u) nargs)
    (nfInd i (normal_instance v) m2) = true).
  { cbn [normal_form_eqb]. now rw eqb_refl eInst eArgs. }
  pose proof (comp_type_ind_comparison hat Γ Δ (tInd i u args) (tInd i v args')
    (nfInd i (normal_instance v) m2) S S' hm hAt hBt htA huB e
    resAt resBt) as cInd.
  exact (conversion_along_cumul_path Γ Conv (tInd i u args) (tInd i v args')
    (tSort S) T
    (typing_unique_path wfΣ Γ (tInd i u args) (tSort S) T htA hT) cInd).
Qed.

(** ** The cofixpoint node

    A cofixpoint applied to a spine is a value at its inductive type, so this
    is the fixed point's argument at the weak-head layer: the two blocks compare
    definition by definition and the congruence is carried along the two
    spines. *)
Lemma comp_deep_normal_whnf_cofix_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall idx nds nargs, n = nfCoFix idx nds nargs -> comp_residuals h ->
  ∑ mfix decl args TS
    (hmf : deep_mfix Σ Γ (fix_context mfix) mfix nds)
    (hsp : deep_spine Σ Γ (tCoFix mfix idx) decl.(dtype) args nargs TS),
    (t = mkApps (tCoFix mfix idx) args) ×
    nth_error mfix idx = Some decl ×
    comp_residuals hmf × comp_residuals hsp.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej idx0 nds0 nargs0 en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate en; cbn [comp_residuals] in hres;
    try solve [exfalso; congruence].
  - match goal with H : nfCoFix _ _ _ = nfCoFix _ _ _ |- _ =>
      injection H as eidx eds eas end. subst.
    destruct hres as [r1 [r2 [r3 r4]]].
    exists mfix, decl, args, T, h2, h3.
    exact (eq_refl, (e, (r2, r3))).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - destruct hres as [_ rr]. exact (IHh2 _ _ _ _ _ _ eq_refl _ _ _ eq_refl rr).
Qed.

Theorem comp_whnf_cofix_comparison {idx nds nargs} :
  comp_mfix_comparison_sound nds ->
  comp_spine_comparison_sound nargs ->
  CompWhnfComparisonAt (nfCoFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (comp_deep_normal_whnf_cofix_inv ht _ _ _ eq_refl hresL)
    as [mfix [decl [args [TS [hmfL [hspL
      [-> [hnth [resmfL resspL]]]]]]]]].
  destruct (comp_deep_normal_whnf_cofix_inv hw _ _ _ eq_refl hresR)
    as [mfix' [decl' [args' [TS' [hmfR [hspR
      [-> [hnth' [resmfR resspR]]]]]]]]].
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
    mfix mfix' nds m1 hmfL hmfR hm resmfL resmfR eDefs hdefsS htyL htyR).
  pose proof (hbridge := normal_ctx_bridge_fix_context_chain wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    (All2_impl htypes (fun _ _ p => p.2))).
  pose proof (hblock := comp_mfix_comparison Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1 hmfL hmfR
    hm hbridge resmfL resmfR eDefs hdefsS htyL htyR hbodL hbodR).
  pose proof (cCoFix := cofix_up_assembly Σ wfΣ Γ mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ
    (All2_impl htypes (fun _ _ p => p.1)) hblock).
  exact (comp_spine_comparison Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) TS TS' args args'
    (tCoFix mfix idx) (tCoFix mfix' idx) T B _ hspL hspR
    hm resspL resspR
    eArgs hargsS hT huB cCoFix).
Qed.

(** ** The constructor node

    The arguments are compared by the argument level along the constructor's
    telescope, and [cumul_Construct] concludes at the type the node's
    declaration computes, which uniqueness of typing carries to the type the
    consumer asks for.  The instantiation the walk needs is the one the node's
    typing records, which [constructor_telescope_typing] reads off it. *)
Lemma comp_deep_normal_whnf_construct_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall i k u nargs md id cd,
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  n = nfConstruct i k (normal_instance u) nargs -> comp_residuals h ->
  ∑ args md' id' cd'
    (hargs : deep_args Σ Γ args (List.rev (cstr_telescope i md' cd' u)) nargs),
    (t = tConstruct i k u args) ×
    declared_constructor Σ (i, k) md' id' cd' ×
    comp_residuals hargs.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej iI kI uI nargsI mdI idI cdI hd0 hp en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate en; cbn [comp_residuals] in hres;
    try solve [exfalso; congruence].
  - match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei ek enu enargs end. subst.
    apply normal_instance_injective in enu. subst uI.
    destruct hres as [r1 [r2 r3]]. exists args, mdecl, idecl, cdecl, h2.
    exact (eq_refl, (d, r2)).
  - (* the record rule builds the same form, and the declaration's eta flag
       tells the two apart *)
    exfalso.
    match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei ek enu enargs end. subst.
    pose proof hd0 as hx. pose proof d as hy.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    unshelve eapply declared_constructor_to_gen in hy; tea.
    destruct (declared_constructor_inj hx hy) as [_ [-> _]]. congruence.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - destruct hres as [_ rr].
    exact (IHh2 _ _ _ _ _ _ eq_refl _ _ _ _ _ _ _ hd0 hp eq_refl rr).
Qed.

Theorem comp_whnf_construct_comparison {i k u nargs md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfConstruct i k (normal_instance u) nargs).
Proof.
  intros hd0 hp hat Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_normal_whnf_construct_inv ht _ _ _ _ _ _ _ hd0 hp
    eq_refl hresL)
    as [args [mdL [idL [cdL [hargsL [-> [hdL resargsL]]]]]]].
  destruct (comp_deep_normal_whnf_construct_inv hw _ _ _ _ _ _ _ hd0 hp
    eq_refl hresR)
    as [args' [mdR [idR [cdR [hargsR [-> [hdR resargsR]]]]]]].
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
  pose proof (hargs := comp_args_cumul_ctx_inst hargsL hargsR hm eArgs hat
    (comp_args_typing_cstr_telescope (typing_wf_local htA) hdL cuL hiL)
    (comp_args_typing_cstr_telescope (typing_wf_local huB) hdR cuR hiR)
    resargsL resargsR).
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

(** ** Record eta

    The node compares two record values through their expansions, which are
    constructor nodes applied to the parameters and the projections, so typing
    one asks for the walk of the constructor's telescope that its arguments
    make.  The certificate development never needs it, because its argument
    walk carries that instantiation as a typing premise; the computational walk
    carries none.  It is a theorem:
    [PCUICAnnotatedProjection.record_eta_instantiation] reads the projections'
    own typings, which come as a substitution for the SMASHED fields, back as a
    telescope walk.  The statement is still named here, since the node is
    stated at it, and discharged just below. *)
Definition RecordEtaInstantiation : Type :=
  forall Γ ind md id cd u params x S,
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    typing Σ Γ (tInd ind u params) (tSort S) ->
    typing Σ Γ x (tInd ind u params) ->
    ctx_inst (typing Σ) Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md id u params x)
      (List.rev (cstr_telescope ind md cd u)).

(** And it holds: the record's own type gives the parameters' walk and their
    number, and the expansion's projections are the substitution the declared
    projections already carry. *)
Theorem comp_record_eta_instantiation : RecordEtaInstantiation.
Proof.
  intros Γ ind md id cd u params x S hd heta hind hx.
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  destruct (typing_ind_args hind ind u params eq_refl)
    as [md' [id' [hd' [cu hpar]]]].
  pose proof (hdi := proj1 hd).
  pose proof hdi as hdig. pose proof hd' as hd'g.
  unshelve eapply declared_inductive_to_gen in hdig, hd'g; tea.
  destruct (declared_inductive_inj hdig hd'g) as [-> ->].
  assert (hlen : #|params| = md.(ind_npars)).
  { rw (record_params_length wfΣ hdi eindices hind).
    symmetry.
    exact (declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hdi)). }
  assert (hip : ctx_inst (typing Σ) Γ params
    (List.rev (subst_instance u md.(ind_params)))).
  { unfold ind_telescope in hpar. rw eindices /= in hpar. exact hpar. }
  exact (record_eta_instantiation hd heta cu hx hlen hip).
Qed.

Lemma comp_deep_normal_whnf_record_inv {Γ t n A nA s}
    (h : deep_normal_whnf Σ Γ t n A nA s) :
  forall ind u nargs md id cd,
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  n = nfConstruct ind 0 (normal_instance u) nargs -> comp_residuals h ->
  ∑ params md' id' cd'
    (hargs : deep_args Σ Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md' id' u params t)
      (List.rev (cstr_telescope ind md' cd' u)) nargs),
    (typing Σ Γ t A -> typing Σ Γ t (tInd ind u params)) ×
    declared_constructor Σ (ind, 0) md' id' cd' ×
    comp_residuals hargs.
Proof.
  unfold deep_normal_whnf in h.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej indI uI nargsI mdI idI cdI hd0 heta en hres;
    try discriminate ej; injection ej; clear ej; intros; subst;
    try discriminate en; cbn [comp_residuals] in hres;
    try solve [exfalso; congruence].
  - (* the non-record constructor rule, ruled out by the eta flag *)
    exfalso.
    match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei ek enu enargs end. subst.
    pose proof hd0 as hx. pose proof d as hy.
    unshelve eapply declared_constructor_to_gen in hx; tea.
    unshelve eapply declared_constructor_to_gen in hy; tea.
    destruct (declared_constructor_inj hx hy) as [_ [-> _]]. congruence.
  - match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as ei enu enargs end. subst.
    apply normal_instance_injective in enu. subst uI.
    destruct hres as [r1 [r2 r3]]. exists params, mdecl, idecl, cdecl, h3.
    exact (id, (d, r3)).
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
  - destruct hres as [_ rr].
    destruct (IHh2 _ _ _ _ _ _ eq_refl _ _ _ _ _ _ hd0 heta eq_refl rr)
      as [params [md' [id' [cd' [hargs [hty rest]]]]]].
    exists params, md', id', cd', hargs. split; [|exact rest].
    intro ht. apply hty.
    destruct (annotated_typing_boundary ht) as [SU hU].
    destruct (inversion_tUp hU) as [hA [ws' hle]].
    eapply type_Lower; eassumption.
Qed.

Theorem comp_whnf_record_comparison {ind u nargs md id cd} :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  comp_args_comparison_sound nargs ->
  CompWhnfComparisonAt (nfConstruct ind 0 (normal_instance u) nargs).
Proof.
  intros hd heta hat
    Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT hresL hresR.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (comp_deep_normal_whnf_record_inv ht _ _ _ _ _ _ hd heta
    eq_refl hresL)
    as [params [mdL [idL [cdL [hargsL [hAL [hdL resargsL]]]]]]].
  apply hAL in htA.
  destruct (comp_deep_normal_whnf_record_inv hw _ _ _ _ _ _ hd heta
    eq_refl hresR)
    as [params' [mdR [idR [cdR [hargsR [hAR [hdR resargsR]]]]]]].
  apply hAR in huB.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [-> [-> ->]].
  destruct (declared_constructor_inj hdg hdRg) as [-> [-> ->]].
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  (* the two record types are sorted, by the typing boundary of the two scrutinees *)
  destruct (annotated_typing_boundary htA) as [SL hindL].
  destruct (annotated_typing_boundary huB) as [SR hindR].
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
  pose proof (hciL := comp_record_eta_instantiation Γ ind md id cdR u params t
    SL hd heta hindL htA).
  pose proof (hciR := comp_record_eta_instantiation Δ ind md id cdR v params' w
    SR hd heta hindR huB).
  pose proof (hpairs := comp_args_pairwise hargsL hargsR hm eArgs hat
    (comp_args_typing_cstr_telescope (typing_wf_local htA) hd cu hciL)
    (comp_args_typing_cstr_telescope (typing_wf_local huB) hd cv hciR)
    resargsL resargsR).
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

(** ** A neutral type

    A type whose form is neutral is a neutral judgement at a sort, and the
    neutral property concludes at whichever type its consumer has a typing for,
    which here is the sort the type judgement records. *)
Theorem comp_type_of_neutral {n} :
  neutral_nf n = true -> CompNeutralComparisonAt n -> CompTypeComparisonAt n.
Proof.
  intros hn hNeutral Γ Δ A B m S S' hm hA hB htA htB e hresL hresR.
  destruct (comp_deep_type_split hA hresL)
    as [A' [hRedA [hA'whnf [hresRed hresW]]]].
  destruct (comp_deep_red_type_conv hRedA hresRed htA) as [htA' cAA'].
  eapply (comp_type_reduction_step hRedA hA'whnf hB hm htA htB e
    hresRed hresR).
  intros Δ0 X p R hX hm0 htX ep hresX.
  destruct (comp_deep_type_whnf_neutral_inv hA'whnf hn hresW)
    as [TL [UL [hNL hresNL]]].
  destruct (comp_deep_type_whnf_neutral_inv hX
    (neutral_nf_eqb Σ n p hn ep) hresX) as [TR [UR [hNR hresNR]]].
  exact (hNeutral Γ Δ0 A' X TL TR UL UR p
    (tSort S) (tSort R) hm0 hNL hNR ep htA' htX hresNL hresNR).
Qed.

Lemma comp_type_of_neutral_both {n} :
  neutral_nf n = true -> CompNeutralComparisonAt n -> CompTypeBothAt n.
Proof.
  intros hn h. apply comp_type_core_both.
  - destruct n; cbn in hn |- *; first [discriminate hn|reflexivity].
  - exact (comp_type_of_neutral hn h).
Qed.

Lemma comp_type_both_strict {n} : CompTypeBothAt n -> CompTypeComparisonAt n.
Proof. exact fst. Qed.

Lemma comp_type_both_upper {n} : CompTypeBothAt n -> CompTypeElUpperAt n.
Proof. exact snd. Qed.

(** ** The guard of the irrelevant iota step

    The step's rule normalizes its two tested types at the PREDICATE's sort,
    and the case node's own typing sorts both of them there: the left one by
    weakening the result type's sorting along the branch's context, the right
    one as a premise of the branch typing.  So the two normalizations the rule
    carries, read by comparison soundness, give the conversion the reduction
    asks for, and the guard is a theorem rather than an assumption. *)
Lemma comp_irrelevant_iota_guard_sorts {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) {T} :
  typing Σ Γ (tCase ci p c brs) T ->
  wf_local Σ (ic_context d)
  × typing Σ (ic_context d) (ic_left d) (tSort p.(psort))
  × typing Σ (ic_context d) (ic_right d) (tSort p.(psort)).
Proof.
  intro ht.
  destruct (annotated_case_parts ht)
    as [ps [md [id [hd [hret [hc [hside hbrs]]]]]]].
  assert (md = d.(ic_mdecl) /\ id = d.(ic_idecl)) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (eps : p.(psort) = ps) by (destruct hside; assumption).
  pose proof (case_type_sorting hd hret hside hc) as hres.
  destruct hbrs as [wfbrs hall].
  assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl))
    by (rw (ic_one_constructor d); reflexivity).
  assert (hbr : nth_error brs 0 = Some d.(ic_branch))
    by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
  destruct (All2i_nth_error_r _ _ _ _ _ _ hall hbr) as [cd' [hcd' hbranch]].
  rw hcd in hcd'. injection hcd' as <-.
  destruct hbranch as [ha [hw [hbody hbodysort]]].
  split; [exact hw|].
  pose proof (weakening Σ Γ _
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c)
    (tSort ps) wfΣ hw hres) as hlift.
  cbn in hlift.
  split; [unfold ic_left, case_comparison_left|unfold ic_right];
    rw eps; [exact hlift|exact hbodysort].
Qed.

Lemma comp_irrelevant_iota_guard {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr}
    (hL : deep_type Σ (ic_context d) (ic_left d) nl p.(psort))
    (hR : deep_type Σ (ic_context d) (ic_right d) nr p.(psort)) :
  CompTypeComparisonAt nl -> comp_residuals hL -> comp_residuals hR ->
  normal_form_eqb Σ nl nr = true ->
  forall T, typing Σ Γ (tCase ci p c brs) T ->
    cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d)
      (tSort p.(psort)).
Proof.
  intros hcmp resL resR e T ht.
  destruct (comp_irrelevant_iota_guard_sorts d ht) as [hw [htL htR]].
  exact (hcmp (ic_context d) (ic_context d) (ic_left d) (ic_right d) nr
    p.(psort) p.(psort) (normal_ctx_bridge_refl hw) hL hR htL htR e
    resL resR).
Qed.

(** ** The assembly

    Every judgement of the computational relation exposes the comparison its
    enclosing rule needs, so one induction over the derivation feeds each node
    the properties of its own components.  The weak-head layer and the normal
    judgement are distinguished here, since the bridge between them is a
    theorem rather than an identity. *)

(** ** Primitive values *)

Lemma comp_prims_comparison {Γ Δ A B nA mA s s'} :
  normal_ctx_bridge Σ Γ Δ ->
  comp_sorted_at Γ A s -> comp_sorted_at Δ B s' ->
  forall vs ws n m (hv : normal_derivation Σ (nj_prims Γ A nA s vs n))
    (hw : normal_derivation Σ (nj_prims Δ B mA s' ws m)),
  All (fun v => typing Σ Γ v A) vs -> All (fun w => typing Σ Δ w B) ws ->
  normal_form_eqb Σ n m = true -> comp_args_comparison_sound n ->
  comp_residuals hv -> comp_residuals hw ->
  All2 (fun v w => cumulSpec0 typing Σ Γ Conv v w A) vs ws.
Proof.
  intros hm sA sB vs. induction vs as [|v vs IH]; intros ws n m hv hw tv tw e hs rv rw.
  - depelim hv. depelim hw; [constructor|]. cbn in e; discriminate e.
  - depelim hv. depelim hw; [cbn in e; discriminate e|].
    cbn [normal_form_eqb] in e. apply andb_true_iff in e as [e1 e2].
    cbn [comp_args_comparison_sound] in hs. destruct hs as [hv0 hs].
    cbn [comp_residuals] in rv, rw. destruct rv as [rv1 rv2], rw as [rw1 rw2].
    depelim tv. depelim tw. constructor.
    + exact (hv0 _ _ _ _ _ _ _ _ _ _ _ _ hm hv1 hw1 sA sB t t0 e1 t rv1 rw1).
    + exact (IH _ _ _ hv2 hw2 tv tw e2 hs rv2 rw2).
Qed.

Lemma comp_whnf_prim_scalar_inv {Γ t n A nA s}
  (h : normal_derivation Σ (nj_normal_whnf Γ t n A nA s)) :
  match n with
  | nfPrimInt i => t = tPrim (primInt; primIntModel i)
  | nfPrimFloat f => t = tPrim (primFloat; primFloatModel f)
  | nfPrimString st => t = tPrim (primString; primStringModel st)
  | _ => True
  end.
Proof.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej; try discriminate ej.
  all: injection ej; intros; subst; try exact I; try reflexivity.
  all: try (exact (IHh2 _ _ _ _ _ _ eq_refl)).
  all: pose proof (normal_derivation_comp_neutral_nf h2) as hf; cbn in hf.
  all: destruct n0; try exact I; discriminate hf.
Qed.

Lemma comp_whnf_prim_array_inv {Γ t nU nTy nDef nVals A nA s}
  (h : normal_derivation Σ (nj_normal_whnf Γ t (nfPrimArray nU nTy nDef nVals) A nA s)) :
  comp_residuals h ->
  ∑ a (h2 : normal_derivation Σ (nj_type Γ a.(array_type) nTy (sType a.(array_universe))))
    (h3 : normal_derivation Σ (nj_normal Γ a.(array_default) nDef a.(array_type) nTy
            (sType a.(array_universe))))
    (h4 : normal_derivation Σ (nj_prims Γ a.(array_type) nTy (sType a.(array_universe))
            a.(array_value) nVals)),
    (t = tPrim (primArray; primArrayModel a)) × (nU = nfUniverse a.(array_universe)) ×
    comp_residuals h2 × comp_residuals h3 × comp_residuals h4.
Proof.
  remember (nfPrimArray nU nTy nDef nVals) as n eqn:en.
  remember (nj_normal_whnf Γ t n A nA s) as j eqn:ej.
  revert Γ t n A nA s ej en.
  induction h; intros Γ0 t0 n0 A0 nA0 s0 ej en r; try discriminate ej.
  all: injection ej; intros; subst; try discriminate.
  all: try match goal with H : nfPrimArray _ _ _ _ = nfPrimArray _ _ _ _ |- _ =>
    injection H; intros; subst end.
  - exists a, h2, h3, h4. cbn [comp_residuals] in r. destruct r as [_ [r2 [r3 r4]]].
    exact (eq_refl, (eq_refl, (r2, (r3, r4)))).
  - pose proof (normal_derivation_comp_neutral_nf h2) as hf. cbn in hf. discriminate hf.
  - cbn [comp_residuals] in r. destruct r as [_ rr].
    exact (IHh2 _ _ _ _ _ _ eq_refl eq_refl rr).
Qed.

Theorem comp_whnf_prim_comparison n :
  prim_nf n = true ->
  match n return Type with
  | nfPrimArray _ nTy nDef nVals =>
      CompTypeComparisonAt nTy × CompNormalComparisonAt nDef ×
      comp_args_comparison_sound nVals
  | _ => unit
  end ->
  CompWhnfComparisonAt n.
Proof.
  intros shape hsub Γ Δ t w A B m nA mA s s' T hm ht hw hA hB htA huB e hT hresL hresR.
  pose proof (huΓ := normal_ctx_bridge_typing wfΣ hm huB).
  destruct n; try discriminate shape.
  4: {
    destruct m; cbn [normal_form_eqb] in e; try discriminate e.
    destruct (comp_whnf_prim_array_inv ht hresL) as (a & h2 & h3 & h4 & -> & -> & r2 & r3 & r4).
    destruct (comp_whnf_prim_array_inv hw hresR) as (a' & h2' & h3' & h4' & -> & -> & r2' & r3' & r4').
    destruct hsub as [hTy [hDef hVals]].
    destruct (prim_typing_hyps_of htA) as (c1 & cd1 & hc1 & hd1 & hinv1 & hyps1).
    destruct (prim_typing_hyps_of huΓ) as (c2 & cd2 & hc2 & hd2 & hinv2 & hyps2).
    destruct (prim_typing_hyps_of huB) as (c3 & cd3 & _ & _ & _ & hyps3).
    apply andb_true_iff in e as [e eVals]; apply andb_true_iff in e as [e eDef];
      apply andb_true_iff in e as [eU eTy].
    cbn [normal_form_eqb] in eU. apply normal_universe_eqb_spec in eU.
    pose proof (hyps1' := hyps1). pose proof (hyps3' := hyps3).
    depelim hyps1'. depelim hyps3'.
    eapply (conversion_retype wfΣ); [|exact hT].
    eapply (cumul_Prim typing Σ Γ Conv _ _ c1 cd1 (typing_wf_local htA) hc1 hd1 hinv1 hyps1 hyps2).
    constructor.
    - exact eU.
    - exact (hTy _ _ _ _ _ _ _ hm h2 h2' hty hty0 eTy r2 r2').
    - exact (hDef _ _ _ _ _ _ _ _ _ _ _ _ hm h3 h3' (comp_sorted_at_here hty)
        (comp_sorted_at_here hty0) hdef hdef0 eDef hdef r3 r3').
    - exact (comp_prims_comparison hm (comp_sorted_at_here hty) (comp_sorted_at_here hty0)
        _ _ _ _ h4 h4' hvalue hvalue0 eVals hVals r4 r4'). }
  all: destruct m; cbn [normal_form_eqb] in e; try discriminate e;
    pose proof (comp_whnf_prim_scalar_inv ht) as eT;
    pose proof (comp_whnf_prim_scalar_inv hw) as eW;
    cbn in eT, eW; subst t w;
    first [apply eqb_eq in e | apply prim_string_eqb_spec in e]; subst.
  all: destruct (prim_typing_hyps_of htA) as (c1 & cd1 & hc1 & hd1 & hinv1 & hyps1).
  all: destruct (prim_typing_hyps_of huΓ) as (c2 & cd2 & hc2 & hd2 & hinv2 & hyps2).
  all: eapply (conversion_retype wfΣ); [|exact hT];
       eapply (cumul_Prim typing Σ Γ Conv _ _ c1 cd1 (typing_wf_local htA) hc1 hd1 hinv1 hyps1 hyps2);
       constructor.
Qed.

Definition comp_comparison_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => CompTypeBothAt n
  | nj_normal _ _ n _ _ _ => CompNormalComparisonAt n
  | nj_normal_whnf _ _ n _ _ _ => CompWhnfComparisonAt n
  | nj_neutral _ _ n _ _ => CompNeutralComparisonAt n
  | nj_args _ _ _ n => comp_args_comparison_sound n
  | nj_prims _ _ _ _ _ n => comp_args_comparison_sound n
  | nj_spine _ _ _ _ n _ => comp_spine_comparison_sound n
  | nj_context _ _ n => comp_context_comparison_sound n
  | nj_branches _ _ _ _ _ _ _ _ n => comp_branches_comparison_sound n
  | nj_mfix _ _ _ n => comp_mfix_comparison_sound n
  | _ => unit
  end.

Lemma normal_derivation_comp_comparison_sound
    {j} (h : normal_derivation Σ j) : comp_comparison_property j.
Proof.
  induction h; cbn [comp_comparison_property] in *; try exact tt;
    try assumption.
  all: try solve [cbn [comp_spine_comparison_sound comp_args_comparison_sound
      comp_context_comparison_sound comp_branches_comparison_sound
      comp_mfix_comparison_sound]; repeat split;
    first [assumption|apply comp_type_both_strict; assumption]].
  all: try solve [eauto 7 using comp_type_sort_both,
    comp_type_product_both, comp_type_ind_both, comp_type_both_strict,
    comp_type_both_upper,
    comp_normal_proof_comparison, comp_whnf_sort_comparison,
    comp_whnf_product_comparison, comp_whnf_lambda_comparison,
    comp_whnf_ind_comparison, comp_whnf_cofix_comparison,
    comp_whnf_construct_comparison, comp_neutral_rel_comparison,
    comp_neutral_const_comparison, comp_neutral_app_comparison,
    comp_neutral_proj_comparison, comp_neutral_case_comparison,
    comp_neutral_case_empty_comparison, comp_neutral_case_irrel_comparison,
    comp_neutral_fix_comparison].
  all: try solve [apply comp_whnf_prim_comparison; [reflexivity|cbn; repeat split;
    first [assumption|apply comp_type_both_strict; assumption]]].
  all: try solve [cbn [comp_mfix_comparison_sound]; refine (_, (_, _));
    assumption].
  (* a neutral form read as a type *)
  1:{ eapply comp_type_of_neutral_both; [|exact IHh3].
      exact (normal_derivation_comp_neutral_nf h3). }
  (* the bridge from the weak-head layer to the normal judgement *)
  1:{ apply comp_normal_of_whnf; [|exact IHh3].
      destruct n; cbn [proof_form]; try reflexivity.
      exfalso. exact (normal_derivation_comp_proof h3 _ eq_refl). }
  (* record eta, whose bookkeeping is the named statement *)
  1:{ exact (comp_whnf_record_comparison d e IHh3). }
  (* a neutral form at the weak-head layer *)
  1:{ eapply comp_whnf_of_neutral; [|exact IHh2].
      exact (normal_derivation_comp_neutral_nf h2). }
  (* the lift node, at the type and at the term level *)
  (* the spine node, whose argument codomain is compared up to lifts *)
  1:{ cbn [comp_spine_comparison_sound].
      exact (IHh2.2, (IHh3.2, (IHh4, IHh8))). }
  1:{ exact (comp_type_up_both IHh). }
  1:{ exact (comp_whnf_up_comparison IHh3.1). }
Qed.

(** Every residual premise a derivation collects is a theorem or the quotient
    retyping statement.  The
    projection's is the named statement about a projected field's type, which
    speaks of no normalization; the irrelevant iota guard's is the comparison
    of the two types that node normalizes, which comparison soundness proves,
    and the residuals of the two sub-derivations it needs for that are the
    induction's own hypotheses.  This is what retires the guard: the
    assumption is replaced by an induction that uses the node's own
    components. *)
Lemma normal_derivation_comp_residuals {j} (h : normal_derivation Σ j) :
  comp_residuals h.
Proof.
  induction h; cbn [comp_residuals] in *; try exact tt;
    try solve [repeat split; assumption].
  (* the irrelevant iota guard, from the node's own two type derivations *)
  1:{ refine (_, (IHh1, IHh2)).
      exact (comp_irrelevant_iota_guard d h1 h2
        (normal_derivation_comp_comparison_sound h1).1 IHh1 IHh2
        (normal_case_guard_comparison _ _ _ _ e)). }
  all: intros T ht.
  (* a projected field: the constructor's own walk types it *)
  1: eapply (projected_field_retyping wfΣ hNorm hInj); eassumption.
  (* the quotient reducts: the retyping statement *)
  1: eapply (fst hQuot); [| | | | | |exact ht]; [| | | |eassumption|]; eassumption.
  eapply (snd hQuot); [| | | | | | |exact ht]; [| | | |eassumption| |]; eassumption.
Qed.

(** Equal computational forms imply conversion at the common assigned
    type, given both source typings and the corresponding type sortings. *)
Theorem comp_deep_normal_comparison_sound
    {Γ t u A n m nA mA s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  comp_sorted_at Γ A s -> comp_sorted_at Γ A s' ->
  typing Σ Γ t A -> typing Σ Γ u A ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu e hAs hAs' htA huA.
  pose proof (normal_derivation_comp_comparison_sound ht) as hs.
  exact (hs Γ Γ t u A A m nA mA s s' A
    (normal_ctx_bridge_refl (typing_wf_local htA)) ht hu hAs hAs' htA huA
    e htA (normal_derivation_comp_residuals ht)
    (normal_derivation_comp_residuals hu)).
Qed.

(** Declarative conversion for the irrelevant iota comparison guard. *)
Theorem comp_irrelevant_iota_guard_conversion : IrrelevantIotaGuardConversion Σ.
Proof.
  intros Γ ci p c brs d nl nr hL hR e T ht.
  exact (comp_irrelevant_iota_guard d hL hR
    (normal_derivation_comp_comparison_sound hL).1
    (normal_derivation_comp_residuals hL)
    (normal_derivation_comp_residuals hR) e T ht).
Qed.

Theorem comp_whred_comparison_sound {Γ t u T} (hr : whred Σ Γ t u) :
  typing Σ Γ t T -> typing Σ Γ u T × cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  exact (comp_residuals_whred_sound wfΣ hNorm hInj hr
    (normal_derivation_comp_residuals hr)).
Qed.

(** ** The term level, assembled for the nodes it covers *)

End Comparison.

End AbstractPositivity.
End ComputationalComparison.
