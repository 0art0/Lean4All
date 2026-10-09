(* Distributed under the terms of the MIT license. *)
(** Joint completeness induction and type comparison steps. Certificate
    induction handles changes of assigned type; normal-form size handles
    recursive children. Context conversion transports declarative agreement. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICContextConversionTyp
  PCUICAstUtils PCUICWfUniverses PCUICAnnotatedTypingUnique
  PCUICAnnotatedTypingBoundary PCUICConversionChain PCUICSubstitution
  PCUICSubslet PCUICLiftSubst PCUICAnnotatedSpine PCUICClosed PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICNormalInjectivity
  PCUICNormalRenaming PCUICNormalFormEquality PCUICNormalComparisonSteps
  PCUICNormalStructuralComplete.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool Lia Arith.Wf_nat.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ComparisonInduction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ).

Lemma type_comparison_below_mono {k l} :
  k <= l -> type_comparison_below Σ l -> type_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ A B m s s' R bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

Lemma term_comparison_below_mono {k l} :
  k <= l -> term_comparison_below Σ l -> term_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ t u A B m nA mA s s' T bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

(** A certified type has a canonical type head or a neutral head. In the
    inductive case the universe instance is the encoding of an instance. *)
Definition certified_type_shape_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ =>
      canonical_type_head n + (neutral_nf n = true)
  | _ => unit
  end.

Lemma certified_type_shape {j} (h : certified_derivation Σ j) :
  certified_type_shape_property j.
Proof.
  induction h; cbn [certified_type_shape_property] in *; try exact tt.
  - exact IHh2.
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - right. exact (normal_derivation_neutral_nf Σ _ h2).
Qed.

(** Canonical type heads compare using the strictly smaller domain,
    codomain, or inductive arguments. *)
Theorem canonical_type_comparison_step {bound Γ Δ A B n m s s' R} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  canonical_type_head n -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms shape bridge left right converted smaller.
  destruct shape.
  - eapply (structural_type_comparison_complete wfΣ injective).
    + constructor.
    + exact bridge.
    + exact left.
    + exact right.
    + exact converted.
  - eapply (type_product_declarative_comparison_step wfΣ injective);
      eassumption.
  - eapply (type_ind_declarative_comparison_step wfΣ injective);
      eassumption.
Qed.

Lemma deep_type_whnf_whne_certificate {Γ A n s} :
  whne Σ Γ A -> deep_type_whnf Σ Γ A n s ->
  ∑ s' U, deep_neutral Σ Γ A n (tSort s') U.
Proof.
  intros neutral cert. unfold deep_type_whnf in cert. depelim cert.
  - exfalso. exact (deep_whne_not_sort Σ _ _ neutral).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ neutral).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ neutral).
  - do 2 eexists. eassumption.
Qed.

(** In a common context, head injectivity also closes the neutral type
    case. This lemma does not require transport of neutral certificates. *)
Theorem common_context_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ A B n m s s' R} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) ->
  deep_type Σ Γ A n s -> deep_type Σ Γ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutrals left right converted smaller.
  pose proof (normal_ctx_bridge_refl
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ left))) as bridge.
  destruct (certified_type_shape left) as [canonical|neutralForm].
  - eapply canonical_type_comparison_step; eassumption.
  - destruct (deep_type_reduction_certificate Σ Γ A n s left)
      as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Γ B m s' right)
      as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
      as headConverted.
    destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
      as [sn [U [leftNeutral sortEq]]].
    pose proof (normal_derivation_neutral_whne wfΣ leftNeutral) as leftWhne.
    pose proof (injective Γ Conv A0 B0 s s' s
      (deep_type_red_whnf redLeft) (deep_type_red_whnf redRight)
      (normal_derivation_type_sorting Σ _ headLeft)
      (normal_derivation_type_sorting Σ _ headRight) headConverted) as agreement.
    depelim agreement.
    + exfalso. exact (deep_whne_not_sort Σ _ _ leftWhne).
    + exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhne).
    + exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhne).
    + destruct (deep_type_whnf_whne_certificate w0 headRight)
        as [sm [V rightNeutral]].
      eapply neutrals.
      * lia.
      * exact bridge.
      * exact leftNeutral.
      * exact rightNeutral.
      * exact (declarative_neutral_injectivity heads Γ A0 B0 (tSort s)
          (dpt_sort Σ Γ s) leftWhne w0 headConverted).
Qed.

(** Context conversion preserves whether a variable is an assumption.
    Convertible definition bodies need not be equal. *)
Lemma normal_ctx_bridge_assumption {Γ Δ i} :
  normal_ctx_bridge Σ Γ Δ ->
  option_map decl_body (nth_error Γ i) = Some None ->
  option_map decl_body (nth_error Δ i) = Some None.
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]] variable.
  destruct (nth_error Γ i) as [d|] eqn:lookup; cbn in variable;
    try discriminate.
  destruct (All2_fold_nth converted lookup) as [d' [lookup' [_ decls]]].
  depelim decls; cbn in variable; try discriminate.
  destruct (All2_nth_error_Some _ _ (normal_ctx_data_eq_sym data) lookup')
    as [d'' [lookup'' [types bodies]]].
  rw lookup''. cbn. rw -bodies. reflexivity.
Qed.

(** Declarative comparisons transport under the same telescope extension;
    their typing boundaries supply its well formedness. *)
Lemma normal_ctx_bridge_cumul_app {Γ Δ Θ pb t u T} :
  normal_ctx_bridge Σ Γ Δ ->
  cumulSpec0 typing Σ (Δ ,,, Θ) pb t u T ->
  cumulSpec0 typing Σ (Γ ,,, Θ) pb t u T.
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]] comparison.
  pose proof (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ comparison).1)
    as wfRight.
  pose proof (wf_local_data_eq_app wfΣ Θ data wfΞ wfRight) as wfMiddle.
  assert (extendedData : normal_ctx_data_eq (Δ ,,, Θ) (Ξ ,,, Θ)).
  { unfold app_context. apply All2_app;
      [apply normal_ctx_data_eq_refl|exact data]. }
  pose proof (normal_ctx_data_eq_cumul wfΣ extendedData wfMiddle comparison)
    as middleComparison.
  destruct (context_cumulativity_wf_local
    (conv_ctx_cumul_ctx converted) wfΓ wfMiddle) as [wfLeft extended].
  exact (context_cumulativity_cumulSpec0 extended wfLeft middleComparison).
Qed.

Lemma comparison_conv_ctx_same_extension {Γ Δ} Θ :
  wf_local Σ (Γ ,,, Θ) -> conv_ctx Σ Γ Δ ->
  conv_ctx Σ (Γ ,,, Θ) (Δ ,,, Θ).
Proof.
  induction Θ as [|d Θ IH]; cbn [app_context].
  - intros local converted. exact converted.
  - intros local converted.
    destruct (All_local_env_tip local) as [tail declaration].
    constructor.
    + exact (IH tail converted).
    + exact (cumul_pb_decls_refl declaration).
Qed.

Lemma normal_ctx_bridge_same_extension {Γ Δ} Θ :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ (Δ ,,, Θ) ->
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ).
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]] wfRight.
  pose proof (wf_local_data_eq_app wfΣ Θ data wfΞ wfRight) as wfMiddle.
  pose proof (context_cumulativity_wf_local
    (conv_ctx_cumul_ctx converted) wfΓ wfMiddle).1 as wfLeft.
  exists (Ξ ,,, Θ). split.
  - exact (comparison_conv_ctx_same_extension Θ wfLeft converted, wfLeft).
  - split; [|exact wfMiddle].
    unfold app_context. apply All2_app;
      [apply normal_ctx_data_eq_refl|exact data].
Qed.

Lemma normal_ctx_bridge_wf_local_app_reverse {Γ Δ} Θ :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ).
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]] wfΔ wfLeft.
  pose proof (context_cumulativity_wf_local
    (conv_ctx_cumul_ctx (conv_ctx_sym wfΓ wfΞ converted)) wfΞ wfLeft).1
    as wfMiddle.
  exact (wf_local_data_eq_app wfΣ Θ (normal_ctx_data_eq_sym data) wfΔ wfMiddle).
Qed.

Lemma normal_ctx_bridge_typing_app_reverse {Γ Δ Θ t T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  typing Σ (Γ ,,, Θ) t T -> typing Σ (Δ ,,, Θ) t T.
Proof.
  intros bridge wfΔ typed.
  pose proof (normal_ctx_bridge_wf_local_app_reverse Θ bridge wfΔ
    (typing_wf_local typed)) as wfRight.
  exact (normal_ctx_bridge_typing_reverse wfΣ
    (normal_ctx_bridge_same_extension Θ bridge wfRight) wfRight typed).
Qed.

(** Changing the ambient context preserves the singleton case's metadata.
    The guard types are then available for normalization in the target. *)
Definition irrelevant_case_data_bridge {Γ Δ ci p c brs}
    (bridge : normal_ctx_bridge Σ Γ Δ) (wfΔ : wf_local Σ Δ)
    (d : irrelevant_case_data Σ Γ ci p c brs) :
    irrelevant_case_data Σ Δ ci p c brs.
Proof.
  refine {| ic_mdecl := ic_mdecl d; ic_idecl := ic_idecl d;
    ic_cdecl := ic_cdecl d; ic_branch := ic_branch d; ic_sort := ic_sort d;
    ic_declared := ic_declared d; ic_relevance := ic_relevance d;
    ic_elimination := ic_elimination d;
    ic_one_constructor := ic_one_constructor d; ic_one_branch := ic_one_branch d |}.
  - exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ (ic_scrutinee d)).
  - destruct (ic_irrelevant d) as [s [typed irrelevant]].
    exists s. exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ typed, irrelevant).
  - exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ (ic_case_typing d)).
  - exact (normal_ctx_bridge_wf_local_app_reverse _ bridge wfΔ (ic_context_wf d)).
  - exact (normal_ctx_bridge_typing_app_reverse bridge wfΔ (ic_left_typing d)).
  - exact (normal_ctx_bridge_typing_app_reverse bridge wfΔ (ic_right_typing d)).
Defined.

Lemma comparison_type_normalization {Γ A s} :
  typing Σ Γ A (tSort s) -> { n : normal_form & deep_type Σ Γ A n s }.
Proof.
  intro typed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed)
    (typing_wf_sort wfΣ typed)) as sorted.
  destruct (@deep_type_normalization_in cf Σ normalizes Γ A (tSort s) (Sort.super s)
    typed sorted) as [nS [n normalized]].
  exists n. exact (deep_normal_sort_type wfΣ normalized).
Qed.

(** The incoming type is not stored in a spine form. Reconstructing its
    certificate at another assigned type therefore retains the same form. *)
Lemma comparison_spine_retype {Γ h T U args n A} :
  deep_spine Σ Γ h T args n A -> typing Σ Γ h U ->
  { B : term & deep_spine Σ Γ h U args n B }.
Proof.
  intros spine typed. unfold deep_spine in spine. depelim spine.
  - exists U. apply dn_spine_nil.
  - destruct (annotated_typing_boundary typed) as [sU sorted].
    pose proof (typing_unique wfΣ Γ h U T typed t) as types.
    pose proof (chain_sort_indices wfΣ normalizes injective types sorted
      (deep_type_has_type Σ _ _ _ _ spine5)) as sorts.
    destruct (comparison_type_normalization sorted) as [nU normalized].
    eexists. eapply dn_spine_cons with (sT := sU) (nT := nU); try eassumption.
    apply normal_sort_eqb_spec.
    etransitivity; [exact sorts|]. now apply normal_sort_eqb_spec.
Qed.

(** A spine's annotation domain agrees with an explicit product domain in
    its incoming type. Product injectivity recovers typing at that domain. *)
Lemma comparison_spine_product_argument
    {Γ h na sa sb X Y a args n A} :
  deep_spine Σ Γ h (tProd na sa sb X Y) (a :: args) n A ->
  typing Σ Γ a.(aa_arg) X ×
  typing Σ Γ
    (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
    (Y{0 := a.(aa_arg)}).
Proof.
  intro spine. unfold deep_spine in spine. depelim spine.
  pose proof (typing_unique wfΣ Γ h (tProd na sa sb X Y)
    (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)) t t0) as types.
  pose proof (deep_type_has_type Σ _ _ _ _ spine5) as sorted.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
    wfΣ types sorted) as converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [sortedLeft sortedRight].
  pose proof (injective Γ Conv _ _ sT sT sT
    (dn_whnf_prod Σ Γ na sa sb X Y)
    (dn_whnf_prod Σ Γ a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod))
    sortedLeft sortedRight converted) as agreement.
  destruct (deep_product_agreement agreement)
    as [names [domainSort [domainWf [codomainSort [codomainWf [domains codomains]]]]]].
  assert (argument : typing Σ Γ a.(aa_arg) X).
  { eapply type_Cumul.
    - exact (deep_normal_soundness Σ _ _ _ _ _ _ spine3).
    - exact (sconv_left domains).
    - apply cumul_Sym. exact (sconv_conv domains). }
  split; [exact argument|].
  pose proof (substitution_cumulSpec0_0 (wfΣ := wfΣ)
    (subslet_ass_tip (na := na) (sT := sa) argument)
    (typing_wf_local (sconv_left codomains)) (sconv_conv codomains)) as results.
  cbn in results.
  eapply type_Cumul.
  - eapply type_App; [| |exact t0|].
    + exact (All_local_env_tip
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ spine2))).2.
    + exact (deep_type_has_type Σ _ _ _ _ spine2).
    + exact (deep_normal_soundness Σ _ _ _ _ _ _ spine3).
  - exact (cumul_typing wfΣ _ _ _ _ _ results).1.
  - now apply cumul_Sym.
Qed.

Lemma comparison_spine_let_head
    {Γ h na sd b X Y R a args n A} :
  deep_spine Σ Γ h (tLetIn na sd b X Y R) (a :: args) n A ->
  typing Σ Γ h (Y{0 := b}).
Proof.
  intro spine. unfold deep_spine in spine. depelim spine.
  pose proof (deep_type_has_type Σ _ _ _ _ spine5) as sorted.
  destruct (annotated_let_body sorted) as [declaration body].
  destruct (annotated_typing_boundary body) as [sR resultSorted].
  assert (zeta : cumulSpec0 typing Σ Γ Conv (tLetIn na sd b X Y R)
    (Y{0 := b}) (R{0 := b})).
  { eapply cumul_zeta; eassumption. }
  pose proof (conversion_retype wfΣ zeta sorted) as converted.
  eapply type_Cumul; [exact t| |exact converted].
  exact (cumul_typing wfΣ _ _ _ _ _ converted).2.
Qed.

(** Read a declared product/let telescope while substituting earlier
    arguments. This relation describes syntax alone, independently of the
    application's annotations and of normalization. *)
Inductive instantiated_telescope_argument :
    term -> list app_annot -> nat -> app_annot -> term -> Type :=
| ita_here na sa sb X Y a args :
    instantiated_telescope_argument (tProd na sa sb X Y) (a :: args) 0 a X
| ita_next na sa sb X Y a args k selected A :
    instantiated_telescope_argument (Y{0 := a.(aa_arg)}) args k selected A ->
    instantiated_telescope_argument (tProd na sa sb X Y) (a :: args) (S k) selected A
| ita_let na sd b X Y R args k selected A :
    instantiated_telescope_argument (Y{0 := b}) args k selected A ->
    instantiated_telescope_argument (tLetIn na sd b X Y R) args k selected A.
Derive Signature for instantiated_telescope_argument.

Lemma instantiated_telescope_argument_lookup {T args k selected A} :
  instantiated_telescope_argument T args k selected A ->
  nth_error args k = Some selected.
Proof. induction 1; cbn; assumption || reflexivity. Qed.

Lemma comparison_rev_subst_context_lookup (ctx : context) σ k d :
  nth_error (List.rev ctx) k = Some d ->
  nth_error (List.rev (subst_context σ 0 ctx)) k =
    Some (subst_decl σ k d).
Proof.
  intro selected.
  assert (inside : k < #|ctx|).
  { apply nth_error_Some_length in selected. now rw List.length_rev in selected. }
  rw (nth_error_rev_inv (subst_context σ 0 ctx) k (ltac:(rw subst_context_length; exact inside))).
  rw subst_context_length nth_error_subst_context.
  rw -(nth_error_rev_inv ctx k inside).
  rw selected. replace (#|ctx| - S (#|ctx| - S k) + 0)%nat with k by lia.
  reflexivity.
Qed.

Lemma comparison_subst_let σ k b T :
  subst σ k (subst [b] k T) = subst (subst σ 0 b :: σ) k T.
Proof.
  pose proof (distr_subst_rec T [b] σ 0 k) as composed.
  cbn [map length] in composed. rw !Nat.add_0_r in composed.
  rw composed.
  rw (subst_app_simpl [subst σ 0 b] σ k T).
  cbn [length]. now replace (1 + k)%nat with (k + 1)%nat by lia.
Qed.

Lemma comparison_rev_subst_context_lookup_inv (ctx : context) σ k d :
  nth_error (List.rev (subst_context σ 0 ctx)) k = Some d ->
  ∑ original, nth_error (List.rev ctx) k = Some original × d = subst_decl σ k original.
Proof.
  intro selected.
  assert (inside : k < #|ctx|).
  { apply nth_error_Some_length in selected.
    now rw List.length_rev subst_context_length in selected. }
  destruct (nth_error (List.rev ctx) k) as [original|] eqn:lookup.
  - exists original. split; [reflexivity|].
    pose proof (comparison_rev_subst_context_lookup ctx σ k original lookup) as mapped.
    congruence.
  - apply nth_error_None in lookup. rw List.length_rev in lookup. lia.
Qed.

Lemma comparison_smash_subst σ ctx :
  smash_context [] (subst_context σ 0 ctx) = subst_context σ 0 (smash_context [] ctx).
Proof.
  pose proof (smash_context_subst [] σ 0 ctx) as commutes.
  now rw subst_context_nil in commutes.
Qed.

Lemma comparison_smashed_telescope_inductive T :
  forall σ args k selected d ind u params,
  nth_error (List.rev (smash_context [] (decompose_prod_assum [] T).1)) k = Some d ->
  nth_error args k = Some selected ->
  subst σ k d.(decl_type) = tInd ind u params ->
  ∑ params', instantiated_telescope_argument (subst σ 0 T) args k selected
    (tInd ind u params').
Proof.
  induction T; intros σ apps slot chosen decl head instance parameters lookup argument domain;
    cbn [decompose_prod_assum] in lookup; try (destruct slot; discriminate lookup).
  - rw decompose_prod_assum_ctx in lookup.
    destruct (decompose_prod_assum [] T2) as [ctx result] eqn:telescope.
    cbn in lookup. rw smash_context_app_ass List.rev_app_distr in lookup.
    cbn in lookup. destruct apps as [|a apps];
      [rw nth_error_nil in argument; discriminate argument|].
    destruct slot as [|slot]; cbn in argument, lookup.
    + injection argument as <-. injection lookup as <-. cbn in domain.
      exists parameters. cbn [subst]. rw domain. constructor.
    + assert (nextDomain : subst (a.(aa_arg) :: σ) slot decl.(decl_type) =
          tInd head instance (map (subst [a.(aa_arg)] slot) parameters)).
      { rw (subst_app_simpl [a.(aa_arg)] σ slot decl.(decl_type)).
        cbn [length]. replace (slot + 1)%nat with (S slot) by lia.
        rw domain. reflexivity. }
      destruct (IHT2 _ _ _ _ _ _ _ _ lookup argument nextDomain) as [params next].
      exists params. cbn [subst]. apply ita_next.
      change (instantiated_telescope_argument
        (subst [a.(aa_arg)] 0 (subst σ 1 T2)) apps slot chosen (tInd head instance params)).
      rw -(subst_app_simpl [a.(aa_arg)] σ 0 T2). exact next.
  - rw decompose_prod_assum_ctx in lookup.
    destruct (decompose_prod_assum [] T3) as [ctx result] eqn:telescope.
    cbn in lookup. rw smash_context_app_def comparison_smash_subst in lookup.
    destruct (comparison_rev_subst_context_lookup_inv _ _ _ _ lookup)
      as [original [raw same]]. subst decl.
    cbn [subst_decl map_decl] in domain.
    rw comparison_subst_let in domain.
    destruct (IHT3 _ _ _ _ _ _ _ _ raw argument domain) as [params next].
    exists params. cbn [subst]. apply ita_let.
    change (instantiated_telescope_argument
      (subst [subst σ 0 T1] 0 (subst σ 1 T3)) apps slot chosen (tInd head instance params)).
    rw -(subst_app_simpl [subst σ 0 T1] σ 0 T3). exact next.
Qed.

(** Replaying a certified application along the declared telescope recovers
    typing at its actual substituted domain, not just its stored annotation. *)
Theorem comparison_spine_declared_argument {T args k selected A} :
  instantiated_telescope_argument T args k selected A ->
  forall Γ h n B, deep_spine Σ Γ h T args n B -> typing Σ Γ selected.(aa_arg) A.
Proof.
  intro path. induction path; intros Γ h n B spine.
  - exact (comparison_spine_product_argument spine).1.
  - pose proof (comparison_spine_product_argument spine).2 as nextHead.
    unfold deep_spine in spine. depelim spine.
    destruct (comparison_spine_retype spine4 nextHead) as [result nextSpine].
    exact (IHpath _ _ _ _ nextSpine).
  - pose proof (instantiated_telescope_argument_lookup path) as lookup.
    destruct args as [|a args]; [destruct k; discriminate lookup|].
    pose proof (comparison_spine_let_head spine) as nextHead.
    destruct (comparison_spine_retype spine nextHead) as [result nextSpine].
    exact (IHpath _ _ _ _ nextSpine).
Qed.

Definition spine_selected_normal_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ h T args n B =>
      forall k selected, nth_error args k = Some selected ->
      ∑ nA narg,
        deep_type Σ Γ selected.(aa_dom) nA selected.(aa_sdom) ×
        deep_normal Σ Γ selected.(aa_arg) narg selected.(aa_dom) nA selected.(aa_sdom) ×
        (nf_size nA < nf_size n) × (nf_size narg < nf_size n)
  | _ => unit
  end.

(** The recursive argument's existing domain and term certificates are
    strict children of the spine form, even after retyping its incoming type. *)
Theorem comparison_spine_selected_normal {j} (h : certified_derivation Σ j) :
  spine_selected_normal_property j.
Proof.
  induction h; cbn [spine_selected_normal_property] in *; try exact tt.
  - intros k selected lookup. destruct k; discriminate lookup.
  - intros k selected lookup. destruct k as [|k]; cbn in lookup.
    + injection lookup as <-. exists nA, narg.
      repeat split; try eassumption; cbn [nf_size]; lia.
    + destruct (IHh4 _ _ lookup) as [nA' [narg' [domain [argument [domSize argSize]]]]].
      exists nA', narg'. repeat split; try eassumption; cbn [nf_size]; lia.
Qed.

Lemma comparison_map_option_out_member {D} (choices : list (option D)) values :
  map_option_out choices = Some values ->
  forall k choice, nth_error choices k = Some choice -> { value : D & choice = Some value }.
Proof.
  induction choices as [|choice choices IH] in values |- *;
    cbn; intros success k selected lookup.
  - destruct k; discriminate lookup.
  - destruct choice as [value|]; [|discriminate success].
    destruct (map_option_out choices) as [tail|] eqn:rest; [|discriminate success].
    destruct k as [|k]; cbn in lookup.
    + injection lookup as <-. exists value. reflexivity.
    + exact (IH tail eq_refl k selected lookup).
Qed.

Lemma comparison_wf_fixpoint_selected_checks {defs idx decl mind} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  check_one_fix decl = Some mind ->
  check_recursivity_kind (lookup_env Σ) mind Finite = true ×
  check_no_projections (lookup_env Σ) mind = true.
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andP => [_ guarded] selected checked.
  destruct (map_option_out (map check_one_fix defs)) as [checks|] eqn:valid;
    [|discriminate guarded].
  destruct checks as [|first rest]; [discriminate guarded|].
  move/andP: guarded => [/andP [same finite] nonrecord].
  assert (lookup : nth_error (map check_one_fix defs) idx = Some (check_one_fix decl)).
  { now rw nth_error_map selected. }
  destruct (All2_nth_error_Some idx _ (map_option_Some _ _ _ valid) lookup)
    as [chosen [position value]].
  rw checked in value. injection value as <-.
  assert (first = mind) as ->.
  { destruct idx as [|idx]; cbn in position; [now injection position|].
    pose proof (forallb_nth_error _ _ idx same) as agrees.
    rw position in agrees. cbn in agrees. now apply ReflectEq.eqb_eq. }
  split; assumption.
Qed.

Lemma comparison_check_one_fix_domain {decl argument ind u params} :
  nth_error (List.rev (smash_context [] (decompose_prod_assum [] decl.(dtype)).1))
    decl.(rarg) = Some argument ->
  argument.(decl_type) = tInd ind u params ->
  check_one_fix decl = Some ind.(inductive_mind).
Proof.
  intros lookup domain. destruct decl as [name ty body recursive sort].
  cbn [check_one_fix].
  destruct (decompose_prod_assum [] ty) as [ctx result] eqn:telescope.
  cbn in lookup. rw telescope in lookup. cbn in lookup |- *.
  rw lookup domain. destruct ind. reflexivity.
Qed.

Lemma comparison_fixpoint_inductive_checks {ind md id} :
  declared_inductive Σ ind md id ->
  check_recursivity_kind (lookup_env Σ) ind.(inductive_mind) Finite = true ->
  check_no_projections (lookup_env Σ) ind.(inductive_mind) = true ->
  md.(ind_finite) = Finite × eta_record id = false ×
  is_allowed_elimination id.(ind_kelim) sSProp = true.
Proof.
  intros declared finite nonrecord.
  unshelve eapply declared_inductive_to_gen in declared; tea.
  destruct declared as [lookup body].
  unfold check_recursivity_kind in finite. rw lookup in finite.
  move/andP: finite => [kind completed].
  apply ReflectEq.eqb_eq in kind.
  unfold check_no_projections in nonrecord. rw lookup in nonrecord.
  pose proof (forallb_nth_error _ _ ind.(inductive_ind) completed) as elimination.
  rw body in elimination. cbn in elimination.
  pose proof (forallb_nth_error _ _ ind.(inductive_ind) nonrecord) as noEta.
  rw body in noEta. cbn in noEta. apply negb_true_iff in noEta.
  repeat split; assumption.
Qed.

(** The guard checker selects an assumption with a syntactic inductive type
    in the smashed declared telescope. Its annotations need no recovery. *)
Lemma comparison_wf_fixpoint_domain {defs idx decl} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  ∑ argument ind u params,
    nth_error (List.rev (smash_context [] (decompose_prod_assum [] decl.(dtype)).1))
      decl.(rarg) = Some argument ×
    argument.(decl_type) = tInd ind u params.
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andP => [_ guarded] selected.
  destruct (map_option_out (map check_one_fix defs)) as [checks|] eqn:checksValid;
    [|discriminate guarded].
  assert (lookup : nth_error (map check_one_fix defs) idx = Some (check_one_fix decl)).
  { now rw nth_error_map selected. }
  destruct (comparison_map_option_out_member _ _ checksValid _ _ lookup) as [mind checked].
  destruct decl as [name ty body recursive sort].
  cbn [check_one_fix] in checked. cbn.
  destruct (decompose_prod_assum [] ty) as [ctx result] eqn:telescope.
  cbn in checked |- *.
  destruct (nth_error (List.rev (smash_context [] ctx)) recursive)
    as [argument|] eqn:domain; [|discriminate checked].
  destruct argument.(decl_type) eqn:inductive;
    cbn [destInd] in checked; try discriminate checked.
  exists argument, ind, ui, args. split; [reflexivity|exact inductive].
Qed.

(** The guard's lookup and the application lookup select the same domain
    after products are instantiated and local definitions are unfolded. *)
Theorem comparison_wf_fixpoint_argument_path {defs idx decl args selected} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  nth_error args decl.(rarg) = Some selected ->
  ∑ ind u params, instantiated_telescope_argument decl.(dtype) args decl.(rarg)
    selected (tInd ind u params) ×
    check_recursivity_kind (lookup_env Σ) ind.(inductive_mind) Finite = true ×
    check_no_projections (lookup_env Σ) ind.(inductive_mind) = true.
Proof.
  intros guarded definition argument.
  destruct (comparison_wf_fixpoint_domain guarded definition)
    as [domain [ind [u [params [lookup inductive]]]]].
  assert (substituted : subst [] decl.(rarg) domain.(decl_type) = tInd ind u params).
  { now rw subst_empty inductive. }
  destruct (comparison_smashed_telescope_inductive decl.(dtype) [] args decl.(rarg)
    selected domain ind u params lookup argument substituted) as [actual path].
  rw subst_empty in path.
  pose proof (comparison_check_one_fix_domain lookup inductive) as checked.
  destruct (comparison_wf_fixpoint_selected_checks guarded definition checked)
    as [finite nonrecord].
  exists ind, u, actual. exact (path, (finite, nonrecord)).
Qed.

(** A certified application supplies typing for the recursive argument at
    the guard's declared inductive domain, regardless of its stored domain. *)
Theorem comparison_wf_fixpoint_argument_typing {defs idx decl Γ args selected n B} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  nth_error args decl.(rarg) = Some selected ->
  deep_spine Σ Γ (tFix defs idx) decl.(dtype) args n B ->
  ∑ ind u params, typing Σ Γ selected.(aa_arg) (tInd ind u params) ×
    check_recursivity_kind (lookup_env Σ) ind.(inductive_mind) Finite = true ×
    check_no_projections (lookup_env Σ) ind.(inductive_mind) = true.
Proof.
  intros guarded definition argument spine.
  destruct (comparison_wf_fixpoint_argument_path guarded definition argument)
    as [ind [u [params [path [finite nonrecord]]]]].
  exists ind, u, params.
  exact (comparison_spine_declared_argument path _ _ _ _ spine, (finite, nonrecord)).
Qed.

(** The guard's two forms are strict children of the case form. Comparing
    each with its target-context normalization preserves a negative test. *)
Theorem irrelevant_case_whne_bridge
    {bound Γ Δ ci p c brs nl nr}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  type_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_form_eqb Σ nl nr = false -> nf_size nl < bound -> nf_size nr < bound ->
  whne Σ Δ (tCase ci p c brs).
Proof.
  intros types bridge wfΔ left right unequal smallerLeft smallerRight.
  pose (d' := irrelevant_case_data_bridge bridge wfΔ d).
  destruct (comparison_type_normalization (ic_left_typing d')) as [ml left'].
  destruct (comparison_type_normalization (ic_right_typing d')) as [mr right'].
  pose proof (normal_ctx_bridge_same_extension
    (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1
    bridge (ic_context_wf d')) as extended.
  assert (leftEqual : normal_form_eqb Σ nl ml = true).
  { eapply types; [exact smallerLeft|exact extended|exact left|exact left'|].
    apply cumul_spec_refl. exact (ic_left_typing d). }
  assert (rightEqual : normal_form_eqb Σ nr mr = true).
  { eapply types; [exact smallerRight|exact extended|exact right|exact right'|].
    apply cumul_spec_refl. exact (ic_right_typing d). }
  eapply (dn_whne_case_irrel Σ Δ ci p c brs d' ml mr);
    [exact left'|exact right'|].
  rw -(normal_form_eqb_compat Σ nl ml nr mr leftEqual rightEqual).
  exact unequal.
Qed.

Lemma normal_ctx_bridge_declarative_agreement {Γ Δ t u} :
  normal_ctx_bridge Σ Γ Δ -> declarative_neutral_agree Σ Δ t u ->
  declarative_neutral_agree Σ Γ t u.
Proof.
  intros bridge agreement.
  induction agreement as [i|c u u' instances|
    na na' sa sa' sb sb' A A' B B' f g a b binders domainSort codomainSort
      domains codomains functions arguments headAgreement IH|
    ci p p' c c' brs brs' typs indices md id declared sorts predicate scrutinee branches|
    p u u' args args' s s' c c' md id cd pd declared sorts instances parameters
      scrutinees headAgreement IH|
    defs defs' idx blocks|defs defs' idx blocks].
  - constructor.
  - constructor. assumption.
  - eapply dna_app; try eassumption.
    + exact (normal_ctx_bridge_cumul wfΣ bridge domains).
    + change (cumulSpec0 typing Σ (Γ ,,, [vass na sa A]) Conv B B' (tSort sb)).
      exact (normal_ctx_bridge_cumul_app (Θ := [vass na sa A]) bridge codomains).
    + exact (normal_ctx_bridge_cumul wfΣ bridge functions).
    + exact (normal_ctx_bridge_cumul wfΣ bridge arguments).
  - eapply dna_case; try eassumption.
    + destruct predicate as [parameters [instances [contexts returns]]].
      split.
      * eapply cumul_ctx_inst_impl; [exact parameters|].
        intros x y T comparison. exact (normal_ctx_bridge_cumul wfΣ bridge comparison).
      * exact (instances, (contexts, normal_ctx_bridge_cumul_app bridge returns)).
    + exact (normal_ctx_bridge_cumul wfΣ bridge scrutinee).
    + eapply All3_impl; [exact branches|].
      intros br br' T [contexts bodies].
      exact (contexts, normal_ctx_bridge_cumul_app bridge bodies).
  - eapply dna_proj; try eassumption.
    + eapply cumul_ctx_inst_impl; [exact parameters|].
      intros x y T comparison. exact (normal_ctx_bridge_cumul wfΣ bridge comparison).
    + exact (normal_ctx_bridge_cumul wfΣ bridge scrutinees).
  - apply dna_fix. eapply All2_impl; [exact blocks|].
    intros d d' [types [bodies rest]].
    exact (normal_ctx_bridge_cumul wfΣ bridge types,
      (normal_ctx_bridge_cumul_app bridge bodies, rest)).
  - apply dna_cofix. eapply All2_impl; [exact blocks|].
    intros d d' [types [bodies rest]].
    exact (normal_ctx_bridge_cumul wfΣ bridge types,
      (normal_ctx_bridge_cumul_app bridge bodies, rest)).
Qed.

(** These neutral spines have no reduction guards. Their domains, arguments,
    and projection parameters may have arbitrary normal forms. *)
Inductive unguarded_neutral_form : normal_form -> Type :=
| unf_rel i : unguarded_neutral_form (nfRel i)
| unf_const c u : unguarded_neutral_form (nfConst c (normal_instance u))
| unf_app r sa sb nf nA nB na :
    unguarded_neutral_form nf ->
    unguarded_neutral_form (nfApp r sa sb nf nA nB na)
| unf_proj p u pars s nc :
    unguarded_neutral_form nc ->
    unguarded_neutral_form (nfProj p u pars s nc).
Derive Signature for unguarded_neutral_form.

Lemma unguarded_neutral_not_fix {n} :
  unguarded_neutral_form n ->
  forall Γ t A s, deep_neutral Σ Γ t n A s -> isFixApp t = false.
Proof.
  intro shape. induction shape;
    intros Γ t A sort cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-.
    reflexivity.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-.
    reflexivity.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na0 & X & Y & f & a & S0 & Tf & node & relevance & binder
        & function & headCert & domain & codomain & argument).
    subst t. unfold isFixApp, PCUICAstUtils.head, decompose_app.
    cbn [decompose_app_rec]. rw fst_decompose_app_rec.
    eapply IHshape. exact headCert.
  - destruct (normal_derivation_neutral_proj_inv cert)
      as (u0 & params & c & md & id & cd & pd & sr & nI & nfield & Tc & src
        & node & instance & declared & npars & recordType & parameters
        & scrutineeType & scrutinee & fieldType & fieldSort).
    subst t. reflexivity.
Qed.

Lemma unguarded_neutral_whne_bridge {n} :
  unguarded_neutral_form n ->
  forall Γ Δ t A s, normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s -> whne Σ Δ t.
Proof.
  intro shape. induction shape; intros Γ Δ t A sort bridge cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-.
    pose proof (normal_derivation_neutral_whne wfΣ cert) as opaque.
    unfold whne in opaque. depelim opaque.
    { apply dn_whne_rel. exact (normal_ctx_bridge_assumption bridge e). }
    all: match goal with H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-.
    pose proof (normal_derivation_neutral_whne wfΣ cert) as opaque.
    unfold whne in opaque. depelim opaque.
    { eapply dn_whne_const; eassumption. }
    all: match goal with H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na0 & X & Y & f & a & S0 & Tf & node & relevance & binder
        & function & headCert & domain & codomain & argument).
    subst t. eapply dn_whne_app.
    + eapply IHshape; [exact bridge|exact headCert].
    + exact (unguarded_neutral_not_fix shape _ _ _ _ headCert).
  - destruct (normal_derivation_neutral_proj_inv cert)
      as (u0 & params & c & md & id & cd & pd & sr & nI & nfield & Tc & src
        & node & instance & declared & npars & recordType & parameters
        & scrutineeType & scrutinee & fieldType & fieldSort).
    subst t. apply dn_whne_proj.
    eapply IHshape; [exact bridge|exact scrutinee].
Qed.

(** These spines retain opacity in the target context. Head injectivity
    there supplies agreement, which transports back to the source context. *)
Theorem unguarded_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ A B n m s s' R} :
  neutral_comparison_below Σ (S bound) -> unguarded_neutral_form n ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros neutrals shape bridge left right converted smaller.
  assert (neutralForm : neutral_nf n = true) by (destruct shape; reflexivity).
  destruct (deep_type_reduction_certificate Σ Γ A n s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
    as headConverted.
  destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
    as [sn [U [leftNeutral sortEq]]].
  pose proof (unguarded_neutral_whne_bridge shape _ _ _ _ _ bridge leftNeutral)
    as leftWhneΔ.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ headConverted)
    as headConvertedΔ.
  pose proof (injective Δ Conv A0 B0 s s' s
    (dn_whnf_ne Σ Δ A0 leftWhneΔ) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
      (normal_derivation_type_sorting Σ _ headLeft))
    (normal_derivation_type_sorting Σ _ headRight) headConvertedΔ) as agreement.
  depelim agreement.
  - exfalso. exact (deep_whne_not_sort Σ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhneΔ).
  - pose proof (declarative_neutral_injectivity heads Δ A0 B0 (tSort s)
      (dpt_sort Σ Δ s) leftWhneΔ w0 headConvertedΔ) as agreementΔ.
    destruct (deep_type_whnf_whne_certificate w0 headRight)
      as [sm [V rightNeutral]].
    eapply neutrals.
    + lia.
    + exact bridge.
    + exact leftNeutral.
    + exact rightNeutral.
    + exact (normal_ctx_bridge_declarative_agreement bridge agreementΔ).
Qed.

Lemma comparison_typed_ind_declared {Γ i u params T} :
  typing Σ Γ (tInd i u params) T ->
  ∑ md id, declared_inductive Σ i md id.
Proof.
  intro typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal typed)
    as [A [head [principal chain]]].
  depelim head. exists mdecl, idecl. exact d.
Qed.

Lemma comparison_whne_red_identity {Γ t t'} :
  whne Σ Γ t -> whred Σ Γ t t' -> t' = t.
Proof.
  intros neutral reduced.
  unfold whred in reduced. depelim reduced; [reflexivity|].
  exfalso. exact (deep_whnf_nostep wfΣ normalizes injective
    (dn_whnf_ne Σ Γ t neutral) reduced1).
Qed.

Lemma comparison_assigned_inductive_head {Γ t A s i u params} :
  typing Σ Γ t A -> typing Σ Γ t (tInd i u params) ->
  typing Σ Γ A (tSort s) -> whnf Σ Γ A ->
  ∑ u' params', A = tInd i u' params'.
Proof.
  intros assigned inductive sorted head.
  destruct (annotated_typing_boundary inductive) as [r sortInd].
  pose proof (typing_unique wfΣ Γ t _ _ inductive assigned) as chain.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
    wfΣ chain sortInd) as converted.
  destruct (property1_ind_left injective Γ Conv i u params A r s r
    (dn_whnf_ind Σ Γ i u params) head sortInd sorted converted)
    as [u' [params' [md [id [same rest]]]]].
  exists u', params'. exact same.
Qed.

Lemma comparison_relevant_ind_normal_sort {Γ t A n nA s i u params md id} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ t (tInd i u params) -> deep_normal Σ Γ t n A nA s ->
  Sort.is_sprop s = false.
Proof.
  intros declared relevant typed normal.
  destruct (annotated_typing_boundary typed) as [r sorted].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant
    wfΣ declared relevant sorted) as [r' [sorted' relevance]].
  pose proof (chain_sort_indices wfΣ normalizes injective
    (typing_unique wfΣ Γ t _ _ typed (deep_normal_soundness Σ _ _ _ _ _ _ normal))
    sorted' (deep_type_has_type Σ _ _ _ _ (deep_normal_boundary Σ _ _ _ _ _ _ normal)))
    as sorts.
  pose proof (compare_sort_relevance Conv _ _ sorts) as agrees.
  destruct s; cbn in agrees |- *; try reflexivity. cbn [relevance_of_family] in agrees. congruence.
Qed.
(** A stuck argument at a relevant nonrecord inductive retains its weak head.
    Normalizations at other assigned types are tracked by the same induction. *)
Definition inductive_argument_whne_bridge (Γ : context) (t : term) (n : normal_form) : Type :=
  forall bound, type_comparison_below Σ bound ->
  forall Δ, normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  forall i u params md id, declared_inductive Σ i md id ->
  id.(ind_relevance) = Relevant -> eta_record id = false ->
  typing Σ Γ t (tInd i u params) -> whne Σ Γ t -> nf_size n <= bound -> whne Σ Δ t.

Definition neutral_whne_bridge_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall bound, type_comparison_below Σ bound ->
      forall Δ, normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
      nf_size n <= bound -> whne Σ Δ t
  | nj_normal Γ t n A nA s | nj_normal_whnf Γ t n A nA s =>
      inductive_argument_whne_bridge Γ t n
  | nj_spine Γ h T args n A =>
      forall k selected, nth_error args k = Some selected ->
        inductive_argument_whne_bridge Γ selected.(aa_arg) n
  | _ => unit
  end.

(** Guard forms and recursive arguments are smaller than their enclosing
    neutral form. Fixpoint transport reads the declared recursive domain. *)
Theorem certified_neutral_whne_bridge {j} (h : certified_derivation Σ j) :
  neutral_whne_bridge_property j.
Proof.
  induction h; cbn [neutral_whne_bridge_property inductive_argument_whne_bridge] in *;
    try exact tt.
  - intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
    pose proof (comparison_whne_red_identity opaque (deep_red_term_parts h2).1) as <-.
    exact (IHh3 bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller).
  - intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
    pose proof (comparison_relevant_ind_normal_sort declared relevant typed
      (dn_normal_proof Σ Γ t A nA t0 h)) as impossible.
    discriminate impossible.
  - intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
    exfalso. exact (deep_whne_not_sort Σ _ _ opaque).
  - intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
    exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ opaque).
  - intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
    destruct (comparison_assigned_inductive_head t typed t0 (dn_whnf_prod Σ Γ na sA sB A B))
      as [u' [params' impossible]]. discriminate impossible.
  - intros bound types Δ bridge wfΔ j u' params md id declared relevant nonrecord typed opaque smaller.
    exfalso. exact (deep_whne_not_ind Σ _ _ _ _ opaque).
  - intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
    exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.
  - intros bound types Δ bridge wfΔ i u' pars md id declared relevant nonrecord typed opaque smaller.
    destruct (comparison_assigned_inductive_head t0 typed
      (normal_derivation_type_sorting Σ _ h1) (dn_whnf_ind Σ Γ ind u params))
      as [v [params' same]]. noconf same.
    pose proof (proj1 d) as recordDeclared.
    unshelve eapply declared_inductive_to_gen in recordDeclared, declared; tea.
    destruct (declared_inductive_inj recordDeclared declared) as [<- <-].
    congruence.
  - intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
    exfalso. exact (whne_not_mkApps_cofix _ _ _ _ opaque).
  - intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
    exact (IHh2 bound types Δ bridge wfΔ smaller).
  - intros bound types Δ bridge wfΔ smaller.
    eapply (unguarded_neutral_whne_bridge (unf_rel i)); [exact bridge|].
    eapply dn_neutral_rel; eassumption.
  - intros bound types Δ bridge wfΔ smaller.
    eapply (unguarded_neutral_whne_bridge (unf_const c u)); [exact bridge|].
    eapply dn_neutral_const; eassumption.
  - intros bound types Δ bridge wfΔ smaller.
    eapply dn_whne_app; [|eassumption].
    eapply IHh2; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ smaller.
    apply dn_whne_proj.
    eapply IHh4; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ smaller.
    eapply dn_whne_case; [eassumption|eassumption| |].
    + exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t0).
    + eapply IHh7; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ smaller.
    eapply (irrelevant_case_whne_bridge); try eassumption;
      cbn [nf_size] in smaller; lia.
  - intros bound types Δ bridge wfΔ smaller.
    eapply dn_whne_case_empty; try eassumption; try reflexivity.
    exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t0).
  - intros bound types Δ bridge wfΔ smaller.
    depelim h1; try head_absurd.
    + apply (f_equal head) in H.
      rw head_mkApps (head_tapp (mk_app_annot na sA sB A0 B a1) f0) in H.
      unfold isFixApp in e0. rw -H in e0. discriminate e0.
    + apply (f_equal head) in H. rw head_mkApps in H. cbn in H. noconf H.
      unfold unfold_fix in e0. rw e in e0. discriminate e0.
    + apply mkApps_notApp_inj in H as [same argsSame]; [|reflexivity|reflexivity].
      noconf same. subst args0.
      eapply dn_whne_fix_short; eassumption.
    + apply mkApps_notApp_inj in H as [same argsSame]; [|reflexivity|reflexivity].
      noconf same. subst args0.
      assert (narg = decl.(rarg)) as ->.
      { unfold unfold_fix in e0. rw e in e0. congruence. }
      rw nth_error_map in e1.
      destruct (nth_error args decl.(rarg)) as [selected|] eqn:selectedLookup;
        [|discriminate e1]. cbn in e1. noconf e1.
      destruct (comparison_wf_fixpoint_argument_typing
        i e selectedLookup h3) as [ind [u [params [argTyped [finite nonrecord]]]]].
      destruct (annotated_typing_boundary argTyped) as [argSort argSorted].
      destruct (comparison_typed_ind_declared argSorted) as [md [id declared]].
      destruct (comparison_fixpoint_inductive_checks declared finite nonrecord)
        as [kind [noEta completed]].
      destruct id.(ind_relevance) eqn:relevant.
      * eapply dn_whne_fix_stuck; [exact e0| |].
        -- now rw nth_error_map selectedLookup.
        -- eapply (IHh3 _ _ selectedLookup bound types Δ bridge wfΔ
             ind u params md id declared relevant noEta argTyped h1).
           cbn [nf_size] in smaller. lia.
      * eapply dn_whne_fix_irrel; [exact e0|exact selectedLookup| |].
        -- exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ argTyped).
        -- exact (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_irrelevant
             wfΣ declared relevant (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ argSorted)).
    + apply mkApps_notApp_inj in H as [same argsSame]; [|reflexivity|reflexivity].
      noconf same. subst args0.
      eapply dn_whne_fix_irrel; [exact e0|exact e1| |].
      * exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t1).
      * destruct i0 as [sarg [sorted irrelevant]]. exists sarg.
        exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted, irrelevant).
  - exact IHh1.
  - intros k selected lookup. destruct k; discriminate lookup.
  - intros k selected lookup bound types Δ bridge wfΔ i u params md id declared
      relevant nonrecord typed opaque smaller.
    destruct k as [|k]; cbn in lookup.
    + injection lookup as <-.
      eapply IHh3; try eassumption. cbn [nf_size] in smaller. lia.
    + eapply (IHh4 _ _ lookup); try eassumption. cbn [nf_size] in smaller. lia.
Qed.

(** All neutral heads compare across context bridges, including fixpoints
    and singleton SProp cases. *)
Theorem neutral_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ A B n m s s' R} :
  type_comparison_below Σ bound -> neutral_comparison_below Σ (S bound) ->
  neutral_nf n = true ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types neutrals neutralForm bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A n s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
    as headConverted.
  destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
    as [sn [U [leftNeutral sortEq]]].
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  pose proof (certified_neutral_whne_bridge leftNeutral bound types Δ bridge wfΔ smaller)
    as leftWhneΔ.
  pose proof (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ headConverted)
    as headConvertedΔ.
  pose proof (injective Δ Conv A0 B0 s s' s
    (dn_whnf_ne Σ Δ A0 leftWhneΔ) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
      (normal_derivation_type_sorting Σ _ headLeft))
    (normal_derivation_type_sorting Σ _ headRight) headConvertedΔ) as agreement.
  depelim agreement.
  - exfalso. exact (deep_whne_not_sort Σ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhneΔ).
  - pose proof (declarative_neutral_injectivity heads Δ A0 B0 (tSort s)
      (dpt_sort Σ Δ s) leftWhneΔ w0 headConvertedΔ) as agreementΔ.
    destruct (deep_type_whnf_whne_certificate w0 headRight)
      as [sm [V rightNeutral]].
    eapply neutrals.
    + lia.
    + exact bridge.
    + exact leftNeutral.
    + exact rightNeutral.
    + exact (normal_ctx_bridge_declarative_agreement bridge agreementΔ).
Qed.

Definition neutral_comparison_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall bound,
        type_comparison_below Σ bound -> term_comparison_below Σ bound ->
        neutral_comparison_below Σ bound ->
        forall Δ u m B s', normal_ctx_bridge Σ Γ Δ ->
          declarative_neutral_agree Σ Γ t u -> deep_neutral Σ Δ u m B s' ->
          nf_size n <= bound -> normal_form_eqb Σ n m = true
  | _ => unit
  end.

(** A change of inferred type retains its term form and uses the certificate
    induction hypothesis at the same size. Other neutral nodes use their
    component comparison steps. *)
Theorem certified_neutral_comparison_step {j}
    (h : certified_derivation Σ j) : neutral_comparison_step_property j.
Proof.
  induction h; cbn [neutral_comparison_step_property] in *; try exact tt.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    pose proof (declarative_neutral_rel_left agreement) as ->.
    rw (normal_derivation_neutral_rel_form _ right).
    apply normal_form_eqb_refl.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    destruct (declarative_neutral_const_left agreement) as [u' [-> instances]].
    rw (normal_derivation_neutral_const_form _ right).
    cbn [normal_form_eqb]. rw eqb_refl.
    now apply normal_instance_eqb_spec.
  - intros bound types terms neutrals Δ u m B' s' bridge agreement right smaller.
    eapply (neutral_app_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_app; eassumption.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    eapply (neutral_proj_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_proj; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    eapply dn_neutral_case; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    + exact (ic_declared d).
    + eapply dn_neutral_case_irrel; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    eapply dn_neutral_case_empty; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_fix_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_fix; eassumption.
  - exact IHh1.
Qed.

(** Recursive neutral comparison follows from type and term comparison at
    smaller sizes. No independent neutral comparison hypothesis is needed. *)
Theorem neutral_comparison_below_of_type_term bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ bound.
Proof.
  induction bound as [bound IH] using lt_wf_rect.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  pose proof (type_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) types)
    as childTypes.
  pose proof (term_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) terms)
    as childTerms.
  pose proof (IH (nf_size n) smaller childTypes childTerms) as childNeutrals.
  exact (certified_neutral_comparison_step left (nf_size n)
    childTypes childTerms childNeutrals Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** Neutral comparison at the next size is available before type and term
    comparison at that size, since its children are strictly smaller. *)
Theorem neutral_comparison_below_successor bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound).
Proof.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  exact (certified_neutral_comparison_step left bound types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right ltac:(lia)).
Qed.

Theorem type_comparison_below_successor
    (heads : DeclarativeNeutralInjectivity Σ) bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) -> type_comparison_below Σ (S bound).
Proof.
  intros types terms neutrals n smaller Γ Δ A B m s s' R
    bridge left right converted.
  destruct (certified_type_shape left) as [canonical|neutralForm].
  - eapply canonical_type_comparison_step; try eassumption. lia.
  - eapply (neutral_type_comparison_step heads); try eassumption. lia.
Qed.

(** At each size, neutrals are proved first, then types, then terms. Only
    the general term successor remains as a local proof obligation. *)
Theorem joint_comparison_induction
    (heads : DeclarativeNeutralInjectivity Σ)
    (termStep : forall bound,
      type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> term_comparison_below Σ (S bound)) :
  forall bound, type_comparison_below Σ bound ×
    term_comparison_below Σ bound × neutral_comparison_below Σ bound.
Proof.
  intro bound. induction bound as [|bound [types [terms neutrals]]].
  - split; [intros n smaller; lia|].
    split; intros n smaller; lia.
  - pose proof (neutral_comparison_below_successor bound types terms) as nextNeutrals.
    pose proof (type_comparison_below_successor heads bound types terms nextNeutrals) as nextTypes.
    exact (nextTypes, (termStep bound nextTypes terms nextNeutrals, nextNeutrals)).
Qed.

Theorem neutral_declarative_comparison_from_children
    {Γ Δ t u n m A B s s'} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  normal_ctx_bridge Σ Γ Δ -> declarative_neutral_agree Σ Γ t u ->
  deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms bridge agreement left right.
  exact (certified_neutral_comparison_step left (nf_size n) types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** At a universe, declarative injectivity supplies source agreement. Only
    the type and term children remain for the joint induction to compare. *)
Theorem neutral_universe_comparison_from_children
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ x y r n m Tx Ty sx sy} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y (tSort r) ->
  deep_neutral Σ Γ x n Tx sx -> deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutral neutral' converted left right.
  pose proof (declarative_neutral_injectivity heads Γ x y (tSort r)
    (dpt_sort Σ Γ r) neutral neutral' converted) as agreement.
  eapply neutral_declarative_comparison_from_children;
    [exact types|exact terms| |exact agreement|exact left|exact right].
  exact (normal_ctx_bridge_refl (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1)).
Qed.

(** Completing the term successor proof discharges the public certified
    application contract through the joint induction. *)
Theorem joint_steps_certified_neutral_app
    (heads : DeclarativeNeutralInjectivity Σ)
    (termStep : forall bound,
      type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> term_comparison_below Σ (S bound)) :
  CertifiedNeutralAppComparison Σ.
Proof.
  intros Γ x y r n m Tx Ty sx sy app app' neutral neutral' converted
    left right relevant relevant'.
  destruct (joint_comparison_induction heads termStep (nf_size n))
    as [types [terms neutrals]].
  exact (neutral_universe_comparison_from_children heads types terms
    neutral neutral' converted left right).
Qed.

End ComparisonInduction.
