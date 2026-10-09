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
  PCUICSubslet PCUICLiftSubst PCUICAnnotatedSpine.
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

(** Follow the neutral head and relevant case scrutinees. Proof scrutinees
    are erased, so their internal fixpoints do not affect opacity. *)
Fixpoint neutral_head_without_fix (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ => true
  | nfApp _ _ _ f _ _ _ => neutral_head_without_fix f
  | nfProj _ _ _ _ c => neutral_head_without_fix c
  | nfCase _ _ _ _ _ _ _ _ _ c _ =>
      if neutral_nf c then neutral_head_without_fix c else true
  | _ => false
  end.

Definition neutral_whne_bridge_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall bound, type_comparison_below Σ bound ->
      forall Δ, normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
      neutral_head_without_fix n = true -> nf_size n <= bound -> whne Σ Δ t
  | _ => unit
  end.

(** Every case rule preserves opacity across the bridge. A stuck singleton
    case uses only the comparisons of its smaller guard forms. *)
Theorem certified_neutral_whne_bridge {j} (h : certified_derivation Σ j) :
  neutral_whne_bridge_property j.
Proof.
  induction h; cbn [neutral_whne_bridge_property] in *; try exact tt.
  - intros bound types Δ bridge wfΔ shape smaller.
    eapply (unguarded_neutral_whne_bridge (unf_rel i)); [exact bridge|].
    eapply dn_neutral_rel; eassumption.
  - intros bound types Δ bridge wfΔ shape smaller.
    eapply (unguarded_neutral_whne_bridge (unf_const c u)); [exact bridge|].
    eapply dn_neutral_const; eassumption.
  - intros bound types Δ bridge wfΔ shape smaller.
    cbn [neutral_head_without_fix] in shape.
    eapply dn_whne_app; [|eassumption].
    eapply IHh2; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ shape smaller.
    cbn [neutral_head_without_fix] in shape.
    apply dn_whne_proj.
    eapply IHh4; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ shape smaller.
    cbn [neutral_head_without_fix] in shape.
    rw (normal_derivation_neutral_nf Σ _ h7) in shape.
    eapply dn_whne_case; [eassumption|eassumption| |].
    + exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t0).
    + eapply IHh7; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ shape smaller.
    eapply irrelevant_case_whne_bridge; try eassumption;
      cbn [nf_size] in smaller; lia.
  - intros bound types Δ bridge wfΔ shape smaller.
    eapply dn_whne_case_empty; try eassumption; try reflexivity.
    exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t0).
  - intros bound types Δ bridge wfΔ shape smaller.
    discriminate shape.
  - exact IHh1.
Qed.

(** Case heads, including singleton SProp guards, now join variables,
    constants, applications and projections in the cross-context type step. *)
Theorem case_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ A B n m s s' R} :
  type_comparison_below Σ bound -> neutral_comparison_below Σ (S bound) ->
  neutral_nf n = true -> neutral_head_without_fix n = true ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types neutrals neutralForm shape bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A n s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
    as headConverted.
  destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
    as [sn [U [leftNeutral sortEq]]].
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  pose proof (certified_neutral_whne_bridge leftNeutral bound types Δ bridge wfΔ shape smaller)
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

(** Only type forms whose neutral head is rooted at a fixpoint remain in
    the type successor. Other heads use the proved type comparison steps. *)
Definition fix_head_type_comparison_below (bound : nat) : Type :=
  forall n, nf_size n < bound -> neutral_nf n = true ->
    neutral_head_without_fix n = false ->
    forall Γ Δ A B m s s' R,
      normal_ctx_bridge Σ Γ Δ ->
      deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
      cumulSpec0 typing Σ Γ Conv A B (tSort R) -> normal_form_eqb Σ n m = true.

Theorem type_comparison_below_successor
    (heads : DeclarativeNeutralInjectivity Σ) bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) ->
  fix_head_type_comparison_below (S bound) -> type_comparison_below Σ (S bound).
Proof.
  intros types terms neutrals fixTypes n smaller Γ Δ A B m s s' R
    bridge left right converted.
  destruct (certified_type_shape left) as [canonical|neutralForm].
  - eapply canonical_type_comparison_step; try eassumption. lia.
  - destruct (neutral_head_without_fix n) eqn:shape.
    + eapply (case_type_comparison_step heads); try eassumption. lia.
    + exact (fixTypes n smaller neutralForm shape Γ Δ A B m s s' R
        bridge left right converted).
Qed.

(** At each size, neutrals are proved first, then types, then terms. The
    pending type argument is restricted to fixpoint heads. *)
Theorem joint_comparison_induction
    (heads : DeclarativeNeutralInjectivity Σ)
    (fixTypeStep : forall bound,
      type_comparison_below Σ bound -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> fix_head_type_comparison_below (S bound))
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
    pose proof (type_comparison_below_successor heads bound types terms nextNeutrals
      (fixTypeStep bound types terms nextNeutrals)) as nextTypes.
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

(** Completing the two successor proofs discharges the public certified
    application contract through the joint induction. *)
Theorem joint_steps_certified_neutral_app
    (heads : DeclarativeNeutralInjectivity Σ)
    (fixTypeStep : forall bound,
      type_comparison_below Σ bound -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> fix_head_type_comparison_below (S bound))
    (termStep : forall bound,
      type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> term_comparison_below Σ (S bound)) :
  CertifiedNeutralAppComparison Σ.
Proof.
  intros Γ x y r n m Tx Ty sx sy app app' neutral neutral' converted
    left right relevant relevant'.
  destruct (joint_comparison_induction heads fixTypeStep termStep (nf_size n))
    as [types [terms neutrals]].
  exact (neutral_universe_comparison_from_children heads types terms
    neutral neutral' converted left right).
Qed.

End ComparisonInduction.
