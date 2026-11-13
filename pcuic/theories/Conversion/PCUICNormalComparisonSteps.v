(* Distributed under the terms of the MIT license. *)
(** Comparison steps for types, proofs, functions, constructors, neutral
    applications, recursive blocks, contexts, and cases. The parent size may
    equal the induction bound; child comparison hypotheses apply only at
    strictly smaller sizes. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICAlphaAdmissible
  PCUICCumulativitySpec PCUICLiftSubst PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICWeakeningTyp PCUICClosedTyp PCUICWfUniverses PCUICSigmaCalculus PCUICGlobalEnv PCUICContextConversionTyp PCUICCases PCUICCtxInst PCUICRenameTyp
  PCUICAnnotatedSpine PCUICCaseInstantiation PCUICBranchInstantiation PCUICSubstitution PCUICClosed
  PCUICContextSubst PCUICSubstCongr PCUICSubslet PCUICInstDef PCUICWeakeningEnvTyp PCUICConversionChain PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalSoundVariance PCUICNormalRenaming PCUICNormalFormEquality
  PCUICNormalComplete PCUICNormalInjectivity PCUICNormalStructuralComplete
  PCUICNormalReductionComplete PCUICNormalValueInjectivity PCUICConstructorObserver PCUICAlphaCase PCUICChainCollapse PCUICIndMovable
  PCUICErasedEntryChain PCUICErasedRaise PCUICTowerNormal PCUICErasedMovable PCUICProductChains.
From MetaRocq.PCUIC Require PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC.Conversion Require PCUICQuotReductRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool Lia.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition type_comparison_below {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ A B m s s' R,
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    convSpec0 typing Σ Γ  A B (tSort R) ->
    normal_form_eqb Σ n m = true.

Definition term_comparison_below {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
    convSpec0 typing Σ Γ  t u T ->
    normal_form_eqb Σ n m = true.

Definition neutral_comparison_below {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ t u A B m s s',
    normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
    declarative_neutral_agree Σ Γ t u ->
    normal_form_eqb Σ n m = true.

(** Completeness of the lift erasing comparison of types: chain related
    types, each certified at its own sort, compare equal up to lifts with the
    carried sorts. *)
Definition el_comparison_below {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ A B m s s',
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    Chain Σ Γ A B ->
    normal_type_el_eqb Σ s n s' m = true.

Definition spine_entry_declarative_agreement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) (a b : app_annot) : Type :=
  eq_binder_annot a.(aa_name) b.(aa_name) ×
  (* The domain and codomain sorts agree by relevance only and the domains
     and codomains are related by chains, as in [dna_app] (TO_REVIEW 1.12,
     notes 21 and 37). *)
  (relevance_of_sort a.(aa_sdom) = relevance_of_sort b.(aa_sdom)) ×
  (relevance_of_sort a.(aa_scod) = relevance_of_sort b.(aa_scod)) ×
  Chain Σ Γ a.(aa_dom) b.(aa_dom) ×
  Chain Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) a.(aa_cod) b.(aa_cod) ×
  (∑ T, convSpec0 typing Σ Γ  a.(aa_arg) b.(aa_arg) T).


(** Decomposing source agreement retains conversions of the annotations in
    each application, as well as agreement of the unapplied heads. *)
Lemma declarative_agreement_decompose_app_rec {cf : checker_flags} {gc : GuardChecker} {Σ Γ t u} :
  declarative_neutral_agree Σ Γ t u ->
  forall args args', All2 (spine_entry_declarative_agreement Σ Γ) args args' ->
    declarative_neutral_agree Σ Γ
      (decompose_app_rec t args).1 (decompose_app_rec u args').1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app_rec t args).2 (decompose_app_rec u args').2.
Proof.
  intro agreement. induction agreement; intros tail tail' tails; cbn;
    try solve [split; [econstructor; eassumption|exact tails]].
  apply IHagreement. constructor; [|exact tails].
  unfold spine_entry_declarative_agreement. cbn.
  repeat split; try assumption. eexists; eassumption.
Qed.

Lemma observer_app_spine_arguments tel s T σ args :
  context_assumptions tel = #|args| ->
  map aa_arg (app_spine_tel tel s T σ args) = args.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in σ, args |- *; cbn.
  - destruct args; [reflexivity|discriminate].
  - intro count. now apply ih.
  - destruct args as [|a args]; [discriminate|].
    intro count. cbn in count. cbn. f_equal. apply ih. lia.
Qed.

(** A neutral head that is not a quotient constant stays neutral under any
    arguments; a quotient eliminator would reduce at its matched argument. *)
Lemma observer_whne_mkApps {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ f} :
  whne Σ Γ f -> isFixApp f = false -> quot_kind_of Σ (head f) = None ->
  forall args, whne Σ Γ (mkApps f args).
Proof.
  intros neutral ordinary plain args. induction args using rev_ind.
  - exact neutral.
  - rw mkApps_app. destruct x as [na sa sb A B a]. cbn.
    apply dn_whne_app; [exact IHargs| |].
    + unfold isFixApp in ordinary |- *. now rw head_mkApps.
    + unfold quot_eliminator_headb. pose proof (head_mkApps f args) as hd.
      unfold head in hd. destruct (decompose_app (mkApps f args)) as [h l].
      cbn in hd. subst h. rw plain. reflexivity.
Qed.

Lemma observer_declarative_spine_arguments {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ f g args args'} :
  isApp f = false -> isApp g = false ->
  declarative_neutral_agree Σ Γ (mkApps f args) (mkApps g args') ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (map aa_arg args) (map aa_arg args').
Proof.
  intros head head' agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] [] All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ (decompose_app (mkApps f args)).1
    (decompose_app (mkApps g args')).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps f args)).2 (decompose_app (mkApps g args')).2) in decomposed.
  rw (decompose_app_mkApps f args ltac:(now rw head))
    (decompose_app_mkApps g args' ltac:(now rw head')) in decomposed.
  apply All2_map. eapply All2_impl; [exact decomposed.2|].
  intros a b agreementEntry. exact agreementEntry.2.2.2.2.2.
Qed.

Lemma declarative_fix_spine_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ defs defs' idx args args'} :
  declarative_neutral_agree Σ Γ
    (mkApps (tFix defs idx) args) (mkApps (tFix defs' idx) args') ->
  chain_mfixpoint Σ Γ defs defs' ×
  All2 (spine_entry_declarative_agreement Σ Γ) args args'.
Proof.
  intro agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] []
    All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ
    (decompose_app (mkApps (tFix defs idx) args)).1
    (decompose_app (mkApps (tFix defs' idx) args')).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps (tFix defs idx) args)).2
      (decompose_app (mkApps (tFix defs' idx) args')).2) in decomposed.
  rw !decompose_app_mkApps in decomposed; try reflexivity.
  destruct decomposed as [heads spines]. cbn in heads, spines.
  destruct (declarative_neutral_fix_left heads) as (mf & node & blocks).
  noconf node. exact (blocks, spines).
Qed.

Lemma declarative_fix_spine_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ defs idx args u} :
  declarative_neutral_agree Σ Γ (mkApps (tFix defs idx) args) u ->
  ∑ defs' args', u = mkApps (tFix defs' idx) args' ×
    chain_mfixpoint Σ Γ defs defs' ×
    All2 (spine_entry_declarative_agreement Σ Γ) args args'.
Proof.
  intro agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] []
    All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ
    (decompose_app (mkApps (tFix defs idx) args)).1 (decompose_app u).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps (tFix defs idx) args)).2 (decompose_app u).2)
    in decomposed.
  rw (decompose_app_mkApps (tFix defs idx) args eq_refl) in decomposed.
  destruct decomposed as [heads spines]. cbn in heads, spines.
  destruct (declarative_neutral_fix_left heads) as (defs' & node & blocks).
  exists defs', (decompose_app u).2. split; [|exact (blocks, spines)].
  pose proof (mkApps_decompose_app u) as shape.
  now rw node in shape.
Qed.

(** Cofixpoint application agreement exposes the selected definition,
    the recursive block, and every application annotation. *)
Lemma declarative_cofix_spine_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ defs idx args u} :
  declarative_neutral_agree Σ Γ (mkApps (tCoFix defs idx) args) u ->
  ∑ defs' args', u = mkApps (tCoFix defs' idx) args' ×
    chain_mfixpoint Σ Γ defs defs' ×
    All2 (spine_entry_declarative_agreement Σ Γ) args args'.
Proof.
  intro agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] []
    All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ
    (decompose_app (mkApps (tCoFix defs idx) args)).1 (decompose_app u).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps (tCoFix defs idx) args)).2 (decompose_app u).2)
    in decomposed.
  rw (decompose_app_mkApps (tCoFix defs idx) args eq_refl) in decomposed.
  destruct decomposed as [heads spines]. cbn in heads, spines.
  destruct (declarative_neutral_cofix_left heads) as (defs' & node & blocks).
  exists defs', (decompose_app u).2. split; [|exact (blocks, spines)].
  pose proof (mkApps_decompose_app u) as shape.
  now rw node in shape.
Qed.

(** Declaration conversion in the left ambient context, following each
    telescope from its oldest declaration to its newest declaration. *)
Definition context_declarative_agreement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : context -> context -> Type :=
  All2_fold (fun Θ Θ' => All_decls_alpha  (eq_sort Σ )
    (fun  t u T => convSpec0 typing Σ (Γ ,,, Θ)  t u T)).

Lemma context_declarative_agreement_of_conv_ctx {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ Θ Θ'} :
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
  context_declarative_agreement Σ Γ Θ Θ'.
Proof.
  intro converted.
  pose proof (conv_ctx_undec converted) as plain.
  unfold conv_context in plain.
  destruct (All2_fold_app_inv_l Γ Γ Θ Θ' eq_refl plain) as [_ extension].
  exact extension.
Qed.

Definition branches_declarative_agreement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) ci md p p' :=
  All3 (fun cd br br' =>
    let Θ := case_branch_context ci md p (forget_types br.(bcontext)) cd in
    let Θ' := case_branch_context ci md p' (forget_types br'.(bcontext)) cd in
    conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ×
    (∑ T, convSpec0 typing Σ (Γ ,,, Θ)  br.(bbody) br'.(bbody) T)).

Section RecursiveComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Context conversion follows from the declaration conversions; equality
    of the normalized declaration types is not needed to build this bridge. *)
Theorem declarative_mfix_context_bridge {Γ Δ defs defs'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  wf_local Σ (Δ ,,, fix_context defs') ->
  chain_mfixpoint Σ Γ defs defs' ->
  normal_ctx_bridge Σ (Γ ,,, fix_context defs) (Δ ,,, fix_context defs').
Proof.
  intros bridge wfLeft wfRight agreement.
  eapply normal_ctx_bridge_fix_context_chain;
    [exact wfΣ|exact bridge|exact wfLeft|exact wfRight|].
  eapply All2_impl; [exact agreement|].
  intros d d' entry. exact entry.1.
Qed.

Theorem spine_declarative_comparison_step {k Γ Δ args args' h g T U n m V W} :
  type_comparison_below Σ k -> el_comparison_below Σ k ->
  term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  All2 (spine_entry_declarative_agreement Σ Γ) args args' ->
  deep_spine Σ Γ h T args n V -> deep_spine Σ Δ g U args' m W ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete elComplete termsComplete bridge agreement.
  induction agreement in h, g, T, U, n, m, V, W |- *;
    intros left right smaller.
  - unfold deep_spine in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [names [domSort [codSort [domains [codomains [Q arguments]]]]]].
    unfold deep_spine in left, right. depelim left. depelim right.
    assert (edom : normal_type_el_eqb Σ (aa_sdom x) nA (aa_sdom y) nA0 = true).
    { eapply elComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left1|exact right1|exact domains]. }
    pose proof (normal_ctx_bridge_vass_chain wfΣ bridge
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
      domains) as extended.
    assert (ecod : normal_type_el_eqb Σ (aa_scod x) nB (aa_scod y) nB0 = true).
    { eapply elComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact codomains]. }
    assert (earg : normal_form_eqb Σ narg narg0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left3|exact right3|exact arguments]. }
    pose proof (IHagreement _ _ _ _ _ _ _ _ left7 right7
      ltac:(cbn [nf_size] in smaller; lia)) as erest.
    cbn [normal_form_eqb]. unfold eq_binder_annot in names.
    now rw names domSort codSort !eqb_refl edom ecod earg erest.
Qed.

(** The list walk keeps the same recursive contexts while taking the tail.
    Each declaration type and body is strictly smaller than the block form. *)
Theorem mfix_declarative_comparison_step {k Γ Δ defs defs' n m} :
  el_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  wf_local Σ (Δ ,,, fix_context defs') ->
  chain_mfixpoint Σ Γ defs defs' ->
  deep_mfix Σ Γ (fix_context defs) defs n ->
  deep_mfix Σ Δ (fix_context defs') defs' m ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros elComplete termsComplete bridge wfLeft wfRight agreement.
  pose proof (declarative_mfix_context_bridge bridge wfLeft wfRight agreement) as extended.
  unfold chain_mfixpoint in agreement.
  generalize (fix_context defs) (fix_context defs') extended agreement.
  clear agreement extended wfLeft wfRight.
  intros Ξ Ξ' extended entries.
  induction entries in n, m |- *; intros left right smaller.
  - unfold deep_mfix in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [types [bodies [[args] [[names] [sorts]]]]].
    unfold deep_mfix in left, right. depelim left. depelim right.
    assert (ety : normal_type_el_eqb Σ (dsort x) nty (dsort y) nty0 = true).
    { eapply elComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left1|exact right1|exact types]. }
    assert (ebody : normal_form_eqb Σ nb nb0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact bodies]. }
    pose proof (IHentries _ _ left3 right3
      ltac:(cbn [nf_size] in smaller; lia)) as erest.
    cbn [normal_form_eqb]. unfold eq_binder_annot in names.
    now rw args names sorts !eqb_refl ety ebody erest.
Qed.

(** Bare fixpoints expose a block and an empty spine. Their comparison step
    supports converted declaration types, bodies, and stored sorts. *)
Theorem neutral_bare_fix_comparison_step
    {k Γ Δ defs defs' idx n m A B s s'} :
  el_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  chain_mfixpoint Σ Γ defs defs' ->
  deep_neutral Σ Γ (tFix defs idx) n A s ->
  deep_neutral Σ Δ (tFix defs' idx) m B s' ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros elComplete termsComplete bridge agreement left right smaller.
  destruct (normal_derivation_neutral_fix_form _ left defs idx [] eq_refl)
    as (nds & nargs & shape).
  destruct (normal_derivation_neutral_fix_form _ right defs' idx [] eq_refl)
    as (mds & margs & shape').
  subst n m.
  destruct (normal_derivation_neutral_fix_inv left)
    as (mf & decl & ar & T & node & declared & typed & guard & types & bodies & check & obligations & block & spine).
  destruct (normal_derivation_neutral_fix_inv right)
    as (mf' & decl' & ar' & T' & node' & declared' & typed' & guard' & types' & bodies' & check' & obligations' & block' & spine').
  change (mkApps (tFix defs idx) [] = mkApps (tFix mf idx) ar) in node.
  change (mkApps (tFix defs' idx) [] = mkApps (tFix mf' idx) ar') in node'.
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  unfold deep_spine in spine, spine'. depelim spine. depelim spine'.
  pose proof (wf_local_fix_context (typing_wf_local typed) bodies) as wfLeft.
  pose proof (wf_local_fix_context (typing_wf_local typed') bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step elComplete termsComplete
    bridge wfLeft wfRight agreement block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual.
Qed.

Theorem neutral_bare_fix_comparison_from_injectivity
    (injective : DeclarativeNeutralInjectivity Σ)
    {k Γ defs idx u T n m A B s s'} :
  el_comparison_below Σ k -> term_comparison_below Σ k ->
  declarative_positive_type Σ Γ T ->
  whne Σ Γ (tFix defs idx) -> whne Σ Γ u ->
  convSpec0 typing Σ Γ  (tFix defs idx) u T ->
  deep_neutral Σ Γ (tFix defs idx) n A s ->
  deep_neutral Σ Γ u m B s' ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros elComplete termsComplete positive neutral neutral' converted left right smaller.
  destruct (declarative_neutral_fix_left
    (declarative_neutral_injectivity injective Γ _ _ _ positive neutral neutral' converted))
    as [defs' [node blocks]]. subst u.
  exact (neutral_bare_fix_comparison_step elComplete termsComplete
    (normal_ctx_bridge_refl (typing_wf_local (normal_derivation_typing Σ _ left)))
    blocks left right smaller).
Qed.

(** Arguments record only their term forms, so the two telescope walks may
    use different declaration types, bodies, and substitutions. *)
Theorem args_declarative_comparison_step {k Γ Δ args args' Ξ Ξ' n m} :
  term_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args' ->
  deep_args Σ Γ args Ξ n -> deep_args Σ Δ args' Ξ' m ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros termsComplete bridge agreement.
  induction agreement in Ξ, Ξ', n, m |- *; intros left right smaller.
  - pose proof (deep_args_nil_form Σ Γ Ξ n left) as ->.
    pose proof (deep_args_nil_form Σ Δ Ξ' m right) as ->.
    apply normal_form_eqb_refl.
  - destruct r as [T converted].
    destruct (deep_args_cons_inv Σ Γ x l Ξ n left)
      as (na & nrest & A & nA & s & Θ & -> & sorted & normal & tail).
    destruct (deep_args_cons_inv Σ Δ y l' Ξ' m right)
      as (nb & mrest & B & mA & s' & Θ' & -> & sorted' & normal' & tail').
    assert (headEqual : normal_form_eqb Σ na nb = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact normal|exact normal'|exact converted]. }
    pose proof (IHagreement _ _ _ _ tail tail'
      ltac:(cbn [nf_size] in smaller; lia)) as restEqual.
    cbn [normal_form_eqb]. now rw headEqual restEqual.
Qed.

(** The inductive-type step allows arbitrary argument forms and an
    unrestricted target form. Constructor agreement recovers the target
    head; the argument comparisons use the smaller-form hypothesis. *)
(** ** The node of a movable cumulative block

    Two such nodes related by a chain have equal masked instances and
    arguments that agree entry by entry along the declared telescope
    (TO_REVIEW notes 128 and 133). *)

Lemma masked_instance_cmp_eqb v u u' :
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true.
Proof.
  unfold cmp_universe_instance_variance. intro h.
  induction h as [|x l l' v u u' hx h ih]; [reflexivity|].
  destruct x; cbn in hx; cbn [masked_instance normal_form_eqb andb].
  - exact ih.
  - apply andb_true_iff; split; [now apply normal_universe_eqb_spec|exact ih].
  - apply andb_true_iff; split; [now apply normal_universe_eqb_spec|exact ih].
Qed.

Lemma chain_bridge {Γ Δ X Z} :
  normal_ctx_bridge Σ Γ Δ -> Chain Σ Δ X Z -> Chain Σ Γ X Z.
Proof.
  intros bridge ch.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (normal_ctx_bridge_conv wfΣ bridge st).
  - exact (chain_raise (normal_ctx_bridge_typing wfΣ bridge h) w l IH).
  - exact (chain_lower (normal_ctx_bridge_typing wfΣ bridge h) w l IH).
Qed.

Lemma args_chain_cons_inv {Γ u u' s s' d tel a a' args args'} :
  args_chain Σ Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ->
  entry_chain Σ Γ u u' s s' d.(decl_type) a a' ×
  args_chain Σ Γ u u' (a :: s) (a' :: s') tel args args'.
Proof. intro h. depelim h. split; assumption. Qed.

Lemma args_chain_bridge {Γ Δ u u' s s' tel args args'} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  args_chain Σ Δ u u' s s' tel args args' ->
  args_chain Σ Γ u u' s s' tel args args'.
Proof.
  intros bridge wfΔ h.
  induction h as [s s'|s s' d tel a a' args args' he h ih]; constructor; [|exact ih].
  revert he. unfold entry_chain.
  repeat match goal with |- context [match ?t with _ => _ end] => destruct t end.
  all: intro he.
  all: first
    [ intros S hS;
      exact (chain_bridge bridge
        (he S (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ hS)))
    | intros T hT;
      exact (normal_ctx_bridge_conv wfΣ bridge
        (he T (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ hT)))
    | intros x S hx;
      exact (chain_bridge bridge
        (he x S (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ hx))) ].
Qed.

(** A tower of lifts over a variable of the substitution commutes with
    weakening, and a tower over a sort has no variable at all. *)
Lemma tower_rel_lift D : forall (s0 : list term) u0 j x n0,
  PCUICEraseAnnotations.up_core D = tRel j -> nth_error s0 j = Some x ->
  lift0 n0 (subst0 s0 D@[u0]) = subst0 (map (lift0 n0) s0) D@[u0].
Proof.
  induction D; intros s0 u0 j x n0 e hx; cbn in e; try discriminate e.
  - injection e as ->. change ((tRel j)@[u0]) with (tRel j).
    rewrite (subst0_rel_nth _ _ _ hx) (subst0_rel_nth _ _ _ (map_nth_error (lift0 n0) _ _ hx)).
    reflexivity.
  - cbn. f_equal. exact (IHD _ _ _ _ _ e hx).
Qed.

Lemma tower_sort_closed C : forall l, PCUICEraseAnnotations.up_core C = tSort l ->
  forall (s0 : list term) k0 u0 n0 m0 (s1 : list term) k1,
  lift n0 m0 (subst s0 k0 C@[u0]) = subst s1 k1 C@[u0].
Proof.
  induction C; intros l0 e s0 k0 u0 n0 m0 s1 k1; cbn in e; try discriminate e.
  - reflexivity.
  - cbn. f_equal. exact (IHC _ e _ _ _ _ _ _ _).
Qed.

(** The arguments of two chain related nodes have equal forms.  The chain
    of an arity entry is used at the variable of the binder its form was
    read under, hence the second, weakened, family of chains.  The declared
    types are read through their erasure (TO_REVIEW notes 150 and 158): the
    shape lemmas of [PCUICErasedRaise] give the core of each entry. *)
Lemma indV_args_comparison (hNorm : DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) {k} u u' (tel : context) :
  el_comparison_below Σ k -> term_comparison_below Σ k ->
  forall pre s s' Γ Δ args args' n m,
    normal_ctx_bridge Σ Γ Δ ->
    movable_tel pre tel = true ->
    (forall j l, nth_error pre j = Some (tSort l) ->
       ∑ x x', (nth_error s j = Some x) × (nth_error s' j = Some x') ×
         Chain Σ Γ x x') ->
    args_chain Σ Γ u u' s s' tel args args' ->
    (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
       args_chain Σ (Γ ,, vass na so X) u u' (map (lift0 1) s) (map (lift0 1) s') tel
         (map (lift0 1) args) (map (lift0 1) args')) ->
    deep_args Σ Γ args (subst_telescope s 0 (subst_instance u tel)) n ->
    deep_args Σ Δ args' (subst_telescope s' 0 (subst_instance u' tel)) m ->
    nf_size (el_args u tel n) < k ->
    normal_form_eqb Σ (el_args u tel n) (el_args u' tel m) = true.
Proof.
  intros elC termC.
  induction tel as [|d tel0 ih];
    intros pre s s' Γ Δ args args' n m hbr hm hinv hch hlift ha hb size.
  - cbn in ha, hb. unfold deep_args in ha, hb. depelim ha. depelim hb. reflexivity.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    destruct (deep_args_tel_cons_inv _ _ _ _ _ _ _ _ _ ha)
      as (a & rest & nh & nr & nA & -> & -> & ha2 & ha3).
    destruct (deep_args_tel_cons_inv _ _ _ _ _ _ _ _ _ hb)
      as (a' & rest' & mh & mr & mA & -> & -> & hb2 & hb3).
    destruct (args_chain_cons_inv hch) as [ech hch0]. cbn [decl_type] in ech.
    assert (hlift0 : forall na0 so X, wf_local Σ (Γ ,, vass na0 so X) ->
      args_chain Σ (Γ ,, vass na0 so X) u u' (map (lift0 1) (a :: s))
        (map (lift0 1) (a' :: s')) tel0 (map (lift0 1) rest) (map (lift0 1) rest')).
    { intros na0 so X wfX. exact (args_chain_cons_inv (hlift na0 so X wfX)).2. }
    cbn [el_args decl_type] in size |- *.
    cbn [normal_form_eqb]. apply andb_true_iff.
    pose proof (normal_derivation_typing Σ _ ha2) as tya. cbn [normalization_typing] in tya.
    pose proof (normal_derivation_typing Σ _ hb2) as tyb. cbn [normalization_typing] in tyb.
    destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tya) as [Su hTu].
    destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tyb) as [Su' hTuΔ].
    pose proof (normal_ctx_bridge_typing wfΣ hbr hTuΔ) as hTu'.
    destruct (entry_movable_inv _ _ hd)
      as [[[[l e]|[j [lA [e hj]]]]|[n0 [a0 [b0 [j [l [lA [e hj]]]]]]]]|[hfo hns]].
    + (* a sort *)
      pose proof (shape_sort wfΣ hNorm hInj hTu l e) as ec.
      unfold entry_chain in ech. rewrite ec in ech.
      pose proof (along_lower ty _ _ _ _ _ _ hTu tya) as tya0.
      rewrite ec subst_inst_sort in tya0.
      rewrite (el_arg_sort u _ _ _ ec) in size |- *. rewrite (el_arg_sort u' _ _ _ ec).
      pose proof (tower_sort_normal_is_type wfΣ hNorm hInj ha2
        (up_core_subst_inst_sort ty s 0 u l ec)) as hta.
      pose proof (tower_sort_normal_is_type wfΣ hNorm hInj hb2
        (up_core_subst_inst_sort ty s' 0 u' l ec)) as htb.
      cbn [nf_size] in size.
      split.
      * cbn [normal_form_eqb].
        refine (elC nh _ Γ Δ a a' mh _ _ hbr hta htb (ech _ tya0)). lia.
      * refine (ih (PCUICEraseAnnotations.erase_annotations ty :: pre) (a :: s) (a' :: s')
          Γ Δ rest rest' nr mr hbr hm _ hch0 hlift0 ha3 hb3 _); [|lia].
        intros [|j0] l0 e0; cbn in e0 |- *.
        -- exists a, a'. repeat split. exact (ech _ tya0).
        -- exact (hinv j0 l0 e0).
    + (* an earlier variable *)
      pose proof (shape_rel wfΣ hNorm hInj hTu j e) as ec.
      unfold entry_chain in ech. rewrite ec in ech.
      rewrite (el_arg_rel u _ _ _ ec) in size |- *. rewrite (el_arg_rel u' _ _ _ ec).
      cbn [nf_size] in size.
      split.
      * refine (termC nh _ Γ Δ a a' _ _ mh _ _ _ _ _ hbr ha2 hb2 (ech _ tya)). lia.
      * refine (ih (PCUICEraseAnnotations.erase_annotations ty :: pre) (a :: s) (a' :: s')
          Γ Δ rest rest' nr mr hbr hm _ hch0 hlift0 ha3 hb3 _); [|lia].
        intros [|j0] l0 e0; cbn in e0 |- *; [rewrite e in e0; discriminate e0|exact (hinv j0 l0 e0)].
    + (* an arity over an earlier sort entry *)
      destruct (shape_prod wfΣ hNorm hInj hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
      destruct (hinv j lA hj) as (x & x' & hx & hx' & chx).
      destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
      rewrite ec subst_inst_prod in hPu.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
      destruct (along_typed ty _ _ _ _ _ hTu') as [Pu' hPu'].
      rewrite ec subst_inst_prod in hPu'.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu') as [hjDu' hCu'].
      pose proof (vass_s_sorted hjDu) as tDu.
      pose proof (vass_s_sorted hjDu') as tDu'.
      pose proof (shape_rel wfΣ hNorm hInj tDu j eD) as cD.
      pose proof (shape_sort wfΣ hNorm hInj hCu l eC) as cC.
      assert (chD : Chain Σ Γ (subst s 0 D@[u]) x).
      { pose proof (along_chain_to D _ _ _ _ _ tDu) as c. rewrite cD in c.
        change (subst s 0 (tRel j)@[u]) with (subst0 s (tRel j)) in c.
        rewrite (subst0_rel_nth _ _ _ hx) in c. exact c. }
      assert (chD' : Chain Σ Γ (subst s' 0 D@[u']) x').
      { pose proof (along_chain_to D _ _ _ _ _ tDu') as c. rewrite cD in c.
        change (subst s' 0 (tRel j)@[u']) with (subst0 s' (tRel j)) in c.
        rewrite (subst0_rel_nth _ _ _ hx') in c. exact c. }
      pose proof (chain_trans chD (chain_trans chx (chain_sym chD'))) as chDD.
      pose proof (up_core_subst_inst_sort C s 1 u l cC) as ecC.
      pose proof (up_core_subst_inst_sort C s' 1 u' l cC) as ecC'.
      destruct (deep_normal_at_tower_prod_inv wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ ha2
        (up_core_subst_inst_prod ty s 0 u _ _ _ _ _ ec) _ ecC)
        as (b1 & C1 & f1 & r & nD & nC & nb & eC1 & -> & cT & cg & hbody & hg).
      destruct (deep_normal_at_tower_prod_inv wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ hb2
        (up_core_subst_inst_prod ty s' 0 u' _ _ _ _ _ ec) _ ecC')
        as (b1' & C1' & f1' & r' & mD & mC & mb & eC1' & -> & cT' & cg' & hbody' & hg').
      rewrite (el_arg_arity u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC) in size |- *.
      rewrite (el_arg_arity u' _ _ _ _ _ _ _ _ _ _ _ _ _ _ ec cD cC).
      cbn [nf_size] in size.
      rewrite ecC in eC1. rewrite ecC' in eC1'.
      pose proof (tower_sort_normal_is_type wfΣ hNorm hInj hbody eC1) as htL.
      pose proof (tower_sort_normal_is_type wfΣ hNorm hInj hbody' eC1') as htR.
      pose proof (deep_type_has_type Σ _ _ _ _ htL) as tL.
      pose proof (typing_wf_local tL) as wfL.
      pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ htR)) as wfR.
      pose proof (normal_ctx_bridge_vass_chain wfΣ hbr wfL wfR chDD) as hbr1.
      pose proof (args_chain_cons_inv (hlift _ _ _ wfL)).1 as eL.
      cbn [decl_type] in eL. unfold entry_chain in eL.
      rewrite ec in eL. cbv beta iota in eL. rewrite cD cC in eL. cbv beta iota in eL.
      rewrite -(tower_rel_lift D s u j x 1 cD hx) -(tower_rel_lift D s' u' j x' 1 cD hx')
        -(tower_sort_closed C l cC s 1 u 1 1 (map (lift0 1) s) 1)
        -(tower_sort_closed C l cC s' 1 u' 1 1 (map (lift0 1) s') 1) in eL.
      pose (V := vass na0 (subst_instance_sort u sA) (subst s 0 D@[u])).
      assert (hRel : typing Σ (Γ ,, V) (tRel 0) (lift0 1 (subst s 0 D@[u])))
        by exact (type_Rel Σ _ 0 V wfL eq_refl).
      assert (hRel' : typing Σ (Γ ,, V) (tRel 0) (lift0 1 (subst s' 0 D@[u'])))
        by exact (chain_retype wfΣ (chain_weakening_0 wfΣ (Γ' := [V]) wfL chDD) hRel).
      (* the left node against the node the chain speaks of *)
      pose proof (PCUICLiftTower.tower_lower hTu tya) as tyc.
      rewrite (up_core_subst_inst_prod ty s 0 u _ _ _ _ _ ec) in tyc.
      assert (tycW : typing Σ (Γ ,, V) (lift0 1 a)
        (tProd na0 (subst_instance_sort u sA) (subst_instance_sort u sB)
           (lift0 1 (subst s 0 D@[u])) (lift 1 1 (subst s 1 C@[u]))))
        by exact (weakening Σ Γ [V] _ _ wfΣ wfL tyc).
      pose proof (chain_trans (chain_sym (PCUICQuotReductRetyping.chain_of_conv cT)) (PCUICLiftTower.chain_to_core hTu)) as chP.
      rewrite (up_core_subst_inst_prod ty s 0 u _ _ _ _ _ ec) in chP.
      assert (chPW : Chain Σ (Γ ,, V)
        (tProd na0 (subst_instance_sort u sA) b1 (lift0 1 (subst s 0 D@[u])) (lift 1 1 C1))
        (tProd na0 (subst_instance_sort u sA) (subst_instance_sort u sB)
           (lift0 1 (subst s 0 D@[u])) (lift 1 1 (subst s 1 C@[u]))))
        by exact (chain_weakening_0 wfΣ (Γ' := [V]) wfL chP).
      assert (cgL : convSpec0 typing Σ (Γ ,, V) (lift0 1 a) (lift0 1 f1)
        (tProd na0 (subst_instance_sort u sA) b1 (lift0 1 (subst s 0 D@[u])) (lift 1 1 C1)))
        by exact (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := [V]) wfL
          (typing_closed_context hg) cg).
      pose proof (PCUICQuotReductRetyping.conv_app_step wfΣ hNorm hInj (na'' := na0) tL tycW chPW
        (conv_Sym typing Σ _ _ _ _ cgL) (conv_Refl typing Σ _ _ _ hRel)) as cL.
      pose proof (conversion_retype wfΣ cL tL) as cL1.
      pose proof (conv_typing wfΣ _ _ _ _ cL1).2 as tA1.
      pose proof (eL _ _ tA1) as chMid.
      destruct (chain_target_sorted wfΣ chMid _ tA1) as [SR tA1'].
      (* the node the chain reaches against the right node *)
      pose proof (chain_trans (chain_sym (PCUICQuotReductRetyping.chain_of_conv (normal_ctx_bridge_conv wfΣ hbr cT')))
        (PCUICLiftTower.chain_to_core hTu')) as chP'.
      rewrite (up_core_subst_inst_prod ty s' 0 u' _ _ _ _ _ ec) in chP'.
      assert (chPW' : Chain Σ (Γ ,, V)
        (tProd na0 (subst_instance_sort u' sA) b1' (lift0 1 (subst s' 0 D@[u'])) (lift 1 1 C1'))
        (tProd na0 (subst_instance_sort u' sA) (subst_instance_sort u' sB)
           (lift0 1 (subst s' 0 D@[u'])) (lift 1 1 (subst s' 1 C@[u']))))
        by exact (chain_weakening_0 wfΣ (Γ' := [V]) wfL chP').
      assert (cgR : convSpec0 typing Σ (Γ ,, V) (lift0 1 a') (lift0 1 f1')
        (tProd na0 (subst_instance_sort u' sA) b1' (lift0 1 (subst s' 0 D@[u'])) (lift 1 1 C1')))
        by exact (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := [V]) wfL
          (typing_closed_context hg) (normal_ctx_bridge_conv wfΣ hbr cg')).
      pose proof (PCUICQuotReductRetyping.conv_app_step wfΣ hNorm hInj (na'' := na0) tA1'
        (conv_typing wfΣ _ _ _ _ cgR).2 (chain_sym chPW')
        (chain_conv wfΣ chPW' cgR) (conv_Refl typing Σ _ _ _ hRel')) as cR.
      pose proof (conversion_retype wfΣ cR tA1') as cR1.
      pose proof (chain_trans (PCUICQuotReductRetyping.chain_of_conv cL1)
        (chain_trans chMid (PCUICQuotReductRetyping.chain_of_conv cR1))) as full.
      split.
      * cbn [normal_form_eqb].
        refine (elC nb _ _ _ _ _ mb _ _ hbr1 htL htR full). lia.
      * refine (ih (PCUICEraseAnnotations.erase_annotations ty :: pre) (a :: s) (a' :: s')
          Γ Δ rest rest' _ mr hbr hm _ hch0 hlift0 ha3 hb3 _); [|lia].
        intros [|j0] l0 e0; cbn in e0 |- *; [rewrite e in e0; discriminate e0|exact (hinv j0 l0 e0)].
    + (* an argument free closed node *)
      assert (ech' : forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T).
      { revert ech hfo. unfold entry_chain. rewrite -ea_up_core.
        destruct (PCUICEraseAnnotations.up_core ty); cbn; intros h hf;
          first [discriminate hf | exact h]. }
      rewrite (el_arg_atom u _ _ hfo) in size |- *. rewrite (el_arg_atom u' _ _ hfo).
      cbn [nf_size] in size.
      split.
      * refine (termC nh _ Γ Δ a a' _ _ mh _ _ _ _ _ hbr ha2 hb2 (ech' _ tya)). lia.
      * refine (ih (PCUICEraseAnnotations.erase_annotations ty :: pre) (a :: s) (a' :: s')
          Γ Δ rest rest' nr mr hbr hm _ hch0 hlift0 ha3 hb3 _); [|lia].
        intros [|j0] l0 e0; cbn in e0 |- *; [|exact (hinv j0 l0 e0)].
        injection e0 as e0. destruct (hns _ e0).
Qed.

(** A chain from a node of a movable cumulative block to a weak head
    normal type reaches a node of the same block. *)
Lemma ind_chain_core_right (normalizes : DeepNormalizationIn Σ)
    (injective : DeepTypeCtorInjStatement Σ) {Δ i u args md id v T S S'} :
  typing Σ Δ (tInd i u args) (tSort S) ->
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  typing Σ Δ T (tSort S') -> whnf Σ Δ T -> Chain Σ Δ (tInd i u args) T ->
  ∑ u' args', (lift_core T = tInd i u' args') ×
    cmp_universe_instance_variance (eq_universe Σ) v u u' ×
    ind_args_chain Σ Δ md id u u' args args'.
Proof.
  intros tX hd hv tT wT ch.
  destruct (chain_core_right wfΣ normalizes injective tX (dn_whnf_ind Σ Δ i u args)
    eq_refl eq_refl tT wT ch)
    as [(r & R & tC & wC & cv)
       |(i0 & u0 & u' & a0 & args' & md' & id' & v' & e & e' & d' & hv' & cmp & ach)].
  - pose proof (injective Δ _ _ S R r (dn_whnf_ind Σ Δ i u args) wC tX tC cv) as ag.
    destruct (deep_ind_agreement_left ag)
      as [(u' & args' & md' & id' & node' & d' & inst & inst' & instances & convertedArgs)
         |(u' & args' & md' & id' & v' & d' & hv' & inst & inst' & cmp & ach & shape)].
    + pose proof hd as hdg. pose proof d' as hdg'.
      unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
      destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst md' id'.
      exists u', args'. split; [exact node'|].
      exact (ind_chain_of_ctx_inst wfΣ (typing_wf_local tX) hd hv
        inst inst' instances convertedArgs).
    + pose proof hd as hdg. pose proof d' as hdg'.
      unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
      destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst md' id'.
      assert (v' = v) as -> by congruence.
      exists u', args'. split; [|split; assumption].
      destruct shape as [node|(sb & s1 & node)]; [exact node|].
      exfalso. pose proof (whnf_lift_core wT).2 as nu.
      rewrite node in nu. discriminate nu.
  - injection e as <- <- <-.
    pose proof hd as hdg. pose proof d' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst md' id'.
    assert (v' = v) as -> by congruence.
    exists u', args'. split; [exact e'|split; assumption].
Qed.

Lemma deep_type_whnf_indV_parts {Γ i u args m S} md id v :
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  deep_type_whnf Σ Γ (tInd i u args) m S ->
  ∑ nargs sx,
    (m = nfIndV i sx (masked_instance v u)
       (el_args u (ind_declared_telescope md id) nargs)) ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs.
Proof.
  intros hd0 hv0 cert. unfold deep_type_whnf in cert. depelim cert.
  - exfalso.
    match goal with hd : declared_inductive _ _ ?md1 ?id1 |- _ =>
      lazymatch md1 with md => fail | _ =>
      pose proof hd0 as hdg; pose proof hd as hdg' end end.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst. congruence.
  - match goal with H : ind_var _ _ _ = Some ?w |- _ =>
      lazymatch w with v => fail | _ => rename H into hv1 end end.
    match goal with hd : declared_inductive _ _ ?md1 ?id1 |- _ =>
      lazymatch md1 with md => fail | _ =>
      pose proof hd0 as hdg; pose proof hd as hdg' end end.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst.
    rewrite hv0 in hv1. injection hv1 as e. subst.
    eexists _, _. split; [reflexivity|eassumption].
  - exfalso. eapply deep_whne_not_ind; eassumption.
Qed.

Lemma deep_type_whnf_core_indV {Γ B m S i u args} md id v :
  lift_core B = tInd i u args ->
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  deep_type_whnf Σ Γ B m S ->
  ∑ nargs sx,
    (nf_strip_up m = nfIndV i sx (masked_instance v u)
       (el_args u (ind_declared_telescope md id) nargs)) ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs.
Proof.
  intros core hd hv cert.
  destruct B; cbn [lift_core] in core; try discriminate core.
  all: first
    [ injection core as -> -> ->;
      destruct (deep_type_whnf_indV_parts md id v hd hv cert) as (nargs & sx & -> & hargs);
      exists nargs, sx; split; [reflexivity|exact hargs]
    | subst;
      destruct (deep_type_whnf_up_parts cert) as [nA [e hA]];
      destruct (deep_type_whnf_indV_parts md id v hd hv hA) as (nargs & sx & -> & hargs);
      subst m; exists nargs; eexists; split; [reflexivity|exact hargs] ].
Qed.

(** The chain comparison at a node of a movable cumulative block
    (TO_REVIEW note 133). *)
Theorem indV_el_comparison_step (normalizes : DeepNormalizationIn Σ)
    (injective : DeepTypeCtorInjStatement Σ) {i s0 mi ma} :
  el_comparison_below Σ (nf_size (nfIndV i s0 mi ma)) ->
  term_comparison_below Σ (nf_size (nfIndV i s0 mi ma)) ->
  forall Γ Δ A B m s s',
    normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ -> whnf Σ Δ B ->
    deep_type_whnf Σ Γ A (nfIndV i s0 mi ma) s -> deep_type_whnf Σ Δ B m s' ->
    Chain Σ Γ A B ->
    normal_type_el_eqb Σ s (nfIndV i s0 mi ma) s' m = true.
Proof.
  intros elC termC Γ Δ A B m s s' bridge wfΔ whB hA hB ch.
  destruct (certified_indV_inv wfΣ _ hA i s0 mi ma eq_refl)
    as (u & args & md & id & v & nargs & sl & hd & hv & em & ea & hargs & tI
        & esl & wS & lsl & es & c).
  subst mi ma.
  assert (chL : Chain Σ Γ (tInd i u args) A).
  { refine (chain_raise tI wS lsl (chain_cons _ (chain_nil _ _ _))).
    exists s. exact (conv_Sym typing Σ Γ _ _ _ c). }
  pose proof (chain_bridge_reverse wfΣ bridge wfΔ (chain_trans chL ch)) as chΔ.
  pose proof (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ tI) as tIΔ.
  pose proof (normal_derivation_type_sorting Σ _ hB) as tB.
  cbn [normalization_type_sorting] in tB.
  destruct (ind_chain_core_right normalizes injective tIΔ hd hv tB whB chΔ)
    as (u' & args' & core & cmp & achΔ).
  destruct (deep_type_whnf_core_indV md id v core hd hv hB)
    as (nargs' & sx & strip & hargs').
  eapply el_gen_indV_intro; [exact strip|exact (masked_instance_cmp_eqb _ _ _ cmp)|].
  assert (coreB : (∑ S1, typing Σ Δ (tInd i u' args') (tSort S1)) ×
    Chain Σ Δ (tInd i u args) (tInd i u' args')).
  { destruct B; cbn [lift_core] in core; try discriminate core.
    all: first
      [ injection core as -> -> ->; split; [eexists; exact tB|exact chΔ]
      | subst;
        destruct (PCUICConversionBoundary.inversion_tUp tB) as [hA' [w' l']];
        split; [eexists; exact hA'|];
        exact (chain_trans chΔ (chain_lower hA' w' l' (chain_nil _ _ _))) ]. }
  destruct coreB as [[S1 tC] chC].
  pose proof (chain_bridge bridge chC) as chΓ.
  pose proof (normal_ctx_bridge_typing wfΣ bridge tC) as tCΓ.
  assert (hlift : forall na so X, wf_local Σ (Γ ,, vass na so X) ->
    ind_args_chain Σ (Γ ,, vass na so X) md id u u'
      (map (lift0 1) args) (map (lift0 1) args')).
  { intros na so X wfX.
    assert (tIW : typing Σ (Γ ,, vass na so X) (tInd i u (map (lift0 1) args)) (tSort sl))
      by exact (weakening Σ Γ [vass na so X] _ _ wfΣ wfX tI).
    assert (tCW : typing Σ (Γ ,, vass na so X) (tInd i u' (map (lift0 1) args')) (tSort S1))
      by exact (weakening Σ Γ [vass na so X] _ _ wfΣ wfX tCΓ).
    assert (chW : Chain Σ (Γ ,, vass na so X) (tInd i u (map (lift0 1) args))
      (tInd i u' (map (lift0 1) args')))
      by exact (chain_weakening_0 wfΣ (Γ' := [vass na so X]) wfX chΓ).
    destruct (ind_chain_core_right normalizes injective tIW hd hv tCW
      (dn_whnf_ind Σ _ i u' (map (lift0 1) args')) chW)
      as (u2 & args2 & core2 & _ & ach2).
    cbn [lift_core] in core2. injection core2 as <- <-. exact ach2. }
  pose proof (args_chain_bridge bridge wfΔ achΔ) as achΓ.
  destruct (ind_var_some _ _ _ _ hv) as [hmov _].
  refine (indV_args_comparison normalizes injective u u' (ind_declared_telescope md id) elC termC
    [] [] [] Γ Δ args args' nargs nargs' bridge (ind_movable_tel _ _ _ hmov) _
    achΓ hlift _ _ _).
  - intros j l e. destruct j; discriminate e.
  - unfold ind_telescope in hargs. rewrite PCUICUnivSubst.rev_subst_instance in hargs.
    rewrite -(subst_telescope_empty 0 (subst_instance u _)) in hargs. exact hargs.
  - unfold ind_telescope in hargs'. rewrite PCUICUnivSubst.rev_subst_instance in hargs'.
    rewrite -(subst_telescope_empty 0 (subst_instance u' _)) in hargs'. exact hargs'.
  - cbn [nf_size]. lia.
Qed.

Theorem type_ind_declarative_comparison_step
    (injective : DeepTypeCtorInjStatement Σ) {k Γ Δ A B i u nargs m S S' R} :
  term_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfInd i (normal_instance u) nargs) S ->
  deep_type Σ Δ B m S' ->
  convSpec0 typing Σ Γ  A B (tSort R) ->
  nf_size (nfInd i (normal_instance u) nargs) <= k ->
  normal_form_eqb Σ (nfInd i (normal_instance u) nargs) m = true.
Proof.
  intros termsComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ S left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  destruct (deep_type_whnf_ind_inv _ _ _ _ _ _ headLeft)
    as (u0 & args & md & id & node & instance & declared & sorted & sortEq & arguments).
  pose proof (normal_instance_injective _ _ (eq_sym instance)) as sameInstance.
  subst u0 A0.
  pose proof (injective Δ  _ B0 S S' S
    (dn_whnf_ind Σ Δ i u args) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted)
    (normal_derivation_type_sorting Σ _ headRight)
    (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConv)) as agreement.
  destruct (deep_type_whnf_ind_var headLeft) as (mdL & idL & declaredL & varianceL).
  destruct (deep_ind_agreement_left agreement)
    as [(u' & args' & md' & id' & node' & declared' & inst & inst' & instances & convertedArgs)
       |(u' & args' & md' & id' & v & declared' & variance' & _)].
  2:{ exfalso. pose proof declaredL as hdg. pose proof declared' as hdg'.
      unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
      destruct (PCUICGlobalEnv.declared_inductive_inj hdg hdg') as [hmd hid]. subst.
      cbn in varianceL. congruence. }
  subst B0.
  destruct (deep_type_whnf_ind_parts wfΣ _ _ declaredL varianceL headRight)
    as (margs & md0 & id0 & shape & argumentForms).
  subst m.
  pose proof (conv_ctx_inst_All2 convertedArgs) as pairs.
  assert (pairsHere : All2 (fun a b => ∑ T,
    convSpec0 typing Σ Γ  a b T) args args').
  { eapply All2_impl; [exact pairs|].
    intros a b [T comparison]. exists T.
    exact (normal_ctx_bridge_conv wfΣ bridge comparison). }
  pose proof (args_declarative_comparison_step termsComplete bridge pairsHere
    arguments argumentForms ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  cbn [normal_form_eqb]. rw eqb_refl argsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem type_product_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ A B r sa sb nA nB m S S' R} :
  type_comparison_below Σ k -> el_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfProd r sa sb nA nB) S ->
  deep_type Σ Δ B m S' ->
  convSpec0 typing Σ Γ  A B (tSort R) ->
  nf_size (nfProd r sa sb nA nB) <= k ->
  normal_form_eqb Σ (nfProd r sa sb nA nB) m = true.
Proof.
  intros typesComplete elComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ S left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ headLeft)
    as (na & X & Y & node & rel & sorted & sortEq & domain & codomain).
  subst A0.
  pose proof (injective Δ  _ B0 S S' S
    (dn_whnf_prod Σ Δ na sa sb X Y) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted)
    (normal_derivation_type_sorting Σ _ headRight)
    (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConv)) as agreementΔ.
  destruct (deep_product_agreement_left agreementΔ)
    as (na' & sa' & sb' & X' & Y' & node' & rest).
  subst B0.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (normal_derivation_type_sorting Σ _ headRight)) as sorted'.
  pose proof (injective Γ  _ _ S S' S
    (dn_whnf_prod Σ Γ na sa sb X Y) (dn_whnf_prod Σ Γ na' sa' sb' X' Y')
    sorted sorted' headConv) as agreement.
  destruct (deep_type_whnf_product_parts headRight)
    as (mA & mB & shape & domain' & codomain').
  subst m.
  (* the two product sorts agree: each certificate pins its sort to its
     product sort and the sorts agree along the conversion *)
  assert (equalProductSort : normal_sort_eqb Σ
    (Sort.sort_of_product sa sb) (Sort.sort_of_product sa' sb') = true).
  { destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ headRight)
      as (na'' & X'' & Y'' & node'' & _ & _ & sortEq' & _).
    noconf node''.
    pose proof (conv_sorts_agree wfΣ normalizes injective sorted sorted'
      headConv) as sortsAgree.
    eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact sortEq|].
    eapply normal_sort_eqb_trans; [exact sortsAgree|exact sortEq']. }
  destruct (deep_product_agreement agreement)
    as [binders [domainSort [domainWf [codomainRel [codomainWf [domains codomains]]]]]].
  pose proof (codomains) as codomainChain.
  assert (equalDomainSort :
    (relevance_of_sort sa == relevance_of_sort sa') = true).
  { now rw domainSort eqb_refl. }
  assert (equalCodomainRel :
    (relevance_of_sort sb == relevance_of_sort sb') = true).
  { now rw codomainRel eqb_refl. }
  assert (equalBinder : (r == na'.(binder_relevance)) = true).
  { rw -rel. unfold eq_binder_annot in binders. now rw binders eqb_refl. }
  assert (domainEqual : normal_type_el_eqb Σ sa nA sa' mA = true).
  { eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact domain|exact domain'|exact domains]. }
  pose proof (normal_ctx_bridge_vass_chain wfΣ bridge
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain'))
    domains) as extended.
  assert (codomainEqual : normal_type_el_eqb Σ sb nB sb' mB = true).
  { eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact codomain|exact codomain'|exact codomainChain]. }
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalProductSort equalCodomainRel
    domainEqual codomainEqual.
Qed.

(** Proof erasure needs a comparison of the propositions, which are stored
    inside the proof form and therefore strictly smaller. The target form
    and both assigned types are unrestricted. *)
Theorem proof_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ t u A B n m nA mA s s' T} :
  type_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  Sort.is_sprop s = true ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete bridge proofSort left right converted smaller.
  assert (isSProp : s = sSProp) by (destruct s; cbn in proofSort; congruence).
  subst s.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (deep_normal_soundness Σ _ _ _ _ _ _ left) as typed.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_normal_soundness Σ _ _ _ _ _ _ right)) as typed'.
  pose proof (conversion_retype wfΣ converted typed) as convertedAtA.
  pose proof (typing_unique wfΣ Γ u A B
    (conv_typing wfΣ _  _ _ _ convertedAtA).2 typed') as typesChain.
  pose proof (chain_sort_indices wfΣ normalizes injective typesChain
    (deep_type_has_type Σ _ _ _ _ leftType)
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_type_has_type Σ _ _ _ _ rightType))) as sorts.
  assert (isSProp' : s' = sSProp)
    by (destruct s'; cbn in sorts; first [reflexivity|discriminate sorts]).
  subst s'.
  pose proof (deep_normal_prop_form left eq_refl) as shape.
  rw shape in smaller.
  rw shape (deep_normal_prop_form right eq_refl).
  cbn [normal_form_eqb].
  eapply typesComplete;
    [cbn [nf_size] in smaller; lia|exact bridge|exact leftType|exact rightType|].
  exact (chain_sprop_conv wfΣ normalizes injective typesChain
    (deep_type_has_type Σ _ _ _ _ leftType)).1.
Qed.

Lemma eta_application_head_conversion {Γ na sa sb Dom Cod f g} :
  typing Σ (Γ ,, vass na sa Dom) Cod (tSort sb) ->
  convSpec0 typing Σ Γ  f g (tProd na sa sb Dom Cod) ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod.
Proof.
  intros tCod heads.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (weakening_convSpec0_0 (wfΣ := wfΣ)
    (Γ' := [vass na sa Dom]) hw
    (typing_closed_context (conv_typing wfΣ _  _ _ _ heads).1) heads) as headsLift.
  cbn in headsLift.
  assert (eCod : (lift 1 1 Cod){0 := tRel 0} = Cod).
  { unfold subst1. change 1 with (Datatypes.S 0) at 2.
    rw (subst_reli_lift_id 0 0 Cod (le_n 0)). apply lift0_id. }
  replace Cod with ((lift 1 1 Cod){0 := tRel 0}) at 3 by now rw eCod.
  eapply conv_App;
    [reflexivity|reflexivity| |reflexivity| |exact hjLift|
     exact (conv_Refl typing Σ _  _ _ (unlift_TypUniv hjLift))|
     exact (conv_Refl typing Σ _  _ _ tCodLift)|exact headsLift|
     exact (conv_Refl typing Σ _  _ _ hRel)].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hjLift)).
  - exact (typing_wf_sort wfΣ tCod).
Qed.

(** Function forms compare domains, codomains, and eta-expanded bodies.
    Both body certificates remain in their own converted binder contexts. *)
Theorem lambda_whnf_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ f g TL TR nTL nTR S S' r r' sa sb sa' sb' nD nC nf mD mC mf T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  el_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nD nC nf) TL nTL S ->
  deep_normal_whnf Σ Δ g (nfLambda r' sa' sb' mD mC mf) TR nTR S' ->
  convSpec0 typing Σ Γ  f g T ->
  nf_size (nfLambda r sa sb nD nC nf) <= k ->
  normal_form_eqb Σ (nfLambda r sa sb nD nC nf)
    (nfLambda r' sa' sb' mD mC mf) = true.
Proof.
  intros typesComplete termsComplete elComplete bridge left right converted smaller.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f TL nTL S r sa sb nD nC nf left)
    as (na & Dom & Cod & node & typeForm & rel & typed & sorted & sortEq & domain & codomain & body).
  destruct (deep_normal_whnf_lambda_inv Σ Δ g TR nTR S' r' sa' sb' mD mC mf right)
    as (na' & Dom' & Cod' & node' & typeForm' & rel' & typed' & sorted' & sortEq' & domain' & codomain' & body').
  subst TL TR.
  pose proof (conversion_retype wfΣ converted typed) as convertedAtProduct.
  pose proof (normal_ctx_bridge_typing wfΣ bridge typed') as tgΓ.
  pose proof (typing_unique wfΣ Γ g _ _
    (conv_typing wfΣ _  _ _ _ convertedAtProduct).2 tgΓ) as typesChain.
  pose proof (normal_ctx_bridge_typing wfΣ bridge sorted') as sortedΓ.
  destruct (chain_product_collapse wfΣ normalizes injective sorted typesChain)
    as [chDom _].
  pose proof (chain_product_codomains wfΣ normalizes injective sorted typesChain) as chCod.
  pose proof (deep_type_has_type Σ _ _ _ _ domain) as tDom.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_type_has_type Σ _ _ _ _ domain')) as tDom'.
  pose proof (chain_sort_relevance wfΣ normalizes injective chDom tDom tDom')
    as domainRel.
  assert (equalDomainSort :
    (relevance_of_sort sa == relevance_of_sort sa') = true).
  { now rw domainRel eqb_refl. }
  assert (binders : eq_binder_annot na na').
  { destruct (annotated_prod_decl sorted) as [_ [sr [_ [[esr hr]]]]].
    destruct (annotated_prod_decl sortedΓ) as [_ [sr' [_ [[esr' hr']]]]].
    cbn in esr, esr', hr, hr'. subst sr sr'.
    unfold eq_binder_annot. rw -hr -hr'.
    exact domainRel. }
  pose proof (deep_type_has_type Σ _ _ _ _ codomain) as tCod.
  pose proof (typing_wf_local tCod) as hwL.
  pose proof (normal_ctx_bridge_vass_chain wfΣ bridge hwL
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain'))
    chDom) as extended.
  pose proof (normal_ctx_bridge_typing wfΣ extended
    (deep_type_has_type Σ _ _ _ _ codomain')) as tCod'.
  assert (equalBinder : (r == r') = true).
  { rw -rel -rel'. unfold eq_binder_annot in binders. now rw binders eqb_refl. }
  assert (equalCodomainRel :
    (relevance_of_sort sb == relevance_of_sort sb') = true).
  { rw (chain_sort_relevance wfΣ normalizes injective chCod tCod tCod'). apply eqb_refl. }
  assert (domainEqual : normal_type_el_eqb Σ sa nD sa' mD = true).
  { eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact domain|exact domain'|exact chDom]. }
  assert (codomainEqual : normal_type_el_eqb Σ sb nC sb' mC = true).
  { eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact codomain|exact codomain'|exact chCod]. }
  pose proof (eta_application_head_conversion tCod convertedAtProduct) as canonical.
  pose proof (weakening Σ Γ [vass na sa Dom] g _ wfΣ hwL
    (conv_typing wfΣ _  _ _ _ convertedAtProduct).2) as tgL1.
  pose proof (weakening Σ Γ [vass na sa Dom] g _ wfΣ hwL tgΓ) as tgR1.
  pose proof (weakening Σ Γ [vass na sa Dom] _ _ wfΣ hwL sorted) as tPiL1.
  pose proof (weakening Σ Γ [vass na sa Dom] _ _ wfΣ hwL sortedΓ) as tPiR1.
  cbn in tgL1, tgR1, tPiL1, tPiR1.
  pose proof (annotated_prod_decl tPiL1) as hjL1.
  pose proof (annotated_prod_decl tPiR1) as hjR1.
  pose proof (inversion_Prod_codom tPiL1) as tCodL1.
  pose proof (inversion_Prod_codom tPiR1) as tCodR1.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hwL eq_refl) as hRel.
  cbn in hRel.
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na sa Dom]) hwL chDom)
    as cDom1.
  cbn in cDom1.
  pose proof (chain_weakening wfΣ (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hwL (chain_sym chCod)) as chCod1.
  cbn in chCod1.
  pose proof (normal_ctx_bridge_vass_chain wfΣ (normal_ctx_bridge_refl hwL)
    (typing_wf_local tCodL1) (typing_wf_local tCodR1) cDom1)
    as hmCod1.
  pose proof (normal_app_codomain_transport wfΣ _ _ na na' sa sa' sb sb'
    (lift0 1 Dom) (lift0 1 Dom') (lift 1 1 Cod) (lift 1 1 Cod')
    (lift0 1 g) (tRel 0) (normal_ctx_bridge_refl hwL) hmCod1
    hjL1 tCodL1 hjR1 tCodR1 tgL1 tgR1 hRel chCod1) as cTransport.
  rw normal_lift_subst_rel0 in cTransport.
  assert (bodyConversion : convSpec0 typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0)) Cod).
  { eapply conv_Trans; [exact (typing_closed_context tCod)|exact canonical|exact cTransport]. }
  assert (bodyEqual : normal_form_eqb Σ nf mf = true).
  { eapply termsComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact body|exact body'|exact bodyConversion]. }
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalCodomainRel domainEqual codomainEqual bodyEqual.
Qed.

Lemma normal_reduct_conversion {Γ Δ f f' g g' A B s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_term Σ Γ f f' A s -> deep_red_term Σ Δ g g' B s' ->
  convSpec0 typing Σ Γ  f g T ->
  convSpec0 typing Σ Γ  f' g' A.
Proof.
  intros bridge left right converted.
  destruct (normal_derivation_atom_sound wfΣ _ left) as [typed leftReduction].
  destruct (normal_derivation_atom_sound wfΣ _ right) as [typed' rightReduction].
  pose proof (conversion_retype wfΣ converted typed) as convertedAtA.
  pose proof (normal_ctx_bridge_conv wfΣ bridge rightReduction) as rightHere.
  pose proof (conversion_retype wfΣ rightHere
    (conv_typing wfΣ _  _ _ _ convertedAtA).2) as rightAtA.
  eapply conv_Trans;
    [exact (typing_closed_context typed)|now apply conv_Sym|].
  eapply conv_Trans;
    [exact (typing_closed_context typed)|exact convertedAtA|exact rightAtA].
Qed.

Lemma normal_lambda_relevant_sort {Γ f A nA S r sa sb nD nC nf} :
  deep_normal Σ Γ f (nfLambda r sa sb nD nC nf) A nA S ->
  Sort.is_sprop S = false.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; try discriminate; assumption.
Qed.

Lemma normal_whnf_product_form {Γ f na sa sb Dom Cod n nT S} :
  deep_normal_whnf Σ Γ f n (tProd na sa sb Dom Cod) nT S ->
  ∑ nD nC nf, n = nfLambda na.(binder_relevance) sa sb nD nC nf.
Proof.
  intro cert. unfold deep_normal_whnf in cert. depelim cert; try contradiction.
  all: try (exfalso; match goal with
    | h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
        exact (prim_not_at_product wfΣ hInj _ _ _ _ _ _ _ _ hs h)
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
    end).
  do 3 eexists. reflexivity.
Qed.

(** A function form on the left recovers a function form on the right by
    type injectivity. No shape restriction is imposed on the target. *)
Theorem lambda_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ f g A B nA mA S S' r sa sb nD nC nf m T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  el_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ f (nfLambda r sa sb nD nC nf) A nA S ->
  deep_normal Σ Δ g m B mA S' ->
  convSpec0 typing Σ Γ  f g T ->
  nf_size (nfLambda r sa sb nD nC nf) <= k ->
  normal_form_eqb Σ (nfLambda r sa sb nD nC nf) m = true.
Proof.
  intros typesComplete termsComplete elComplete bridge left right converted smaller.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (conversion_retype wfΣ converted
    (deep_normal_soundness Σ _ _ _ _ _ _ left)) as convertedAtA.
  pose proof (typing_unique wfΣ Γ g A B
    (conv_typing wfΣ _  _ _ _ convertedAtA).2
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_normal_soundness Σ _ _ _ _ _ _ right))) as sourceTypes.
  pose proof (chain_sort_indices wfΣ normalizes injective sourceTypes
    (deep_type_has_type Σ _ _ _ _ leftType)
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_type_has_type Σ _ _ _ _ rightType))) as sorts.
  assert (sameProofSort : Sort.is_sprop S = Sort.is_sprop S').
  { exact (relevance_is_sprop _ _ sorts). }
  assert (rightRelevant : Sort.is_sprop S' = false).
  { rw -sameProofSort. exact (normal_lambda_relevant_sort left). }
  destruct (deep_normal_lambda_reduction_certificate Σ Γ f A nA S
    r sa sb nD nC nf left) as (f' & TL & redLeft & headLeft).
  destruct (deep_normal_reduction_certificate right rightRelevant)
    as (TR & g' & [typeRedRight redRight] & headRight).
  pose proof (normal_reduct_conversion bridge redLeft redRight converted) as headConv.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f' TL nA S
    r sa sb nD nC nf headLeft)
    as (na & Dom & Cod & node & typeForm & rel & typed & sorted & sortEq & domain & codomain & body).
  subst TL.
  pose proof (deep_normal_whnf_boundary Σ _ _ _ _ _ _ headRight) as rightHeadType.
  pose proof (normal_derivation_type_sorting Σ _ rightHeadType) as rightSorted.
  pose proof (typing_unique wfΣ Γ g' _ _
    (conv_typing wfΣ _  _ _ _ headConv).2
    (normal_ctx_bridge_typing wfΣ bridge
      (normal_derivation_typing Σ _ headRight))) as headTypes.
  pose proof (typing_wf_local rightSorted) as wfΔ.
  destruct (chain_product_right wfΣ normalizes injective bridge wfΔ sorted
    (deep_type_red_whnf typeRedRight) headTypes)
    as (na' & sa' & sb' & Dom' & Cod' & node').
  subst TR.
  destruct (normal_whnf_product_form headRight) as (mD & mC & mf & shape).
  subst m.
  exact (lambda_whnf_declarative_comparison_step normalizes injective
    typesComplete termsComplete elComplete bridge headLeft headRight headConv smaller).
Qed.

Inductive canonical_type_head : normal_form -> Type :=
| cth_sort R : canonical_type_head (nfSort R)
| cth_product r sa sb nD nC : canonical_type_head (nfProd r sa sb nD nC)
| cth_inductive i u args : canonical_type_head (nfInd i (normal_instance u) args)
(* A node of a movable cumulative block (TO_REVIEW notes 127, 134). *)
| cth_inductiveV i s m a : canonical_type_head (nfIndV i s m a)
(* A stuck lift read as a term of its sort (TO_REVIEW 1.12, note 23). *)
| cth_up s s' n : canonical_type_head (nfUp s s' n).
Derive Signature for canonical_type_head.

(** A canonical type-valued normal form is a type: its weak-head type is a
    sort, possibly under a stuck lift, in which case its inhabitants lower to
    the sort. *)
Lemma normal_whnf_canonical_type_sort {Γ t n A nA s} :
  canonical_type_head n -> deep_normal_whnf Σ Γ t n A nA s ->
  ∑ R, deep_type_whnf Σ Γ t n R
    × (forall u, typing Σ Γ u A -> typing Σ Γ u (tSort R)).
Proof.
  intros shape cert. pose proof cert as cert0.
  unfold deep_normal_whnf in cert.
  depelim cert.
  all: try (eexists; split;
    [exact (deep_normal_whnf_sort_type wfΣ cert0)|intros member hv; exact hv]).
  all: try (exfalso; match goal with
    H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as neutral;
      cbn [neutral_nf_property neutral_nf] in neutral;
      destruct shape; discriminate neutral
    end).
  all: try (exfalso; inversion shape; fail).
  (* the stuck lift: the inner derivation is at a sort, which the lifted
     type lowers to *)
  clear cert0.
  match goal with H : certified_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ =>
    pose proof H as inner; depelim H end.
  all: try (exfalso; inversion shape; fail).
  all: try (exfalso; match goal with
    H' : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H') as neutral;
      cbn [neutral_nf_property neutral_nf] in neutral;
      destruct shape; discriminate neutral
    end).
  all: try (exfalso; match goal with
    HW : certified_derivation _ (nj_whnf _ (tUp _ _ (tUp _ _ _))) |- _ =>
      discriminate (certified_whnf_up_body Σ _ _ _ _ HW).2 end).
  all: eexists; split; [exact (deep_normal_whnf_sort_type wfΣ inner)|].
  all: intros member hv.
  all: match goal with HT : Σ ;;; _ |- tUp _ _ (tSort _) : tSort _ |- _ =>
    destruct (PCUICConversionBoundary.inversion_tUp HT) as [hBody [wTarget lTarget]];
    exact (type_Lower _ _ _ _ _ _ hv hBody wTarget lTarget) end.
Qed.

Lemma normal_canonical_type_certificate {Γ t n A nA s} :
  canonical_type_head n -> deep_normal Σ Γ t n A nA s ->
  ∑ R, deep_type Σ Γ t n R.
Proof.
  intros shape cert. unfold deep_normal in cert. depelim cert.
  - destruct (normal_whnf_canonical_type_sort shape cert3) as [R [typeWhnf lower]].
    exists R. eapply dn_type_red; [|exact typeWhnf].
    unfold deep_red_term in cert2. depelim cert2.
    match goal with
      ht : Σ ;;; _ |- t : _, c : convSpec0 _ _ _  t _ _ |- _ =>
        eapply dn_red_type; [exact (lower _ ht)|eassumption|eassumption|];
        exact (conversion_retype wfΣ c (lower _ ht))
    end.
  - depelim shape; discriminate.
Qed.

(** A stuck lift compares through its body: the body is strictly smaller
    and chain related to the right side after lowering, so the lift erasing
    comparison applies and is strict at the agreeing sorts. *)
Theorem type_up_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ A B s0 s1 n' m s s' R} :
  el_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfUp s0 s1 n') s -> deep_type Σ Δ B m s' ->
  convSpec0 typing Σ Γ  A B (tSort R) -> nf_size (nfUp s0 s1 n') <= k ->
  normal_form_eqb Σ (nfUp s0 s1 n') m = true.
Proof.
  intros elComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  destruct (deep_type_whnf_up_inv Σ Γ A0 _ _ _ s headLeft)
    as [A1 [-> [_ [w [_ [l hA1]]]]]].
  destruct (certified_whnf_up_body Σ Γ _ _ A1 (deep_type_red_whnf redLeft)) as [whA1 _].
  pose proof (deep_type_whnf_to_type Σ _ _ _ _ whA1 hA1) as tA1.
  pose proof (deep_type_whnf_to_type Σ _ _ _ _ (deep_type_red_whnf redRight) headRight) as tB0.
  pose proof (chain_raise (deep_type_has_type Σ _ _ _ _ tA1) w l
    (chain_cons (existT _ s headConv) (chain_nil _ _ _))) as ch.
  pose proof (elComplete n' ltac:(cbn [nf_size] in smaller; lia) Γ Δ A1 B0 m s0 s'
    bridge tA1 tB0 ch) as el.
  change (normal_type_el_eqb Σ s (nfUp s0 s1 n') s' m = true) in el.
  pose proof (conv_sorts_agree wfΣ normalizes injective (deep_type_has_type Σ _ _ _ _ left)
    (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ right)) converted)
    as sorts.
  exact (el_eqb_strict_at_sort left right sorts el).
Qed.

(** A node of a movable cumulative block compares through the chain
    comparison of its instance mask and arguments, made strict at the
    agreeing sorts (TO_REVIEW note 134). *)
Theorem type_indV_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ A B i s0 mi ma m s s' R} :
  el_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfIndV i s0 mi ma) s -> deep_type Σ Δ B m s' ->
  convSpec0 typing Σ Γ  A B (tSort R) -> nf_size (nfIndV i s0 mi ma) <= k ->
  normal_form_eqb Σ (nfIndV i s0 mi ma) m = true.
Proof.
  intros elComplete termsComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  assert (el : normal_type_el_eqb Σ s (nfIndV i s0 mi ma) s' m = true).
  { refine (indV_el_comparison_step normalizes injective _ _ Γ Δ A0 B0 m s s' bridge wfΔ
      (deep_type_red_whnf redRight) headLeft headRight
      (chain_cons (existT _ s headConv) (chain_nil _ _ _))).
    - intros n' small. exact (elComplete n' ltac:(lia)).
    - intros n' small. exact (termsComplete n' ltac:(lia)). }
  pose proof (conv_sorts_agree wfΣ normalizes injective (deep_type_has_type Σ _ _ _ _ left)
    (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ right)) converted)
    as sorts.
  exact (el_eqb_strict_at_sort left right sorts el).
Qed.

(** Reading a type-valued normal form as a type avoids comparing it twice.
    The sort, product, saturated inductive, and stuck lift cases then use
    their own steps. *)
Theorem canonical_type_term_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ t u A B n m nA mA s s' T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  el_comparison_below Σ k ->
  canonical_type_head n -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete elComplete shape bridge left right converted smaller.
  destruct (normal_canonical_type_certificate shape left) as [R leftType].
  pose proof (conversion_retype wfΣ converted
    (deep_type_has_type Σ _ _ _ _ leftType)) as convertedAtSort.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
    (conv_typing wfΣ _  _ _ _ convertedAtSort).2) as sortedRight.
  destruct (deep_normal_typed_at_sort wfΣ normalizes injective right sortedRight)
    as [R' rightType].
  destruct shape.
  - exact (structural_type_comparison_complete wfΣ normalizes injective _ (stf_sort R0)
      _ _ _ _ _ _ _ _ bridge leftType rightType convertedAtSort).
  - exact (type_product_declarative_comparison_step normalizes injective
      typesComplete elComplete bridge leftType rightType convertedAtSort smaller).
  - exact (type_ind_declarative_comparison_step injective termsComplete
      bridge leftType rightType convertedAtSort smaller).
  - exact (type_indV_declarative_comparison_step normalizes injective elComplete
      termsComplete bridge leftType rightType convertedAtSort smaller).
  - exact (type_up_declarative_comparison_step normalizes injective elComplete
      bridge leftType rightType convertedAtSort smaller).
Qed.

(** Projection congruence compares every field of two record eta expansions,
    with the instance and parameters each expansion actually records. *)
Lemma record_eta_projections_convert
    {Γ ind md id cd u v params params' t w T} :
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  typing Σ Γ t (tInd ind u params) -> typing Σ Γ w (tInd ind v params') ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ  a b A)
    Γ params params' (List.rev md.(ind_params)@[u]) ->
  convSpec0 typing Σ Γ  t w T ->
  All2 (fun a b => ∑ A, convSpec0 typing Σ Γ  a b A)
    (PCUICCumulativitySpec.record_projections ind md id u params t)
    (PCUICCumulativitySpec.record_projections ind md id v params' w).
Proof.
  intros declared record left right instances parameters converted.
  destruct (eta_record_inv record) as [cd0 [constructors [noIndices rest]]].
  destruct (annotated_typing_boundary left) as [S sorted].
  destruct (annotated_typing_boundary right) as [S' sorted'].
  pose proof (record_params_length wfΣ (proj1 declared) noIndices sorted) as count.
  pose proof (record_params_length wfΣ (proj1 declared) noIndices sorted') as count'.
  rw (onNpars (on_declared_inductive (proj1 declared)).1) in count, count'.
  pose proof (declared_observer_inductive_walk (proj1 declared) left) as walk.
  pose proof (declared_observer_inductive_walk (proj1 declared) right) as walk'.
  assert (telescope : ind_telescope md id u = md.(ind_params)@[u]).
  { now rw /ind_telescope noIndices /app_context /=. }
  assert (telescope' : ind_telescope md id v = md.(ind_params)@[v]).
  { now rw /ind_telescope noIndices /app_context /=. }
  rw telescope in walk. rw telescope' in walk'.
  pose proof (annotated_scrutinee_instance (proj1 declared) left) as consistent.
  pose proof (annotated_scrutinee_instance (proj1 declared) right) as consistent'.
  pose proof (conversion_retype wfΣ converted left) as scrutinees.
  unfold PCUICCumulativitySpec.record_projections, mapi. apply record_mapi_pairwise.
  apply forall_nth_error_Alli. intros k pd selected. cbn.
  set (p := mkProjection ind md.(ind_npars) k).
  assert (projection : declared_projection Σ p md id cd pd).
  { split; [exact declared|]. split; [exact selected|reflexivity]. }
  pose proof (declared_projection_sorting projection left count walk) as field.
  pose proof (declared_projection_sorting projection right count' walk') as field'.
  exists (subst0 (t :: List.rev params) pd.(proj_type)@[u]).
  eapply conv_Proj;
    [exact projection|exact (compare_sort_instances_agree pd.(proj_sort) instances)
    |exact (typing_wf_sort wfΣ field')|exact instances|exact consistent|exact consistent'
    |exact count|exact field|exact parameters|exact scrutinees|reflexivity].
Qed.

(** Record eta compares parameters and projections, whose term certificates
    are strict children of the constructor form. No record-value comparison
    is required to compare one of those children. *)
Theorem record_normal_forms_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ t w ind u v nargs margs md id cd A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t (nfConstruct ind 0 (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ w (nfConstruct ind 0 (normal_instance v) margs) B mA s' ->
  convSpec0 typing Σ Γ  t w T ->
  nf_size (nfConstruct ind 0 (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct ind 0 (normal_instance u) nargs)
    (nfConstruct ind 0 (normal_instance v) margs) = true.
Proof.
  intros termsComplete bridge declared record left right converted smaller.
  destruct (deep_normal_record_certificate wfΣ Γ t A nA s ind u nargs md id cd declared record left)
    as (t' & AL & params & mdL & idL & cdL & nIL & sIL & reduced & _ & declaredL & typed & sorted
      & arguments).
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind v margs md id cd declared record right)
    as (w' & AR & params' & mdR & idR & cdR & nIR & sIR & reduced' & _ & declaredR & typed' & sorted'
      & arguments').
  pose proof declared as dg. pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (normal_ctx_bridge_typing wfΣ bridge typed') as typedHere.
  pose proof (normal_derivation_type_sorting Σ _ sorted) as sortedLeft.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (normal_derivation_type_sorting Σ _ sorted')) as sortedRight.
  pose proof (converted_core_types_agree wfΣ injective normalizes headsConverted typed typedHere
    sortedLeft sortedRight (dn_whnf_ind Σ Γ ind u params) (dn_whnf_ind Σ Γ ind v params')
    eq_refl eq_refl eq_refl) as types.
  destruct (deep_ind_agreement_left types)
    as [(v0 & params0 & md0 & id0 & node & declaration & consistent & consistent' & instances & parameters)
       |(v0 & params0 & md0 & id0 & vr & declaration & variance & _)].
  2:{ exfalso. pose proof (proj1 declared) as di. pose proof declaration as di0.
      unshelve eapply declared_inductive_to_gen in di, di0; tea.
      destruct (declared_inductive_inj di di0) as [<- <-].
      destruct (ind_var_movable _ _ _ _ variance) as [movable _].
      rewrite (ind_movable_no_eta _ _ _ movable) in record. discriminate record. }
  noconf node.
  pose proof (proj1 declared) as di. pose proof declaration as di0.
  unshelve eapply declared_inductive_to_gen in di, di0; tea.
  destruct (declared_inductive_inj di di0) as [<- <-].
  destruct (eta_record_inv record) as [cd0 [constructors [noIndices rest]]].
  rw /ind_telescope noIndices /app_context /= in parameters.
  pose proof (record_eta_projections_convert declared record typed typedHere
    instances parameters headsConverted) as projections.
  pose proof (All2_app _ _ _ _ _ _ _ (conv_ctx_inst_All2 parameters) projections) as pairs.
  pose proof (args_declarative_comparison_step termsComplete bridge pairs arguments arguments'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Lemma normal_construct_relevant_sort {Γ t ind ctor u args A nA S} :
  deep_normal Σ Γ t (nfConstruct ind ctor u args) A nA S ->
  Sort.is_sprop S = false.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; try discriminate; assumption.
Qed.

Lemma normal_whnf_record_form {Γ t ind u params n nI S md id cd} :
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal_whnf Σ Γ t n (tInd ind u params) nI S ->
  ∑ args, n = nfConstruct ind 0 (normal_instance u) args.
Proof.
  intros declared record cert. unfold deep_normal_whnf in cert. depelim cert; try contradiction.
  all: try (exfalso; match goal with
    | h : typing _ _ (tPrim _) (tInd _ _ _), hI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
        exact (prim_not_at_ind wfΣ hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h)
    | h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
        exact (prim_not_at_product wfΣ hInj _ _ _ _ _ _ _ _ hs h)
    | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
    | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
    end).
  - exfalso.
    pose proof (proj1 declared) as di. pose proof (proj1 d) as di0.
    unshelve eapply declared_inductive_to_gen in di, di0; tea.
    destruct (declared_inductive_inj di di0) as [_ ->]. congruence.
  - exfalso.
    pose proof (proj1 declared) as di. pose proof (proj1 d) as di0.
    unshelve eapply declared_inductive_to_gen in di, di0; tea.
    destruct (declared_inductive_inj di di0) as [_ ->]. congruence.
  - eexists. reflexivity.
  - exfalso.
    pose proof (proj1 declared) as di. pose proof d as di0.
    unshelve eapply declared_inductive_to_gen in di, di0; tea.
    destruct (declared_inductive_inj di di0) as [_ ->]. congruence.
  - exfalso. specialize (e ind u params md id eq_refl (proj1 declared)). congruence.
Qed.

(** The record form is also read through a stuck lift over the record type,
    under which the certificate normalizes the term at the record type. *)
Lemma normal_whnf_record_form_core {Γ t T ind u params n nI S md id cd} :
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  lift_core T = tInd ind u params ->
  deep_normal_whnf Σ Γ t n T nI S ->
  ∑ args, n = nfConstruct ind 0 (normal_instance u) args.
Proof.
  intros declared record core cert.
  destruct T; cbn [lift_core] in core; try discriminate core.
  all: try (noconf core; exact (normal_whnf_record_form declared record cert)).
  subst. unfold deep_normal_whnf in cert. depelim cert; try contradiction.
    all: try (match goal with
      | H : prim_type _ _ = _ |- _ => simp prim_type in H; discriminate H
      | H : _ = prim_type _ _ |- _ => simp prim_type in H; discriminate H
      end).
    match goal with H : certified_derivation _ (nj_normal_whnf _ _ _ (tInd _ _ _) _ _) |- _ =>
      exact (normal_whnf_record_form declared record H) end.
Qed.

(** Type injectivity recovers the record eta form on an unrestricted target.
    Field comparison then uses only strict children of the supplied form. *)
Theorem record_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ t w ind u nargs m md id cd A B nA mA S S' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t (nfConstruct ind 0 (normal_instance u) nargs) A nA S ->
  deep_normal Σ Δ w m B mA S' ->
  convSpec0 typing Σ Γ  t w T ->
  nf_size (nfConstruct ind 0 (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct ind 0 (normal_instance u) nargs) m = true.
Proof.
  intros termsComplete bridge declared record left right converted smaller.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (conversion_retype wfΣ converted
    (deep_normal_soundness Σ _ _ _ _ _ _ left)) as convertedAtA.
  pose proof (typing_unique wfΣ Γ w A B
    (conv_typing wfΣ _  _ _ _ convertedAtA).2
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_normal_soundness Σ _ _ _ _ _ _ right))) as sourceTypes.
  pose proof (chain_sort_indices wfΣ normalizes injective sourceTypes
    (deep_type_has_type Σ _ _ _ _ leftType)
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_type_has_type Σ _ _ _ _ rightType))) as sorts.
  assert (sameProofSort : Sort.is_sprop S = Sort.is_sprop S').
  { exact (relevance_is_sprop _ _ sorts). }
  assert (rightRelevant : Sort.is_sprop S' = false).
  { rw -sameProofSort. exact (normal_construct_relevant_sort left). }
  destruct (deep_normal_record_certificate wfΣ Γ t A nA S ind u nargs md id cd declared record left)
    as (t' & AL & params & mdL & idL & cdL & nIL & sIL & redLeft & raisedL & declaredL & typed
      & sorted & arguments).
  destruct (deep_normal_reduction_certificate right rightRelevant)
    as (TR & w' & [typeRedRight redRight] & headRight).
  pose proof (normal_reduct_conversion bridge redLeft redRight converted) as headConv.
  pose proof (deep_normal_whnf_boundary Σ _ _ _ _ _ _ headRight) as rightHeadType.
  pose proof (normal_derivation_type_sorting Σ _ rightHeadType) as rightSorted.
  pose proof (normal_derivation_type_sorting Σ _ sorted) as leftSorted.
  pose proof (typing_unique wfΣ Γ w' _ _
    (conv_typing wfΣ _  _ _ _ headConv).2
    (normal_ctx_bridge_typing wfΣ bridge
      (normal_derivation_typing Σ _ headRight))) as headTypes.
  pose proof (typing_wf_local rightSorted) as wfΔ.
  destruct (chain_core_right wfΣ normalizes injective
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ leftSorted)
    (dn_whnf_ind Σ Δ ind u params) eq_refl eq_refl rightSorted
    (deep_type_red_whnf typeRedRight)
    (chain_bridge_reverse wfΣ bridge wfΔ (raises_chain raisedL headTypes)))
    as [(r & R & coreSorted & coreWhnf & coreConv)|lifted].
  2:{ exfalso.
      destruct lifted as (i0 & u0 & u0' & a0 & a0' & md0 & id0 & vr & e0 & _ & declaration
        & variance & _).
      noconf e0. pose proof (proj1 declared) as di. pose proof declaration as di0.
      unshelve eapply declared_inductive_to_gen in di, di0; tea.
      destruct (declared_inductive_inj di di0) as [<- <-].
      destruct (ind_var_movable _ _ _ _ variance) as [movable _].
      rewrite (ind_movable_no_eta _ _ _ movable) in record. discriminate record. }
  pose proof (injective Δ  _ (lift_core TR) sIL R r
    (dn_whnf_ind Σ Δ ind u params) coreWhnf
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ leftSorted) coreSorted coreConv)
    as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [(v & params' & md0 & id0 & node & rest)
       |(v0 & params0 & md0 & id0 & vr & declaration & variance & _)].
  2:{ exfalso. pose proof (proj1 declared) as di. pose proof declaration as di0.
      unshelve eapply declared_inductive_to_gen in di, di0; tea.
      destruct (declared_inductive_inj di di0) as [<- <-].
      destruct (ind_var_movable _ _ _ _ variance) as [movable _].
      rewrite (ind_movable_no_eta _ _ _ movable) in record. discriminate record. }
  destruct (normal_whnf_record_form_core declared record node headRight) as (margs & shape).
  subst m.
  exact (record_normal_forms_declarative_comparison_step normalizes injective termsComplete bridge
    declared record left right converted smaller).
Qed.

(** A constructor form with a plain instance belongs to a block that is not
    compared up to its variance: the masked form is the other rule's. *)
Lemma deep_normal_whnf_construct_plain_no_variance Γ t A nA s i k u nargs md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal_whnf Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ind_var i md id = None.
Proof.
  intros hd hp h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hup). clear h0 hr.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try match goal with hu : is_up (tUp _ _ _) = false |- _ => discriminate hu end.
  all: try ctor_mask_absurd.
  - injection H as hi hki hu hnargs. subst i k.
    pose proof hd as hdg. pose proof d as hdg'.
    unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
    destruct (declared_constructor_inj hdg hdg') as [-> [-> _]].
    assumption.
  - injection H as hi hki hu hnargs. subst i k.
    exfalso.
    pose proof hd as hdg. pose proof d as hdg'.
    unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
    destruct (declared_constructor_inj hdg hdg') as [_ [hid _]].
    rw -hid in hp. rw e in hp. discriminate hp.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_construct_plain_no_variance {Γ t A nA s i k u nargs md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ind_var i md id = None.
Proof.
  intros hd hp h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  exact (deep_normal_whnf_construct_plain_no_variance _ _ _ _ _ _ _ _ _ _ _ _ hd hp h3).
Qed.

(** A constructor form carries either the instance of its node or, in a
    block compared up to its variance, the masked instance (note 132.4). *)
Lemma deep_normal_construct_form_cases {Γ t A nA s i k X Y} :
  deep_normal Σ Γ t (nfConstruct i k X Y) A nA s ->
  (∑ u, X = normal_instance u) + (∑ X', X = nfCons nfNil X').
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h3 I)
    as (Ar & nAr & sr & hr & h' & hup). clear h3 hr.
  unfold deep_normal_whnf in h'. dependent destruction h'; try discriminate; try nf_up_absurd.
  all: try match goal with hu : is_up (tUp _ _ _) = false |- _ => discriminate hu end.
  all: try match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
    injection H; intros; subst end.
  all: try solve [left; eexists; reflexivity].
  all: try solve [right; unfold ctor_mask; eexists; reflexivity].
  match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf Σ _ H) as hf; discriminate hf end.
Qed.

(** Both constructor forms of a block without eta reduce to a typed
    constructor node; the no confusion steps need nothing more. *)
Lemma deep_normal_construct_head_certificate {Γ t A nA s i k X Y md id cd} :
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k X Y) A nA s ->
  ∑ u args md' id' cd' T,
    deep_red_term Σ Γ t (tConstruct i k u args) T s ×
    declared_constructor Σ (i, k) md' id' cd' ×
    typing Σ Γ (tConstruct i k u args) T.
Proof.
  intros hd hp h.
  destruct (deep_normal_construct_form_cases h) as [[u ->]|[X' ->]].
  - destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s i k u Y md id cd hd hp h)
      as (args & md' & id' & cd' & T & red & hd' & _ & ty).
    exists u, args, md', id', cd', T. exact (red, (hd', ty)).
  - destruct (deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ h)
      as (u & args & md' & id' & cd' & vr & nargs & nT & sT & T & red & ty & hd' & _).
    exists u, args, md', id', cd', T. exact (red, (hd', ty)).
Qed.

(** Constructors of a block that is not compared up to its variance convert
    only at equal instances. *)
Lemma plain_constructor_instances
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ i k k' u u' args args' md id cd T} :
  declared_constructor Σ (i, k) md id cd -> ind_var i md id = None ->
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i k' u' args') T ->
  cmp_universe_instance (eq_universe Σ) u u'.
Proof.
  intros declaration plain converted.
  destruct (converted_constructor_instances wfΣ injective normalizes converted)
    as [instances|(mdV & idV & vr & declaredV & variance & _)]; [exact instances|].
  exfalso. pose proof (proj1 declaration) as di. pose proof declaredV as di0.
  unshelve eapply declared_inductive_to_gen in di, di0; tea.
  destruct (declared_inductive_inj di di0) as [<- <-]. congruence.
Qed.

(** For non-record constructors, the argument certificates use the declared
    telescope. Its two instantiations need not have equal annotations. *)
Theorem construct_nonrecord_field_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ i ctor u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  convSpec0 typing Σ Γ
    (tConstruct i ctor u args) (tConstruct i ctor u' args') T ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args' ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor u' args')
    (nfConstruct i ctor (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord converted agreement
    left right smaller.
  pose proof (deep_normal_whnf_construct_plain_no_variance _ _ _ _ _ _ _ _ _ _ _ _
    declaration nonrecord left) as plain.
  destruct (converted_constructor_instances wfΣ injective normalizes converted)
    as [instances|(mdV & idV & vr & declaredV & variance & _)].
  2:{ exfalso. pose proof (proj1 declaration) as di. pose proof declaredV as di0.
      unshelve eapply declared_inductive_to_gen in di, di0; tea.
      destruct (declared_inductive_inj di di0) as [<- <-]. congruence. }
  destruct (deep_normal_whnf_construct_nonrecord_shape wfΣ Γ _ A nA s
    i ctor u n md id cd declaration nonrecord left)
    as (ar & mdL & idL & cdL & node & declaredL & formsL).
  destruct (deep_normal_whnf_construct_nonrecord_shape wfΣ Δ _ B mA s'
    i ctor u' m md id cd declaration nonrecord right)
    as (ar' & mdR & idR & cdR & node' & declaredR & formsR).
  noconf node. noconf node'.
  pose proof declaration as dg.
  pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (args_declarative_comparison_step termsComplete bridge
    agreement formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem construct_nonrecord_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ i ctor u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  convSpec0 typing Σ Γ
    (tConstruct i ctor u args) (tConstruct i ctor u' args') T ->
  conv_ctx_inst (fun Ξ t v T => convSpec0 typing Σ Ξ  t v T)
    Γ args args' (List.rev (cstr_telescope i md cd u)) ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor u' args')
    (nfConstruct i ctor (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord converted agreement left right smaller.
  exact (construct_nonrecord_field_comparison_step normalizes injective termsComplete bridge
    declaration nonrecord converted (conv_ctx_inst_All2 agreement) left right smaller).
Qed.

(** A generated discriminator supplies the tag equality needed by the
    constructor comparison step. Argument conversion along the declared
    telescope remains an explicit premise. *)
Theorem construct_nonrecord_case_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ i ctor ctor' u u' args args' md id cd n m A B nA mA s s' T
      ci p brs oldT} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  id.(ind_relevance) = Relevant -> ci.(ci_ind) = i ->
  typing Σ Γ (tCase ci p (tConstruct i ctor u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct i ctor u args) (tConstruct i ctor' u' args') T ->
  conv_ctx_inst (fun Ξ t v T => convSpec0 typing Σ Ξ  t v T)
    Γ args args' (List.rev (cstr_telescope i md cd u)) ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor' u' args')
    (nfConstruct i ctor' (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor' (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord relevant family
    typed allowed converted agreement left right smaller.
  subst i.
  pose proof (constructor_tags_equal_from_case injective normalizes
    (proj1 declaration) relevant typed allowed converted) as tags.
  subst ctor'.
  exact (construct_nonrecord_declarative_comparison_step normalizes injective termsComplete bridge
    declaration nonrecord converted agreement left right smaller).
Qed.

(** Both tags and field conversions are recovered by generated observers
    from the declarations and constructor conversion. *)
Theorem indexed_construct_nonrecord_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ i ctor ctor' u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct i ctor u args) (tConstruct i ctor' u' args') T ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor' u' args')
    (nfConstruct i ctor' (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor' (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord relevant noParameters indexAssumptions fields
    finite allowed converted left right smaller.
  pose proof (indexed_constructor_tags_equal injective normalizes declaration relevant
    noParameters indexAssumptions fields finite nonrecord allowed converted) as tags.
  subst ctor'.
  pose proof (observer_tag_elimination_any _ allowed) as unrestricted.
  assert (fieldElimination : forall field d, nth_error cd.(cstr_args) field = Some d ->
    is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ×
    is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u])).
  { intros field d atField. rw unrestricted. split; reflexivity. }
  pose proof (indexed_constructor_arguments_convert injective normalizes declaration relevant
    noParameters indexAssumptions fields finite nonrecord fieldElimination converted) as agreement.
  exact (construct_nonrecord_field_comparison_step normalizes injective termsComplete bridge
    declaration nonrecord converted agreement left right smaller).
Qed.

(** The sort stored in an inductive type certificate establishes relevance
    of its declared sort, including at a converted universe instance. *)
Lemma nonrecord_ind_type_positive {Γ i u args md id n s} :
  declared_inductive Σ i md id -> eta_record id = false ->
  Sort.is_sprop s = false -> deep_type_whnf Σ Γ (tInd i u args) n s ->
  declarative_positive_type Σ Γ (tInd i u args).
Proof.
  intros declared nonrecord relevant cert. unfold deep_type_whnf in cert. depelim cert.
  all: try solve [exfalso; now eapply deep_whne_not_ind].
  all: pose proof declared as dg; pose proof d as dg';
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea;
    destruct (declared_inductive_inj dg dg') as [<- <-];
    (eapply dpt_ind; [exact declared|exact nonrecord|]);
    match goal with e : normal_sort_eqb _ _ _ = true |- _ =>
      apply normal_sort_eqb_spec in e;
      pose proof (compare_sort_relevance  _ _ e) as sorts end;
    rewrite <- sorts; destruct s; cbn in relevant; try discriminate; reflexivity.
Qed.

(** A source term converted to a reduct inherits every type of the reduct. *)
Lemma source_typing_of_reduct {Γ t t' A A0} :
  convSpec0 typing Σ Γ  t t' A -> typing Σ Γ t' A0 -> typing Σ Γ t A0.
Proof.
  intros reduction typed.
  exact (conv_typing wfΣ _  _ _ _ (conversion_retype wfΣ
    (conv_Sym typing Σ Γ  t t' A reduction) typed)).2.
Qed.

(** A cofixpoint or constructor value is certified at an inductive type,
    possibly under a stuck lift of that type; the inner certificate types the
    value at the inductive type itself. *)
Ltac whnf_inductive_type_of_head :=
  let cert := fresh "cert" in
  intro cert; unfold deep_normal_whnf in cert; depelim cert; try discriminate;
  try nf_up_absurd;
  try (match goal with
    | H : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as impossible;
      discriminate impossible
    end);
  try (do 3 eexists; eassumption);
  match goal with
  | H : certified_derivation Σ (nj_normal_whnf _ _ _ _ _ _),
    HW : certified_derivation Σ (nj_whnf _ (tUp _ _ _)) |- _ =>
      let inner := fresh "inner" in
      pose proof H as inner; depelim H; try discriminate; try nf_up_absurd;
      try (match goal with
        | H' : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
          pose proof (normal_derivation_neutral_nf Σ _ H') as impossible;
          discriminate impossible
        end);
      try (exfalso; discriminate (certified_whnf_up_body Σ _ _ _ _ HW).2);
      do 3 eexists; exact (normal_derivation_typing Σ _ inner)
  end.

Lemma cofix_whnf_inductive_type {Γ t idx nds nargs A nA s} :
  deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ i u args, typing Σ Γ t (tInd i u args).
Proof.
  whnf_inductive_type_of_head.
Qed.

Lemma inductive_typed_term_canonical_type_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t u i v args m B mA s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ t (tInd i v args) ->
  canonical_type_head m -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros bridge leftAtInd shape right converted.
  destruct (normal_canonical_type_certificate shape right) as [R sortedRight].
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_type_has_type Σ _ _ _ _ sortedRight)) as rightAtSort.
  destruct (annotated_typing_boundary leftAtInd) as [si sortedInd].
  destruct (annotated_typing_boundary rightAtSort) as [sr sortedSort].
  pose proof (converted_types_agree wfΣ typeInjective normalizes converted leftAtInd
    rightAtSort sortedInd
    (dn_whnf_ind Σ Γ i v args) (dn_whnf_sort Σ Γ R)) as agreement.
  depelim agreement.
  all: try solve [cbn [lift_core] in *; congruence].
  match goal with hc : convSpec0 _ _ _  (lift_core _) (lift_core _) (tSort _) |- _ =>
    cbn [lift_core] in hc;
    destruct (deep_ind_agreement_left (typeInjective Γ  _ _ _ _ _
      (dn_whnf_ind Σ Γ i v args) (dn_whnf_sort Σ Γ R) sortedInd sortedSort hc))
      as [(v' & args' & md & id & impossible & rest)
         |(v' & args' & md & id & vr & _ & _ & _ & _ & _ & _
           & [impossible|(sb & s1 & impossible)])];
    discriminate impossible
  end.
Qed.

(** A cofixpoint value inhabits an inductive family, whereas a sort,
    product, or inductive type inhabits a universe. Type injectivity keeps
    these forms separate through arbitrary conversion and context changes. *)
Theorem cofix_canonical_type_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t u idx nds nargs m A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  canonical_type_head m -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros bridge left shape right converted.
  unfold deep_normal in left. depelim left; try discriminate.
  destruct (cofix_whnf_inductive_type left3) as (i & v & args & typedReduct).
  destruct (normal_derivation_atom_sound wfΣ _ left2) as [_ reduction].
  pose proof (source_typing_of_reduct reduction typedReduct) as typed.
  exact (inductive_typed_term_canonical_type_no_confusion normalizes typeInjective
    bridge typed shape right converted).
Qed.

Lemma constructor_whnf_inductive_type {Γ t i ctor v args A nA s} :
  deep_normal_whnf Σ Γ t (nfConstruct i ctor v args) A nA s ->
  ∑ j u params, typing Σ Γ t (tInd j u params).
Proof.
  whnf_inductive_type_of_head.
Qed.

(** The same exclusion covers constructor forms, including eta-expanded
    records. It does not require constructor-tag or field injectivity. *)
Theorem constructor_canonical_type_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t u i ctor v args m A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfConstruct i ctor v args) A nA s ->
  canonical_type_head m -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros bridge left shape right converted.
  unfold deep_normal in left. depelim left; try discriminate.
  destruct (constructor_whnf_inductive_type left3) as (j & u' & params & typedReduct).
  destruct (normal_derivation_atom_sound wfΣ _ left2) as [_ reduction].
  pose proof (source_typing_of_reduct reduction typedReduct) as typed.
  exact (inductive_typed_term_canonical_type_no_confusion normalizes typeInjective
    bridge typed shape right converted).
Qed.

(** With explicit lifts the certified type may be a stuck lift of the
    positive inductive type; the inner certificate types the value at the
    inductive type itself, whose sort is relevant because lifts preserve
    the proof-irrelevance status of sorts. *)
Lemma leq_sort_is_sprop {s s'} :
  leq_sort Σ s s' -> Sort.is_sprop s = Sort.is_sprop s'.
Proof.
  destruct s, s'; cbn; intro l; try contradiction; reflexivity.
Qed.

Lemma cofix_whnf_positive_type {Γ t idx nds nargs A nA s} :
  deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  Sort.is_sprop s = false ->
  ∑ A0, typing Σ Γ t A0 × declarative_positive_type Σ Γ A0.
Proof.
  intros cert relevant. unfold deep_normal_whnf in cert. depelim cert; try discriminate; try nf_up_absurd.
  - eexists; split; [eassumption|eapply nonrecord_ind_type_positive; eassumption].
  - match goal with
    | H : certified_derivation Σ (nj_neutral _ _ (nfCoFix _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as impossible;
      discriminate impossible
    end.
  - match goal with
    | H : certified_derivation Σ (nj_normal_whnf _ _ _ _ _ _),
      HW : certified_derivation Σ (nj_whnf _ (tUp _ _ _)),
      HS : normal_sort_eqb _ s _ = true, HL : leq_sort _ _ _ |- _ =>
        pose proof H as inner;
        pose proof (normal_sort_eqb_relevance _ _ _ HS) as rel;
        apply relevance_is_sprop in rel;
        pose proof (leq_sort_is_sprop HL) as rel';
        depelim H; try discriminate; try nf_up_absurd
    end.
    + eexists; split; [exact (normal_derivation_typing Σ _ inner)|].
      eapply nonrecord_ind_type_positive; [eassumption|eassumption| |eassumption].
      congruence.
    + match goal with
      | H' : certified_derivation Σ (nj_neutral _ _ (nfCoFix _ _ _) _ _) |- _ =>
        pose proof (normal_derivation_neutral_nf Σ _ H') as impossible;
        discriminate impossible
      end.
    + exfalso; match goal with
      | HW : certified_derivation Σ (nj_whnf _ (tUp _ _ _)) |- _ =>
        discriminate (certified_whnf_up_body Σ _ _ _ _ HW).2
      end.
Qed.

Lemma cofix_positive_reduct {Γ t idx nds nargs A nA s} :
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ t' A' A0, deep_red_term Σ Γ t t' A' s × typing Σ Γ t' A0 × typing Σ Γ t A0 ×
    declarative_positive_type Σ Γ A0.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; try discriminate; try nf_up_absurd.
  destruct (cofix_whnf_positive_type cert3 e) as (A0 & typed & positive).
  destruct (normal_derivation_atom_sound wfΣ _ cert2) as [_ reduction].
  exists t', A', A0. split; [exact cert2|]. split; [exact typed|].
  split; [exact (source_typing_of_reduct reduction typed)|exact positive].
Qed.

(** At a positive type, a cofixpoint spine retains its opaque head during
    normalization: function eta, record eta, and proof erasure are excluded. *)
Lemma positive_cofix_whnf_form (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ defs idx args n A nA s T} :
  declarative_positive_type Σ Γ T ->
  typing Σ Γ (mkApps (tCoFix defs idx) args) T ->
  deep_normal_whnf Σ Γ (mkApps (tCoFix defs idx) args) n A nA s ->
  ∑ nds nargs, n = nfCoFix idx nds nargs.
Proof.
  intros positive typed cert. unfold deep_normal_whnf in cert. depelim cert.
  all: try (match goal with
    | H : certified_derivation Σ (nj_normal_whnf _ _ _ _ _ _),
      HW : certified_derivation Σ (nj_whnf _ (tUp _ _ _)) |- _ =>
        depelim H; try (exfalso; discriminate (certified_whnf_up_body Σ _ _ _ _ HW).2)
    end).
  all: try head_absurd.
  all: try solve [exfalso; eapply (positive_type_not_product wfΣ injective normalizes);
    eassumption].
  all: try solve [exfalso; eapply (positive_type_not_eta_record wfΣ injective normalizes);
    [exact positive|eapply declared_constructor_inductive'; eassumption|
     eassumption|exact typed|eassumption]].
  all: try solve [exfalso; match goal with
    | H : certified_derivation Σ (nj_neutral _ (mkApps (tCoFix _ _) _) _ _ _) |- _ =>
      exact (whne_not_mkApps_cofix _ _ _ _ (normal_derivation_neutral_whne wfΣ H))
    end].
  all: match goal with
  | node : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
    apply mkApps_notApp_inj in node as [heads spines];
      [noconf heads|reflexivity|reflexivity]
  end.
  all: do 2 eexists; reflexivity.
Qed.

Lemma positive_cofix_normal_form
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ defs idx args n A nA s T} :
  declarative_positive_type Σ Γ T ->
  typing Σ Γ (mkApps (tCoFix defs idx) args) T ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args) n A nA s ->
  ∑ nds nargs, n = nfCoFix idx nds nargs.
Proof.
  intros positive typed cert. unfold deep_normal in cert. depelim cert.
  - pose proof (whnf_whred_identity wfΣ normalizes injective
      (dn_whnf_cofix_app Σ Γ defs idx args) (deep_red_term_parts cert2).1) as node.
    subst t'. exact (positive_cofix_whnf_form normalizes injective positive typed cert3).
  - exfalso. eapply (positive_type_not_irrelevant wfΣ injective normalizes);
      [exact positive|exact typed|eassumption|].
    exists sSProp. split; [exact (deep_type_has_type Σ _ _ _ _ cert)|constructor; reflexivity].
Qed.

(** Cofixpoint block types, bodies, and application annotations may all
    differ by conversion. Both walks use only smaller child forms. *)
Theorem cofix_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ defs defs' idx args args' nds mds nargs margs A B nA mA s s'} :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  chain_mfixpoint Σ Γ defs defs' ->
  All2 (spine_entry_declarative_agreement Σ Γ) args args' ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args)
    (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ (mkApps (tCoFix defs' idx) args')
    (nfCoFix idx mds margs) B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) (nfCoFix idx mds margs) = true.
Proof.
  intros typesComplete elComplete termsComplete bridge blocks spines left right smaller.
  destruct (deep_normal_cofix_certificate left)
    as (mf & decl & ar & T & TL & reduced & declared & typed & guard & types & bodies & check & block & spine).
  destruct (deep_normal_cofix_certificate right)
    as (mf' & decl' & ar' & T' & TR & reduced' & declared' & typed' & guard' & types' & bodies' & check' & block' & spine').
  pose proof (whnf_whred_identity wfΣ normalizes injective
    (dn_whnf_cofix_app Σ Γ defs idx args) (deep_red_term_parts reduced).1) as node.
  pose proof (whnf_whred_identity wfΣ normalizes injective
    (dn_whnf_cofix_app Σ Δ defs' idx args') (deep_red_term_parts reduced').1) as node'.
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  pose proof (wf_local_fix_context (typing_wf_local typed) bodies) as wfLeft.
  pose proof (wf_local_fix_context (typing_wf_local typed') bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step elComplete termsComplete
    bridge wfLeft wfRight blocks block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  pose proof (spine_declarative_comparison_step typesComplete elComplete termsComplete
    bridge spines spine spine'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual argumentsEqual.
Qed.


(** Cofixpoint comparison with an arbitrary target form. Source agreement
    supplies the selected index, recursive block, and application spine. *)
Theorem cofix_comparison_from_agreement
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ defs idx args u nds nargs m A B nA mA s s' T} :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  term_comparison_below Σ bound ->
  declarative_positive_type Σ Γ T ->
  declarative_neutral_agree Σ Γ (mkApps (tCoFix defs idx) args) u ->
  convSpec0 typing Σ Γ  (mkApps (tCoFix defs idx) args) u T ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args)
    (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Γ u m B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) m = true.
Proof.
  intros typesComplete elComplete termsComplete positive agreement converted left right smaller.
  destruct (declarative_cofix_spine_left agreement)
    as (defs' & args' & node & blocks & spines). subst u.
  destruct (positive_cofix_normal_form normalizes injective positive
    (conv_typing wfΣ _  _ _ _ converted).2 right)
    as (mds & margs & shape). subst m.
  exact (cofix_declarative_comparison_step normalizes injective
    typesComplete elComplete termsComplete
    (normal_ctx_bridge_refl (typing_wf_local (conv_typing wfΣ _  _ _ _ converted).1))
    blocks spines left right smaller).
Qed.

(** The cofixpoint branch of the extended declarative injectivity
    hypothesis closes comparison once the smaller forms are comparable. *)
Theorem cofix_comparison_from_injectivity
    (normalizes : DeepNormalizationIn Σ) (typeInjective : DeepTypeCtorInjStatement Σ)
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ defs idx args u nds nargs m A B nA mA s s' T} :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  term_comparison_below Σ bound ->
  declarative_positive_type Σ Γ T ->
  declarative_opaque_head Σ Γ u ->
  convSpec0 typing Σ Γ  (mkApps (tCoFix defs idx) args) u T ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args)
    (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Γ u m B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) m = true.
Proof.
  intros typesComplete elComplete termsComplete positive opaque converted left right smaller.
  exact (cofix_comparison_from_agreement normalizes typeInjective
    typesComplete elComplete termsComplete positive
    (headInjective Γ _ _ _ positive (doh_cofix Σ Γ defs idx args) opaque converted)
    converted left right smaller).
Qed.

(** Conversion of arbitrary source terms whose certificates expose cofix
    forms. The indices, block conversions, and spine conversions are derived
    from declarative injectivity at the exposed heads. *)
Theorem cofix_normal_forms_comparison_from_injectivity
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t u idx idx' nds mds nargs margs A B nA mA s s' T} :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  convSpec0 typing Σ Γ  t u T ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ u (nfCoFix idx' mds margs) B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) (nfCoFix idx' mds margs) = true.
Proof.
  intros typesComplete elComplete termsComplete bridge converted left right smaller.
  unfold deep_normal in left. depelim left; try discriminate.
  destruct (cofix_whnf_positive_type left3 e) as (A0 & typedPositive & positive).
  destruct (deep_normal_whnf_cofix_shape left3)
    as (defs & decl & args & R & node & declared & guard & types & bodies & check & block & spine).
  subst t'.
  pose proof (normal_derivation_typing Σ _ left3) as typed.
  destruct (deep_normal_cofix_certificate right)
    as (defs' & decl' & args' & R' & TR & reduced' & declared' & typed' & guard' & types' & bodies' & check' & block' & spine').
  pose proof (conversion_retype wfΣ
    (normal_reduct_conversion bridge left2 reduced' converted) typedPositive) as headsConverted.
  destruct (declarative_cofix_spine_left
    (headInjective Γ _ _ _ positive
      (doh_cofix Σ Γ defs idx args) (doh_cofix Σ Γ defs' idx' args') headsConverted))
    as (mf & ar & headNode & blocks & spines).
  apply mkApps_notApp_inj in headNode as [heads arguments]; [|reflexivity|reflexivity].
  noconf heads. subst ar.
  pose proof (wf_local_fix_context (typing_wf_local typed) bodies) as wfLeft.
  pose proof (wf_local_fix_context (typing_wf_local typed') bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step elComplete termsComplete
    bridge wfLeft wfRight blocks block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  pose proof (spine_declarative_comparison_step typesComplete elComplete termsComplete
    bridge spines spine spine'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual argumentsEqual.
Qed.


(** Generated indexed discriminators distinguish constructor tags after
    reduction, including across converted ambient contexts. *)
Theorem indexed_constructor_normal_form_tags_equal
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T -> k = k'.
Proof.
  intros bridge declared declared' relevant noParameters indices fields finite noEta
    allowed left right converted.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & rest).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & rest').
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  exact (indexed_constructor_tags_equal injective normalizes declared relevant noParameters
    indices fields finite noEta allowed headsConverted).
Qed.

(** Constructor comparison for arbitrary sources whose certificates expose
    indexed constructor forms. The declaration supplies tags and field
    conversions; the induction hypothesis compares only smaller field forms. *)
Theorem indexed_constructor_normal_forms_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared declared' relevant noParameters indices fields finite noEta
    allowed left right converted smaller.
  pose proof (deep_normal_construct_plain_no_variance declared noEta left) as plain.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (indexed_constructor_tags_equal injective normalizes declared relevant noParameters
    indices fields finite noEta allowed headsConverted) as tags.
  subst k'.
  pose proof (observer_tag_elimination_any _ allowed) as unrestricted.
  assert (fieldElimination : forall field d, nth_error cd.(cstr_args) field = Some d ->
    is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ×
    is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u])).
  { intros field d atField. rw unrestricted. split; reflexivity. }
  pose proof (indexed_constructor_arguments_convert injective normalizes declared relevant noParameters
    indices fields finite noEta fieldElimination headsConverted) as agreement.
  pose proof (args_declarative_comparison_step termsComplete bridge agreement formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (plain_constructor_instances normalizes injective declared plain headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** The generated case exposes all fields to one neutral handler. Source
    injectivity then compares fields without any normal-form comparison. *)
Theorem constructor_spine_observer_fields_convert
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' handler U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    (Sort.super observer_tag_sort) (tSort observer_tag_sort)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant consistent parameterCount indicesAssumptions fields
    finite noEta allowed typedConstructor typedHandler head ordinary plain neutral converted.
  pose proof (constructor_spine_observer_typing_parameter_lets declared consistent parameterCount
    indicesAssumptions fields finite noEta allowed typedConstructor typedHandler) as observed.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)) in *.
  set (ci := mk_case_info ind md.(ind_npars) Relevant).
  set (p := parameterized_observer_predicate ind md id u pars indices
    (tSort observer_tag_sort) (Sort.super observer_tag_sort)).
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (constructor_spine_observer_body ctor Δ handler)).
  set (br := mk_branch (cstr_branch_context ind md cd)
    (constructor_spine_observer_body ctor Δ handler ctor cd)).
  change (typing Σ Γ (tCase ci p (tConstruct ind ctor u args) brs)
    (tSort observer_tag_sort)) in observed.
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies. now rw nth_error_mapi (proj2 declared). }
  assert (matches : convSpec0 typing Σ Γ
    (tCase ci p (tConstruct ind ctor u args) brs)
    (tCase ci p (tConstruct ind ctor u' args') brs) (tSort observer_tag_sort)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ observed).
    intros A atA. exact (conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  destruct (constructor_case_branch_data (conv_typing wfΣ _  _ _ _ matches).2)
    as (br1 & atBranch1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  pose proof (fields ctor cd (proj2 declared)) as fieldAssumptions.
  assert (cache : context_assumptions (cstr_branch_context ind md cd) = #|cd.(cstr_args)|).
  { rw (observer_assumption_context_length _ (observer_assumption_context_expand_lets
      md.(ind_params) cd.(cstr_args) fieldAssumptions)).
    apply expand_lets_ctx_length. }
  change (#|args| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity.
  change (#|args'| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity'.
  assert (count : #|List.skipn md.(ind_npars) args| = #|cd.(cstr_args)|).
  { rw List.length_skipn. unfold br in arity. cbn in arity.
    rw cache in arity. lia. }
  assert (count' : #|List.skipn md.(ind_npars) args'| = #|cd.(cstr_args)|).
  { rw List.length_skipn. unfold br in arity'. cbn in arity'.
    rw cache in arity'. lia. }
  pose proof (converted_constructor_case_results wfΣ injective normalizes (ci := ci)
    (proj1 declared) relevant atBranch atBranch arity arity' observed converted) as results.
  change (convSpec0 typing Σ Γ  (iota_red md.(ind_npars) p args br)
    (iota_red md.(ind_npars) p args' br) (tSort observer_tag_sort)) in results.
  unfold br in results.
  rw (constructor_spine_observer_branch_iota_parameter_lets fieldAssumptions count)
    (constructor_spine_observer_branch_iota_parameter_lets fieldAssumptions count') in results.
  pose proof (headInjective Γ _ _ _ (dpt_sort Σ Γ observer_tag_sort)
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _))
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _)) results) as agreement.
  pose proof (observer_declarative_spine_arguments head head agreement) as arguments.
  assert (assumptions : context_assumptions (List.rev Δ) = #|cd.(cstr_args)|).
  { unfold Δ. now rw context_assumptions_rev inst_case_context_assumptions cache. }
  unfold app_spine in arguments.
  now rw (observer_app_spine_arguments (List.rev Δ) _ _ []
      (List.skipn md.(ind_npars) args) ltac:(rw assumptions; symmetry; exact count))
    (observer_app_spine_arguments (List.rev Δ) _ _ []
      (List.skipn md.(ind_npars) args') ltac:(rw assumptions; symmetry; exact count')) in arguments.
Qed.

(** Field injectivity at any positive observer result type, including a
    neutral proposition when only Prop elimination is available. *)
Theorem constant_spine_observer_fields_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' X sx handler fallback U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ X (tSort sx) -> typing Σ Γ fallback X ->
  declarative_positive_type Σ Γ X ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    sx (lift0 #|inst_case_context pars u (cstr_branch_context ind md cd)| X)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant consistent parameterCount finite noEta allowed typedConstructor typedX typedFallback positive typedHandler head ordinary plain neutral converted.
  pose proof (constant_spine_observer_typing_with_lets declared consistent parameterCount
    finite noEta allowed typedConstructor typedX typedFallback typedHandler) as observed.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx)).
  set (p := parameterized_observer_predicate ind md id u pars indices
    X sx).
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (constant_spine_observer_body ctor Δ X sx handler fallback)).
  set (br := mk_branch (cstr_branch_context ind md cd)
    (constant_spine_observer_body ctor Δ X sx handler fallback ctor cd)).
  change (typing Σ Γ (tCase ci p (tConstruct ind ctor u args) brs)
    X) in observed.
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies. now rw nth_error_mapi (proj2 declared). }
  assert (matches : convSpec0 typing Σ Γ
    (tCase ci p (tConstruct ind ctor u args) brs)
    (tCase ci p (tConstruct ind ctor u' args') brs) X).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ observed).
    intros A atA. exact (conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  destruct (constructor_case_branch_data (conv_typing wfΣ _  _ _ _ matches).2)
    as (br1 & atBranch1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  assert (cache : context_assumptions (cstr_branch_context ind md cd) =
    context_assumptions cd.(cstr_args)).
  { unfold cstr_branch_context. apply context_assumptions_expand_lets_ctx. }
  change (#|args| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity.
  change (#|args'| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity'.
  assert (count : #|List.skipn md.(ind_npars) args| = context_assumptions cd.(cstr_args)).
  { rw List.length_skipn. unfold br in arity. cbn in arity.
    rw cache in arity. lia. }
  assert (count' : #|List.skipn md.(ind_npars) args'| = context_assumptions cd.(cstr_args)).
  { rw List.length_skipn. unfold br in arity'. cbn in arity'.
    rw cache in arity'. lia. }
  pose proof (converted_constructor_case_results wfΣ injective normalizes (ci := ci)
    (proj1 declared) relevant atBranch atBranch arity arity' observed converted) as results.
  change (convSpec0 typing Σ Γ  (iota_red md.(ind_npars) p args br)
    (iota_red md.(ind_npars) p args' br) X) in results.
  unfold br in results.
  rw (constant_spine_observer_branch_iota_with_lets count)
    (constant_spine_observer_branch_iota_with_lets count') in results.
  pose proof (headInjective Γ _ _ _ positive
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _))
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _)) results) as agreement.
  pose proof (observer_declarative_spine_arguments head head agreement) as arguments.
  assert (assumptions : context_assumptions (List.rev Δ) = context_assumptions cd.(cstr_args)).
  { unfold Δ. now rw context_assumptions_rev inst_case_context_assumptions cache. }
  unfold app_spine in arguments.
  now rw (observer_app_spine_arguments (List.rev Δ) _ _ []
      (List.skipn md.(ind_npars) args) ltac:(rw assumptions; symmetry; exact count))
    (observer_app_spine_arguments (List.rev Δ) _ _ []
      (List.skipn md.(ind_npars) args') ltac:(rw assumptions; symmetry; exact count')) in arguments.
Qed.

Theorem prop_spine_observer_fields_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' X handler fallback U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ X (tSort sProp) -> typing Σ Γ fallback X ->
  whne Σ Γ X ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    sProp (lift0 #|inst_case_context pars u (cstr_branch_context ind md cd)| X)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant consistent parameterCount finite noEta allowed typedConstructor typedX typedFallback neutralX
    typedHandler head ordinary plain neutral converted.
  exact (constant_spine_observer_fields_convert_with_lets normalizes injective headInjective
    declared relevant consistent parameterCount finite noEta allowed typedConstructor typedX typedFallback
    (dpt_neutral Σ Γ X sProp neutralX typedX eq_refl)
    typedHandler head ordinary plain neutral converted).
Qed.

Definition observer_proposition_name : binder_annot name :=
  {| binder_name := nAnon;
     binder_relevance := relevance_of_sort (Sort.super sProp) |}.

Definition observer_proof_name : binder_annot name :=
  {| binder_name := nAnon; binder_relevance := relevance_of_sort (sProp : sort) |}.

(** An inhabited proposition supplies a substitution for a fresh proposition
    and its fresh proof. The proposition remains neutral while observing
    constructor fields. *)
Lemma fresh_observer_proposition {Γ P p} :
  typing Σ Γ P (tSort sProp) -> typing Σ Γ p P ->
  let declarations :=
    [vass observer_proof_name sProp (tRel 0);
     vass observer_proposition_name (Sort.super sProp) (tSort sProp)] in
  wf_local Σ (Γ ,,, declarations) ×
  typing Σ (Γ ,,, declarations) (tRel 1) (tSort sProp) ×
  typing Σ (Γ ,,, declarations) (tRel 0) (tRel 1) ×
  subslet Σ Γ [p; P] declarations.
Proof.
  intros typedP typedp. cbn zeta.
  pose proof (typing_wf_local typedP) as wfΓ.
  pose proof (type_Sort Σ Γ sProp wfΓ (typing_wf_sort wfΣ typedP)) as sortedProp.
  assert (judgeP : lift_typing typing Σ Γ
    (j_vass_s observer_proposition_name (tSort sProp) (Sort.super sProp))).
  { split; [exact tt|]. exists (Sort.super sProp).
    split; [exact sortedProp|]. now split. }
  pose proof (localenv_cons_abs wfΓ judgeP) as wfP.
  pose proof (type_Rel Σ _ 0 _ wfP eq_refl) as typedVariableP.
  change (typing Σ
    (Γ ,, vass observer_proposition_name (Sort.super sProp) (tSort sProp))
    (tRel 0) (tSort sProp)) in typedVariableP.
  assert (judgep : lift_typing typing Σ
    (Γ ,, vass observer_proposition_name (Sort.super sProp) (tSort sProp))
    (j_vass_s observer_proof_name (tRel 0) sProp)).
  { split; [exact tt|]. exists sProp.
    split; [exact typedVariableP|]. now split. }
  pose proof (localenv_cons_abs wfP judgep) as wfPp.
  split; [exact wfPp|].
  split; [exact (type_Rel Σ _ 1 _ wfPp eq_refl)|].
  split; [exact (type_Rel Σ _ 0 _ wfPp eq_refl)|].
  apply cons_let_ass; [exact (subslet_ass_tip typedP)|].
  rw (subst_rel_eq [P] 0 0 P 0 eq_refl eq_refl) lift0_id. exact typedp.
Qed.

(** A fresh handler is inhabited by the constant function returning Type₀.
    Substituting that inhabitant removes the auxiliary context from the field
    conversions supplied by declarative neutral injectivity. *)
Theorem constructor_spine_observer_fields_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' handler U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    (Sort.super observer_tag_sort) (tSort observer_tag_sort)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant consistent parameterCount finite noEta allowed
    typedConstructor typedHandler head ordinary plain neutral converted.
  pose proof (typing_wf_local typedConstructor) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedX.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedFallback.
  exact (constant_spine_observer_fields_convert_with_lets normalizes injective headInjective
    declared relevant consistent parameterCount finite noEta allowed typedConstructor
    typedX typedFallback (dpt_sort Σ Γ observer_tag_sort)
    typedHandler head ordinary plain neutral converted).
Qed.

Theorem parameterized_constructor_fields_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant finite noEta allowed converted.
  destruct (conv_typing wfΣ _  _ _ _ converted) as [typed typed'].
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount principal]].
  set (pars := firstn md.(ind_npars) args) in *.
  set (indices := cstr_node_indices ind md cd u args) in *.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)).
  pose proof (constructor_observer_branch_contexts declared typed ctor cd (proj2 declared)) as wfΔ.
  change (wf_local Σ (Γ ,,, Δ)) in wfΔ.
  pose proof (type_Sort Σ (Γ ,,, Δ) observer_tag_sort wfΔ
    (wf_sort_super (wf_sort_type0 Σ))) as sortedResult.
  pose proof (type_annotated_prod sortedResult) as sortedHandler.
  set (H := it_mkProd_or_LetIn Δ (Sort.super observer_tag_sort) (tSort observer_tag_sort)) in *.
  set (sH := it_sort_of_prod Δ (Sort.super observer_tag_sort)) in *.
  pose proof (type_annotated_lambda_prod
    (type_Sort Σ (Γ ,,, Δ) Sort.type0 wfΔ (wf_sort_type0 Σ)) sortedResult) as typedConstant.
  set (constant := it_mkLambda_or_LetIn Δ (tSort observer_tag_sort)
    (Sort.super observer_tag_sort) (tSort Sort.type0)) in *.
  pose proof (typing_wf_local typed) as wfΓ.
  set (handlerName := {| binder_name := nAnon; binder_relevance := relevance_of_sort sH |}).
  assert (judge : lift_typing typing Σ Γ (j_vass_s handlerName H sH)).
  { split; [exact tt|]. exists sH. split; [exact sortedHandler|]. constructor; now split. }
  set (Γh := Γ ,, vass handlerName sH H).
  assert (wfHandlerContext : wf_local Σ Γh).
  { exact (localenv_cons_abs wfΓ judge). }
  assert (closedCache : closedn_ctx #|pars| (cstr_branch_context ind md cd)).
  { pose proof (closed_wf_local wfΣ
      (PCUICConversionBoundary.conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent)) as closedTelescope.
    rw app_context_nil_l /cstr_telescope -subst_instance_app_ctx
      closedn_subst_instance_context in closedTelescope.
    rw parameterCount -(onNpars (on_declared_inductive (proj1 declared)).1).
    exact (closed_ctx_expand_lets _ _ closedTelescope). }
  assert (contextLift : inst_case_context (map (lift0 1) pars) u (cstr_branch_context ind md cd) =
    lift_context 1 0 Δ).
  { unfold Δ. symmetry. exact (observer_lift_inst_case_context 1 pars u _ closedCache). }
  pose proof (type_Rel Σ Γh 0 (vass handlerName sH H) wfHandlerContext eq_refl) as typedHandler.
  change (typing Σ Γh (tRel 0) (lift0 1 H)) in typedHandler.
  unfold H in typedHandler. rw lift_it_mkProd_or_LetIn in typedHandler.
  cbn -[lift_context] in typedHandler. rw -contextLift in typedHandler.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ wfHandlerContext principal)
    as liftedConstructor.
  change (typing Σ Γh (tConstruct ind ctor u (map (lift0 1) args))
    (tInd ind u (map (lift0 1) (pars ++ indices)))) in liftedConstructor.
  rw map_app in liftedConstructor.
  pose proof (weakening_convSpec0_0 (wfΣ := wfΣ) (Γ' := [vass handlerName sH H])
    wfHandlerContext (typing_closed_context typed) converted) as liftedConversion.
  change (convSpec0 typing Σ Γh
    (tConstruct ind ctor u (map (lift0 1) args))
    (tConstruct ind ctor u' (map (lift0 1) args')) (lift0 1 U)) in liftedConversion.
  pose proof (constructor_spine_observer_fields_convert_with_lets normalizes injective headInjective
    (pars := map (lift0 1) pars) (indices := map (lift0 1) indices) declared relevant
    consistent ltac:(now rw length_map) finite noEta allowed
    liftedConstructor typedHandler eq_refl eq_refl eq_refl
    (dn_whne_rel Σ Γh 0 eq_refl) liftedConversion) as observedFields.
  rw -!map_skipn in observedFields.
  apply All2_map_inv in observedFields.
  assert (fieldConversions : All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')).
  { eapply All2_impl; [exact observedFields|].
    intros a b [T compared].
    pose proof (substitution_convSpec0_0 (wfΣ := wfΣ)
      (subslet_ass_tip (na := handlerName) (sT := sH) typedConstant)
      wfHandlerContext compared) as substituted.
    rw (simpl_subst_k [constant] a 0 1 eq_refl)
      (simpl_subst_k [constant] b 0 1 eq_refl) in substituted.
    eexists. exact substituted. }
  exact fieldConversions.
Qed.

Theorem parameterized_constructor_arguments_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
Proof.
  intros declared relevant finite noEta plain allowed converted.
  pose proof (parameterized_constructor_fields_convert_with_lets normalizes injective
    headInjective declared relevant finite noEta allowed converted) as fieldConversions.
  destruct (constructor_parameters_convert injective normalizes declared declared converted)
    as [parameterConversions|[vr variance]]; [|congruence].
  pose proof (All2_app _ _ _ _ _ _ _ parameterConversions fieldConversions) as arguments.
  now rw !firstn_skipn in arguments.
Qed.

Theorem parameterized_constructor_arguments_convert
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
Proof.
  intros declared relevant _ _ finite noEta plain allowed converted.
  exact (parameterized_constructor_arguments_convert_with_lets normalizes injective headInjective
    declared relevant finite noEta plain allowed converted).
Qed.


Theorem parameterized_constructor_fields_convert_at_prop_variable_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U proposition fallback} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  option_map decl_body (nth_error Γ proposition) = Some None ->
  typing Σ Γ (tRel proposition) (tSort sProp) ->
  typing Σ Γ fallback (tRel proposition) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant finite noEta allowed propositionAssumption typedProposition typedFallback converted.
  destruct (conv_typing wfΣ _  _ _ _ converted) as [typed typed'].
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount principal]].
  set (pars := firstn md.(ind_npars) args) in *.
  set (indices := cstr_node_indices ind md cd u args) in *.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)).
  pose proof (constructor_observer_branch_contexts declared typed ctor cd (proj2 declared)) as wfΔ.
  change (wf_local Σ (Γ ,,, Δ)) in wfΔ.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ typedProposition) as sortedResult.
  change (typing Σ (Γ ,,, Δ) (lift0 #|Δ| (tRel proposition)) (tSort sProp))
    in sortedResult.
  pose proof (type_annotated_prod sortedResult) as sortedHandler.
  set (H := it_mkProd_or_LetIn Δ sProp (lift0 #|Δ| (tRel proposition))) in *.
  set (sH := it_sort_of_prod Δ sProp) in *.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ typedFallback) as liftedFallback.
  pose proof (type_annotated_lambda_prod liftedFallback sortedResult) as typedConstant.
  set (constant := it_mkLambda_or_LetIn Δ (lift0 #|Δ| (tRel proposition))
    sProp (lift0 #|Δ| fallback)) in *.
  pose proof (typing_wf_local typed) as wfΓ.
  set (handlerName := {| binder_name := nAnon; binder_relevance := relevance_of_sort sH |}).
  assert (judge : lift_typing typing Σ Γ (j_vass_s handlerName H sH)).
  { split; [exact tt|]. exists sH. split; [exact sortedHandler|]. constructor; now split. }
  set (Γh := Γ ,, vass handlerName sH H).
  assert (wfHandlerContext : wf_local Σ Γh).
  { exact (localenv_cons_abs wfΓ judge). }
  assert (closedCache : closedn_ctx #|pars| (cstr_branch_context ind md cd)).
  { pose proof (closed_wf_local wfΣ
      (PCUICConversionBoundary.conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent)) as closedTelescope.
    rw app_context_nil_l /cstr_telescope -subst_instance_app_ctx
      closedn_subst_instance_context in closedTelescope.
    rw parameterCount -(onNpars (on_declared_inductive (proj1 declared)).1).
    exact (closed_ctx_expand_lets _ _ closedTelescope). }
  assert (contextLift : inst_case_context (map (lift0 1) pars) u (cstr_branch_context ind md cd) =
    lift_context 1 0 Δ).
  { unfold Δ. symmetry. exact (observer_lift_inst_case_context 1 pars u _ closedCache). }
  pose proof (type_Rel Σ Γh 0 (vass handlerName sH H) wfHandlerContext eq_refl) as typedHandler.
  change (typing Σ Γh (tRel 0) (lift0 1 H)) in typedHandler.
  unfold H in typedHandler. rw lift_it_mkProd_or_LetIn in typedHandler.
  rw Nat.add_0_r in typedHandler.
  assert (codomainLift : lift 1 #|Δ| (lift0 #|Δ| (tRel proposition)) =
    lift0 #|lift_context 1 0 Δ| (tRel (S proposition))).
  { rw lift_context_length !lift_rel_ge; try lia. f_equal. lia. }
  rw codomainLift -contextLift in typedHandler.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ
    wfHandlerContext typedProposition) as liftedProposition.
  change (typing Σ Γh (tRel (S proposition)) (tSort sProp)) in liftedProposition.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ
    wfHandlerContext typedFallback) as handlerFallback.
  change (typing Σ Γh (lift0 1 fallback) (tRel (S proposition))) in handlerFallback.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ wfHandlerContext principal)
    as liftedConstructor.
  change (typing Σ Γh (tConstruct ind ctor u (map (lift0 1) args))
    (tInd ind u (map (lift0 1) (pars ++ indices)))) in liftedConstructor.
  rw map_app in liftedConstructor.
  pose proof (weakening_convSpec0_0 (wfΣ := wfΣ) (Γ' := [vass handlerName sH H])
    wfHandlerContext (typing_closed_context typed) converted) as liftedConversion.
  change (convSpec0 typing Σ Γh
    (tConstruct ind ctor u (map (lift0 1) args))
    (tConstruct ind ctor u' (map (lift0 1) args')) (lift0 1 U)) in liftedConversion.
  pose proof (prop_spine_observer_fields_convert_with_lets normalizes injective headInjective
    (pars := map (lift0 1) pars) (indices := map (lift0 1) indices) declared relevant
    consistent ltac:(now rw length_map) finite noEta allowed
    liftedConstructor liftedProposition handlerFallback
    (dn_whne_rel Σ Γh (S proposition) propositionAssumption) typedHandler eq_refl eq_refl eq_refl
    (dn_whne_rel Σ Γh 0 eq_refl) liftedConversion) as observedFields.
  rw -!map_skipn in observedFields.
  apply All2_map_inv in observedFields.
  assert (fieldConversions : All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')).
  { eapply All2_impl; [exact observedFields|].
    intros a b [T compared].
    pose proof (substitution_convSpec0_0 (wfΣ := wfΣ)
      (subslet_ass_tip (na := handlerName) (sT := sH) typedConstant)
      wfHandlerContext compared) as substituted.
    rw (simpl_subst_k [constant] a 0 1 eq_refl)
      (simpl_subst_k [constant] b 0 1 eq_refl) in substituted.
    eexists. exact substituted. }
  exact fieldConversions.
Qed.

(** Restricted elimination observes fields in Prop. Fresh variables keep the
    result proposition neutral; an inhabited proposition removes them again. *)
Theorem parameterized_constructor_fields_convert_prop_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U P p} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ P (tSort sProp) -> typing Σ Γ p P ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant finite noEta allowed typedP typedp converted.
  destruct (fresh_observer_proposition typedP typedp)
    as [wfFresh [typedVariableP [typedVariablep replaceVariables]]].
  set (declarations :=
    [vass observer_proof_name sProp (tRel 0);
     vass observer_proposition_name (Sort.super sProp) (tSort sProp)]) in *.
  pose proof (weakening_convSpec0_0 (wfΣ := wfΣ) (Γ' := declarations)
    wfFresh (typing_closed_context typedP) converted) as liftedConversion.
  change (convSpec0 typing Σ (Γ ,,, declarations)
    (tConstruct ind ctor u (map (lift0 2) args))
    (tConstruct ind ctor u' (map (lift0 2) args')) (lift0 2 U)) in liftedConversion.
  pose proof (parameterized_constructor_fields_convert_at_prop_variable_with_lets normalizes
    (Γ := Γ ,,, declarations) (proposition := 1)
    injective headInjective declared relevant finite noEta allowed
    eq_refl typedVariableP typedVariablep liftedConversion) as observations.
  rw -!map_skipn in observations.
  apply All2_map_inv in observations.
  eapply All2_impl; [exact observations|].
  intros a b [T compared].
  pose proof (substitution_convSpec0_0 (wfΣ := wfΣ)
    replaceVariables wfFresh compared) as substituted.
  rw (simpl_subst_k [p; P] a 0 2 eq_refl)
    (simpl_subst_k [p; P] b 0 2 eq_refl) in substituted.
  eexists. exact substituted.
Qed.

Theorem prop_constructor_fields_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args').
Proof.
  intros declared relevant prop finite noEta allowed converted.
  pose proof (conv_typing wfΣ _  _ _ _ converted).1 as typed.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (type_Construct Σ Γ ind ctor u args md id cd (typing_wf_local typed)
    declared consistent walk) as principal.
  pose proof (PCUICConversionBoundary.conv_boundary_cstr_type_sorting
    (typing_wf_local typed) declared consistent walk) as sorted.
  rw prop in sorted.
  exact (parameterized_constructor_fields_convert_prop_with_lets normalizes injective headInjective
    declared relevant finite noEta allowed sorted principal converted).
Qed.

Theorem prop_constructor_arguments_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
Proof.
  intros declared relevant prop finite noEta plain allowed converted.
  pose proof (prop_constructor_fields_convert_with_lets normalizes injective headInjective
    declared relevant prop finite noEta allowed converted) as fieldConversions.
  destruct (constructor_parameters_convert injective normalizes declared declared converted)
    as [parameterConversions|[vr variance]]; [|congruence].
  pose proof (All2_app _ _ _ _ _ _ _ parameterConversions fieldConversions) as arguments.
  now rw !firstn_skipn in arguments.
Qed.

Theorem parameterized_construct_nonrecord_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ i ctor ctor' u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct i ctor u args) (tConstruct i ctor' u' args') T ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor' u' args')
    (nfConstruct i ctor' (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor' (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord relevant indexAssumptions fields
    finite allowed converted left right smaller.
  pose proof (parameterized_constructor_tags_equal injective normalizes declaration relevant
    indexAssumptions fields finite nonrecord allowed converted) as tags.
  subst ctor'.
  pose proof (deep_normal_whnf_construct_plain_no_variance _ _ _ _ _ _ _ _ _ _ _ _
    declaration nonrecord left) as plain.
  pose proof (parameterized_constructor_arguments_convert normalizes injective headInjective declaration relevant
    indexAssumptions fields finite nonrecord plain allowed converted) as agreement.
  exact (construct_nonrecord_field_comparison_step normalizes injective termsComplete bridge
    declaration nonrecord converted agreement left right smaller).
Qed.

Theorem parameterized_constructor_normal_forms_comparison_step_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared declared' relevant finite noEta
    allowed left right converted smaller.
  pose proof (deep_normal_construct_plain_no_variance declared noEta left) as plain.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (parameterized_constructor_tags_equal_with_lets injective normalizes declared relevant
    finite noEta allowed headsConverted) as tags.
  subst k'.
  pose proof (parameterized_constructor_arguments_convert_with_lets normalizes injective headInjective declared relevant
    finite noEta plain allowed headsConverted) as agreement.
  pose proof (args_declarative_comparison_step termsComplete bridge agreement formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (plain_constructor_instances normalizes injective declared plain headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem parameterized_constructor_normal_forms_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared declared' relevant indices fields finite noEta
    allowed left right converted smaller.
  pose proof (deep_normal_construct_plain_no_variance declared noEta left) as plain.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (parameterized_constructor_tags_equal injective normalizes declared relevant
    indices fields finite noEta allowed headsConverted) as tags.
  subst k'.
  pose proof (parameterized_constructor_arguments_convert normalizes injective headInjective declared relevant
    indices fields finite noEta plain allowed headsConverted) as agreement.
  pose proof (args_declarative_comparison_step termsComplete bridge agreement formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (plain_constructor_instances normalizes injective declared plain headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** Constructors with parameters but no fields compare by type injectivity
    and the recursive comparison of their parameter forms. *)
Theorem parameter_only_constructor_normal_forms_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> cd.(cstr_args) = [] ->
  declared_constructor Σ (i, k') md id cd' -> cd'.(cstr_args) = [] ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared noFields declared' noFields' relevant indices fields
    finite noEta allowed left right converted smaller.
  pose proof (deep_normal_construct_plain_no_variance declared noEta left) as plain.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (parameterized_constructor_tags_equal injective normalizes declared relevant indices
    fields finite noEta allowed headsConverted) as tags.
  destruct (constructor_parameter_only_arguments_convert injective normalizes declared noFields
    declared' noFields' headsConverted) as [agreement|[vr variance]]; [|congruence].
  pose proof (args_declarative_comparison_step termsComplete bridge agreement formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (plain_constructor_instances normalizes injective declared plain headsConverted) as instances.
  subst k'. cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** For nullary indexed families the discriminator completes comparison
    of arbitrary source terms; there are no field comparisons to recurse on. *)
Theorem indexed_nullary_constructor_normal_forms_comparison
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    branchDecl.(cstr_args) = []) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros bridge declared declared' relevant noParameters indices noFields finite noEta
    allowed left right converted.
  pose proof (deep_normal_construct_plain_no_variance declared noEta left) as plain.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  assert (fields : forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)).
  { intros j branchDecl atBranch. rw (noFields j branchDecl atBranch). constructor. }
  pose proof (indexed_constructor_tags_equal injective normalizes declared relevant noParameters
    indices fields finite noEta allowed headsConverted) as tags.
  assert (emptyArgs : args = []).
  { pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
      wfΣ declared typedL) as walk.
    pose proof (ctx_inst_length walk) as count.
    rw /cstr_telescope noParameters (noFields k cd (proj2 declared)) in count.
    cbn in count. destruct args; [reflexivity|discriminate]. }
  assert (emptyArgs' : args' = []).
  { pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
      wfΣ declared' typedR) as walk.
    pose proof (ctx_inst_length walk) as count.
    rw /cstr_telescope noParameters (noFields k' cd' (proj2 declared')) in count.
    cbn in count. destruct args'; [reflexivity|discriminate]. }
  subst args args' k'.
  pose proof (deep_args_nil_form Σ Γ _ nargs formsL) as ->.
  pose proof (deep_args_nil_form Σ Δ _ margs formsR) as ->.
  pose proof (plain_constructor_instances normalizes injective declared plain headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** A constructor form cannot coincide with a neutral form when its indexed
    family admits the generated discriminator. *)
Theorem parameterized_constructor_neutral_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ t v i k X nargs m md id cd A B nA mA s s' T} :
  declared_constructor Σ (i, k) md id cd ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k X nargs) A nA s ->
  neutral_nf m = true -> deep_normal Σ Γ v m B mA s' ->
  convSpec0 typing Σ Γ  t v T -> False.
Proof.
  intros declared relevant indices fields finite noEta allowed
    left neutralForm right converted.
  destruct (deep_normal_construct_head_certificate declared noEta left) as (uC & args & mdL & idL & cdL & TL & reduced & rest).
  destruct (deep_normal_neutral_reduction_certificate Σ _ _ _ _ _ _ neutralForm right)
    as (v' & T' & B' & mA' & sr & reduced' & neutral & rest').
  pose proof (normal_reduct_conversion
    (normal_ctx_bridge_refl (typing_wf_local (conv_typing wfΣ _  _ _ _ converted).1))
    reduced reduced' converted) as headsConverted.
  exact (parameterized_constructor_neutral_distinct injective normalizes declared relevant
    indices fields finite noEta allowed headsConverted
    (normal_derivation_neutral_whne wfΣ neutral)).
Qed.

(** A constructor form cannot coincide with a neutral form when its indexed
    family admits the generated discriminator. *)
Theorem indexed_constructor_neutral_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ t v i k X nargs m md id cd A B nA mA s s' T} :
  declared_constructor Σ (i, k) md id cd ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k X nargs) A nA s ->
  neutral_nf m = true -> deep_normal Σ Γ v m B mA s' ->
  convSpec0 typing Σ Γ  t v T -> False.
Proof.
  intros declared relevant noParameters indices fields finite noEta allowed left neutralForm right converted.
  exact (parameterized_constructor_neutral_normal_forms_no_confusion normalizes injective declared relevant
    indices fields finite noEta allowed left neutralForm right converted).

Qed.

(** Finite constructor families exclude cofixpoint normal forms, without
    a case observer or an elimination-sort restriction. *)
Theorem finite_constructor_cofix_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t v i k X nargs idx nds margs md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k X nargs) A nA s ->
  deep_normal Σ Δ v (nfCoFix idx nds margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T -> False.
Proof.
  intros bridge declared finite noEta left right converted.
  destruct (deep_normal_construct_head_certificate declared noEta left) as (uC & args & mdL & idL & cdL & TL & reduced & rest).
  destruct (deep_normal_cofix_certificate right)
    as (defs & decl & args' & R & TR & reduced' & rest').
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  exact (finite_constructor_not_cofix wfΣ injective normalizes declared finite headsConverted).
Qed.

(** At a positive type, an opaque cofixpoint cannot convert to a neutral
    head. This is the mixed-head branch of declarative injectivity. *)
Lemma converted_cofix_not_neutral
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ defs idx args u T} :
  declarative_positive_type Σ Γ T -> whne Σ Γ u ->
  convSpec0 typing Σ Γ  (mkApps (tCoFix defs idx) args) u T -> False.
Proof.
  intros positive neutral converted.
  destruct (declarative_cofix_spine_left
    (headInjective Γ _ _ _ positive (doh_cofix Σ Γ defs idx args)
      (doh_neutral Σ Γ u neutral) converted))
    as (defs' & args' & node & _). subst u.
  exact (whne_not_mkApps_cofix _ _ _ _ neutral).
Qed.

Theorem cofix_neutral_normal_forms_no_confusion
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ t u idx nds nargs m A B nA mA s s' T} :
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  neutral_nf m = true -> deep_normal Σ Γ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros left neutralForm right converted.
  unfold deep_normal in left. depelim left; try discriminate.
  destruct (cofix_whnf_positive_type left3 e) as (A0 & typedPositive & positive).
  destruct (deep_normal_whnf_cofix_shape left3)
    as (defs & decl & args & R & node & rest). subst t'.
  destruct (deep_normal_neutral_reduction_certificate Σ _ _ _ _ _ _ neutralForm right)
    as (u' & T' & B' & mA' & sr & reduced & neutral & rest').
  pose proof (conversion_retype wfΣ (normal_reduct_conversion
    (normal_ctx_bridge_refl (typing_wf_local (conv_typing wfΣ _  _ _ _ converted).1))
    left2 reduced converted) typedPositive) as headsConverted.
  exact (converted_cofix_not_neutral headInjective positive
    (normal_derivation_neutral_whne wfΣ neutral) headsConverted).
Qed.

(** Function eta cannot change a cofixpoint form into a lambda form,
    even when the ambient contexts and assigned types differ. *)
(** ** Primitive values

    A primitive value is typed at [prim_type p c], a weak-head neutral
    constant application sorted at a relevant sort, hence a positive type.
    Primitive values are opaque heads for the declarative injectivity
    hypothesis, which yields componentwise agreement and no confusion with
    every other head. *)
Lemma prim_type_positive {Γ p c cd} :
  wf_local Σ Γ -> declared_constant Σ c cd ->
  primitive_invariants (prim_val_tag p) cd ->
  primitive_typing_hyps typing Σ Γ p ->
  declarative_positive_type Σ Γ (prim_type p c).
Proof.
  intros wfΓ hd hinv hyps.
  assert (whnfP : whne Σ Γ (prim_type p c)).
  { destruct p as [tag m]; destruct m as [i|f|st|a]; cbn in hinv; destruct hinv as [_ hbod _]; simp prim_type.
    1-3: exact (dn_whne_const _ _ _ _ _ hd hbod).
    cbn zeta. exact (dn_whne_app _ _ _ _ _ _ _ _ _ (dn_whne_const _ _ _ _ _ hd hbod) eq_refl (quot_eliminator_headb_const _ _ _)). }
  destruct p as [tag m]; destruct m as [i|f|st|a].
  4: { eapply (dpt_neutral Σ Γ _ (sType a.(array_universe)) whnfP
         (PCUICAnnotatedTypingBoundary.prim_type_array_sorting (wfΣ := wfΣ) wfΓ hd hinv hyps)).
       reflexivity. }
  all: cbn in hinv; destruct hinv as [hcty hbod huniv].
  all: eapply (dpt_neutral Σ Γ _ (subst_instance_sort [] Sort.type0) whnfP); [|reflexivity].
  all: change (tSort (subst_instance_sort [] Sort.type0)) with ((tSort Sort.type0)@[[]]); rw -hcty; simp prim_type.
  all: refine (type_Const _ _ _ [] _ wfΓ hd _); rw huniv; reflexivity.
Qed.

Lemma prim_nf_certificate {Γ t n A nA s} :
  prim_nf n = true -> deep_normal Σ Γ t n A nA s ->
  ∑ p c cd A1 nA1 s0, deep_red_term Σ Γ t (tPrim p) A1 s ×
    typing Σ Γ t (prim_type p c) ×
    primitive_constant Σ (prim_val_tag p) = Some c ×
    declared_constant Σ c cd × primitive_invariants (prim_val_tag p) cd ×
    primitive_typing_hyps typing Σ Γ p ×
    deep_normal_whnf Σ Γ (tPrim p) n (prim_type p c) nA1 s0.
Proof.
  intros shape cert. unfold deep_normal in cert. depelim cert; try discriminate shape.
  pose proof (cert3' := cert3).
  destruct (normal_derivation_atom_sound wfΣ _ cert2) as [_ reduction].
  unfold deep_normal_whnf in cert3. depelim cert3; try discriminate shape.
  all: try (match goal with
    | H : certified_derivation Σ (nj_normal_whnf _ _ _ _ _ _),
      HW : certified_derivation Σ (nj_whnf _ (tUp _ _ _)) |- _ =>
        clear cert3'; pose proof (cert3' := H); depelim H; try discriminate shape;
        try (exfalso; discriminate (certified_whnf_up_body Σ _ _ _ _ HW).2)
    end).
  all: try solve [exfalso; match goal with h : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf Σ _ h) as hf; rw hf in shape; discriminate shape end].
  all: try solve [exfalso; match goal with h : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf Σ _ h) as hf; cbn in hf;
    destruct n; cbn in hf, shape; discriminate end].
  all: try solve [exfalso; match goal with H : prim_nf (nf_up _ _ ?n0) = true |- _ =>
    destruct n0; discriminate H end].
  all: try subst t'.
  all: pose proof (hT := normal_derivation_typing Σ _ cert3'); cbn [normalization_typing] in hT.
  all: destruct (inversion_tPrim hT) as (c' & cd & _ & hc & hd & hinv & hyps).
  all: match goal with hc0 : primitive_constant _ _ = Some _ |- _ =>
    rw hc0 in hc; injection hc as <- end.
  all: eexists _, _, cd, _, _, _; repeat split; try eassumption.
  all: first [exact cert2|exact cert3'|exact (source_typing_of_reduct reduction hT)].
Qed.
Theorem cofix_lambda_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t u idx nds nargs r sa sb nD nC nf A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ u (nfLambda r sa sb nD nC nf) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros bridge left right converted.
  destruct (cofix_positive_reduct left) as (t' & A' & A0 & reduced & typedPositive & _ & positive).
  destruct (deep_normal_lambda_reduction_certificate Σ _ _ _ _ _ _ _ _ _ _ _ right)
    as (u' & B' & reduced' & form).
  destruct (deep_normal_whnf_lambda_inv Σ _ _ _ _ _ _ _ _ _ _ _ form)
    as (na & Dom & Cod & node & rest). subst B'.
  pose proof (conversion_retype wfΣ
    (normal_reduct_conversion bridge reduced reduced' converted) typedPositive) as headsConverted.
  eapply (positive_type_not_product wfΣ typeInjective normalizes positive).
  - exact (conv_typing wfΣ _  _ _ _ headsConverted).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge (normal_derivation_typing Σ _ form)).
Qed.

Lemma proof_form_type_irrelevant {Γ t p A nA s} :
  deep_normal Σ Γ t (nfProof p) A nA s -> is_irrelevant typing Σ Γ A.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert.
  - unfold deep_normal_whnf in cert3. depelim cert3; try discriminate; try nf_up_absurd.
    all: try (match goal with
      | H : certified_derivation Σ (nj_normal_whnf _ _ _ _ _ _),
        HW : certified_derivation Σ (nj_whnf _ (tUp _ _ _)) |- _ =>
          depelim H; try discriminate; try nf_up_absurd;
          try (exfalso; discriminate (certified_whnf_up_body Σ _ _ _ _ HW).2)
      end).
    all: match goal with
    | H : certified_derivation Σ (nj_neutral _ _ (nfProof _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as impossible;
      discriminate impossible
    end.
  - exists sSProp. split; [exact (deep_type_has_type Σ _ _ _ _ cert)|constructor; reflexivity].
Qed.

(** Proof erasure cannot identify a cofixpoint form with a proof form.
    Relevance is recovered from the certificates and transported through
    the ambient context bridge and the root conversion. *)
Theorem cofix_proof_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : DeepTypeCtorInjStatement Σ)
    {Γ Δ t u idx nds nargs p A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ u (nfProof p) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros bridge left right converted.
  destruct (cofix_positive_reduct left) as (t' & A' & A0 & reduced & _ & typedPositive & positive).
  pose proof (conversion_retype wfΣ converted typedPositive) as convertedAtPositive.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_normal_soundness Σ _ _ _ _ _ _ right)) as rightTyped.
  destruct (proof_form_type_irrelevant right) as [sp [sorted irrelevant]].
  eapply (positive_type_not_irrelevant wfΣ typeInjective normalizes positive).
  - exact (conv_typing wfΣ _  _ _ _ convertedAtPositive).2.
  - exact rightTyped.
  - exists sp. split; [exact (normal_ctx_bridge_typing wfΣ bridge sorted)|exact irrelevant].
Qed.

(** Ordinary neutral applications compare all four children across the
    ambient context bridge and the bridge extended by their domains. *)
Theorem neutral_app_declarative_comparison_step
    {bound Γ Δ na sa sb Dom Cod f a u n m A B s s'} :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  term_comparison_below Σ bound ->
  neutral_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  isFixApp f = false ->
  declarative_neutral_agree Σ Γ (tApp na sa sb Dom Cod f a) u ->
  deep_neutral Σ Γ (tApp na sa sb Dom Cod f a) n A s ->
  deep_neutral Σ Δ u m B s' -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete elComplete termsComplete neutralsComplete bridge ordinary
    agreement left right smaller.
  destruct (declarative_neutral_app_left agreement)
    as (na' & sa' & sb' & Dom' & Cod' & g & b & node & names & domSort & codSort &
      domains & codomains & functions & arguments & heads).
  subst u.
  assert (ordinary' : isFixApp g = false).
  { rw -(declarative_neutral_fix_head_agreement heads). exact ordinary. }
  destruct (normal_derivation_neutral_app_form _ left ordinary)
    as (nf & nD & nC & narg & shape).
  destruct (normal_derivation_neutral_app_form _ right ordinary')
    as (mf & mD & mC & marg & shape').
  subst n m.
  destruct (normal_derivation_neutral_app_inv left)
    as (na0 & Dom0 & Cod0 & f0 & a0 & Sf & Tf & node & rel & binder & function & head & dom & cod & arg).
  destruct (normal_derivation_neutral_app_inv right)
    as (na1 & Dom1 & Cod1 & g0 & b0 & Sg & Tg & node' & rel' & binder' & function' & head' & dom' & cod' & arg').
  noconf node. noconf node'.
  assert (domainEqual : normal_type_el_eqb Σ sa nD sa' mD = true).
  { eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact dom|exact dom'|exact domains]. }
  pose proof (normal_ctx_bridge_vass_chain wfΣ bridge
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ cod))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ cod'))
    domains) as extended.
  assert (codomainEqual : normal_type_el_eqb Σ sb nC sb' mC = true).
  { eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact cod|exact cod'|exact codomains]. }
  assert (argumentEqual : normal_form_eqb Σ narg marg = true).
  { eapply termsComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact arg|exact arg'|exact arguments]. }
  assert (headEqual : normal_form_eqb Σ nf mf = true).
  { eapply neutralsComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact head|exact head'|exact heads]. }
  cbn [normal_form_eqb]. unfold eq_binder_annot in names.
  now rw names domSort codSort !eqb_refl
    domainEqual codomainEqual headEqual argumentEqual.
Qed.


(** Projection comparison follows its neutral scrutinee certificate rather
    than normalizing that record value through eta expansion. *)
Theorem neutral_proj_declarative_comparison_step
    {bound Γ Δ p u params s c y n m A B sx sy} :
  term_comparison_below Σ bound -> neutral_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declarative_neutral_agree Σ Γ (tProj p u params s c) y ->
  deep_neutral Σ Γ (tProj p u params s c) n A sx ->
  deep_neutral Σ Δ y m B sy -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros termsComplete neutralsComplete bridge agreement left right smaller.
  destruct (declarative_neutral_proj_left agreement)
    as (u' & params' & s' & c' & md0 & id0 & cd0 & pd0 & node & declaration &
      sorts & instances & parameters & scrutinees).
  subst y.
  pose proof (declarative_neutral_proj_head_agreement agreement) as heads.
  destruct (normal_derivation_neutral_proj_form _ left) as (np & nc & shape).
  destruct (normal_derivation_neutral_proj_form _ right) as (mp & mc & shape').
  subst n m.
  destruct (normal_derivation_neutral_proj_inv left)
    as (u0 & params0 & c0 & md & id & cd & pd & sr & nI & nfield & Tc & src &
      node & inst & declared & len & ind & param & ct & scrut & field & sort).
  destruct (normal_derivation_neutral_proj_inv right)
    as (u1 & params1 & c1 & md' & id' & cd' & pd' & sr' & nI' & nfield' & Tc' & src' &
      node' & inst' & declared' & len' & ind' & param' & ct' & scrut' & field' & sort').
  noconf node. noconf node'.
  pose proof declaration as dg. pose proof declared as dl. pose proof declared' as dr.
  unshelve eapply declared_projection_to_gen in dg, dl, dr; tea.
  destruct (declared_projection_inj dg dl) as [<- [<- [<- <-]]].
  destruct (declared_projection_inj dg dr) as [<- [<- [<- <-]]].
  pose proof (args_declarative_comparison_step termsComplete bridge
    (conv_ctx_inst_All2 parameters) param param'
    ltac:(cbn [nf_size] in smaller; lia)) as parametersEqual.
  assert (scrutineeEqual : normal_form_eqb Σ nc mc = true).
  { eapply neutralsComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact scrut|exact scrut'|exact heads]. }
  assert (instancesEqual : normal_form_eqb Σ (normal_instance u) (normal_instance u') = true).
  { now apply normal_instance_eqb_spec. }
  assert (sortsEqual : normal_sort_eqb Σ s s' = true).
  { now apply normal_sort_eqb_spec. }
  cbn [normal_form_eqb]. now rw eqb_refl instancesEqual parametersEqual sortsEqual scrutineeEqual.
Qed.

(** Stuck fixpoint applications use the declaration and annotation
    conversions recovered from declarative agreement of their sources. *)
Theorem neutral_fix_spine_declarative_comparison_step
    {bound Γ Δ defs defs' idx args args' n m A B s s'} :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declarative_neutral_agree Σ Γ
    (mkApps (tFix defs idx) args) (mkApps (tFix defs' idx) args') ->
  deep_neutral Σ Γ (mkApps (tFix defs idx) args) n A s ->
  deep_neutral Σ Δ (mkApps (tFix defs' idx) args') m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete elComplete termsComplete bridge agreement left right smaller.
  destruct (declarative_fix_spine_agreement agreement) as [blocks spines].
  destruct (normal_derivation_neutral_fix_form _ left defs idx args eq_refl)
    as (nds & nargs & shape).
  destruct (normal_derivation_neutral_fix_form _ right defs' idx args' eq_refl)
    as (mds & margs & shape').
  subst n m.
  destruct (normal_derivation_neutral_fix_inv left)
    as (mf & decl & ar & T & node & declared & typed & guard & types & bodies & check & obligations & block & spine).
  destruct (normal_derivation_neutral_fix_inv right)
    as (mf' & decl' & ar' & T' & node' & declared' & typed' & guard' & types' & bodies' & check' & obligations' & block' & spine').
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  pose proof (wf_local_fix_context (typing_wf_local typed) bodies) as wfLeft.
  pose proof (wf_local_fix_context (typing_wf_local typed') bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step elComplete termsComplete
    bridge wfLeft wfRight blocks block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  pose proof (spine_declarative_comparison_step typesComplete elComplete termsComplete
    bridge spines spine spine'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual argumentsEqual.
Qed.


(** Source agreement determines the target fixpoint head and its index;
    no shape restriction is needed on the right source or normal form. *)
Theorem neutral_fix_declarative_comparison_step
    {bound Γ Δ defs idx args u n m A B s s'} :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declarative_neutral_agree Σ Γ (mkApps (tFix defs idx) args) u ->
  deep_neutral Σ Γ (mkApps (tFix defs idx) args) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete elComplete termsComplete bridge agreement left right smaller.
  destruct (declarative_fix_spine_left agreement)
    as (defs' & args' & shape & blocks & spines).
  subst u.
  exact (neutral_fix_spine_declarative_comparison_step
    typesComplete elComplete termsComplete bridge agreement left right smaller).
Qed.


Lemma declarative_vdef_context_bridge {Γ Δ na na' s s' b b' A A'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,, vdef na s b A) ->
  wf_local Σ (Δ ,, vdef na' s' b' A') ->
  eq_binder_annot na na' ->
  convSpec0 typing Σ Γ  A A' (tSort s) ->
  convSpec0 typing Σ Γ  b b' A ->
  normal_sort_eqb Σ s s' = true ->
  normal_ctx_bridge Σ (Γ ,, vdef na s b A) (Δ ,, vdef na' s' b' A').
Proof.
  intros [Ξ [move [data wfΞ]]] wfLeft wfRight names types bodies sorts.
  exists (Ξ ,, vdef na' s b' A').
  exact (normal_ctx_bridge_vdef_at wfΣ move data wfΞ wfLeft wfRight
    names types bodies sorts).
Qed.

(** Each declaration is compared under the bridge for its tail. Conversion
    of the source declarations also extends that bridge independently of
    the normal-form comparisons. *)
Theorem context_declarative_comparison_step
    {bound Γ Δ Θ Θ' n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  context_declarative_agreement Σ Γ Θ Θ' ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ n -> deep_context Σ Δ Θ' m ->
  nf_size n <= bound ->
  normal_form_eqb Σ n m = true ×
    normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros typesComplete termsComplete bridge agreement.
  unfold context_declarative_agreement in agreement.
  induction agreement in n, m |- *; intros wfLeft wfRight left right smaller.
  - unfold deep_context in left, right. depelim left. depelim right.
    exact (normal_form_eqb_refl _ _, bridge).
  - depelim p.
    + unfold deep_context in left, right. depelim left. depelim right.
      destruct (IHagreement _ _
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
        left1 right1 ltac:(cbn [nf_size] in smaller; lia))
        as [tailEqual extended].
      assert (typeEqual : normal_form_eqb Σ nA nA0 = true).
      { eapply typesComplete;
          [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact eqt]. }
      assert (sortsEqual : normal_sort_eqb Σ s s' = true).
      { now apply normal_sort_eqb_spec. }
      split.
      * cbn [normal_form_eqb]. unfold eq_binder_annot in eqna.
        now rw eqna eqb_refl sortsEqual typeEqual tailEqual.
      * exact (normal_ctx_bridge_vass wfΣ extended wfLeft wfRight
          eqna eqt sortsEqual).
    + unfold deep_context in left, right. depelim left. depelim right.
      destruct (IHagreement _ _
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
        left1 right1 ltac:(cbn [nf_size] in smaller; lia))
        as [tailEqual extended].
      assert (typeEqual : normal_form_eqb Σ nA nA0 = true).
      { eapply typesComplete;
          [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact eqt]. }
      assert (bodyEqual : normal_form_eqb Σ nb nb0 = true).
      { eapply termsComplete;
          [cbn [nf_size] in smaller; lia|exact extended|exact left3|exact right3|exact eqb]. }
      assert (sortsEqual : normal_sort_eqb Σ s s' = true).
      { now apply normal_sort_eqb_spec. }
      split.
      * cbn [normal_form_eqb]. unfold eq_binder_annot in eqna.
        now rw eqna eqb_refl sortsEqual typeEqual bodyEqual tailEqual.
      * exact (declarative_vdef_context_bridge extended wfLeft wfRight
          eqna eqt eqb sortsEqual).
Qed.


Corollary context_conversion_comparison_step
    {bound Γ Δ Θ Θ' n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ n -> deep_context Σ Δ Θ' m ->
  nf_size n <= bound ->
  normal_form_eqb Σ n m = true ×
    normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros typesComplete termsComplete bridge converted.
  exact (context_declarative_comparison_step typesComplete termsComplete
    bridge (context_declarative_agreement_of_conv_ctx converted)).
Qed.


(** Conversion of a branch body supplies conversion of its assigned types
    by typing uniqueness. Each context, type, body, and remaining branch
    list is compared using only smaller forms. *)
(** The branch types are compared up to lifts along the chain that typing
    uniqueness gives for the two bodies, and the comparison is made strict by
    [el_eqb_strict_at_sort]: both branch types are typed at the predicate
    sorts, which agree (TO_REVIEW 1.12, note 23). *)
Lemma branch_typing_cons_inv {A B} {R : nat -> A -> B -> Type} {n x y l r} :
  All2i R n (x :: l) (y :: r) -> R n x y × All2i R (S n) l r.
Proof. intros h. depelim h. split; assumption. Qed.

Lemma nf_core_sort_eqb_steps phi sx sx' x :
  normal_sort_eqb phi sx sx' = true ->
  normal_sort_eqb phi (nf_core_sort sx x) (nf_core_sort sx' x) = true.
Proof.
  intro e. destruct x; cbn [nf_core_sort]; try exact e.
  apply normal_sort_eqb_refl.
Qed.

(** [el_gen] reads its outer sorts only up to sort equality. *)
Lemma el_gen_sorts_eqb_steps eqf phi sx sx' x sy sy' y :
  normal_sort_eqb phi sx sx' = true -> normal_sort_eqb phi sy sy' = true ->
  el_gen eqf phi sx x sy y = true -> el_gen eqf phi sx' x sy' y = true.
Proof.
  intros ex ey h.
  rewrite el_gen_strip_l el_gen_strip_r in h.
  rewrite el_gen_strip_l el_gen_strip_r.
  pose proof (nf_core_sort_eqb_steps phi _ _ x ex) as cx.
  pose proof (nf_core_sort_eqb_steps phi _ _ y ey) as cy.
  pose proof (nf_strip_up_not_up x) as nx. pose proof (nf_strip_up_not_up y) as ny.
  remember (nf_strip_up x) as x0 eqn:Ex. remember (nf_strip_up y) as y0 eqn:Ey.
  remember (nf_core_sort sx x) as a eqn:Ea. remember (nf_core_sort sx' x) as a' eqn:Ea'.
  remember (nf_core_sort sy y) as b eqn:Eb. remember (nf_core_sort sy' y) as b' eqn:Eb'.
  rename cx into ea, cy into eb.
  clear Ex Ey Ea Ea' Eb Eb'.
  destruct (nf_el_core x0) eqn:core.
  - rewrite (el_gen_generic _ _ _ _ _ _ core) in h.
    rewrite (el_gen_generic _ _ _ _ _ _ core).
    destruct y0; try (exfalso; eapply ny; reflexivity);
      cbn [nf_core_sort nf_strip_up] in h |- *;
      apply andb_prop in h as [hs he]; apply andb_true_intro; split; try exact he;
      apply (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ ea));
      apply (normal_sort_eqb_trans _ _ _ _ hs); exact eb.
  - destruct x0; cbn in core; try discriminate core;
      try (exfalso; eapply nx; reflexivity).
    all: destruct y0; try (exfalso; eapply ny; reflexivity); cbn in h |- *; exact h.
Qed.

Theorem branches_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ ci md id p p' ctors brs brs' n m k} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  el_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  All2i (fun i cd br =>
    typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) i cd).1)
      (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) i cd).2 (tSort p.(psort)))
    k ctors brs ->
  All2i (fun i cd br' =>
    typing Σ (Δ ,,, (case_branch_type ci.(ci_ind) md id p' br'
        (case_predicate_term ci md id p') i cd).1)
      (case_branch_type ci.(ci_ind) md id p' br'
        (case_predicate_term ci md id p') i cd).2 (tSort p'.(psort)))
    k ctors brs' ->
  branches_declarative_agreement Σ Γ ci.(ci_ind) md p p' ctors brs brs' ->
  deep_branches Σ Γ ci md id p k ctors brs n ->
  deep_branches Σ Δ ci md id p' k ctors brs' m ->
  nf_size n <= bound ->
  branches_el_gen (normal_form_eqb Σ) Σ p.(psort) n p'.(psort) m = true.
Proof.
  intros typesComplete termsComplete elComplete bridge typed typed' agreement.
  unfold branches_declarative_agreement in agreement.
  induction agreement in k, n, m, typed, typed' |- *; intros left right smaller.
  - unfold deep_branches in left, right. depelim left. depelim right.
    reflexivity.
  - destruct r as [contexts [T bodies]].
    unfold deep_branches in left, right. depelim left. depelim right.
    destruct (branch_typing_cons_inv typed) as [typedL tailL].
    destruct (branch_typing_cons_inv typed') as [typedR tailR].
    cbn beta in typedL, typedR.
    rw !case_branch_type_fst in left1, left2, left3, right1, right2, right3, typedL, typedR.
    destruct (context_conversion_comparison_step typesComplete termsComplete
      bridge contexts
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
      left1 right1 ltac:(cbn [nf_size] in smaller; lia))
      as [contextsEqual extended].
    pose proof (deep_normal_soundness Σ _ _ _ _ _ _ left3) as bodyTyped.
    pose proof (conversion_retype wfΣ bodies bodyTyped) as bodiesAtType.
    pose proof (typing_unique wfΣ _ _ _ _
      (conv_typing wfΣ _  _ _ _ bodiesAtType).2
      (normal_ctx_bridge_typing wfΣ extended
        (deep_normal_soundness Σ _ _ _ _ _ _ right3))) as typeChain.
    assert (typesEqual : normal_type_el_eqb Σ p.(psort) nty p'.(psort) nty0 = true).
    { eapply el_gen_sorts_eqb_steps; cycle 2.
      - eapply elComplete;
          [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact typeChain].
      - pose proof (conv_sorts_agree wfΣ normalizes injective
          (deep_type_has_type Σ _ _ _ _ left2) typedL
          (conv_Refl typing Σ _  _ _ (deep_type_has_type Σ _ _ _ _ left2))) as eL.
        pose proof (conv_sorts_agree wfΣ normalizes injective
          (deep_type_has_type Σ _ _ _ _ right2) typedR
          (conv_Refl typing Σ _  _ _ (deep_type_has_type Σ _ _ _ _ right2))) as eR.
        exact eL.
      - pose proof (conv_sorts_agree wfΣ normalizes injective
          (deep_type_has_type Σ _ _ _ _ right2) typedR
          (conv_Refl typing Σ _  _ _ (deep_type_has_type Σ _ _ _ _ right2))) as eR.
        exact eR. }
    assert (bodiesEqual : normal_form_eqb Σ nb nb0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left3|exact right3|exact bodies]. }
    pose proof (IHagreement _ _ _ tailL tailR left4 right4
      ltac:(cbn [nf_size] in smaller; lia)) as tailEqual.
    rw branches_el_gen_cons. cbn [branch_el_gen].
    now rw contextsEqual typesEqual bodiesEqual tailEqual.
Qed.


Lemma branch_declarative_entry
    {Γ ci md id cd kk p p' br br' sp sp' T} :
  wf_local Σ Γ -> declared_constructor Σ (ci, kk) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  consistent_instance_ext Σ md.(ind_universes) p'.(puinst) ->
  cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst) ->
  context_assumptions md.(ind_params) = #|p.(pparams)| ->
  context_assumptions md.(ind_params) = #|p'.(pparams)| ->
  context_subst md.(ind_params)@[p.(puinst)] p.(pparams) sp ->
  context_subst md.(ind_params)@[p'.(puinst)] p'.(pparams) sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp'
    md.(ind_params)@[p.(puinst)] md.(ind_params)@[p'.(puinst)] ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) ->
  eq_context_upto_names br'.(bcontext) (cstr_branch_context ci md cd) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p br) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p' br') ->
  convSpec0 typing Σ (Γ ,,, inst_case_branch_context p br)
     br.(bbody) br'.(bbody) T ->
  let Θ := case_branch_context ci md p (forget_types br.(bcontext)) cd in
  let Θ' := case_branch_context ci md p' (forget_types br'.(bcontext)) cd in
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ×
    (∑ U, convSpec0 typing Σ (Γ ,,, Θ)  br.(bbody) br'.(bbody) U).
Proof.
  intros wfΓ declared instance instance' instances len len' sub sub' substitutions
    names names' wfBranch wfBranch' converted.
  cbn zeta.
  rw (case_branch_context_eq names) (case_branch_context_eq names').
  split; [|exists T; exact converted].
  exact (alpha_branch_ctx_cc_names (wfΣ := wfΣ) wfΓ declared
    instance instance' instances len len' sub sub' substitutions
    names names' wfBranch wfBranch').
Qed.

(** The kernel's parameter and branch conversions supply the instantiated
    context conversions used by the branch comparison step. *)
Theorem branches_declarative_agreement_of_typing
    {Γ ci md id p p' ps ps' brs brs' typs} :
  wf_local Σ Γ -> declared_inductive Σ ci.(ci_ind) md id ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  consistent_instance_ext Σ md.(ind_universes) p'.(puinst) ->
  cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst) ->
  context_assumptions md.(ind_params) = #|p.(pparams)| ->
  context_assumptions md.(ind_params) = #|p'.(pparams)| ->
  conv_ctx_inst (fun Ξ t u T => convSpec0 typing Σ Ξ  t u T) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))) ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    (case_predicate_term ci md id p') brs' ->
  conv_branches (fun Ξ t u T => convSpec0 typing Σ Ξ  t u T)
    Γ p brs brs' typs ->
  branches_declarative_agreement Σ Γ ci.(ci_ind) md p p' id.(ind_ctors) brs brs'.
Proof.
  intros wfΓ declared instance instance' instances len len' parameters typed typed' converted.
  assert (typedParameters : conv_ctx_inst (typed_conv (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply conv_ctx_inst_impl; [exact parameters|].
    intros t u T comparison. exact (comparison, conv_typing wfΣ _  _ _ _ comparison). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) wfΓ declared
    instance instance' instances len len' typedParameters)
    as (sp & sp' & sub & sub' & substitutions).
  destruct typed as [_ typed]. destruct typed' as [_ typed'].
  assert (info : All2 (fun cd br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
    wf_local Σ (Γ ,,, inst_case_branch_context p br)) id.(ind_ctors) brs).
  { eapply All2i_All2_forget; [exact typed|].
    intros i cd br [names [wfBranch rest]]. split; [exact names|].
    rw case_branch_type_fst (case_branch_context_eq names) in wfBranch.
    exact wfBranch. }
  assert (info' : All2 (fun cd br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
    wf_local Σ (Γ ,,, inst_case_branch_context p' br)) id.(ind_ctors) brs').
  { eapply All2i_All2_forget; [exact typed'|].
    intros i cd br [names [wfBranch rest]]. split; [exact names|].
    rw case_branch_type_fst (case_branch_context_eq names) in wfBranch.
    exact wfBranch. }
  pose proof (all_declared_ctors declared) as constructors.
  clear typed typed' parameters typedParameters declared.
  unfold conv_branches in converted.
  unfold branches_declarative_agreement.
  induction info as [|cd br ctors brs [names wfBranch] info IH]
    in brs', typs, info', constructors, converted |- *.
  - depelim info'. constructor.
  - destruct brs' as [|br' brs']; depelim info'.
    destruct typs as [|T typs]; depelim converted.
    depelim constructors.
    match goal with
    | H : _ × wf_local Σ (Γ ,,, inst_case_branch_context p' br') |- _ =>
        destruct H as [names' wfBranch']
    end.
    match goal with
    | H : conv_branch _ Γ p br br' T |- _ => destruct H as [binderNames bodies]
    end.
    match goal with
    | H : sigT _ |- _ =>
        destruct H as [kk declaredCtor]
    end.
    constructor.
    + eapply branch_declarative_entry; eassumption.
    + eapply IH; eassumption.
Qed.


Lemma predicate_declarative_context_conversion
    {Γ ci md id p p' ps ps'} :
  wf_local Σ Γ -> declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    p'.(pindices) (case_predicate_context ci.(ci_ind) md id p') ->
  chain_predicate Σ Γ p p' (List.rev (ind_telescope md id p.(puinst))) ->
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p') ×
  Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p'.(preturn).
Proof.
  intros wfΓ declared side side' [parameters [[instances] [names returns]]].
  destruct side as [_ pred instance wfPred predNames _ _ _ _ _ _ _].
  destruct side' as [_ pred' instance' wfPred' predNames' _ _ _ _ _ _ _].
  assert (len : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (len' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  assert (typedParameters : conv_ctx_inst (typed_conv (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply conv_ctx_inst_impl; [exact parameters|].
    intros t u T comparison. exact (comparison, conv_typing wfΣ _  _ _ _ comparison). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) wfΓ declared
    instance instance' instances len len' typedParameters)
    as (sp & sp' & sub & sub' & substitutions).
  assert (typedPairs : All2 (fun t u => ∑ A, typing Σ Γ t A ×
    convSpec0 typing Σ Γ  t u A)
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))).
  { eapply All2_impl; [exact (conv_ctx_inst_All2 parameters)|].
    intros t u [A comparison]. exists A.
    exact ((conv_typing wfΣ _  _ _ _ comparison).1, comparison). }
  assert (lengths : #|p.(pparams)| = #|p'.(pparams)|) by lia.
  destruct (All2_app_inv _ _ _ p.(pparams) p.(pindices)
    p'.(pparams) p'.(pindices) lengths typedPairs) as [parameterPairs _].
  pose proof (case_predicate_context_eq predNames) as contextLeft.
  pose proof (case_predicate_context_eq predNames') as contextRight.
  rw contextLeft in wfPred. rw contextRight in wfPred'.
  split.
  - rw contextLeft contextRight.
    exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) wfΓ declared
      instance instance' instances len len' sub sub' substitutions
      parameterPairs predNames predNames' wfPred wfPred').
  - rw contextLeft. exact returns.
Qed.

Theorem branches_conv_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ ci md id p p' ps ps' brs brs' typs n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  el_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    p'.(pindices) (case_predicate_context ci.(ci_ind) md id p') ->
  chain_predicate Σ Γ p p' (List.rev (ind_telescope md id p.(puinst))) ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    (case_predicate_term ci md id p') brs' ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Δ ci p' ps' md id
    (case_predicate_term ci md id p') brs' ->
  conv_branches (fun Ξ t u T => convSpec0 typing Σ Ξ  t u T)
    Γ p brs brs' typs ->
  deep_branches Σ Γ ci md id p 0 id.(ind_ctors) brs n ->
  deep_branches Σ Δ ci md id p' 0 id.(ind_ctors) brs' m ->
  nf_size n <= bound ->
  branches_el_gen (normal_form_eqb Σ) Σ p.(psort) n p'.(psort) m = true.
Proof.
  intros typesComplete termsComplete elComplete bridge wfΓ declared side side' predicates
    typed typed' typedΔ' converted.
  assert (eps : ps = p.(psort)) by (destruct side; congruence).
  assert (eps' : ps' = p'.(psort)) by (destruct side'; congruence).
  subst ps ps'.
  assert (typedTypes : All2i (fun i cd br =>
    typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) i cd).1)
      (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) i cd).2 (tSort p.(psort)))
    0 id.(ind_ctors) brs).
  { destruct typed as [_ typedBranches].
    eapply All2i_impl; [exact typedBranches|].
    intros i cd br [_ [_ [_ h]]]. exact h. }
  assert (typedTypes' : All2i (fun i cd br' =>
    typing Σ (Δ ,,, (case_branch_type ci.(ci_ind) md id p' br'
        (case_predicate_term ci md id p') i cd).1)
      (case_branch_type ci.(ci_ind) md id p' br'
        (case_predicate_term ci md id p') i cd).2 (tSort p'.(psort)))
    0 id.(ind_ctors) brs').
  { destruct typedΔ' as [_ typedBranches].
    eapply All2i_impl; [exact typedBranches|].
    intros i cd br [_ [_ [_ h]]]. exact h. }
  destruct side as [_ pred instance _ _ _ _ _ _ _ _ _].
  destruct side' as [_ pred' instance' _ _ _ _ _ _ _ _ _].
  assert (len : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (len' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  pose proof (branches_declarative_agreement_of_typing wfΓ declared
    instance instance' (unbox predicates.2.1) len len' predicates.1 typed typed' converted)
    as agreement.
  exact (branches_declarative_comparison_step normalizes injective typesComplete
    termsComplete elComplete bridge typedTypes typedTypes' agreement).
Qed.


(** Declarative case agreement supplies conversion of the two assigned
    result types at the left predicate's sort.  Typing uniqueness would only
    relate them by a chain, and chain related types need not convert (a lift
    may sit under a product binder), so the strict comparison of the stuck
    singleton case's result-type test is fed from the case's own data. *)
Lemma declarative_neutral_case_result_types {Γ ci p p' c c' brs brs' A B md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') ->
  typing Σ Γ (tCase ci p c brs) A -> typing Σ Γ (tCase ci p' c' brs') B ->
  leq_sort Σ p.(psort) (Sort.sup p.(psort) p'.(psort)) ->
  leq_sort Σ p'.(psort) (Sort.sup p.(psort) p'.(psort)) ->
  (wf_sort Σ (Sort.sup p.(psort) p'.(psort)) ->
    convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
      (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
      (tSort (Sort.sup p.(psort) p'.(psort)))) ->
  Chain Σ Γ (case_result_type ci md id p p.(pindices) c)
    (case_result_type ci md id p' p'.(pindices) c').
Proof.
  intros declaredI agreement typed typed' leL leR upper.
  destruct (declarative_neutral_case_left agreement)
    as (p0 & c0 & brs0 & typs & indices & md0 & id0 & node & declared &
      predicateSorts & predicates & scrutinees & branchConversions).
  noconf node.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & mdL & idL & declaredL & returnL & scrutineeL & sideL & branchesL).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed')
    as (ps' & mdR & idR & declaredR & returnR & scrutineeR & sideR & branchesR).
  pose proof declared as dg. pose proof declaredL as dL. pose proof declaredR as dR.
  pose proof declaredI as dI.
  unshelve eapply declared_inductive_to_gen in dg, dL, dR, dI; tea.
  destruct (declared_inductive_inj dg dL) as [<- <-].
  destruct (declared_inductive_inj dg dR) as [<- <-].
  destruct (declared_inductive_inj dg dI) as [<- <-].
  assert (ps = p.(psort)) as -> by (destruct sideL; congruence).
  assert (ps' = p'.(psort)) as -> by (destruct sideR; congruence).
  pose proof (typing_wf_local typed) as wfΓ.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideR predicates)
    as [contexts _].
  assert (parameters : conv_ctx_inst (typed_conv (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply conv_ctx_inst_impl; [exact predicates.1|].
    intros t u T comparison. exact (comparison, conv_typing wfΣ _  _ _ _ comparison). }
  set (U := Sort.sup p.(psort) p'.(psort)) in *.
  assert (hU : wf_sort Σ U).
  { exact (wf_sort_sup (typing_wf_sort wfΣ returnL) (typing_wf_sort wfΣ returnR)). }
  assert (allowed : is_allowed_ind_elimination id.(ind_kelim) U).
  { pose proof sideL as [_ _ _ _ _ alL _ _ _ _ _ _].
    pose proof sideR as [_ _ _ _ _ alR _ _ _ _ _ _].
    exact (is_allowed_ind_elimination_sup _ _ _ alL alR). }
  destruct (raised_case_parts Σ wfΣ declared returnL scrutineeL sideL branchesL hU leL allowed)
    as [returnUL [sideUL _]].
  destruct (raised_case_parts Σ wfΣ declared returnR scrutineeR sideR branchesR hU leR allowed)
    as [returnUR [sideUR _]].
  assert (sameU : eq_sort Σ  U U).
  { first [reflexivity | (constructor; reflexivity)
      | (apply normal_sort_eqb_spec; apply normal_sort_eqb_refl)]. }
  pose proof (typing_wf_local returnL) as wfPred.
  pose proof (typing_wf_local returnR) as wfPred'.
  pose proof (case_result_types_assembled wfΣ (p := lift_predicate p U)
    (p' := lift_predicate p' U) wfΓ declared returnUL sideUL scrutineeL
    returnUR sideUR scrutineeR sameU (unbox predicates.2.1) parameters
    (conversion_retype wfΣ scrutinees scrutineeL) (upper hU)
    normal_ctx_data_eq_refl wfPred'
    ((conv_ctx_sym wfPred wfPred' contexts))
    (contexts)) as middle.
  pose proof (case_type_sorting (wfΣ := wfΣ) declared returnL sideL scrutineeL) as sortedL.
  pose proof (case_type_sorting (wfΣ := wfΣ) declared returnR sideR scrutineeR) as sortedR.
  assert (raisedL : convSpec0 typing Σ Γ
      (case_type (case_predicate_context ci.(ci_ind) md id p) (lift_predicate p U)
        p.(pindices) c)
      (tUp p.(psort) U (case_type (case_predicate_context ci.(ci_ind) md id p) p
        p.(pindices) c)) (tSort U)).
  { pose proof (raised_spine Σ wfΣ (case_predicate_ctx_inst wfΓ declared sideL scrutineeL)
      returnL hU leL) as conv.
    unfold case_type, case_motive, lift_predicate. cbn. exact conv. }
  assert (raisedR : convSpec0 typing Σ Γ
      (case_type (case_predicate_context ci.(ci_ind) md id p') (lift_predicate p' U)
        p'.(pindices) c')
      (tUp p'.(psort) U (case_type (case_predicate_context ci.(ci_ind) md id p') p'
        p'.(pindices) c')) (tSort U)).
  { pose proof (raised_spine Σ wfΣ (case_predicate_ctx_inst wfΓ declared sideR scrutineeR)
      returnR hU leR) as conv.
    unfold case_type, case_motive, lift_predicate. cbn. exact conv. }
  unfold case_result_type.
  eapply chain_raise; [exact sortedL|exact hU|exact leL|].
  eapply chain_cons; [exists U; apply conv_Sym; exact raisedL|].
  eapply chain_cons; [exists U; exact middle|].
  eapply chain_cons; [exists U; exact raisedR|].
  eapply chain_lower; [exact sortedR|exact hU|exact leR|apply chain_nil].
Qed.

(** A relevant, nonrecord inductive admits the neutral term form directly.
    The existing type certificates supply the typing and comparison data. *)
Lemma relevant_ind_type_sort {Γ i u args md id n s} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  deep_type_whnf Σ Γ (tInd i u args) n s -> Sort.is_sprop s = false.
Proof.
  intros declared relevant cert. unfold deep_type_whnf in cert. depelim cert.
  all: try solve [exfalso; now eapply deep_whne_not_ind].
  all: pose proof declared as dg; pose proof d as dg';
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea;
    destruct (declared_inductive_inj dg dg') as [<- <-];
    match goal with e : normal_sort_eqb _ _ _ = true |- _ =>
      apply normal_sort_eqb_spec in e;
      pose proof (compare_sort_relevance  _ _ e) as sorts end;
    pose proof (ind_relevance_compat (on_declared_inductive declared).2) as rel;
    rw relevant in rel;
    destruct s, idecl.(ind_sort); cbn in *; try discriminate; reflexivity.
Qed.

Lemma relevant_ind_neutral_normal_certificate
    {Γ i u args md id t n nI s Tc nTc si} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  eta_record id = false -> typing Σ Γ t (tInd i u args) ->
  deep_type_whnf Σ Γ (tInd i u args) nI s ->
  deep_neutral Σ Γ t n Tc si -> deep_type Σ Γ Tc nTc si ->
  normal_form_eqb Σ nI nTc = true -> normal_sort_eqb Σ si s = true ->
  deep_normal Σ Γ t n (tInd i u args) nI s.
Proof.
  intros declared relevant nonrecord typed ind neutral inferred forms sorts.
  pose proof (normal_derivation_type_sorting Σ _ ind) as sorted.
  eapply dn_normal_red.
  - eapply dn_red_type; [exact sorted|apply dn_red_refl|apply dn_whnf_ind|].
    exact (conv_Refl typing Σ Γ  _ _ sorted).
  - eapply dn_red_term; [exact sorted|exact typed|apply dn_red_refl| |].
    + apply dn_whnf_ne. exact (normal_derivation_neutral_whne wfΣ neutral).
    + exact (conv_Refl typing Σ Γ  _ _ typed).
  - eapply dn_normal_neutral.
    + exact typed.
    + exact ind.
    + exact I.
    + intros i' u' args' md' id' node declared'. noconf node.
      pose proof declared as dg. pose proof declared' as dg'.
      unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
      destruct (declared_inductive_inj dg dg') as [<- <-]. exact nonrecord.
    + exact neutral.
    + exact inferred.
    + exact (normal_form_eqb_el _ _ _ _ _ forms (normal_sort_eqb_sym _ _ _ sorts)).
    + exact (normal_sort_eqb_relevance _ _ _ (normal_sort_eqb_sym _ _ _ sorts)).
  - exact (relevant_ind_type_sort declared relevant ind).
Qed.

(** Relevant cases compare different predicate instances, parameters,
    returns, and branch bodies. All component forms are unrestricted. *)
Theorem neutral_case_relevant_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ ci p c brs u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  el_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) u ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete elComplete bridge declared relevant
    agreement left right smaller.
  destruct (declarative_neutral_case_left agreement)
    as (p' & c' & brs' & typs & indices & mdG & idG & node & declaredG &
      predicateSorts & predicates & scrutinees & branchConversions).
  subst u.
  destruct (normal_derivation_neutral_case_relevant wfΣ _ left _ _ declared relevant)
    as (np & nctx & nret & nbs & nc & shape).
  destruct (normal_derivation_neutral_case_relevant wfΣ _ right _ _ declared relevant)
    as (mp & mctx & mret & mbs & mc & shape').
  subst n m.
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant left)
    as (ciL & pL & cL & brsL & mdL & idL & siL & sIL & nIL & TcL & nTcL & ?s_nTcL &
      nodeL & _ & _ & _ & _ & _ & declaredL & caseL & scrutineeL & sideL & typedBranchesL &
      argsL & contextL & returnL & branchesL & neutralL & indL & typeL & formsL & sortsL).
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant right)
    as (ciR & pR & cR & brsR & mdR & idR & siR & sIR & nIR & TcR & nTcR & ?s_nTcR &
      nodeR & _ & _ & _ & _ & _ & declaredR & caseR & scrutineeR & sideR & typedBranchesR &
      argsR & contextR & returnR & branchesR & neutralR & indR & typeR & formsR & sortsR).
  noconf nodeL. noconf nodeR.
  pose proof declared as dg. pose proof declaredG as dG.
  pose proof declaredL as dL. pose proof declaredR as dR.
  unshelve eapply declared_inductive_to_gen in dg, dG, dL, dR; tea.
  destruct (declared_inductive_inj dg dG) as [<- <-].
  destruct (declared_inductive_inj dg dL) as [<- <-].
  destruct (declared_inductive_inj dg dR) as [<- <-].
  pose proof (typing_wf_local scrutineeL) as wfΓ.
  pose proof (case_side_conditions_bridge wfΣ bridge wfΓ sideR) as sideRHere.
  pose proof (case_branch_typing_bridge wfΣ bridge wfΓ typedBranchesR) as typedBranchesRHere.
  pose proof (args_declarative_comparison_step termsComplete bridge
    (conv_ctx_inst_All2 predicates.1) argsL argsR
    ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideRHere predicates)
    as [contextsConverted returnsConverted].
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contextsConverted
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnL))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnR))
    contextL contextR ltac:(cbn [nf_size] in smaller; lia))
    as [contextsEqual extended].
  assert (returnsEqual :
      normal_type_el_eqb Σ p.(psort) nret p'.(psort) mret = true).
  { pose proof sideL as [_ _ _ _ _ _ _ _ _ _ _ epsL].
    pose proof sideR as [_ _ _ _ _ _ _ _ _ _ _ epsR].
    cbn in epsL, epsR. rw epsL epsR.
    eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact returnL|exact returnR|exact returnsConverted]. }
  pose proof (branches_conv_comparison_step normalizes injective typesComplete termsComplete
    elComplete bridge wfΓ declared sideL sideRHere predicates
    typedBranchesL typedBranchesRHere typedBranchesR
    branchConversions branchesL branchesR
    ltac:(cbn [nf_size] in smaller; lia)) as branchesEqual.
  destruct sideL as [_ _ _ _ _ _ _ _ _ noEtaL _ _].
  destruct sideR as [_ _ _ _ _ _ _ _ _ noEtaR _ _].
  pose proof (relevant_ind_neutral_normal_certificate declared relevant noEtaL
    scrutineeL indL neutralL typeL formsL sortsL) as normalL.
  pose proof (relevant_ind_neutral_normal_certificate declared relevant noEtaR
    scrutineeR indR neutralR typeR formsR sortsR) as normalR.
  assert (scrutineesEqual : normal_form_eqb Σ nc mc = true).
  { eapply termsComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact normalL|exact normalR|exact scrutinees]. }
  assert (instancesEqual : normal_form_eqb Σ
    (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true).
  { apply normal_instance_eqb_spec. exact (unbox predicates.2.1). }
  cbn [normal_form_eqb branches_el_gen list_el_gen].
  now rw predicateSorts !eqb_refl instancesEqual argsEqual contextsEqual
    returnsEqual branchesEqual scrutineesEqual.
Qed.


(** Empty SProp elimination compares its retained predicate annotations and
    the proposition forms of its erased scrutinees across converted contexts. *)
Theorem neutral_case_empty_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ ci p c u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  el_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  declarative_neutral_agree Σ Γ (tCase ci p c []) u ->
  deep_neutral Σ Γ (tCase ci p c []) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete elComplete bridge declared empty irrelevant
    agreement left right smaller.
  destruct (declarative_neutral_case_left agreement)
    as (p' & c' & brs' & typs & indices & mdG & idG & node & declaredG &
      predicateSorts & predicates & scrutinees & branchConversions).
  unfold conv_branches in branchConversions. depelim branchConversions.
  subst u.
  destruct (normal_derivation_neutral_case_empty wfΣ _ left _ _ declared empty irrelevant)
    as (np & nctx & nret & nc & shape).
  destruct (normal_derivation_neutral_case_empty wfΣ _ right _ _ declared empty irrelevant)
    as (mp & mctx & mret & mc & shape').
  subst n m.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ciL & pL & cL & mdL & idL & nIL & ?s_nIL &
      nodeL & _ & _ & _ & _ & _ & declaredL & _ & caseL & scrutineeL & sideL & typedBranchesL &
      argsL & contextL & returnL & normalL).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant right)
    as (ciR & pR & cR & mdR & idR & nIR & ?s_nIR &
      nodeR & _ & _ & _ & _ & _ & declaredR & _ & caseR & scrutineeR & sideR & typedBranchesR &
      argsR & contextR & returnR & normalR).
  noconf nodeL. noconf nodeR.
  pose proof declared as dg. pose proof declaredG as dG.
  pose proof declaredL as dL. pose proof declaredR as dR.
  unshelve eapply declared_inductive_to_gen in dg, dG, dL, dR; tea.
  destruct (declared_inductive_inj dg dG) as [<- <-].
  destruct (declared_inductive_inj dg dL) as [<- <-].
  destruct (declared_inductive_inj dg dR) as [<- <-].
  pose proof (typing_wf_local scrutineeL) as wfΓ.
  pose proof (case_side_conditions_bridge wfΣ bridge wfΓ sideR) as sideRHere.
  pose proof (args_declarative_comparison_step termsComplete bridge
    (conv_ctx_inst_All2 predicates.1) argsL argsR
    ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideRHere predicates)
    as [contextsConverted returnsConverted].
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contextsConverted
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnL))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnR))
    contextL contextR ltac:(cbn [nf_size] in smaller; lia))
    as [contextsEqual extended].
  assert (returnsEqual :
      normal_type_el_eqb Σ p.(psort) nret p'.(psort) mret = true).
  { pose proof sideL as [_ _ _ _ _ _ _ _ _ _ _ epsL].
    pose proof sideR as [_ _ _ _ _ _ _ _ _ _ _ epsR].
    cbn in epsL, epsR. rw epsL epsR.
    eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact returnL|exact returnR|exact returnsConverted]. }
  pose proof (proof_declarative_comparison_step normalizes injective (s := sSProp) typesComplete
    bridge eq_refl normalL normalR scrutinees
    ltac:(cbn [nf_size] in smaller; lia)) as scrutineesEqual.
  assert (instancesEqual : normal_form_eqb Σ
    (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true).
  { apply normal_instance_eqb_spec. exact (unbox predicates.2.1). }
  cbn [normal_form_eqb branches_el_gen list_el_gen].
  now rw predicateSorts !eqb_refl instancesEqual argsEqual contextsEqual
    returnsEqual scrutineesEqual.
Qed.

(** A context bridge preserves the number of declarations. *)
Lemma comparison_typing_rel_bound {Γ n T} :
  typing Σ Γ (tRel n) T -> n < #|Γ|.
Proof.
  intros h. remember (tRel n) as t eqn:e.
  induction h; try discriminate; subst; eauto.
  noconf e. match goal with
  | H : nth_error _ _ = Some _ |- _ => exact (nth_error_Some_length H)
  end.
Qed.

Lemma comparison_transport_length {Γ Δ} :
  normal_ctx_transport Σ Δ Γ -> wf_local Σ Γ -> #|Γ| <= #|Δ|.
Proof.
  intros [_ [moveTyping _]] wfΓ.
  destruct #|Γ| as [|k] eqn:len; [lia|].
  destruct (nth_error Γ k) as [decl|] eqn:found.
  - pose proof (moveTyping [] _ _ (type_Rel _ _ _ _ wfΓ found)) as moved.
    pose proof (comparison_typing_rel_bound moved) as bound.
    cbn [app_context app] in bound. lia.
  - apply nth_error_None in found. lia.
Qed.

Lemma comparison_context_bridge_length {Γ Δ} :
  normal_ctx_bridge Σ Γ Δ -> #|Γ| = #|Δ|.
Proof.
  intros [Ξ [[forward [backward [wfΓ _]]] [data wfΞ]]].
  pose proof (comparison_transport_length forward wfΞ) as le1.
  pose proof (comparison_transport_length backward wfΓ) as le2.
  pose proof (All2_length data) as right. lia.
Qed.

(** The singleton case's own typing supplies its branch body typing. *)
Lemma irrelevant_case_branch_body_typing {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  typing Σ (ic_context d) d.(ic_branch).(bbody) (ic_right d).
Proof.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts
    (ic_case_typing d))
    as (ps & md & id & declared & returnType & scrutinee & side & branches).
  pose proof declared as dg. pose proof (ic_declared d) as dg'.
  unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
  destruct (declared_inductive_inj dg dg') as [declarations inductives].
  rw -declarations -inductives in branches.
  destruct branches as [_ branches].
  assert (constructorIndex : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl)).
  { rw (ic_one_constructor d). reflexivity. }
  assert (branchIndex : nth_error brs 0 = Some d.(ic_branch)).
  { exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)). }
  destruct (All2i_nth_error_r _ _ _ _ _ _ branches branchIndex)
    as [cd [index [names [wfBranch [body sorted]]]]].
  rw constructorIndex in index. injection index as <-.
  exact body.
Qed.

(** The test sort of an irrelevant case agrees with its predicate sort. *)
Lemma irrelevant_case_sort_eqb
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) :
  normal_sort_eqb Σ d.(ic_sort) p.(psort) = true.
Proof.
  pose proof (ic_case_typing d) as typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & mdL & idL & declaredL & returnL & scrutineeL & sideL & branchesL).
  pose proof (ic_declared d) as dI. pose proof declaredL as dL.
  unshelve eapply declared_inductive_to_gen in dI, dL; tea.
  destruct (declared_inductive_inj dI dL) as [em ei].
  subst mdL idL.
  assert (ps = p.(psort)) as -> by (destruct sideL; congruence).
  pose proof (case_type_sorting (wfΣ := wfΣ) declaredL returnL sideL scrutineeL) as sorted.
  pose proof (weakening Σ Γ _ _ _ wfΣ (ic_context_wf d) sorted) as lifted.
  pose proof (ic_left_typing d) as leftTyped.
  refine (conv_sorts_agree wfΣ normalizes injective leftTyped (B := ic_left d) _
    (conv_Refl typing Σ _  _ _ leftTyped)).
  exact lifted.
Qed.

(** Both tests of a stuck singleton SProp case compare using only smaller
    type forms. Case conversion gives the lifted result-type conversion;
    branch-body conversion gives the branch result-type conversion. *)
Theorem irrelevant_case_guard_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ ci p p' c c' brs brs' nl nr ml mr}
    (d : irrelevant_case_data Σ Γ ci p c brs)
    (d' : irrelevant_case_data Σ Δ ci p' c' brs') :
  type_comparison_below Σ bound -> el_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (ic_context d) (ic_context d') ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') ->
  leq_sort Σ p.(psort) (Sort.sup p.(psort) p'.(psort)) ->
  leq_sort Σ p'.(psort) (Sort.sup p.(psort) p'.(psort)) ->
  (wf_sort Σ (Sort.sup p.(psort) p'.(psort)) ->
    convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
       (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
      (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
      (tSort (Sort.sup p.(psort) p'.(psort)))) ->
  (∑ T, convSpec0 typing Σ (ic_context d)
    d.(ic_branch).(bbody) d'.(ic_branch).(bbody) T) ->
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  deep_type Σ (ic_context d') (ic_left d') ml d'.(ic_sort) ->
  deep_type Σ (ic_context d') (ic_right d') mr d'.(ic_sort) ->
  nf_size nl < bound -> nf_size nr < bound ->
  normal_type_el_eqb Σ p.(psort) nl p'.(psort) ml = true ×
  normal_type_el_eqb Σ p.(psort) nr p'.(psort) mr = true.
Proof.
  intros typesComplete elComplete bridge branchBridge agreement leL leR upper [T bodies]
    leftTest rightTest leftTest' rightTest' smallerLeft smallerRight.
  pose proof (ic_case_typing d) as typed.
  pose proof (normal_ctx_bridge_typing wfΣ bridge (ic_case_typing d')) as typed'.
  pose proof (declarative_neutral_case_result_types (ic_declared d) agreement typed typed'
    leL leR upper) as results.
  pose proof (chain_weakening_0 wfΣ (ic_context_wf d) results) as liftedResults.
  assert (depths :
    #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1| =
    #|(case_branch_result ci d'.(ic_mdecl) d'.(ic_idecl) p' d'.(ic_branch) d'.(ic_cdecl)).1|).
  { pose proof (comparison_context_bridge_length bridge) as ambient.
    pose proof (comparison_context_bridge_length branchBridge) as extended.
    unfold ic_context, app_context in extended. rw !length_app in extended. lia. }
  assert (leftsConverted : Chain Σ (ic_context d) (ic_left d) (ic_left d')).
  { unfold ic_left, case_comparison_left.
    pose proof (ic_declared d) as dL. pose proof (ic_declared d') as dR.
    unshelve eapply declared_inductive_to_gen in dL, dR; tea.
    destruct (declared_inductive_inj dL dR) as [em ei].
    rw em ei in depths |- *. rw -depths.
    exact liftedResults. }
  assert (lefts : normal_type_el_eqb Σ d.(ic_sort) nl d'.(ic_sort) ml = true).
  { eapply elComplete;
      [exact smallerLeft|exact branchBridge|exact leftTest|exact leftTest'|exact leftsConverted]. }
  pose proof (irrelevant_case_branch_body_typing d) as bodyTyped.
  pose proof (normal_ctx_bridge_typing wfΣ branchBridge
    (irrelevant_case_branch_body_typing d')) as bodyTyped'.
  pose proof (typing_unique wfΣ _ _ _ _
    (conv_typing wfΣ _  _ _ _ (conversion_retype wfΣ bodies bodyTyped)).2
    bodyTyped') as branchTypes.
  assert (rights : normal_type_el_eqb Σ d.(ic_sort) nr d'.(ic_sort) mr = true).
  { eapply elComplete;
      [exact smallerRight|exact branchBridge|exact rightTest|exact rightTest'|exact branchTypes]. }
  pose proof (irrelevant_case_sort_eqb normalizes injective d) as sortL.
  pose proof (irrelevant_case_sort_eqb normalizes injective d') as sortR.
  exact (el_gen_sorts_eqb_steps _ _ _ _ _ _ _ _ sortL sortR lefts,
    el_gen_sorts_eqb_steps _ _ _ _ _ _ _ _ sortL sortR rights).
Qed.

(** An irrelevant case with a nonempty constructor list retains two tests. *)
Definition neutral_case_nonempty_irrel_form_property
    (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c brs) n _ _ =>
      forall md id, declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_relevance) = Irrelevant -> id.(ind_ctors) <> [] ->
        ∑ np nctx nret nbs nc nl nr,
          n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
            (normal_instance p.(puinst)) np nctx nret nbs nc
            (nfCons nl (nfCons nr nfNil))
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_nonempty_irrel_form {j}
    (h : certified_derivation Σ j) : neutral_case_nonempty_irrel_form_property j.
Proof.
  induction h; cbn [neutral_case_nonempty_irrel_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - intros md id declared irrelevant nonempty. exfalso.
    pose proof d as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [<- <-]. congruence.
  - intros md id declared irrelevant nonempty.
    exists nparams, nctx, nret, nbs, nc, nl, nr. reflexivity.
  - intros md id declared irrelevant nonempty. exfalso.
    pose proof d as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [<- <-]. congruence.
  - exact IHh.
  - exact IHh1.
Qed.

Lemma singleton_branch_declarative_context_bridge
    {bound Γ Δ ci md id p p' cd br br' n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  conv_ctx Σ (Γ ,,, (case_branch_result ci md id p br cd).1)
    (Γ ,,, (case_branch_result ci md id p' br' cd).1) ->
  deep_branches Σ Γ ci md id p 0 [cd] [br] n ->
  deep_branches Σ Δ ci md id p' 0 [cd] [br'] m ->
  nf_size n <= bound ->
  normal_ctx_bridge Σ (Γ ,,, (case_branch_result ci md id p br cd).1)
    (Δ ,,, (case_branch_result ci md id p' br' cd).1).
Proof.
  intros typesComplete termsComplete bridge contexts left right smaller.
  unfold deep_branches in left, right. depelim left. depelim right.
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contexts
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
    left1 right1 ltac:(cbn [nf_size] in smaller; lia)) as [_ extended].
  exact extended.
Qed.

(** Nonempty SProp cases compare all retained annotations, their erased
    scrutinees, and both guard type forms across convertible contexts. *)
Theorem neutral_case_irrel_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ ci p c brs u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  el_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Irrelevant -> id.(ind_ctors) <> [] ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) u ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete elComplete bridge declared irrelevant nonempty
    agreement left right smaller.
  destruct (declarative_neutral_case_left agreement)
    as (p' & c' & brs' & typs & indices & mdG & idG & node & declaredG &
      predicateSorts & predicates & scrutinees & branchConversions).
  subst u.
  destruct (normal_derivation_neutral_case_nonempty_irrel_form left
    md id declared irrelevant nonempty)
    as (np & nctx & nret & nbs & nc & nl & nr & shape).
  destruct (normal_derivation_neutral_case_nonempty_irrel_form right
    md id declared irrelevant nonempty)
    as (mp & mctx & mret & mbs & mc & ml & mr & shape').
  subst n m.
  destruct (normal_derivation_neutral_case_irrel_inv left)
    as (ciL & pL & cL & brsL & dL & nIL & ?s_nIL &
      nodeL & _ & _ & _ & _ & _ & testLL & testRL & sideL & typedBranchesL &
      argsL & contextL & returnL & branchesL & normalL).
  destruct (normal_derivation_neutral_case_irrel_inv right)
    as (ciR & pR & cR & brsR & dR & nIR & ?s_nIR &
      nodeR & _ & _ & _ & _ & _ & testLR & testRR & sideR & typedBranchesR &
      argsR & contextR & returnR & branchesR & normalR).
  noconf nodeL. noconf nodeR.
  pose proof declared as dg. pose proof declaredG as dG.
  pose proof (ic_declared dL) as dLdecl. pose proof (ic_declared dR) as dRdecl.
  unshelve eapply declared_inductive_to_gen in dg, dG, dLdecl, dRdecl; tea.
  destruct (declared_inductive_inj dg dG) as [mdEqG idEqG].
  destruct (declared_inductive_inj dg dLdecl) as [mdEqL idEqL].
  destruct (declared_inductive_inj dg dRdecl) as [mdEqR idEqR].
  rw mdEqG idEqG in predicates.
  rw mdEqL idEqL in sideL typedBranchesL argsL contextL returnL branchesL.
  rw mdEqR idEqR in sideR typedBranchesR argsR contextR returnR branchesR.
  pose proof (ic_one_constructor dL) as ctorsL.
  pose proof (ic_one_constructor dR) as ctorsR.
  rw idEqL in ctorsL. rw idEqR in ctorsR.
  assert (sameCtor : dR.(ic_cdecl) = dL.(ic_cdecl)) by congruence.
  pose proof branchesL as singletonL. pose proof branchesR as singletonR.
  rw sameCtor in singletonR.
  rw -ctorsL -(ic_one_branch dL) in branchesL.
  rw -ctorsR -(ic_one_branch dR) in branchesR.
  pose proof (typing_wf_local (ic_scrutinee dL)) as wfΓ.
  pose proof (case_side_conditions_bridge wfΣ bridge wfΓ sideR) as sideRHere.
  pose proof (case_branch_typing_bridge wfΣ bridge wfΓ typedBranchesR) as typedBranchesRHere.
  pose proof (args_declarative_comparison_step termsComplete bridge
    (conv_ctx_inst_All2 predicates.1) argsL argsR
    ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideRHere predicates)
    as [contextsConverted returnsConverted].
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contextsConverted
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnL))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnR))
    contextL contextR ltac:(cbn [nf_size] in smaller; lia))
    as [contextsEqual extended].
  assert (returnsEqual :
      normal_type_el_eqb Σ p.(psort) nret p'.(psort) mret = true).
  { pose proof sideL as [_ _ _ _ _ _ _ _ _ _ _ epsL].
    pose proof sideR as [_ _ _ _ _ _ _ _ _ _ _ epsR].
    cbn in epsL, epsR. rw epsL epsR.
    eapply elComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact returnL|exact returnR|exact returnsConverted]. }
  pose proof (branches_conv_comparison_step normalizes injective typesComplete termsComplete
    elComplete bridge wfΓ declared sideL sideRHere predicates
    typedBranchesL typedBranchesRHere typedBranchesR
    branchConversions branchesL branchesR
    ltac:(cbn [nf_size] in smaller; lia)) as branchesEqual.
  pose proof (proof_declarative_comparison_step normalizes injective (s := sSProp) typesComplete
    bridge eq_refl normalL normalR scrutinees
    ltac:(cbn [nf_size] in smaller; lia)) as scrutineesEqual.
  pose proof sideL as sideMetaL. pose proof sideRHere as sideMetaR.
  destruct sideMetaL as [_ predL instanceL _ _ _ _ _ _ _ _ _].
  destruct sideMetaR as [_ predR instanceR _ _ _ _ _ _ _ _ _].
  assert (lenL : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 predL). }
  assert (lenR : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 predR). }
  pose proof (branches_declarative_agreement_of_typing wfΓ declared
    instanceL instanceR (unbox predicates.2.1) lenL lenR predicates.1
    typedBranchesL typedBranchesRHere branchConversions) as branchAgreement.
  assert (oneBranch :
    conv_ctx Σ (Γ ,,, (case_branch_result ci md id p dL.(ic_branch) dL.(ic_cdecl)).1)
      (Γ ,,, (case_branch_result ci md id p' dR.(ic_branch) dL.(ic_cdecl)).1) ×
    (∑ T, convSpec0 typing Σ
      (Γ ,,, (case_branch_result ci md id p dL.(ic_branch) dL.(ic_cdecl)).1)
       dL.(ic_branch).(bbody) dR.(ic_branch).(bbody) T)).
  { set cd := dL.(ic_cdecl) in ctorsL |- *.
    set br := dL.(ic_branch).
    set br' := dR.(ic_branch).
    assert (branchesLeft : brs = [br]) by exact (ic_one_branch dL).
    assert (branchesRight : brs' = [br']) by exact (ic_one_branch dR).
    unfold branches_declarative_agreement in branchAgreement.
    rw ctorsL branchesLeft branchesRight in branchAgreement.
    depelim branchAgreement.
    unfold case_branch_result. rw !case_branch_type_fst. assumption. }
  destruct oneBranch as [branchContexts bodyConversions].
  pose proof (singleton_branch_declarative_context_bridge typesComplete termsComplete
    bridge branchContexts singletonL singletonR
    ltac:(cbn [nf_size] in smaller; lia)) as branchBridge.
  assert (guardBridge : normal_ctx_bridge Σ (ic_context dL) (ic_context dR)).
  { unfold ic_context. rw mdEqL idEqL mdEqR idEqR sameCtor. exact branchBridge. }
  assert (guardBodies : ∑ T, convSpec0 typing Σ (ic_context dL)
     dL.(ic_branch).(bbody) dR.(ic_branch).(bbody) T).
  { unfold ic_context. rw mdEqL idEqL. exact bodyConversions. }
  pose proof sideL as [_ _ _ _ _ _ _ _ _ _ _ epsL1].
  pose proof sideR as [_ _ _ _ _ _ _ _ _ _ _ epsR1].
  cbn in epsL1, epsR1.
  destruct ((normal_derivation_comparison_sound wfΣ normalizes injective _ returnL).2 _ _ _ _ _ _ _
      extended returnL returnR ltac:(rw -epsL1 -epsR1; exact returnsEqual))
    as [[cmin [cminL cminR]] upper].
  rw -epsL1 -epsR1 in cminL cminR upper.
  destruct (leq_sort_sup_of_common _ _ _ _ cminL cminR) as [leL leR].
  assert (upperHere : wf_sort Σ (Sort.sup p.(psort) p'.(psort)) ->
    convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) dL.(ic_mdecl) dL.(ic_idecl) p)
       (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
      (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
      (tSort (Sort.sup p.(psort) p'.(psort)))).
  { intros hU. first [rw -mdEqL -idEqL | rw mdEqL idEqL | idtac].
    exact (upper _ hU leL leR). }
  destruct (irrelevant_case_guard_declarative_comparison_step normalizes injective dL dR
    typesComplete elComplete bridge guardBridge agreement leL leR upperHere guardBodies testLL testRL testLR testRR
    ltac:(cbn [nf_size] in smaller; lia) ltac:(cbn [nf_size] in smaller; lia))
    as [leftTestsEqual rightTestsEqual].
  assert (instancesEqual : normal_form_eqb Σ
    (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true).
  { apply normal_instance_eqb_spec. exact (unbox predicates.2.1). }
  cbn [normal_form_eqb branches_el_gen list_el_gen].
  now rw predicateSorts !eqb_refl instancesEqual argsEqual contextsEqual
    returnsEqual branchesEqual scrutineesEqual leftTestsEqual rightTestsEqual.
Qed.

(** All case forms share the same smaller-child comparison interface. *)
Theorem neutral_case_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {bound Γ Δ ci p c brs u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  el_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) u ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete elComplete bridge declared agreement left right smaller.
  destruct id.(ind_relevance) eqn:relevance.
  - eapply (neutral_case_relevant_declarative_comparison_step normalizes injective); eassumption.
  - destruct id.(ind_ctors) eqn:constructors.
    + assert (empty : brs = []).
      { destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts
          (normal_derivation_typing Σ _ left))
          as (ps & md' & id' & declared' & returnType & scrutinee & side & branches).
        pose proof declared as dg. pose proof declared' as dg'.
        unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
        destruct (declared_inductive_inj dg dg') as [declarations inductives].
        rw declarations inductives in branches.
        destruct branches as [_ branches]. rw constructors in branches.
        depelim branches. reflexivity. }
      subst brs.
      eapply (neutral_case_empty_declarative_comparison_step normalizes injective); eassumption.
    + eapply (neutral_case_irrel_declarative_comparison_step normalizes injective);
        try eassumption.
      rw constructors. discriminate.
Qed.

End RecursiveComparison.

End AbstractPositivity.

Set Default Goal Selector "!".
